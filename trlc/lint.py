#!/usr/bin/env python3
#
# TRLC - Treat Requirements Like Code
# Copyright (C) 2022-2026 Bayerische Motoren Werke Aktiengesellschaft (BMW AG)
#
# This file is part of the TRLC Python Reference Implementation.
#
# TRLC is free software: you can redistribute it and/or modify it
# under the terms of the GNU General Public License as published by
# the Free Software Foundation, either version 3 of the License, or
# (at your option) any later version.
#
# TRLC is distributed in the hope that it will be useful, but WITHOUT
# ANY WARRANTY; without even the implied warranty of MERCHANTABILITY
# or FITNESS FOR A PARTICULAR PURPOSE. See the GNU General Public
# License for more details.
#
# You should have received a copy of the GNU General Public License
# along with TRLC. If not, see <https://www.gnu.org/licenses/>.

from collections import deque

from trlc import ast
from trlc.errors import Message_Handler, TRLC_Error
from trlc.vcg import VCG


class Linter:
    def __init__(self, mh, stab, verify_checks, debug_vcg):
        # lobster-exclude: Not safety relevant
        assert isinstance(mh, Message_Handler)
        assert isinstance(stab, ast.Symbol_Table)
        assert isinstance(verify_checks, bool)
        assert isinstance(debug_vcg, bool)

        self.mh = mh
        self.stab = stab
        self.verify_checks = verify_checks
        self.debug_vcg = debug_vcg

        self.abstract_extensions = {}
        self.checked_types = set()

    def perform_sanity_checks(self):
        # lobster-exclude: Not safety relevant
        ok = True
        for package in self.stab.values(ast.Package):
            for n_typ in package.symbols.values(ast.Type):
                try:
                    self.verify_type(n_typ)
                except TRLC_Error:
                    ok = False

        # Complain about abstract types without extensions
        # lobster-trace: LRM.Abstract_Type_Not_Extended
        for package in self.stab.values(ast.Package):
            for n_typ in package.symbols.values(ast.Record_Type):
                if n_typ.is_abstract and not self.abstract_extensions[n_typ]:
                    self.mh.check(
                        n_typ.location,
                        f"abstract type {n_typ.name} does not have any extensions",
                        "abstract_leaf_types",
                    )

        # Complain about non-optional self or mutual recursion
        self.verify_record_recursion()

        return ok

    def verify_type(self, n_typ):
        # lobster-exclude: Not safety relevant
        assert isinstance(n_typ, ast.Type)

        if n_typ in self.checked_types:
            return
        else:
            self.checked_types.add(n_typ)

        if isinstance(n_typ, ast.Record_Type):
            self.verify_record_type(n_typ)

        elif isinstance(n_typ, ast.Tuple_Type):
            self.verify_tuple_type(n_typ)

        elif isinstance(n_typ, ast.Array_Type):
            self.verify_array_type(n_typ)

        elif isinstance(n_typ, ast.Union_Type):
            invalid_members = [
                t
                for t in n_typ.types
                if not isinstance(t, (ast.Record_Type, ast.Tuple_Type))
            ]
            if invalid_members:
                for t in invalid_members:
                    self.mh.error(
                        n_typ.location,
                        f"{t.__class__.__name__} {t.name} is not a Record_Type "
                        "or Tuple_Type",
                        fatal=False,
                    )
                return
            # lobster-trace: LRM.Union_Type_Minimum_Members
            if len(n_typ.types) == 1:
                if isinstance(n_typ.types[0], ast.Record_Type):
                    message = (
                        "union type with a single member is equivalent to a"
                        " plain record reference"
                    )
                else:
                    message = (
                        "union type with a single tuple member is equivalent to a"
                        " plain tuple type"
                    )
                self.mh.check(
                    n_typ.location,
                    message,
                    "union_single_type",
                )
            # lobster-trace: LRM.Union_Type_No_Subtype_Relations
            for i, t_i in enumerate(n_typ.types):
                for j, t_j in enumerate(n_typ.types):
                    if (
                        i != j
                        and isinstance(t_i, ast.Record_Type)
                        and isinstance(t_j, ast.Record_Type)
                        and t_i is not t_j
                        and t_i.is_subclass_of(t_j)
                    ):
                        self.mh.check(
                            n_typ.location,
                            "%s is a subtype of %s which is already"
                            " in this union" % (t_i.name, t_j.name),
                            "union_redundant_subtype",
                        )
            for member_type in n_typ.types:
                self.verify_type(member_type)

    def verify_tuple_type(self, n_tuple_type):
        assert isinstance(n_tuple_type, ast.Tuple_Type)

        # Detect confusing separators
        # lobster-trace: LRM.Tuple_Based_Literal_Ambiguity
        previous_was_int = False
        previous_was_bad_sep = False
        bad_separator = None
        location = None
        for n_item in n_tuple_type.iter_sequence():
            if previous_was_bad_sep:
                assert isinstance(n_item, ast.Composite_Component)
                if isinstance(n_item.n_typ, ast.Builtin_Integer):
                    explanation = [
                        "For example 0%s100 would be a base %u literal"
                        % (bad_separator, {"b": 2, "x": 16}[bad_separator]),
                        "instead of the tuple segment 0 %s 100." % bad_separator,
                    ]
                else:
                    explanation = [
                        "For example 0%s%s would be a lexer error"
                        % (bad_separator, n_item.n_typ.get_example_value()),
                        "instead of the tuple segment 0 %s %s."
                        % (bad_separator, n_item.n_typ.get_example_value()),
                    ]

                self.mh.check(
                    location,
                    "%s separator after integer component"
                    " creates ambiguities" % bad_separator,
                    "separator_based_literal_ambiguity",
                    "\n".join(explanation),
                )

            elif isinstance(n_item, ast.Composite_Component) and isinstance(
                n_item.n_typ, ast.Builtin_Integer
            ):
                previous_was_int = True

            elif (
                isinstance(n_item, ast.Separator)
                and previous_was_int
                and n_item.to_string() in ("x", "b")
            ):
                previous_was_bad_sep = True
                bad_separator = n_item.to_string()
                location = n_item.location

            else:
                previous_was_int = False
                previous_was_bad_sep = False

        # Walk over components
        for n_component in n_tuple_type.components.values():
            self.verify_type(n_component.n_typ)

        # Verify checks
        if self.verify_checks:
            vcg = VCG(mh=self.mh, n_ctyp=n_tuple_type, debug=self.debug_vcg)
            vcg.analyze()

    def verify_record_type(self, n_record_type):
        # lobster-exclude: Not safety relevant
        assert isinstance(n_record_type, ast.Record_Type)

        # Mark abstract extensions
        if n_record_type.is_abstract:
            if n_record_type not in self.abstract_extensions:
                self.abstract_extensions[n_record_type] = set()
        elif n_record_type.parent:
            ancestor = n_record_type.parent
            while ancestor is not None and ancestor.is_abstract:
                if ancestor not in self.abstract_extensions:
                    self.abstract_extensions[ancestor] = set()
                self.abstract_extensions[ancestor].add(n_record_type)
                ancestor = ancestor.parent

        # Walk over components
        for n_component in n_record_type.components.values():
            self.verify_type(n_component.n_typ)

        # Verify checks
        if self.verify_checks:
            vcg = VCG(mh=self.mh, n_ctyp=n_record_type, debug=self.debug_vcg)
            vcg.analyze()

    def verify_array_type(self, n_typ):
        # lobster-exclude: Not safety relevant
        assert isinstance(n_typ, ast.Array_Type)

        if n_typ.upper_bound is None:
            pass
        elif n_typ.lower_bound > n_typ.upper_bound:
            self.mh.check(
                n_typ.loc_upper,
                "upper bound must be at least %u" % n_typ.lower_bound,
                "impossible_array_types",
            )
        elif n_typ.upper_bound == 0:
            self.mh.check(
                n_typ.loc_upper, "this array makes no sense", "impossible_array_types"
            )
        elif n_typ.upper_bound == 1 and n_typ.lower_bound == 1:
            self.mh.check(
                n_typ.loc_upper,
                "array of fixed size 1 should not be an array",
                "weird_array_types",
                "An array with a fixed size of 1 should not\nbe an array at all.",
            )
        elif n_typ.upper_bound == 1 and n_typ.lower_bound == 0:
            self.mh.check(
                n_typ.loc_upper,
                "do not use an array with bounds [0 .. 1]; "
                "use a non-array component with a default value",
                "weird_array_types",
                "Declare the component using the array's element type.\n"
                "Use `optional` or `= null` when absence is meaningful, "
                "or provide a non-null default value.\n",
            )

    def _find_import_location(self, cu, name, is_wildcard):
        # lobster-exclude: Utility function
        for raw_name, raw_loc, raw_wildcard, _tokens in cu.raw_imports:
            if raw_name == name and raw_wildcard == is_wildcard:
                return raw_loc
        return None

    def _import_in_markup(self, file, item, include_descendants=False):
        # lobster-exclude: Utility function
        # A package referenced in a markup string counts as used. For a
        # wildcard root, a reference to any descendant package also counts.
        for token in file.lexer.tokens:
            literal = token.ast_link
            if not isinstance(literal, ast.String_Literal):
                continue
            if not literal.has_references:
                continue
            for reference in literal.references:
                if reference.package.name == item.name:
                    return True
                if include_descendants and reference.package.name.startswith(
                    item.name + "."
                ):
                    return True
        return False

    def verify_imports(self):
        # lobster-trace: LRM.Wildcard_Import
        for file in self.mh.sm.all_files.values():
            if not file.primary and not file.secondary:
                continue
            cu = file.cu
            if not cu.imports and not cu.wildcard_roots:
                continue

            # Redundant explicit imports already covered by a wildcard import.
            for item in cu.imports:
                root = cu.covered_by_wildcard(item)
                if root is None:
                    continue
                imp_location = self._find_import_location(cu, item.name, False)
                if imp_location is not None:
                    self.mh.check(
                        imp_location,
                        "redundant import %s, already covered by"
                        " wildcard import %s.*" % (item.name, root.name),
                        "unused_imports",
                        "Consider deleting this import statement.",
                    )

            # Unused explicit imports.
            for item in cu.imports:
                if item in cu.referenced_imports:
                    continue
                # Skip the ones already reported as redundant above.
                if cu.covered_by_wildcard(item) is not None:
                    continue
                if self._import_in_markup(file, item):
                    continue
                imp_location = self._find_import_location(cu, item.name, False)
                if imp_location is not None:
                    self.mh.check(
                        imp_location,
                        "unused import %s" % item.name,
                        "unused_imports",
                        "Consider deleting this import statement if not needed.",
                    )

            # Unused wildcard imports (no package in the subtree referenced).
            for root in cu.wildcard_roots:
                if root in cu.referenced_imports:
                    continue
                if self._import_in_markup(file, root, include_descendants=True):
                    continue
                imp_location = self._find_import_location(cu, root.name, True)
                if imp_location is not None:
                    self.mh.check(
                        imp_location,
                        "unused wildcard import %s.*" % root.name,
                        "unused_imports",
                        "Consider deleting this import statement if not needed.",
                    )

            # Trivial wildcard imports (root has no sub-packages).
            # lobster-trace: LRM.Wildcard_Trivial
            for root in cu.wildcard_roots:
                if not root.sub_packages.table:
                    # Skip if already reported as unused (deleting is better
                    # advice than replacing).
                    if root not in cu.referenced_imports:
                        continue
                    if self._import_in_markup(file, root, include_descendants=True):
                        continue
                    imp_location = self._find_import_location(cu, root.name, True)
                    if imp_location is not None:
                        self.mh.check(
                            imp_location,
                            "wildcard import %s.* is equivalent to import %s"
                            " since %s has no sub-packages"
                            % (root.name, root.name, root.name),
                            "unused_imports",
                            "Consider replacing with: import %s" % root.name,
                        )

    @staticmethod
    def _record_sort_key(rec):
        # lobster-exclude: Utility function
        return (
            rec.n_package.name,
            rec.location.line_no or 0,
            rec.location.col_no or 0,
            rec.name,
        )

    @classmethod
    def _is_type_grounded(cls, n_typ, grounded, concrete_subtypes):
        # lobster-exclude: Utility function
        if isinstance(n_typ, ast.Record_Type):
            subtypes = concrete_subtypes.get(n_typ, [])
            if subtypes:
                return any(sub in grounded for sub in subtypes)
            return n_typ in grounded
        if isinstance(n_typ, ast.Tuple_Type):
            return all(
                cls._is_type_grounded(comp.n_typ, grounded, concrete_subtypes)
                for comp in n_typ.all_components()
                if not comp.optional
            )
        if isinstance(n_typ, ast.Array_Type):
            if n_typ.element_type is None or n_typ.lower_bound == 0:
                return True
            if n_typ.upper_bound is not None and n_typ.upper_bound < n_typ.lower_bound:
                return True
            return cls._is_type_grounded(
                n_typ.element_type, grounded, concrete_subtypes
            )
        if isinstance(n_typ, ast.Union_Type):
            members = n_typ.members()
            if not members:
                return True
            return any(
                cls._is_type_grounded(member, grounded, concrete_subtypes)
                for member in members
            )
        return True

    @classmethod
    def _collect_ungrounded_targets(
        cls, n_typ, grounded, concrete_subtypes, ungrounded_set, tuple_path=()
    ):
        # lobster-exclude: Utility function
        if cls._is_type_grounded(n_typ, grounded, concrete_subtypes):
            return
        if isinstance(n_typ, ast.Record_Type):
            if n_typ in ungrounded_set:
                yield (n_typ, tuple_path)
        elif isinstance(n_typ, ast.Tuple_Type):
            for comp in n_typ.iter_components():
                if not comp.optional:
                    yield from cls._collect_ungrounded_targets(
                        comp.n_typ,
                        grounded,
                        concrete_subtypes,
                        ungrounded_set,
                        tuple_path + ((n_typ, comp),),
                    )
        elif isinstance(n_typ, ast.Array_Type):
            if n_typ.element_type is not None and n_typ.lower_bound >= 1:
                yield from cls._collect_ungrounded_targets(
                    n_typ.element_type,
                    grounded,
                    concrete_subtypes,
                    ungrounded_set,
                    tuple_path,
                )
        elif isinstance(n_typ, ast.Union_Type):
            for member in n_typ.members():
                yield from cls._collect_ungrounded_targets(
                    member,
                    grounded,
                    concrete_subtypes,
                    ungrounded_set,
                    tuple_path,
                )

    @staticmethod
    def _find_cyclic_sccs(nodes, adj):
        # lobster-exclude: Utility function
        index_counter = 0
        indices = {}
        lowlink = {}
        stack = []
        on_stack = set()
        cyclic_sccs = []

        # Iterative Tarjan's strongly connected components algorithm to avoid
        # hitting Python's recursion limit on deep type graphs.
        for start in nodes:
            if start in indices:
                continue
            call_stack = [(start, 0)]
            while call_stack:
                node, edge_idx = call_stack[-1]
                if edge_idx == 0:
                    indices[node] = index_counter
                    lowlink[node] = index_counter
                    index_counter += 1
                    stack.append(node)
                    on_stack.add(node)

                neighbors = adj.get(node, ())
                if edge_idx < len(neighbors):
                    call_stack[-1] = (node, edge_idx + 1)
                    target = neighbors[edge_idx][0]
                    if target not in indices:
                        call_stack.append((target, 0))
                    elif target in on_stack:
                        lowlink[node] = min(lowlink[node], indices[target])
                else:
                    call_stack.pop()
                    if call_stack:
                        parent = call_stack[-1][0]
                        lowlink[parent] = min(lowlink[parent], lowlink[node])
                    if lowlink[node] == indices[node]:
                        scc = []
                        while True:
                            member = stack.pop()
                            on_stack.remove(member)
                            scc.append(member)
                            if member is node:
                                break
                        has_self_loop = any(
                            edge[0] is node for edge in adj.get(node, ())
                        )
                        if len(scc) > 1 or has_self_loop:
                            cyclic_sccs.append(scc)

        return cyclic_sccs

    @staticmethod
    def _find_witness_cycle(anchor, scc_set, adj):
        # lobster-exclude: Utility function
        queue = deque()
        visited = set()
        for dst, edge_kind, edge_info in adj.get(anchor, ()):
            if dst not in scc_set or dst is anchor or dst in visited:
                continue
            visited.add(dst)
            queue.append((dst, [(anchor, edge_kind, edge_info, dst)]))

        while queue:
            cur, path = queue.popleft()
            for dst, edge_kind, edge_info in adj.get(cur, ()):
                if dst not in scc_set or dst is cur:
                    continue
                next_path = path + [(cur, edge_kind, edge_info, dst)]
                if dst is anchor:
                    return next_path
                if dst not in visited:
                    visited.add(dst)
                    queue.append((dst, next_path))
        return []

    @staticmethod
    def _format_cycle(path, format_name):
        # lobster-exclude: Utility function
        parts = []
        for src, edge_kind, edge_info, dst in path:
            if edge_kind == "component":
                comp, tuple_path = edge_info
                step = f"{format_name(src)}.{comp.name}"
                if tuple_path:
                    via = " -> ".join(
                        f"{t_typ.name}.{t_comp.name}" for t_typ, t_comp in tuple_path
                    )
                    step = f"{step} (via {via})"
                parts.append(step)
            else:
                parts.append(f"{format_name(src)} (extended by {format_name(dst)})")
        if path and path[-1][1] == "component":
            parts.append(format_name(path[-1][3]))
        return " -> ".join(parts)

    def _report_recursion_scc(self, scc, adj):
        # lobster-exclude: Utility function
        scc_set = set(scc)
        ordered = sorted(scc, key=self._record_sort_key)

        if len(ordered) == 1:
            rec = ordered[0]
            seen_comps = {}
            for dst, edge_kind, edge_info in adj.get(rec, ()):
                if dst is not rec or edge_kind != "component":
                    continue
                comp, tuple_path = edge_info
                if comp not in seen_comps or len(tuple_path) < len(seen_comps[comp]):
                    seen_comps[comp] = tuple_path

            descs = []
            comp_names = []
            for comp, tuple_path in seen_comps.items():
                desc = comp.name
                if tuple_path:
                    via = " -> ".join(
                        f"{t_typ.name}.{t_comp.name}" for t_typ, t_comp in tuple_path
                    )
                    desc = f"{desc} (via {via})"
                if comp.member_of is not rec:
                    ref = self.mh.cross_file_reference(comp.location)
                    desc = f"{desc} (inherited from {comp.member_of.name} at {ref})"
                descs.append(desc)
                comp_names.append(comp.name)

            if len(descs) == 1:
                explanation = (
                    f"Component {descs[0]} requires a non-optional reference to"
                    f" {rec.name}.\n"
                    "Without an optional reference or an array with lower bound 0,\n"
                    f"instances of {rec.name} can only be created with circular"
                    " references.\n"
                    f"Consider marking {comp_names[0]} as optional"
                    " (or using = null)."
                )
            else:
                explanation = (
                    f"Components {', '.join(descs)} require non-optional references"
                    f" to {rec.name}.\n"
                    "Without an optional reference or an array with lower bound 0,\n"
                    f"instances of {rec.name} can only be created with circular"
                    " references.\n"
                    "Consider marking them as optional (or using = null)."
                )
            self.mh.check(
                rec.location,
                f"record type {rec.name} has a non-optional self-reference",
                "non_optional_recursion",
                explanation,
            )
            return

        # Pick the first record in declaration order that declares an outgoing
        # component edge inside the SCC so abstract bases without fields do
        # not steal the diagnostic anchor from their concrete subtypes.
        anchor = ordered[0]
        for rec in ordered:
            if any(
                dst in scc_set and edge_kind == "component"
                for dst, edge_kind, _ in adj.get(rec, ())
            ):
                anchor = rec
                break

        multi_package = len({rec.n_package for rec in ordered}) > 1

        def format_name(rec):
            return rec.fully_qualified_name() if multi_package else rec.name

        display_order = [anchor] + [rec for rec in ordered if rec is not anchor]
        names = [format_name(rec) for rec in display_order]
        if len(names) == 2:
            participants = f"{names[0]} and {names[1]}"
        else:
            participants = f"{', '.join(names[:-1])}, and {names[-1]}"

        cycle_path = self._find_witness_cycle(anchor, scc_set, adj)
        lines = []
        if cycle_path:
            lines.append(f"Cycle: {self._format_cycle(cycle_path, format_name)}")
        for other in display_order[1:]:
            ref = self.mh.cross_file_reference(other.location)
            lines.append(f"{format_name(other)} is declared at {ref}.")
        lines.append("Without an optional reference or an array with lower bound 0,")
        lines.append(
            "instances of these types can only be created with circular references."
        )
        lines.append(
            "Consider marking at least one component in the cycle as optional"
            " (or using = null)."
        )

        self.mh.check(
            anchor.location,
            f"non-optional mutual recursion between {participants}",
            "non_optional_recursion",
            "\n".join(lines),
        )

    def verify_record_recursion(self):
        # lobster-trace: LRM.Non_Optional_Recursion
        records = []
        for package in self.stab.values(ast.Package):
            for n_typ in package.symbols.values(ast.Record_Type):
                records.append(n_typ)

        if not records:
            return

        concrete_subtypes = {rec: [] for rec in records}
        for rec in records:
            if rec.is_abstract:
                continue
            ancestor = rec
            while ancestor is not None:
                if ancestor in concrete_subtypes:
                    concrete_subtypes[ancestor].append(rec)
                ancestor = ancestor.parent

        # Compute the least fixed point of record types that can be
        # instantiated without cyclic references. Abstract types without any
        # concrete subtypes are evaluated on their own components so that an
        # unextended abstract base without cycles does not trigger false
        # recursion warnings (it is already reported by abstract_leaf_types).
        candidate_records = [
            rec for rec in records if not rec.is_abstract or not concrete_subtypes[rec]
        ]
        grounded = set()
        changed = True
        while changed:
            changed = False
            for rec in candidate_records:
                if rec in grounded:
                    continue
                if all(
                    self._is_type_grounded(comp.n_typ, grounded, concrete_subtypes)
                    for comp in rec.all_components()
                    if not comp.optional
                ):
                    grounded.add(rec)
                    changed = True

        ungrounded = [
            rec
            for rec in records
            if not self._is_type_grounded(rec, grounded, concrete_subtypes)
        ]
        if not ungrounded:
            return

        ungrounded_set = set(ungrounded)
        comp_adj = {}
        for rec in ungrounded:
            edges = []
            for comp in rec.all_components():
                if comp.optional:
                    continue
                for target, tuple_path in self._collect_ungrounded_targets(
                    comp.n_typ, grounded, concrete_subtypes, ungrounded_set
                ):
                    edges.append((target, "component", (comp, tuple_path)))
            comp_adj[rec] = edges

        # Pass 1: cycles formed purely by non-optional component references.
        pass1_sccs = self._find_cyclic_sccs(ungrounded, comp_adj)
        reported_nodes = set()
        findings = []
        for scc in pass1_sccs:
            reported_nodes.update(scc)
            findings.append((scc, comp_adj))

        # Pass 2: remaining cycles that arise because an abstract type has no
        # non-recursive concrete subtype (e.g. Sub extends Base { child Base }).
        remaining = [rec for rec in ungrounded if rec not in reported_nodes]
        if remaining:
            remaining_set = set(remaining)
            full_adj = {}
            for rec in remaining:
                full_edges: list[tuple] = [
                    edge for edge in comp_adj[rec] if edge[0] in remaining_set
                ]
                if rec.is_abstract:
                    for sub in concrete_subtypes[rec]:
                        if sub in remaining_set:
                            full_edges.append((sub, "subtype", None))
                full_adj[rec] = full_edges

            for scc in self._find_cyclic_sccs(remaining, full_adj):
                findings.append((scc, full_adj))

        findings.sort(
            key=lambda item: min(self._record_sort_key(rec) for rec in item[0])
        )
        for scc, adj in findings:
            self._report_recursion_scc(scc, adj)
