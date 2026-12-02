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

        return ok

    def verify_type(self, n_typ, has_default=False):
        # lobster-exclude: Not safety relevant
        assert isinstance(n_typ, ast.Type)
        assert isinstance(has_default, bool)

        if n_typ in self.checked_types:
            return
        else:
            self.checked_types.add(n_typ)

        if isinstance(n_typ, ast.Record_Type):
            self.verify_record_type(n_typ)

        elif isinstance(n_typ, ast.Tuple_Type):
            self.verify_tuple_type(n_typ)

        elif isinstance(n_typ, ast.Array_Type):
            self.verify_array_type(n_typ, has_default=has_default)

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
            self.verify_type(
                n_component.n_typ,
                has_default=n_component.default_value is not None,
            )

        # Verify checks
        if self.verify_checks:
            vcg = VCG(mh=self.mh, n_ctyp=n_record_type, debug=self.debug_vcg)
            vcg.analyze()

    def verify_array_type(self, n_typ, has_default=False):
        # lobster-exclude: Not safety relevant
        assert isinstance(n_typ, ast.Array_Type)
        assert isinstance(has_default, bool)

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
            if has_default:
                self.mh.check(
                    n_typ.loc_upper,
                    "do not use an array for 0 to 1 values when default is used",
                    "weird_array_types",
                    "Use one of these alternatives:\n"
                    "- make the value optional and remove the default\n"
                    "- keep a default value, but use a non-array type\n"
                    "In any case, do not use an array for this pattern.",
                )
            else:
                self.mh.check(
                    n_typ.loc_upper,
                    "consider making this array an optional %s"
                    % n_typ.element_type.name,
                    "weird_array_types",
                    "An array with 0 to 1 components should just\n"
                    "be an optional %s instead." % n_typ.element_type.name,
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
