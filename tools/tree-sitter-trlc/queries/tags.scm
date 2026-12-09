; TRLC tags.scm — code navigation queries (`tree-sitter tags`)
;
; Capture names follow the standard `@role.kind` vocabulary described at
; https://tree-sitter.github.io/tree-sitter/4-code-navigation.html
; `class` is used for all of TRLC's user-defined type declarations (record
; types, enumerations, tuple types), since the standard vocabulary has no
; dedicated "enum"/"tuple"/"struct" kind. `object` and `field` are common,
; widely-used extensions beyond the official table (e.g. record instances
; and their component/field names).

; ── Type definitions ──────────────────────────────────────
(record_declaration
  name: (described_name
    name: (identifier) @name)) @definition.class

(enumeration_declaration
  name: (described_name
    name: (identifier) @name)) @definition.class

(tuple_declaration
  name: (described_name
    name: (identifier) @name)) @definition.class

; ── Members ───────────────────────────────────────────────
(enumeration_literal
  (described_name
    name: (identifier) @name)) @definition.constant

(component_declaration
  name: (described_name
    name: (identifier) @name)) @definition.field

(field_declaration
  name: (described_name
    name: (identifier) @name)) @definition.field

; ── Record objects (instances) ────────────────────────────
(record_object_declaration
  name: (identifier) @name) @definition.object

; ── Type references ────────────────────────────────────────
(record_declaration
  parent: (qualified_name
    (identifier) @name) @reference.class)

(component_declaration
  type: (qualified_name
    (identifier) @name) @reference.class)

(field_declaration
  type: (qualified_name
    (identifier) @name) @reference.class)

(record_object_declaration
  type: (qualified_name
    (identifier) @name) @reference.class)

; ── Calls ──────────────────────────────────────────────────
(call_expression
  function: (identifier) @name) @reference.call

(call_expression
  function: (member_expression
    member: (identifier) @name)) @reference.call
