# TRLC Markdown Requirements Writing Guide

This guide is for requirement authors who write `.trlc.md` content.

It explains how to structure requirement documents and which Markdown constructs are supported by the parser.

## Purpose

Use `.trlc.md` when you want to define TRLC requirements in Markdown while keeping content readable for reviewers.

## Minimal File Shape

```md
# PackageName
import SomePackage <br>
import AnotherPackage

## RecordIdentifier
| Property | Value |
|----------|-------|
| type     | Requirement |
| asil     | SomePackage.ASIL.B |

### top_level
true

### description
This is a multi-line field value.
You can continue writing text on multiple lines.

<hr><br><hr>
```

## Supported Syntax and Behavior

| Markdown construct                    | Meaning                                    | Rule / Constraint                                                                                                                                     | Description                                                                                                                                                                                         |
| ------------------------------------- | ------------------------------------------ | ----------------------------------------------------------------------------------------------------------------------------------------------------- | --------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| `# PackageName`                       | Package declaration                        | Must be exactly one whitespace-free token. May be a nested package name, i.e. identifier-safe segments separated by `.` (for example `# ns.app`).     | Groups and organizes all requirements defined in the file under one namespace. Can be imported by other `.trlc.md` files to reference its types and values.                                         |
| `import pkg`                          | Import package declaration                 | Allows zero or more imports, directly after the package declaration. Nested names (`import ns.base`) and wildcards (`import ns.*`) are supported. See "Packages and Imports" below for how `<br>` tags between imports are handled. | Makes the types and enum values defined in another package available in current files. Each `import` statement accepts exactly one package name; use multiple `import` lines for multiple packages. |
| `## RequirementName`                 | Requirement/record name declaration        | Heading text must already be a valid TRLC identifier.                                                                                                 | Declares a named requirement object. The name is the unique identifier of this requirement within the package.                                                                                       | 
| Requirement property table            | Requirement property and field assignments | Mandatory under each `##`. Table should follow this format: `\| Property \| Value \|`, `\|----\|----\|`, then one or more `\| key \| value \|` rows. | Defines key-value properties for the requirement/record. The header and separator are for table structure/readability, and each data row maps to a field assignment.                                |
| `type` property row                   | Requirement/record type declaration        | Mandatory once per requirement block; value must match the record type name defined in RSL (case-sensitive).                                          | Record is opened only when the `type` row is found. Without it, the requirement block is skipped.                                                                                                   |
| `### FieldName` + single scalar line | Field assignment (scalar)                  | One-line scalar values can be inferred as enum/boolean/number.                                                                                        | Useful for short typed values.                                                                                                                                                                      |
| `### FieldName` + multi-line block   | Field assignment (string block)            | Preserves raw paragraph/list/table/link content as one string block; trims only leading/trailing blank lines.                                         | Useful for long-form fields such as descriptions.                                                                                                                                                   |
| `<hr>`                                | Visual separator                           | No parsing effect.                                                                                                                                    | Improves readability only.                                                                                                                                                                          |
| `<hr><br><hr>`                        | Visual separator between requirements      | No parsing effect.                                                                                                                                    | Improves readability only.                                                                                                                                                                          |
| `<details>` and `</details>`           | Collapsible content                        | Ignored within a requirement; their contents are parsed normally. Escaped tags are preserved as text.                                                 | A `<summary>...</summary>` block is ignored and must have a closing tag.                                                                                                                            |
| HTML comments (`<!-- ... -->`)         | Literal comment text                       | Tags inside comments do not count as opening or closing paired tags. Comment text in a field is preserved as field content.                           | Use comments to show tag-like examples without affecting `<details>` or `<summary>` matching.                                                                                                       |
| Anchors and URLs                      | Plain string content                       | Preserves full literal text exactly.                                                                                                                  | Link syntax is stored as literal text; URLs are not resolved or validated by parser logic.                                                                                                          |

## Packages and Imports

The `# PackageName` heading and the `import` lines that follow it are the
markdown spelling of the TRLC preamble: the heading replaces the `package`
keyword, everything else follows the `package_name` and `import_clause`
grammar of the language reference manual. This means `.trlc.md` files have
the same package semantics as `.trlc` files:

- nested package names, e.g. `# ns.app` or `import ns.base`
- wildcard imports, e.g. `import ns.*`, which make `ns` and every package
  below it visible
- the same diagnostics, e.g. importing the current package, importing the
  same package twice, or referring to an unknown package

Some Markdown exporters write adjacent imports on one line, joined by an
HTML break tag, e.g. `import base<br>import support`. A genuine `<br>`,
`<br/>`, or `<BR>` tag between two `import` clauses is treated exactly like
a newline, so this is accepted as if it were two separate `import` lines.
Only a real break tag is recognized this way; any other `<...>` markup is
left as-is and will be rejected as an invalid package name, the same as it
would be on a single `import` line.

Unlike a plain `import ns`, a wildcard import `import ns.*` does not enable
using an **unqualified** type name for records declared directly in `ns`.
Types reached through a wildcard import must always use their full
package-qualified name (e.g. `ns.Greeting`, not `Greeting`) in the `type`
row of a requirement's property table.

```md
# ns.app

import ns.*

## Hello_World
| Property | Value            |
|----------|------------------|
| type     | ns.base.Greeting |
```

As in `.trlc` files, every parent package must exist, so `ns` must be
declared before `ns.app` can be used.

## Writing Rules to Follow

- Use identifier-safe names for `#`, `##`, and `###` headings.
- A `#` heading may additionally contain `.` to name a nested package.
- Always include a requirement property table under each `##` record.
- Use a two-column header followed immediately by a separator row such as
  `| --- | --- |`, then two-column property rows. Each separator cell requires
  at least three hyphens; optional colons specify column alignment.
- Always include a `type` row in that table.
- Place the record property table before any `###` field headings. Tables under
  `###` are field content, even if they contain a `type` row; they cannot supply
  the record's required type or other record attributes.
- A property can be defined either in the property table (`| key | value |`) or using a `### FieldName` block.
- Keep the first table row as a header row (`Property | Value`).
- Use `<hr>` and `<hr><br><hr>` for readability; `<br>` is also accepted as a line-break for import statements.
- Recognized paired tags (`details` and `summary`) must have matching opening
  and closing tags within the same requirement. Details blocks may be nested.
  Missing opening or closing tags produce an error. Escaped tags and tags
  inside HTML comments do not count as opening or closing tags. Content inside
  a summary block is ignored.

## Tuple-Reference Arrays

Fields declared as an array of tuples can be written directly in Markdown.

**Supported layouts:**

```md
// Table cell — comma-separated, fully qualified
| refs | Pkg.item_a @ 1 , Pkg.item_b @ 2 |

// Table cell — <br>-separated
| refs | Pkg.item_a @ 1 <br> Pkg.item_b @ 2 |

// Field block — one per line (flexible whitespace around separator)
### refs
Pkg.item_a @ 1
Pkg.item_b @ 2
Pkg.item_c         @         3

// Field block — comma-separated
### refs
Pkg.item_a @ 1, Pkg.item_b @ 2

// Unqualified — same-package item, package prefix may be omitted
### refs
item_a @ 1
item_b @ 2

// Mixed — qualified (cross-package) and unqualified (same-package) in one array
### refs
item_a @ 1, OtherPkg.item_b @ 2

// Markdown link text is accepted; the URL target is ignored.
| derived_from | [req1@26](doc.md#req1), req2, [req3](ignored.md#req3) |
```

All LRM separator kinds are supported: `@`, `:`, `;`, and plain identifier (e.g. `covers`).

**Rules:**

- References may be **fully qualified** (`Pkg.item_name sep version`) or **unqualified** (`item_name sep version`).
  - Use the unqualified form when the item is defined in the **same package** as the current file (`# PackageName` heading).
  - Use the qualified form when referencing an item from a **different package**.
  - Both forms can be mixed in the same array.
- Do **not** use bracket notation `[...]` — it conflicts with Markdown URL syntax and produces an error.
- An entry may be written as a Markdown link `[label](target)`. The label is parsed as the reference (for example `req1@26` or `req2`); the target is **ignored** in this version and is not checked.
- The label must be a valid identifier, optionally followed by a separator and an integer version. An invalid entry (for example `[req 1](doc.md)`) is reported as an error.
- A reference without a version (`req2`) is only valid if the tuple declares its version component as `optional`.

## Plain (Non-Tuple) Arrays

Fields declared as an array of a non-tuple type -- `Integer`, `Decimal`,
`Boolean`, `String`, `Token`, an enum, or a plain record reference -- can also be
written directly in Markdown, the same way as tuple-reference arrays.

**Supported layouts:**

```md
// Table cell — comma-separated
| numbers | 1, 2, 3 |

// Table cell — <br>-separated
| tags | "alpha" <br> "beta" |

// Field block — one per line
### numbers
1
2
3

// Field block — comma-separated
### modes
Mode.Fast, Mode.Slow

// Plain record references — qualified or same-package unqualified
### refs
item_a, OtherPkg.item_b

// A single value needs no comma
### numbers
42
```

**Rules:**

- Each entry must match the field's declared element type:
  - `Integer`/`Decimal`: a plain number, optionally signed (e.g. `-3`, `2.5`).
  - `Boolean`: `true` or `false`.
  - `Token`: a single unquoted word (see "Token Fields" below).
  - `String`: plain text, or a double-quoted string (e.g. `"alpha"`). Use quotes
    if the value itself must contain a comma.
  - An enum: `EnumType.Literal` (qualified the same way as a scalar enum value).
  - A plain record reference: an identifier, qualified (`Pkg.item`) or
    unqualified for the same package (`item`) -- **without** a tuple
    separator/version suffix (that syntax is reserved for tuple-array fields).
- Entries are separated by commas, newlines, or `<br>`, exactly like
  tuple-reference arrays.
- Do **not** use bracket notation `[...]` — it conflicts with Markdown URL
  syntax and produces an error, same as for tuple-reference arrays.

## Token Fields

Fields declared with the builtin type `Token` (see the "Tokens" section of
the language reference manual) hold a single word. The value is written
without quotes at the start and end, in a table row or in a single-line
`### FieldName` block:

```md
| ref | REQ-123 |

### ref
REQ-123
```

**Rules:**

- A token contains no whitespace, comma or bracket
  (`(`, `)`, `[`, `]`, `{`, `}`). A value with whitespace, or a value that
  spans several lines, is an error.
- A token does not start or end with a quote. Quoted text, or a value that
  starts or ends with a quote, is an error. A quote in the middle of a token
  (for example `abc"def`) is part of the token.
- A token cannot contain `//` or `/*`, as in `.trlc` files. A value that
  contains either sequence is an error.
- A `Token` array is written like any other plain array (comma, newline or
  `<br>` separated), and each entry must be a single token.
- A union type may contain `Token`; a value that is a valid token (see the
  rules above) is then the `Token` member. As in `.trlc` files, such a union
  cannot also contain a record type or a tuple type with separators.
- `Token` values behave like `String` values in checks.

## Troubleshooting

### Error: unexpected character in heading

- Cause: `##` or `###` heading is not identifier-safe.
- Fix: rename heading to a TRLC-style identifier (for example `My_Record_Name`).

### Record skipped due to missing type

- Cause: no `type` row in the property table.
- Fix: add `| type | SomeType |`.

### Value not typed as expected

- Cause: value does not match scalar pattern, or body is multi-line.
- Fix: keep typed scalar values on a single line under `### FieldName`.

### Error: bracket notation for tuple-reference arrays is not supported

- Cause: array value written with `[...]` (e.g. `[Pkg.item @ 1]`).
- Fix: remove the brackets and use comma or newline separation instead.

### Error: bracket notation for array fields is not supported

- Cause: a plain (non-tuple) array value written with `[...]` (e.g. `[1, 2, 3]`).
- Fix: remove the brackets and use comma or newline separation instead.

### Error: invalid entry '...' in array field '...'

- Cause: one of the comma/newline-separated entries does not match the
  field's declared element type (for example `two` in an `Integer [1 .. *]`
  field, or `item_a @ 1` in a plain record-reference array).
- Fix: use a value matching the element type -- see "Plain (Non-Tuple)
  Arrays" above.

### Error: array field '...' has no elements

- Cause: the field's declared array requires at least one element (its
  lower bound is 1 or more), but the field is present (as a table row or
  field block) with a blank value, e.g. `| numbers | |` or a
  `### numbers` block with no content.
- Fix: provide at least one value of the field's declared element type.
- Note: if the field's array is declared with a lower bound of 0 (e.g.
  `Integer [0 .. *]`), a blank value is accepted as a valid empty array
  and does not raise this error.

### Array field parsed as plain string

- Cause: the field is not declared as an array in the RSL model (e.g. it is
  a plain scalar `String`), so the whole value is stored as a single string.
- Fix: check that the RSL field is declared with array bounds (e.g.
  `refs ItemRef [1 .. *]` or `tags String [1 .. *]`).

