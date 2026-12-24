# TRLC Release Notes

## Language support

The TRLC tool and the Language Reference Manual have got a seperate versioning each.
The
[version mapping table](https://bmw-software-engineering.github.io/trlc/lrm-versions.html#tool-lrm-mapping)
explains how the manual versions are associated with the tool releases.

## Limitations

The new `Markup_String` type currently has limited language support,
but we expect to add more features surrounding it later. (For example
quantifying over all references.)

The `--verify` feature has several limitations that can create false
alarms and cause inaccurate or impossible counter-examples to be
generated in the following situations:

* Decimal numbers may generate real or irrational examples.
* Quantifiers.
* Tuples in arrays.
* Markup_Strings are treated just like strings (i.e. they do not carry
  a constraint yet about legal syntax of inline references).
* The builtin `matches` function.

## Changelog

### 4.0.2-dev

* [TRLC] Add new option `--mode {development,strict,strict-fail-fast}` to
  control how errors and warnings affect checking and the exit code.
  * `strict` (the default, matching previous behaviour): keeps checking
    after errors or warnings and reports all of them at the end. Returns a
    non-zero exit code if any error was found.
  * `development`: behaves like `strict`, but returns exit code 0 even if
    errors were found.
  * `strict-fail-fast`: stops at the very first error instead of continuing
    to check further. Warnings collected so far are still shown, and the
    exit code is non-zero.
  * In every mode, a syntax error stops the run immediately with a
    non-zero exit code.
  * This option replaces `--no-user-warnings` and `--no-error-recovery`.
    Using either of them is now an error that points to `--mode`:
    * `--no-error-recovery` is replaced by `--mode strict-fail-fast`.
    * Warnings can no longer be suppressed from the command line.

### 4.0.1

* [TRLC] Tuple-array entries in `.trlc.md` files can omit optional trailing
  fields, so users only need to provide the values required for an entry.
  Invalid integers are rejected with an example of the expected tuple format,
  helping users correct the entry.

* [TRLC] Fix array fields in `.trlc.md` files: arrays of integers, decimals,
  booleans, strings, enumeration values, and record references are now parsed
  correctly, alongside tuple-reference arrays.

* [LRM, TRLC] Added the builtin type `Token`: an unquoted word without
  whitespace or commas. It behaves like a `String` in checks, may be used
  in arrays and union types, but not in tuples. See the "Tokens" section of
  the LRM. Plain-array and scalar `Token` values in `.trlc.md` files are
  described in the
  [Markdown writing guide](trlc/TRLC_MARKDOWN_REQUIREMENTS_WRITING_GUIDE.md).

* [TRLC] Fixed a bug where a blank `.trlc.md` field for an optional
  component (for example a tuple) raised a spurious error instead of
  being treated as not provided.

* [LRM, TRLC] TRLC supports UTF-8 byte order marks (BOMs) in RSL, TRLC, and
  Markdown source files.

* [BAZEL] Load `py_test`, `py_library`, and `py_binary` from
  `@rules_python//python:defs.bzl` instead of relying on `native.py_test` or
  built-in rule autoloading, so TRLC works with Bazel 9 out of the box.

* [TRLC] Fix `expected expression of type X, got Y instead` when accessing a
  component inherited from a parent record through a reference to an
  extension of that record. For example `ref.level`, where `level` is
  declared in `Base` and `ref` references a `Leaf` that extends `Base`
  (directly or transitively).


### 4.0.0

* [TRLC] Removed the `--no-lint` option. Lint checks are always enabled.

* [LRM, TRLC] The LRM now defines the option to provide default values for
  record components.

* [TRLC] Validate matching opening and closing `<details>` and `<summary>`
  tags in `.trlc.md` files, ignoring tag-like text inside HTML comments.
  Record property tables must have a two-column Markdown header and separator
  row.

* [TRLC, LRM] Union types can include previously declared tuple types as
  alternatives alongside record types.

* [TRLC] Removed the `--error-on-warnings` option.


### 3.1.3

* [BAZEL] `trlc_requirements_test` and `trlc_specification_test` accept an
  `args` list with extra TRLC command-line arguments (for example
  `--error-on-warnings`). Previously passing `args` failed because the
  macros set it themselves.

* [BAZEL] The default entry point and library of `trlc_requirements_test`
  and `trlc_specification_test` are resolved relative to the TRLC module,
  so a dependent module may import TRLC under a different repository name.


### 3.1.2

* [LRM, TRLC] Tuple-reference arrays in `.trlc.md` files now accept entries
  written as Markdown links, e.g. `[req1@26](doc.md#req1)`, and entries
  without a version. The link target is ignored. An invalid entry in a
  tuple-reference array field is now reported with a dedicated error.

* [LRM, TRLC] A type may now be used before its declaration within the same
  `.rsl` file, as the type of a record component, the type of a tuple
  field, or a member of a union type.

* [TRLC] Ignore </br> tags at the end of import statements in `trlc.md` files.

* [TRLC] Dropped support for sections in `trlc.md` files.


### 3.1.1

* [TRLC] Add `--exclude PATH` and `--exclude-from-file FILE` command line
  options to skip specific files or directories from processing.
  `--exclude` takes a single path; `--exclude-from-file` reads paths from a
  text file, one per line (empty lines and lines starting with `#` are
  ignored). Both can be specified more than once and combined; anything
  under an excluded directory is skipped as well.


### 3.1.0

* [TRLC] Drop support for Python versions below 3.10. TRLC now requires
  Python 3.10 through 3.14.

* [TRLC_RST] Fix trlc_rst rendering plain-String description fields as broken
  field lists

* [TRLC] Add support for tuple-reference arrays in `.trlc.md` files.
  Supports comma, `<br>`, and newline separation, and all LRM separator
  kinds (`@`, `:`, `;`, identifier). Bracket notation is not supported.

* [LRM, TRLC] Add support for nested package hierarchies and wildcard imports.
  See the [Subpackages Tutorial](documentation/TUTORIAL-PACKAGE.md#subpackages)
  for more detail.

* [TRLC] Markdown (`.trlc.md`) files now share the TRLC preamble
  grammar: the `# PackageName` heading may name a nested package and
  `import` may name a nested package or use a wildcard, with the same
  diagnostics as `.rsl`/`.trlc` files.

* [TRLC] Fix a crash when a markdown (`.trlc.md`) file contains an
  `import` statement.

* [TRLC] Fix `--verify` crashing with a `KeyError` in the CVC5 backend
  when a `checks` block dereferences a record field whose type has an
  enum or tuple component that was not otherwise referenced first.
  This could happen when a tuple or enumeration type is first referenced while
  translating a  quantifier body (e.g. `forall` over an array whose element is
  a tuple with a union-record-typed or abstract-record-typed item field).

### 3.0.1

* [TRLC] Add experimental feature to parse markdown files and interpret their content as trlc objects.
For more details see: https://github.com/bmw-software-engineering/trlc/issues/226

* [Bazel] Update the trlc bazel target to support trlc markdown feature.

### 3.0.0

* [Bazel] Fixed python setup to support other versions than 3.12

* [TRLC_RST] Add CLI support for `--fields` and `--records` filtering.

* [TRLC_RST] Render soft-wrapped description lines as a single RST
  paragraph instead of splitting each line into its own paragraph.
  Insert a blank line to start a new paragraph.

* [TRLC, BAZEL] Removed the support for the CVC5 binary, and hence the
  `--use-cvc5-binary` option is no longer available.
  The option `--verify` now uses the CVC5 Python package
  on all OS, and the CVC5 binary is no longer needed.

* [Sphinx] TRLC Plugin: fix parallel parsing: extension declareds parallel_read_safe -> only merge if worker actually
  owns the document

### 2.0.5

* [TRLC_RST] Render `Markup_String` `[[references]]` as Sphinx cross-references in the RST renderer.

* [TRLC] Add VCG support for field access on record/union references
  (two-phase check analysis, #156 step 2/2).

* [TRLC, API] Fix various typos in the documentation.

* [TRLC, LRM] Allow union types as tuple field types:
  `tuple Ref { item [TypeA, TypeB] separator @ version Integer }` now
  permits a tuple field to reference objects of any of the listed record types.

* [BAZEL] Fix cvc5.BUILD to use platform-aware binary path
  (`bin/cvc5.exe` on Windows, `bin/cvc5` elsewhere).

* [Lint] Fix cascaded abstract types (#183)

### 2.0.4

* [TRLC_RST] Add tool to convert TRLC Requirements to Sphinx RST Files

* [TRLC] Add support for Python 3.14.

* [TRLC, LRM] Add union type syntax for record attributes:
  `parent [TypeA, TypeB]` allows an attribute to reference objects of any of the listed record types.

* [LRM] Refactor `Abstract_Type` requirement

* [TRLC] Rework system tests as Bazel-native golden-file tests: each
  test directory is now a single `py_test` with one method per output
  mode (`output`, `output.brief`, `output.json`, `output.smtlib`),
  selectable via `--test_filter`.

* [TRLC] Add `--log FILE PREFIX` to write all output to FILE
  and strip PREFIX from file paths (used by Bazel system test actions).

* [TRLC] `Message_Handler` now accepts `out_path` to open and manage
  its own output file; use as a context manager to ensure it is closed.

* [TRLC] Update Bazel CVC5 version to 1.3.2.

* [BAZEL] Update Rules Python to 1.1.0

* [BAZEL] Add Rules Lint for Formatting and Linting

* [BAZEL] Update Bazel to 8.5.1

### 2.0.3

* [API] Fix incorrect output of `Integer_Literal.dump()` method.

### 2.0.2

* [TRLC] Fix AssertionError when using Markup_String with triple double quoted strings

* [TRLC] Add linter warning on unused imports.

* [TRLC] Add support for Python 3.13.

* [TRLC] Fix help message for command line argument `--no-detailed-info`.

* [TRLC] Modify behavior of `--brief`:
  the summary showing the total number of processed model and requirement files and
  issues is always printed.

### 2.0.1

* [TRLC] Fix an UnboundLocalError when missing a term
  in an expression.

* [LRM, TRLC] Add check to detect duplicated components of a record when parsing a TRLC file.
  Below is an example of a `*.trlc` file demonstrating the new behavior.
  ```
  Something duplicated
  {
    description = "This is fine!"
    description = "This is the duplicate."  // will be detected as an error
  }
  ```
  The Language Reference Manual has been updated accordingly, and its version
  has been increased to 3.1

### 2.0.0

This new major release includes a number of incompatible
changes. These have been tagged in the changelog.

* [Incompatible, TRLC, LRM, API] New major version as all deprecated
  features have been removed:

  * The deprecated builtin function syntax `trlc:foo` has been
	removed. You should now use `foo` instead.

  * Support for check files has been removed. You can simply move any
    checks into the rsl file.

  * API support surrounding check files in the Source_Manager has been
    removed.

* [Incompatible, TRLC, LRM, API] The LRM had rules that names need to
  be sufficiently distinct, for example having `Foo`, `foo` or `Fo_o`
  in the same namespace would not be allowed. This was previously not
  implemented at all.

  The rules have been strengthened to apply to all names (packages,
  types, literals, objects) and are now enforced. This is also a
  backwards incompatible change as it may invalidate some previously
  valid `.trlc` or `.rsl` files.

* [TRLC] The `--verify` command is now supported on Windows without
  the use of an external `cvc5` install, now that the Python package
  for CVC5 is also available on Windows.

* [TRLC, LRM] New builtin function `oneof`. This can be used to test
  if precisely one of a number of parameters is true. For example:

* [TRLC] The warning about late package declarations is no longer
  issued.

* [TRLC] New command-line flag `-I` which can be used to register
  include directories. You can use this to automatically parse a
  minimal set of file. Normally when invoking e.g. `trlc foo.trlc` this
  will fail, because you did not provide e.g. `foo.rsl`.

  With the `-I` flag you can now automatically let the tool discover
  any dependencies. When using e.g. `trlc -I . foo.trlc` the tool will
  discover it also needs `foo.rsl` and maybe `potato.rsl` which you
  imported in `foo.trlc`.

  Especially in large projects this will be much faster than
  explicitly parsing everything.

* [API] The source manager has a new function
  [register_include](https://bmw-software-engineering.github.io/trlc/manual/infrastructure.html#trlc.trlc.Source_Manager.register_include)
  which should be used before any `register_file` or `register_dir`
  calls.

* [API] *When using includes*, the symbol table will contain packages
  for every discovered package. These are indistinguishable from normal
  (but empty) packages, so if you're relying on iterating over all
  known packages you will find a lot of unused and empty ones now. If
  the include mechanism is not used, then there is no change in
  behaviour.

* [TRLC] Various performance improvements when parsing large files.

* [TRLC] Add `--version` flag that can be used to figure out the
  installed TRLC version.

* [TRLC] Fix bug when creating a lexer with an empty file with
  delivered file content. The lexer attempted to open the file instead
  of using the empty string passed to the constructor.

* [TRLC] Fix a bug in the verifier mistranslating existential
  quantifiers. This could both lead to false alarms and missed bugs.

* [TRLC] Fix a bug parsing record references of incorrect types,
  instead of an ICE we now create an error message.

### 1.2.2

* [API] Add callbacks to the
  [Source_Manager](https://bmw-software-engineering.github.io/trlc/manual/infrastructure.html#trlc.trlc.Source_Manager)
  to notify clients of the parse progress.

### 1.2.1

* [TRLC] New minor version release due to minor API changes and major
  command-line changes.

* [TRLC] When using `--verify` you can now also specify a
  [CVC5](https://github.com/cvc5/cvc5) executable using
  `--use-cvc5-binary`. This allows you to use the `--verify` option on
  platforms where there is no CVC5 PyPI package (i.e. Windows or more
  recent versions of OSX).

* [TRLC] The [PyVCG](https://pypi.org/project/PyVCG) package is now required
  on all platforms. The optional dependency is now
  [CVC5](https://pypi.org/project/cvc5) instead.

* [TRLC] Remove the `--lint` option. Lint messages are now enabled by
  default, and `.trlc` files are processed as well. Instead, there is a
  `--no-lint` option which turns off the extra warnings.

* [TRLC] Add the `--skip-trlc-files` option which disables processing
  of `.trlc` files. Enabling this option is equivalent to the old
  `--lint` mode.

* [TRLC] Add the `--error-on-warnings` option which generates a status
  code of 1 if any warning is raised.

* [TRLC] We now always print a short summary, indicating how many
  files were processed and how many messages were generated. The
  `--show-file-list` option still exists and still prints the complete
  list of files. This summary may be suppressed with the `--brief`
  option.

* [API] The
  [Source_Manager](https://bmw-software-engineering.github.io/trlc/manual/infrastructure.html#trlc.trlc.Source_Manager)
  has new and different constructor flags, although it can still be
  constructed with no parameters.

* [API] The
  [Message_Handler](https://bmw-software-engineering.github.io/trlc/manual/errors.html#trlc.errors.Message_Handler)
  now uses an enumeration instead of a string to signal message
  severity/kind. For normal use this is transparent, but if you
  subclass the message handler then you need to deal with this. The
  category (for lint messages) is now also a separate parameter
  instead of being baked into the message.

* [TRLC] Please note that if you parse messages in CI, the [regex has
  changed
  slightly](https://github.com/bmw-software-engineering/trlc/blob/main/documentation/TUTORIAL-CI.md#parsing-the-output).

* [TRLC] Fix an issue where `--skip-trlc-files` would incorrectly
  register and parse the preamble of `.trlc` files.

* [TRLC] Fix a spurious space in the summary output.

* [TRLC] Fix support for Python 3.11. The package can now be installed
  without issues.

* [TRLC] Fix issue in VCG where the matches function could be
  generated more than once. This was only an issue in the debug output
  and was not visible to users.

### 1.1.10

* [TRLC] Fix missing typechecks for numeric subtypes on value
  assignments. It was possible to assign an integer to a decimal
  component, or the other way around. This now correctly generates an
  error.

* [TRLC, LRM] You can now also write `"""foo"""` string literals. Just
  like the `'''` strings, these can contain newlines.

* [TRLC, LRM] User defined checks are now not allowed to contain a
  newline. However, you can now provide additional information that
  _can_ contain a newline. For example:

  ```trlc
  checks Requirement {
    top_level == true or derived_from != null,
      error "linkage incorrect",
      """You must either link this requirement to other requirements
         using the derived_from attribute, or you need to set
         top_level to true."""
  }
  ```

  Would now produce something like this:

  ```
  Requirement Potato {
              ^^^^^^ checks-5/foo.trlc:3: check error: linkage incorrect
                   | You must either link this requirement to other requirements
                   | using the derived_from attribute, or you need to set
                   | top_level to true.
  ```

  For more details please
  [refer to the LRM](https://bmw-software-engineering.github.io/trlc/lrm-2.9.html#bnf-check_declaration).

### 1.1.9

* [TRLC] Add support for Python 3.11. We now support Python 3.8 up to
  and including 3.11.

* [TRLC] Add new option `--no-detailed-info` which suppresses the
  additional information the linter may add to a message, such as
  counter-examples or reasoning.

* [TRLC] The tool is now much less likely to abort on parse errors,
  instead we continue where it's possible to generate more errors in
  other unrelated packages and declarations. This may occasionally
  generate follow-on errors that look weird, however once you fix the
  earlier errors things should work out.

* [TRLC] Add new option `--no-error-recovery` which restores the old
  behaviour w.r.t. error handling. With this option, every error you
  see is absolutely a real error which you need to fix; but of course
  there could be more errors once you fix them.

* [LRM] Mark `.check` files as a deprecated feature. You should move
  your checks into the corresponding `.rsl` file. The linter also
  complains about these now.

### 1.1.8

* [TRLC] Hotfix for the CVC5 API issue: pinning PyVCG to 1.0.3, which
  in turn pins CVC5 to 1.0.5 (the last known good version).

### 1.1.7

* [TRLC, LRM] Fixed a missing restriction on tuple types that
  permitted interesting nesting of tuples with separators and optional
  components. The restriction forbids any tuple with declared
  separators from having components that are themselves tuples with
  separators. We may relax this restriction in the future to permit
  some combinations where this doesn't lead to parsing problems for
  values.

  The problem can be seen in this example:

  ```trlc
  tuple T {
     a String
	 separator @
	 b optional Integer
  }

  tuple Q {
     a T
	 separator @
	 b optional Integer
  }
  ```

  If we now write `"foo" @ 12` then there is no possible way to
  specify if you meant:

  * Instance of Q where `a` is `"foo" @ 12` and `b` is unspecified
  * Instance of Q where `a` is just `"foo"` and `b` is `12`

* [TRLC, LRM] Fixed LRM and tools allowing empty enumerations. This is
  now explicitly forbidden. It was always unreasonable to do this as
  it would have been impossible to use the enumeration type, and there
  is no legitimate use-case anyway since you cannot add more literals
  later through e.g. a type extension.

* [TRLC] Add alternative entry-point for users who cannot modify their
  PATH. You can now do `python3 -m trlc [args...]` and it works just
  like `trlc [args...]`.

* [TRLC] Fix tool crash when encountering a file not in UTF-8
  encoding. We now print an error message indicating the issue.

* [TRLC] Fix bug when parsing arrays: arrays without comma separators
  were accepted when they should have been rejected.

* [TRLC] Fix tool crash when parsing a file with an unterminated `/*`
  comment.

* [LRM] Fix typo in several places: `.rls` should be `.rsl`.

### 1.1.6

* [TRLC] Add new option `--lint --verify`. This option requires
  [PyVCG](https://pypi.org/project/PyVCG) to be installed (which is
  only available on GNU/Linux or OSX). This option attempts to
  statically verify all checks for freedom of run-time errors (no null
  dereferences, no division by zero, and no array out of bounds
  access). For example with this `.rsl`:

  ```
  type T1 {
    x optional Integer
    y optional Integer
    z          Integer
  }

  checks T1 {
    x != null implies y == x, fatal "potato"
    y != null implies x > 1, warning "potato"
  }
  ```

  The `--lint --verify` option might say:

  ```
  y != null implies x > 1, warning "potato"
                    ^ test1.rsl:11: warning: expression could be null [vcg-evaluation-of-null]
                    | example record_type triggering error:
                    |   T1 bad_potato {
                    |     /* x is null */
                    |     y = 0
                    |     z = 0
                    |   }
  ```

* [Package] Provide Linux and OSX packages, along with the default
  package, which should automatically install PyVCG where it is
  available. On Windows, `pip` should fall back to the platform-agnostic package.

* [TRLC] Add new option `--no-user-warnings` to suppress any warning
  generated from a user-defined check.

* [TRLC] Fix missing static check on exponents (they must not be
  negative).

* [TRLC] Fix missing static check for Boolean types on check
  expressions (tools would crash without error message).

* [TRLC, LRM] Fix several tool crashes when the `null` literal
  appeared in expressions outside equality. Re-worded the section on
  null values in the LRM to be much stricter. We consider this to be a
  bug-fix and not a change of semantics.

* [LRM] Clarify equality semantics for arrays, tuples, and record
  references. Moved the definition of null equality into the same
  place.

### 1.1.5

* [LRM, TRLC] Remove limitation on late packages. You may now declare
  any number of packages in `trlc` files; and you may even import
  them. It is still recommended to have a `rsl` file for a package
  spanning multiple files, even if it's basically blank; however the
  technical limitation and language rules surrounding late packages
  have been removed.

* [LRM, TRLC] Add base 2 and base 16 integer literals. You can now
  write things like `0xdeadbeef` and `0b10010010`. Octal literals are
  not supported.

* [LRM, TRLC] Add support for readability separators in integer and
  decimal literals. You can now write things like `1_000_000.00` or
  `0b1001_0010`.

* [TRLC] Improve --lint output by appending a rule name in the output
  (in a style similar to clang-tidy). In the future it will be
  possible to turn rules off you don't like.

* [TRLC] Relax errors surrounding array sizes, they are now lint
  messages like the language manual suggests.

* [TRLC] A warning is now issued by the tools when encountering a
  duplicate import statement.

* [TRLC] A warning is now issued by the tools when encountering
  duplicate late package declarations.

* [TRLC] New --lint check for detecting tuples with separators that
  could be confused with base 2 or base 16 integer literals.

### 1.1.4

* [TRLC] Improve error messages by using a more human-readable form of
  expected tokens, so now you see `opening brace '{'` instead of
  `C_BRA`.

### 1.1.3

* [TRLC] New API function `fully_qualified_name` for `Record_Object`
  which can be used to get the `package.name` name for any record.

* [TRLC] The API function `to_python_object` now emits fully qualified
  names for record references.

### 1.1.2

* [LRM, TRLC] Also allow `:` and `;` as a tuple field separators.

### 1.1.1

* [LRM, TRLC] New (backwards-incompatible) keywords: `tuple`,
  `separator`, `freeze`, `abstract`, and `final`. New punctuation:
  `@`.

* [LRM, TRLC] Support for tuple types: these are algebraic datatypes
  that also support user-defined syntax. The main use case is
  versioned identifiers, e.g. allowing you to write `12345@42` for
  example to refer to a codebeamer item 12345 at version 42. Instead
  of only allowing this use-case, tuples should be a widely applicable
  generic datatype, for specifying e.g. coordinates, qualified
  information, complex numbers, vectors, etc.

  Have a look at the new [Tuples Tutorial](documentation/TUTORIAL-TUPLES.md) for
  some examples.

* [LRM, TRLC] Support for freezing record components: you can now
  declare that a particular component is always a certain value for
  all instances of that record type. This is not the same as a
  "default" value, instead that value can never be changed,
  overwritten, or unfrozen again.

  Have a look at the updated [Catch-all base types
  tutorial](documentation/TUTORIAL-OPTIONAL-BASE.md) for an example.

* [LRM, TRLC] Support for abstract and final types: abstract must be
  extended before they can be used, and final types cannot gain new
  components.

  Have a look at the new [Advanced tips &
  tricks](documentation/TUTORIAL-ADVANCED-TYPES.md) tutorial for examples.

* [TRLC] Introducing the tuple type required significant
  reorganisation of the AST, to mark this significant backwards
  incompatible change we have increased the minor version instead of
  just the patch version. The key incompatible changes are:

  * New base-class for record types and tuple types, called
    `Composite_Type`.

  * Components and fields now share the same type
    `Composite_Component`.

  * New base-class `Typed_Entity` for entities with a type, in which
    case the type is stored in the `n_typ` attribute. The entities
    `Quantified_Variable`, `Composite_Component` (previously
    `Record_Component`), `Enumeration_Literal_Spec`, and
    `Record_Object` are now typed entities, and their inconsistent
    attribute for their type is now `n_typ` consistently.

  * Renamed `n_record` to `n_type` for `Composite_Component` (formally
    `Record_Component`).

* [TRLC] Fix unary operators in array aggregates; this used to crash
  the tools and now works as expected.

* [TRLC] Fix anchoring of some error messages which incorrectly linked
  to the declaration of `x` instead of the part of the expression
  where `x` was used.

* [TRLC] Warning and error messages that show source context now strip
  leading spaces to preserve space.

* [TRLC] User defined types (records, enumerations, and tuples) now
  all subclass from `Concrete_Type` in the API which provides a useful
  new function: `fully_qualified_name()` which returns something like
  `package.typename`. These types are now also python hashable, so you
  can create dictionaries and sets with them without issues.

### 1.0.13

* [TRLC] Do not enter (sub-)directories named `bazel-*`. This
  behaviour can be turned off by using the new option
  `--include-bazel-dirs`.

* [TRLC] Add new option `--show-file-list` which dumps, on success,
  all files processed by the tool.

* [TRLC] Error messages now show all files relative to the current
  working directory.

### 1.0.12

* [TRLC, LRM] New type `Decimal` which allows you to specify values
  such as `0.1` with infinite precision. These are a subset of
  rational numbers.

* [TRLC, LRM] New implicitly declared built-in functions `Integer` and
  `Decimal` which can be used to convert a value to an `Integer` and
  `Decimal` respectively. The language does not support implicit
  conversion, you will have to make sure all types are converted
  correctly yourself.

* [TRLC, LRM] new type `Markup_String` which is a special kind of
  `String` that behaves in exactly the same way. However, you reference
  other TRLC records directly: `for example see [[potato,
  package.wibble]]`. These references are checked and validated by
  TRLC.

### 1.0.11

* [TRLC] You can now provide more than one directory on the
  command-line to process, as well as individual files. If no files or
  directories are provided the default is now to analyse the current
  directory `.` including all subdirectories.

* [TRLC] In error messages that reference another file+location more
  of the path is now shown to help you find the problem. For example
  instead of `previous definition at foo.rsl:1` you now would get
  `previous definition at potato/foo.rsl:1`.

### 1.0.10

* [TRLC] Fix issue where TRLC could sometimes return 0 instead of 1 if
  there were non-fatal errors.

* [TRLC] Fix missing array length checks. Arrays now correctly have
  their desired size enforced.

### 1.0.9

* [LRM] The LRM for TRLC is [now written in
  TRLC](https://github.com/bmw-software-engineering/trlc/tree/main/language-reference-manual). There
  is also an [HTML
  version](https://bmw-software-engineering.github.io/trlc/lrm.html)
  available for easier reading. During conversion, we fixed a number of
  issues in the LRM (missing keywords, etc.) and made a few cleanups
  and simplifications; however the language and its semantics have not
  changed.

* [LRM, TRLC] Add support for existential quantification. This
  introduces a new keywords `exists`.

* [LRM, TRLC] Also permit `in` and `not in` for arrays. This is a
  convenient short-cut for existential quantification over an array to
  test for membership.

* [LRM, TRLC] Fix oversight in the LRM, not allowing `true` and
  `false` to appear as values.

### 1.0.8

* [TRLC] Fix ICE when attempting to parse completely empty files.

* [LRM, TRLC] Two minor improvements for the handling of triple quoted
  strings: empty lines are now ignored when removing common leading
  whitespace, and trailing whitespace is stripped.

### 1.0.7

* [TRLC] Implement missing feature: integer values in record
  declarations can be prefixed by a unary `+` or `-`.

* [TRLC] Make parse order of files more predictable (which also makes
  error messages more predictable) and not so dependent on filesystem
  ordering.

### 1.0.6

* [LRM, TRLC] Support declarations of checks in the `.rsl` files. This
  means you don't need to have a separate check file, allowing you to
  implement your process or business logic closer to the type
  declarations. Dedicated check files continue to be supported.

* [LRM, TRLC] Rework builtin functions to not have the ugly `trlc:`
  prefix. Builtin functions now look more natural, e.g. `len` instead
  of `trlc:len`. The legacy functions will remain as a deprecated
  feature, and we'll remove them at a future date.

* [TRLC] Fix bug in array parsing and evaluation.

* [TRLC] Add the first two checks to the `--lint` option: one about
  misleading unary operators, and another on using deprecated
  functions.

* [TRLC] Fix a bug where a record reference to a type extension
  instead of the base type was not permitted, when it should be.

### 1.0.5

* [TRLC] Add `--brief` mode intended for CI. Expand tutorial to
  explain how it works.

* [TRLC] Add two new API functions (a [simpler
  lookup](https://bmw-software-engineering.github.io/trlc/manual/ast.html#trlc.ast.Symbol_Table.lookup_assuming)
  and [inheritance
  checking](https://bmw-software-engineering.github.io/trlc/manual/ast.html#trlc.ast.Record_Type.is_subclass_of)
  for record types).

### 1.0.4

* [LRM, TRLC] First public release
