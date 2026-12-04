# Copilot Instructions for TRLC (Starter)

Use these instructions for any work in this repository.

## Project profile

- Repository: TRLC (Treat Requirements Like Code), Python reference
  implementation plus docs and Bazel integration.
- Priorities: language correctness, deterministic behavior, and keeping spec/docs/tests aligned.
- Runtime constraints: Python 3.10–3.14 supported.

## Default workflow

1. Read nearby docs before changing behavior:
   - `documentation/architecture.md`
   - `documentation/dev_setup.md`
   - `documentation/LRM.md` and `language-reference-manual/` for language-level changes
2. Prefer small, focused patches that solve root causes.
3. Prefer the target style below, even when surrounding code uses older patterns.
4. Introduce style migration incrementally in touched areas; avoid
   broad no-op rewrites.
5. When touching `language-reference-manual/lrm.trlc`, increment the
   LRM version only if it has not already been incremented since the
   latest release tag (`trlc-*`); check git tags/history first, then keep
   related references/docs in sync.
6. Update `CHANGELOG.md` for every user-facing change intended for the next TRLC
   release.
   This includes changes to the TRLC tool and the TRLC language reference manual.
   Use the latest `trlc-*` release tag as the baseline for identifying changes to
   include, and follow the existing changelog format.
   Do not repeat information that is already captured in other user-facing documentation,
   but provide references to it where appropriate.
   Do not include internal-only changes that are not relevant to end users, such as:
   - internal refactoring that does not affect user-facing behavior,
   - changes to development tooling or build scripts,
   - test additions, removals, or changes.
   Do not mention tests in `CHANGELOG.md`, even when they accompany a user-facing change.
   Describe only the user-facing feature or behavior change.

## Target style migration policy

Adopt the following style over time in production code:

- No `assert` statements for runtime behavior checks in production
  paths; use explicit validation and errors.
- Prefer f-strings over `%` formatting and `.format(...)` for string interpolation.
- Do not use horizontal alignment for assignments, dict colons, or
  similar layout; use regular Python spacing instead.
- Prefer smaller files and split toward one file per class where practical.
- Format code according to Black-compatible conventions; enforced via Ruff
  (`bazel run //:format.fix`) for Python and Buildifier for Starlark/BUILD files.
- Class names shall no longer follow the Ada naming convention, but
  shall be in PascalCase (e.g., `MyClass`).
- Function and method names shall be in snake_case (e.g., `my_function`).

Legacy TRLC code used runtime `assert` checks heavily; migrate away
incrementally by replacing them with explicit validation and proper
error handling in touched code.

When changing existing code, apply these rules in the edited scope where safe.
Old code may remain in legacy style until it is touched for other reasons.

## Environment and commands

Repo is migrating Make→Bazel: prefer Bazel; use Make only if no Bazel target exists.

## Change policy by area

### Python implementation (`trlc/`, `trlc.py`, utilities)

- For behavior changes, prefer system tests. Use unit tests only when
  surrounding classes can be mocked; do not generate RSL/TRLC files or
  construct large object graphs in unit tests. Prefer refactoring production
  assertions into explicit validation to enable mocking over copying legacy test
  patterns.
  It is a long-term refactoring effort to gradually replace runtime `assert` checks with explicit validation.
- Preserve existing public API and CLI semantics unless task explicitly
  requires a breaking change.
- Keep error messages and diagnostics stable where feasible (many tests assert exact output).

### Problem signaling with Message_Handler

- Use `Message_Handler` for all user-visible diagnostics in parser, lexer,
  checker, and related tooling code. Do not introduce ad-hoc `print(...)`
  based error/warning output.
- Prefer the dedicated API methods:
  - `mh.error(location, message, explanation=None, fatal=True, user=False)`
    for errors. Use `fatal=False` only when recovery is intentional.
  - `mh.warning(location, message, explanation=None, user=False)` for
    non-fatal warnings.
  - `mh.check(location, message, check, explanation=None)` for lint/check
    style findings that need a check category.
  - `mh.lex_error(location, message)` for lexer-originated fatal errors.
  - `mh.ice_loc(location, message)` only for internal-compiler-error paths.
- For user-facing diagnostics, do not leave `explanation` as `None` unless
  there is truly no actionable guidance possible.
- Prefer explanations that help users fix the issue: describe what went
  wrong, why it is invalid in this context, and the concrete next step.
- Keep explanations specific and stable (avoid vague text like "invalid"
  without remediation guidance).
- Always pass a precise `Location` so diagnostics include source context.
- When an issue originates elsewhere, include
  `mh.cross_file_reference(other_location)` in the explanation text to add
  traceable cross-file context.
- Keep diagnostic wording concise and stable; many tests assert exact output.
- Count semantics are handled by `Message_Handler` (`warnings`, `errors`,
  `suppressed`); do not duplicate manual counters in new code.

### Language and checker behavior

- If language semantics change, update both:
  - language reference/manual sources in `language-reference-manual/` and/or `documentation/`
  - relevant tests and expected outputs
- Keep code, docs, and traceability artifacts logically in sync in the same change.

### Traceability naming for system tests

- In `tests-system/`, folder names start with `rbt`.
- Then use the requirement identifier with `_` replaced by `-`.
- Additional tests for the same requirement use suffixes `-1`, `-2`, `-3`, ...

## Guardrails

- Do not edit generated artifacts unless explicitly requested (for
  example `docs/` HTML output files).
- Do not introduce new dependencies unless necessary; if added, update
  the appropriate requirements files.
- Avoid broad renames/moves unless the task specifically asks for structural changes.
- Keep commits/patches atomic: code + tests + docs that belong to the
  same behavior change.

## Expected Copilot output style

- Explain assumptions briefly when requirements are ambiguous.
- Propose the smallest safe implementation first.
- After edits, run the narrowest relevant checks first, then broader checks if needed.
