# TRLC Tutorial (Basic Concepts)

This is part of the [TRLC Tutorial](TUTORIAL.md).

## Integrating in CI

TRLC has a special option `--brief` that is designed to integrate the
TRLC tooling into CI. It modifies the output, where normally you'd see
something like this:

```
Requirement fuel {
            ^^^^ car.trlc:13: error: required component critical (see model.rsl:5) is not defined
```

Running in `--brief` mode produces this instead:

```
car.trlc:13:13: trlc error: required component critical (see model.rsl:5) is not defined
```

## Parsing the output

The output is designed to be machine parseable, with the following
regular expression to match:

```
(.*)\.(rsl|trlc|check)(:\d+(:\d+)?)? trlc (check )?(warning|error|issue): .*
```

The components of this regular expression are:

* filename (with optional line (with optional column))
* message kind, with the following options:
  * trlc error (syntax or compiler errors)
  * trlc issue (user mistakes, e.g. potential division by zero)
  * trlc warning (warnings from the language)
  * trlc check warning (user defined warnings)
  * trlc check error (user defined errors or fatal errors)
* message

## Enabling extra checks

The TRLC tools also come with a static analysis mode that performs
additional checks. To enable this use `--verify`, and it requires the
optional dependency [CVC5](https://pypi.org/project/cvc5/) (GNU/Linux
only). It is strongly suggested to turn this on in CI.

The TRLC tool goes beyond what the language definition requires and
produces additional messages that may be helpful. For example it warns
you if you're trying to unconditionally dereference an optional
component in a check.

```
len(description) >= 10, "too short"
    ^^^^^^^^^^^ evaluation_of_null.rsl:8: issue: expression could be null [vcg-evaluation-of-null]
              | example record_type triggering error:
              |   Requirement bad_potato {
              |     /* description is null */
              |   }
Processed 1 model and 0 requirement files and found 1 warning
```

## Return code and `--mode`

The `--mode` option controls how errors and warnings affect checking
and the return code:

| Mode               | Behaviour                                                                                 | Return code                      |
|--------------------|-------------------------------------------------------------------------------------------|----------------------------------|
| `strict` (default) | Keeps checking after errors and warnings, and shows everything found at the end.          | 1 if there is any error, else 0  |
| `development`      | Same as `strict`.                                                                         | 0, unless a syntax error stops the run |
| `strict-fail-fast` | Stops at the very first error. Warnings found up to that point are still shown.           | 1 if there is any error, else 0  |

In all modes, syntax errors and other fatal errors stop the tool
immediately with a non-zero return code, and warnings alone (user or
language warnings) never cause a non-zero return code.

Use `strict` or `strict-fail-fast` in CI. The `development` mode is
useful locally, for example when you want to see all messages without
a failing exit status interrupting your workflow.

The former options `--no-user-warnings` and `--no-error-recovery` have
been removed. Use `--mode strict-fail-fast` instead of
`--no-error-recovery`; warnings can no longer be suppressed.
