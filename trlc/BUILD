load("@rules_python//python:defs.bzl", "py_library")
load("@trlc_dependencies//:requirements.bzl", "requirement")

py_library(
    name = "trlc",
    srcs = [
        "__init__.py",
        "__main__.py",
        "_ast_node.py",
        "ast.py",
        "errors.py",
        "lexer.py",
        "lexer_md.py",
        "lint.py",
        "location_md.py",
        "math.py",
        "nested.py",
        "parser.py",
        "traceability.py",
        "trlc.py",
        "trlc_markdown_parser.py",
        "vcg.py",
        "version.py",
    ],
    visibility = ["//visibility:public"],
    deps = [
        requirement("pyvcg"),
        requirement("cvc5"),
    ],
)
