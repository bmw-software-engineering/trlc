load("@rules_python//python:defs.bzl", "py_binary", "py_library")

exports_files(
    [
        "clean_coverage.sh",
    ],
    visibility = ["//visibility:public"],
)

py_library(
    name = "verify_hashes",
    srcs = ["verify_hashes.py"],
    visibility = ["//tests-unit:__pkg__"],
)

py_binary(
    name = "verify_hashes_cli",
    srcs = ["verify_hashes.py"],
    main = "verify_hashes.py",
)
