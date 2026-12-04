"""System test runner – runs all modes for one test directory.

Arguments are supplied by the ``trlc_system_test`` / ``trlc_partial_test``
macro via Bazel ``args`` on the ``py_test`` target:

  sys.argv[1]  root_dir   -- workspace-relative path of the test root,
                             e.g. "tests-system" or "tests-large-partial"
  sys.argv[2]  test_dir   -- subdirectory name within root_dir

Available modes are discovered at runtime by listing the ``output*`` golden
files present in the test directory.  An optional ``options`` file in the
directory may supply extra trlc flags (whitespace-separated), e.g.
``--no-detailed-info`` or source paths for partial-loading tests.

Path resolution uses only standard Bazel test environment variables
(https://bazel.build/reference/test-encyclopedia):

  TEST_SRCDIR    -- absolute path to the base of the runfiles tree (required)
  TEST_WORKSPACE -- local repository workspace name               (optional)
  TEST_TMPDIR    -- private writable directory for test output     (required)
"""

import difflib
import os
import sys

_RUNFILES_MANIFEST = None

_ROOT_DIR = sys.argv[1]
_TEST_DIR = sys.argv[2]


def _candidate_paths(*parts):
    """Return plausible filesystem paths for runfiles-backed content."""
    test_srcdir = os.environ.get("TEST_SRCDIR")
    workspace = os.environ.get("TEST_WORKSPACE", "_main")
    script_root = os.path.normpath(
        os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..")
    )

    candidates = []
    if test_srcdir:
        candidates.append(os.path.join(test_srcdir, workspace, *parts))
        candidates.append(os.path.join(test_srcdir, *parts))
    candidates.append(os.path.join(script_root, *parts))

    # Keep order stable but avoid duplicate checks.
    return list(dict.fromkeys(os.path.normpath(p) for p in candidates))


def _load_manifest():
    """Load runfiles manifest entries once, if available."""
    global _RUNFILES_MANIFEST  # pylint: disable=global-statement

    if _RUNFILES_MANIFEST is not None:
        return _RUNFILES_MANIFEST

    _RUNFILES_MANIFEST = {}
    manifest_path = os.environ.get("RUNFILES_MANIFEST_FILE")
    if not manifest_path or not os.path.isfile(manifest_path):
        return _RUNFILES_MANIFEST

    with open(manifest_path, encoding="UTF-8") as fh:
        for line in fh:
            line = line.rstrip("\n")
            if not line:
                continue
            logical, sep, physical = line.partition(" ")
            if sep and physical:
                _RUNFILES_MANIFEST[logical] = physical

    return _RUNFILES_MANIFEST


def _manifest_lookup(*parts):
    """Resolve a runfiles logical path via manifest, returning filesystem path."""
    manifest = _load_manifest()
    if not manifest:
        return None

    workspace = os.environ.get("TEST_WORKSPACE", "_main")
    rel = "/".join(parts)
    keys = [f"{workspace}/{rel}", rel]

    for key in keys:
        path = manifest.get(key)
        if path:
            return os.path.normpath(path)

    return None


def _resolve_existing_path(*parts):
    """Resolve a path either from filesystem candidates or runfiles manifest."""
    for candidate in _candidate_paths(*parts):
        if os.path.exists(candidate):
            return candidate

    return _manifest_lookup(*parts)


def _resolve_file(*parts):
    """Resolve a required file path, raising if not found."""
    path = _resolve_existing_path(*parts)
    if path and os.path.isfile(path):
        return path
    raise FileNotFoundError("Unable to resolve file in runfiles: %s" % "/".join(parts))


def _get_modes():
    """Return the list of modes to run, derived from golden files present."""
    test_src = _resolve_existing_path(_ROOT_DIR, _TEST_DIR)
    if test_src and os.path.isdir(test_src):
        return sorted(f for f in os.listdir(test_src) if f.startswith("output"))

    # Native Windows often provides runfiles via manifest without a full
    # directory tree on disk, so discover output files from manifest keys.
    manifest = _load_manifest()
    if manifest:
        workspace = os.environ.get("TEST_WORKSPACE", "_main")
        prefixes = [
            f"{workspace}/{_ROOT_DIR}/{_TEST_DIR}/",
            f"{_ROOT_DIR}/{_TEST_DIR}/",
        ]
        modes = set()
        for logical in manifest:
            for prefix in prefixes:
                if logical.startswith(prefix):
                    rel = logical[len(prefix) :]
                    if "/" not in rel and rel.startswith("output"):
                        modes.add(rel)
                    break
        if modes:
            return sorted(modes)

    raise FileNotFoundError(
        "Unable to resolve test directory in runfiles: %s/%s" % (_ROOT_DIR, _TEST_DIR)
    )


def _get_extra_args():
    """Return extra trlc flags from the optional ``options`` file, or ``[]``."""
    options_path = _resolve_existing_path(_ROOT_DIR, _TEST_DIR, "options")
    if options_path and os.path.isfile(options_path):
        with open(options_path, encoding="UTF-8") as fh:
            return fh.read().split()
    return []


def _run_mode(mode):
    """Run trlc for *mode* and return a diff string, or None on success."""
    # Import inside the function so that coverage instruments trlc.
    from trlc.trlc import trlc  # noqa: PLC0415

    golden_path = _resolve_file(_ROOT_DIR, _TEST_DIR, mode)
    test_src = os.path.dirname(golden_path)
    root = os.path.dirname(test_src)
    sources = test_src + os.sep
    actual_path = os.path.join(os.environ["TEST_TMPDIR"], "actual_" + mode)

    # chdir to root so that relative paths in options files (e.g.
    # "large/pkg.trlc" in tests-large-partial) resolve correctly.
    os.chdir(root)

    args = ["trlc"]

    # Match tests-system/Makefile semantics:
    # plain output runs without --verify; only output.smtlib enables it.
    if mode == "output.smtlib":
        args += ["--verify"]
    elif mode == "output.brief":
        args += ["--brief"]
    elif mode == "output.json":
        args += ["--debug-api-dump"]

    args.extend(_get_extra_args())
    args.append(sources)

    # Add logging configuration last so --log only consumes FILE and optional PREFIX.
    args.extend(["--log", actual_path, root + os.sep])

    sys.argv = args
    trlc()

    with open(actual_path, encoding="UTF-8") as fh:
        actual = fh.read()
    with open(golden_path, encoding="UTF-8") as fh:
        golden = fh.read()

    if actual == golden:
        return None
    return "".join(
        difflib.unified_diff(
            golden.splitlines(keepends=True),
            actual.splitlines(keepends=True),
            fromfile="golden (%s/%s)" % (_TEST_DIR, mode),
            tofile="actual",
        )
    )


failed = []
for _mode in _get_modes():
    diff = _run_mode(_mode)
    if diff is not None:
        print(diff, file=sys.stderr)
        failed.append(_mode)

if failed:
    print("FAILED modes: %s" % ", ".join(failed), file=sys.stderr)
    sys.exit(1)
