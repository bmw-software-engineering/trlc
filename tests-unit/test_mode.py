import contextlib
import io
import os
import shutil
import sys
import tempfile
import unittest

from trlc.trlc import trlc as trlc_main

RSL_WARNING_ONLY = """package Foo

type T {
    a String
}

checks T {
    len(a) > 3, warning "a must be longer than 3", a
}
"""

RSL_WITH_ERROR = """package Foo

type T {
    a String
}

checks T {
    len(a) > 3, error "a must be longer than 3", a
}
"""

TRLC_VALID = """package Foo

T First {
    a = "po"
}

T Second {
    a = "po"
}
"""

RSL_WITH_FATAL = """package Foo

type T {
    a String
}

checks T {
    len(a) > 3, fatal "a must be longer than 3", a
    len(a) > 4, error "a must be longer than 4", a
}
"""

RSL_ARRAY = """package Foo

type T {
    a String[1 .. 3]
}
"""

TRLC_MISSING_COMMA = """package Foo

T First {
    a = ["x" "y"]
}

T Second {
    a = ["x" "y"]
}
"""

RSL_ENUM = """package Foo

enum E {
    A
    B
}

type T {
    e E
}
"""

TRLC_ENUM_MISMATCH = """package Foo

T First {
    e = C
}

T Second {
    e = C
}
"""

TRLC_SYNTAX_ERROR = """package Foo

T First {
    a = = "po"
}
"""


TRLC_TWO_SYNTAX_ERRORS = """package Foo

T First {
    a = = "po"
}

T Second {
    a = = "po"
}
"""


class Test_Mode(unittest.TestCase):
    """Exit codes and error handling of the --mode command line option."""

    def setUp(self):
        self.tmp = tempfile.mkdtemp()

    def tearDown(self):
        shutil.rmtree(self.tmp, ignore_errors=True)

    def write_model(self, rsl, trlc):
        for name, content in (("foo.rsl", rsl), ("foo.trlc", trlc)):
            with open(os.path.join(self.tmp, name), "w", encoding="utf-8") as f:
                f.write(content)

    def run_cli(self, mode, *args):
        out = io.StringIO()
        old_argv = sys.argv
        sys.argv = ["trlc", "--mode", mode, *args, self.tmp]
        try:
            with contextlib.redirect_stdout(out), contextlib.redirect_stderr(out):
                try:
                    rv = trlc_main()
                except SystemExit as exc:
                    rv = exc.code
        finally:
            sys.argv = old_argv
        return rv, out.getvalue()

    def test_warnings_only_succeed_in_all_modes(self):
        self.write_model(RSL_WARNING_ONLY, TRLC_VALID)
        for mode in ("development", "strict", "strict-fail-fast"):
            with self.subTest(mode=mode):
                rv, out = self.run_cli(mode)
                self.assertEqual(rv, 0, out)
                self.assertIn("check warning", out)

    def test_check_errors_exit_code(self):
        self.write_model(RSL_WITH_ERROR, TRLC_VALID)
        expected = {"development": 0, "strict": 1, "strict-fail-fast": 1}
        for mode, code in expected.items():
            with self.subTest(mode=mode):
                rv, out = self.run_cli(mode)
                self.assertEqual(rv, code, out)
                self.assertIn("check error", out)

    def test_check_errors_are_collected_unless_fail_fast(self):
        self.write_model(RSL_WITH_ERROR, TRLC_VALID)
        expected = {"development": 2, "strict": 2, "strict-fail-fast": 1}
        for mode, count in expected.items():
            with self.subTest(mode=mode):
                _, out = self.run_cli(mode)
                self.assertEqual(out.count("check error"), count, out)

    def test_syntax_error_exit_code(self):
        self.write_model(RSL_WARNING_ONLY, TRLC_SYNTAX_ERROR)
        for mode in ("development", "strict", "strict-fail-fast"):
            with self.subTest(mode=mode):
                rv, out = self.run_cli(mode)
                self.assertEqual(rv, 1, out)
                self.assertIn("error", out)

    def test_syntax_error_stops_the_run(self):
        self.write_model(RSL_WARNING_ONLY, TRLC_TWO_SYNTAX_ERRORS)
        for mode in ("development", "strict", "strict-fail-fast"):
            with self.subTest(mode=mode):
                _, out = self.run_cli(mode)
                self.assertEqual(out.count("encountered"), 1, out)

    def test_fatal_check_exit_code(self):
        self.write_model(RSL_WITH_FATAL, TRLC_VALID)
        expected = {"development": 0, "strict": 1, "strict-fail-fast": 1}
        for mode, code in expected.items():
            with self.subTest(mode=mode):
                rv, out = self.run_cli(mode)
                self.assertEqual(rv, code, out)
                self.assertIn("check error", out)

    def test_fatal_check_stops_only_its_object_unless_fail_fast(self):
        self.write_model(RSL_WITH_FATAL, TRLC_VALID)
        expected = {"development": 2, "strict": 2, "strict-fail-fast": 1}
        for mode, count in expected.items():
            with self.subTest(mode=mode):
                _, out = self.run_cli(mode)
                self.assertEqual(out.count("a must be longer than 3"), count, out)
                self.assertNotIn("a must be longer than 4", out)

    def test_registration_failure_exit_code(self):
        self.write_model(RSL_WARNING_ONLY, TRLC_VALID)
        exclude = os.path.join(self.tmp, "foo.rsl")
        for mode in ("development", "strict", "strict-fail-fast"):
            with self.subTest(mode=mode):
                rv, out = self.run_cli(mode, "-I", self.tmp, "--exclude", exclude)
                self.assertEqual(rv, 1, out)
                self.assertIn("include directory contains an excluded path", out)

    def test_missing_array_comma_stops_the_run(self):
        self.write_model(RSL_ARRAY, TRLC_MISSING_COMMA)
        for mode in ("development", "strict", "strict-fail-fast"):
            with self.subTest(mode=mode):
                rv, out = self.run_cli(mode)
                self.assertEqual(rv, 1, out)
                self.assertEqual(out.count("comma separating"), 1, out)

    def test_enum_mismatch_does_not_stop_the_run(self):
        self.write_model(RSL_ENUM, TRLC_ENUM_MISMATCH)
        expected = {"development": (0, 2), "strict": (1, 2), "strict-fail-fast": (1, 1)}
        for mode, (code, count) in expected.items():
            with self.subTest(mode=mode):
                rv, out = self.run_cli(mode)
                self.assertEqual(rv, code, out)
                self.assertEqual(out.count("unknown symbol C"), count, out)

    def test_default_mode_is_strict(self):
        self.write_model(RSL_WITH_ERROR, TRLC_VALID)
        out = io.StringIO()
        old_argv = sys.argv
        sys.argv = ["trlc", self.tmp]
        try:
            with contextlib.redirect_stdout(out), contextlib.redirect_stderr(out):
                rv = trlc_main()
        finally:
            sys.argv = old_argv
        self.assertEqual(rv, 1, out.getvalue())
        self.assertEqual(out.getvalue().count("check error"), 2, out.getvalue())


if __name__ == "__main__":
    unittest.main()
