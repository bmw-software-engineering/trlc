import contextlib
import io
import sys
import unittest

from trlc.trlc import trlc as trlc_main


class Test_Removed_Options(unittest.TestCase):
    """The options replaced by --mode must fail with a helpful message."""

    def run_cli(self, *args):
        err = io.StringIO()
        old_argv = sys.argv
        sys.argv = ["trlc", *args]
        try:
            with contextlib.redirect_stdout(io.StringIO()):
                with contextlib.redirect_stderr(err):
                    with self.assertRaises(SystemExit) as ctx:
                        trlc_main()
        finally:
            sys.argv = old_argv
        return ctx.exception.code, err.getvalue()

    def test_no_error_recovery(self):
        rv, err = self.run_cli("--no-error-recovery")
        self.assertEqual(rv, 2)
        self.assertIn("--no-error-recovery has been replaced by --mode", err)
        self.assertIn("--mode strict-fail-fast", err)

    def test_no_user_warnings(self):
        rv, err = self.run_cli("--no-user-warnings")
        self.assertEqual(rv, 2)
        self.assertIn("--no-user-warnings has been replaced by --mode", err)
        self.assertIn("{development,strict,strict-fail-fast}", err)

    def test_removed_options_are_hidden_from_help(self):
        out = io.StringIO()
        old_argv = sys.argv
        sys.argv = ["trlc", "--help"]
        try:
            with contextlib.redirect_stdout(out):
                with self.assertRaises(SystemExit):
                    trlc_main()
        finally:
            sys.argv = old_argv
        self.assertNotIn("--no-error-recovery", out.getvalue())
        self.assertNotIn("--no-user-warnings", out.getvalue())
        self.assertIn("--mode", out.getvalue())


if __name__ == "__main__":
    unittest.main()
