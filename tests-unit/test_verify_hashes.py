import io
import unittest
from unittest.mock import call, mock_open, patch
from urllib.error import HTTPError, URLError

from util import verify_hashes


class TestVerifyHashes(unittest.TestCase):
    def test_pin_without_hashes_is_reported_as_failure(self):
        lock = "bigtree==0.17.0\n"
        output = io.StringIO()
        expected = {"a" * 64, "b" * 64}
        with (
            patch("sys.argv", ["verify_hashes.py", "requirements.txt"]),
            patch("builtins.open", mock_open(read_data=lock)),
            patch.dict(verify_hashes.os.environ, {"GITHUB_OUTPUT": ""}),
            patch.object(
                verify_hashes, "fetch_pypi_hashes", return_value=expected
            ) as fetch,
            patch("sys.stdout", output),
        ):
            self.assertEqual(verify_hashes.main(), 1)
        fetch.assert_called_once_with("bigtree", "0.17.0")
        self.assertIn(
            "FAIL requirements.txt: bigtree==0.17.0 has incorrect/no hashes",
            output.getvalue(),
        )
        for digest in expected:
            self.assertIn(f"--hash=sha256:{digest}", output.getvalue())

    def test_unpublished_hash_prints_all_expected_hashes(self):
        lock = "example==1.0 \\\n    --hash=sha256:" + "a" * 64 + "\n"
        expected = {"b" * 64, "c" * 64}
        output = io.StringIO()
        with (
            patch("sys.argv", ["verify_hashes.py", "requirements.txt"]),
            patch("builtins.open", mock_open(read_data=lock)),
            patch.dict(verify_hashes.os.environ, {"GITHUB_OUTPUT": ""}),
            patch.object(verify_hashes, "fetch_pypi_hashes", return_value=expected),
            patch("sys.stdout", output),
        ):
            self.assertEqual(verify_hashes.main(), 1)
        for digest in expected:
            self.assertIn(f"--hash=sha256:{digest}", output.getvalue())

    def test_transient_errors_are_retried(self):
        for error in (
            TimeoutError("timeout"),
            URLError("network error"),
            HTTPError("url", 429, "rate limited", {}, None),
            HTTPError("url", 503, "unavailable", {}, None),
        ):
            with self.subTest(error=error):
                response = io.BytesIO(b'{"urls": [{"digests": {"sha256": "abc"}}]}')
                with (
                    patch.object(
                        verify_hashes.urllib.request,
                        "urlopen",
                        side_effect=[error, error, response],
                    ) as urlopen,
                    patch.object(verify_hashes.time, "sleep") as sleep,
                ):
                    self.assertEqual(
                        verify_hashes.fetch_pypi_hashes("example", "1.0"), {"abc"}
                    )
                self.assertEqual(urlopen.call_count, 3)
                self.assertEqual(sleep.call_args_list, [call(1), call(2)])

    def test_permanent_http_error_is_not_retried(self):
        error = HTTPError("url", 404, "not found", {}, None)
        with (
            patch.object(
                verify_hashes.urllib.request, "urlopen", side_effect=error
            ) as urlopen,
            patch.object(verify_hashes.time, "sleep") as sleep,
        ):
            with self.assertRaises(HTTPError):
                verify_hashes.fetch_pypi_hashes("example", "1.0")
        self.assertEqual(urlopen.call_count, 1)
        sleep.assert_not_called()

    def test_exhausted_timeout_reports_failure(self):
        lock = "example==1.0 \\\n    --hash=sha256:" + "a" * 64 + "\n"
        output = io.StringIO()
        with (
            patch("sys.argv", ["verify_hashes.py", "requirements.txt"]),
            patch("builtins.open", mock_open(read_data=lock)),
            patch.dict(verify_hashes.os.environ, {"GITHUB_OUTPUT": ""}),
            patch.object(
                verify_hashes.urllib.request,
                "urlopen",
                side_effect=TimeoutError("timeout"),
            ) as urlopen,
            patch.object(verify_hashes.time, "sleep") as sleep,
            patch("sys.stdout", output),
        ):
            self.assertEqual(verify_hashes.main(), 1)
        self.assertEqual(urlopen.call_count, 3)
        self.assertEqual(sleep.call_args_list, [call(1), call(2)])
        self.assertIn(
            "FAIL requirements.txt: cannot verify example==1.0: timeout",
            output.getvalue(),
        )


if __name__ == "__main__":
    unittest.main()
