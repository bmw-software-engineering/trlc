#!/usr/bin/env python3
"""Verify that hashes in pip-compile lock files match the ones published on PyPI.

Only packages that are new or changed compared to --base-ref are checked.
Without --base-ref every package is checked.

Exit codes: 0 = all hashes verified, 1 = mismatch or lookup failure.
If GITHUB_OUTPUT is set, "major=true|false" is written to it, telling whether
any changed package has a new major version.
"""

import argparse
import json
import os
import re
import subprocess
import sys
import urllib.error
import urllib.request

PIN_RE = re.compile(r"^([A-Za-z0-9][A-Za-z0-9._-]*)==([^\s;\\]+)", re.MULTILINE)
HASH_RE = re.compile(r"--hash=sha256:([0-9a-f]{64})")
BLOCK_RE = re.compile(
    r"^[A-Za-z0-9][^\n]*?==[^\n]*(?:\\\n[ \t]+--hash=[^\n]*)+", re.MULTILINE
)
NAME_RE = re.compile(r"^[A-Za-z0-9][A-Za-z0-9._-]*$")
VERSION_RE = re.compile(r"^[A-Za-z0-9][A-Za-z0-9._+!-]*$")
PYPI_URL = "https://pypi.org/pypi/{name}/{version}/json"


def parse_lock(text):
    """Return {normalized_name: (version, {hashes})}."""
    packages = {}
    for block in BLOCK_RE.findall(text):
        match = PIN_RE.match(block)
        if not match:
            continue
        name = re.sub(r"[-_.]+", "-", match.group(1)).lower()
        packages[name] = (match.group(2), set(HASH_RE.findall(block)))
    return packages


def read_base(base_ref, path):
    result = subprocess.run(
        ["git", "show", f"{base_ref}:{path}"],
        capture_output=True,
        text=True,
        check=False,
    )
    return result.stdout if result.returncode == 0 else ""


def fetch_pypi_hashes(name, version):
    if not NAME_RE.match(name) or not VERSION_RE.match(version):
        raise ValueError(f"suspicious package spec {name}=={version}")
    url = PYPI_URL.format(name=name, version=version)
    with urllib.request.urlopen(url, timeout=30) as response:  # nosec B310
        data = json.load(response)
    return {entry["digests"]["sha256"] for entry in data["urls"]}


def major_of(version):
    return version.split(".", maxsplit=1)[0]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("lock_files", nargs="+")
    parser.add_argument("--base-ref", help="git ref to diff against")
    args = parser.parse_args()

    failed = False
    major_bump = False

    for path in args.lock_files:
        with open(path, "r", encoding="utf-8") as handle:
            new = parse_lock(handle.read())
        old = parse_lock(read_base(args.base_ref, path)) if args.base_ref else {}

        for name, (version, hashes) in sorted(new.items()):
            if name in old and old[name] == (version, hashes):
                continue
            if name in old and major_of(old[name][0]) != major_of(version):
                major_bump = True
            if not hashes:
                print(f"FAIL {path}: {name}=={version} has no hashes")
                failed = True
                continue
            try:
                published = fetch_pypi_hashes(name, version)
            except (urllib.error.URLError, ValueError, KeyError) as err:
                print(f"FAIL {path}: cannot verify {name}=={version}: {err}")
                failed = True
                continue
            unknown = hashes - published
            if unknown:
                print(
                    f"FAIL {path}: {name}=={version} has hashes not published "
                    f"on PyPI: {', '.join(sorted(unknown))}"
                )
                failed = True
            else:
                print(f"OK   {path}: {name}=={version} ({len(hashes)} hashes)")

    output = os.environ.get("GITHUB_OUTPUT")
    if output:
        with open(output, "a", encoding="utf-8") as handle:
            handle.write(f"major={'true' if major_bump else 'false'}\n")

    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
