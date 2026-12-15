#!/usr/bin/env python3
#
# TRLC - Treat Requirements Like Code
# Copyright (C) 2026 Bayerische Motoren Werke Aktiengesellschaft (BMW AG)
#
# This file is part of the TRLC Python Reference Implementation.
#
# TRLC is free software: you can redistribute it and/or modify it
# under the terms of the GNU General Public License as published by
# the Free Software Foundation, either version 3 of the License, or
# (at your option) any later version.
#
# TRLC is distributed in the hope that it will be useful, but WITHOUT
# ANY WARRANTY; without even the implied warranty of MERCHANTABILITY
# or FITNESS FOR A PARTICULAR PURPOSE. See the GNU General Public
# License for more details.
#
# You should have received a copy of the GNU General Public License
# along with TRLC. If not, see <https://www.gnu.org/licenses/>.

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
import time
import urllib.error
import urllib.request

PIN_RE = re.compile(r"^([A-Za-z0-9][A-Za-z0-9._-]*)==([^\s;\\]+)", re.MULTILINE)
HASH_RE = re.compile(r"--hash=sha256:([0-9a-f]{64})")
HASH_LINE_RE = re.compile(r"^[ \t]+--hash=sha256:[0-9a-f]{64}\b")
NAME_RE = re.compile(r"^[A-Za-z0-9][A-Za-z0-9._-]*$")
VERSION_RE = re.compile(r"^[A-Za-z0-9][A-Za-z0-9._+!-]*$")
PYPI_URL = "https://pypi.org/pypi/{name}/{version}/json"


def parse_lock(text):
    """Return {normalized_name: (version, {hashes})}."""
    packages = {}
    lines = text.splitlines()
    for index, line in enumerate(lines):
        match = PIN_RE.match(line)
        if not match:
            continue
        name = re.sub(r"[-_.]+", "-", match.group(1)).lower()
        hash_lines = []
        next_index = index + 1
        while next_index < len(lines) and HASH_LINE_RE.match(lines[next_index]):
            hash_lines.append(lines[next_index])
            next_index += 1
        packages[name] = (match.group(2), set(HASH_RE.findall("\n".join(hash_lines))))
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
    for attempt in range(3):
        try:
            with urllib.request.urlopen(url, timeout=30) as response:  # nosec B310
                data = json.load(response)
            return {entry["digests"]["sha256"] for entry in data["urls"]}
        except OSError as err:
            if attempt == 2 or (
                isinstance(err, urllib.error.HTTPError)
                and err.code != 429
                and not 500 <= err.code < 600
            ):
                raise
            time.sleep(2**attempt)


def major_of(version):
    return version.split(".", maxsplit=1)[0]


def print_expected_hashes(name, version, hashes):
    print(f"Expected hashes for {name}=={version}:")
    for digest in sorted(hashes):
        print(f"    --hash=sha256:{digest}")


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
                print(f"FAIL {path}: {name}=={version} has incorrect/no hashes")
            try:
                published = fetch_pypi_hashes(name, version)
            except (OSError, ValueError, KeyError) as err:
                print(f"FAIL {path}: cannot verify {name}=={version}: {err}")
                failed = True
                continue
            if not hashes:
                print_expected_hashes(name, version, published)
                failed = True
                continue
            unknown = hashes - published
            if unknown:
                print(
                    f"FAIL {path}: {name}=={version} has hashes not published "
                    f"on PyPI: {', '.join(sorted(unknown))}"
                )
                print_expected_hashes(name, version, published)
                failed = True
            else:
                print(f"OK   {path}: {name}=={version} ({len(hashes)} hashes)")

    output = os.environ.get("GITHUB_OUTPUT")
    if output:
        with open(output, "a", encoding="utf-8") as handle:
            handle.write(f"major={'true' if major_bump else 'false'}\n")

    return 1 if failed else 0


if __name__ == "__main__":
    working_directory = os.environ.get("BUILD_WORKING_DIRECTORY")
    if working_directory:
        os.chdir(working_directory)
    sys.exit(main())
