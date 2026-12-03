#!/bin/bash

set -e

release_versions=docs/.lrm-release-versions

build_lrm ()
{
    echo "Building for $1"
    rm -rf tmp
    mkdir tmp
    git show $1:language-reference-manual/lrm.rsl > tmp/lrm.rsl
    git show $1:language-reference-manual/lrm.trlc > tmp/lrm.trlc
    ./trlc-lrm-generator.py --lrm_dir tmp --tag \
        --release-versions "$release_versions" --release-tag "$1"
}

# Versions prior to this used MD, so we don't bother

mkdir -p docs
: > "$release_versions"

for tag in $(git tag | grep trlc- | sort -V); do
    echo -e "trlc-1.0.9\n${tag}" | sort -VC && build_lrm ${tag}
done

echo "Building for TRLC (current)"
./trlc-lrm-generator.py --update-index --release-versions "$release_versions"

rm "$release_versions"
rm -rf tmp
