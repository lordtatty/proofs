#!/usr/bin/env bash
# Prints the version to release, and writes it to $GITHUB_OUTPUT if set:
# $REQUESTED if gorelease accepts it, otherwise gorelease's suggestion. Only
# v0 versions are released for now.
set -euo pipefail

cd "$(dirname "$0")/.."
gorelease="go run golang.org/x/exp/cmd/gorelease@v0.0.0-20261221221335-b60be12c2001"
base=$(git describe --tags --abbrev=0 --match 'v*' 2>/dev/null || echo none)

if [[ -n ${REQUESTED:-} ]]; then
	report=$($gorelease -base="$base" -version="$REQUESTED")
	version=$REQUESTED
else
	report=$($gorelease -base="$base")
	version=$(sed -n 's/^Suggested version: //p' <<<"$report")
fi
echo "$report"

if [[ ! $version =~ ^v0\.[0-9]+\.[0-9]+$ ]]; then
	echo "Only versions v0.x.y are released for now, not \"$version\"."
	exit 1
fi
if git rev-parse -q --verify "refs/tags/$version" >/dev/null; then
	echo "$version is already tagged."
	exit 1
fi
echo "Releasing $version (the last release is $base)."
if [[ -n ${GITHUB_OUTPUT:-} ]]; then
	echo "version=$version" >>"$GITHUB_OUTPUT"
fi
