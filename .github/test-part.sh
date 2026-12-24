#!/usr/bin/env bash
# Runs one part of go test ./..., so that several machines can share it:
#
#   .github/test-part.sh PART PARTS
#
# PART counts from 0. Each part but the last is one of the slow packages. The
# last is every package that isn't another part, so none can be left out.
set -euo pipefail

cd "$(dirname "$0")/.."
part=$1 parts=$2
slow=(./internal/symex ./prove ./examples/bugs ./internal/sat ./internal/float)

if ((part < 0 || part >= parts || parts > ${#slow[@]} + 1)); then
	echo "There is no part $part of $parts." >&2
	exit 1
fi

if ((part < parts - 1)); then
	packages=${slow[part]}
else
	packages=$(go list ./...)
	for other in "${slow[@]:0:parts-1}"; do
		packages=$(grep -vxF -- "$(go list "$other")" <<<"$packages")
	done
fi
# shellcheck disable=SC2086 # one argument for each package
go test $packages
