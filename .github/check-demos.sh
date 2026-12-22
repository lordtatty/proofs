#!/usr/bin/env bash
# Runs the demos, which are meant to fail, and checks that each fails with
# the message listed in demo-failures.txt, and that no others fail.
set -uo pipefail

cd "$(dirname "$0")/.."
expected=.github/demo-failures.txt
output=$(mktemp)
trap 'rm -f "$output"' EXIT

demos=$(grep -ho '^func Test[A-Za-z0-9_]*' examples/*/*_demo_test.go | sed 's/^func //' | paste -sd'|')

if go test -count=1 -tags demo -run "^($demos)\$" ./examples/... >"$output" 2>&1; then
	cat "$output"
	echo "The demos passed, but each should fail."
	exit 1
fi

ok=true
while IFS= read -r message; do
	if ! grep -qF -- "$message" "$output"; then
		echo "Missing: $message"
		ok=false
	fi
done <"$expected"

failed=$(grep -c -- '^--- FAIL' "$output")
listed=$(wc -l <"$expected")
if [ "$failed" -ne "$listed" ]; then
	echo "$failed demos failed, but $listed are listed."
	ok=false
fi

if ! $ok; then
	cat "$output"
	exit 1
fi
echo "All $listed demos fail as they should."
