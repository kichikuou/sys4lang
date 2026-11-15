#!/bin/bash
#
# Round-trip test for AIN v11: compile the project under src/, decompile the
# resulting .ain, and verify that the decompiled project is byte-for-byte
# identical to src/.

set -u

cd "$(dirname "$0")"

ROOT=../..
SYS4C="${SYS4C:-$ROOT/_build/default/bin/sys4c.exe}"
SYS4DC="${SYS4DC:-$ROOT/_build/default/bin/sys4dc.exe}"

tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT

# The native (mingw) Windows binaries can't resolve Cygwin paths like
# /tmp/...; pass them a Windows path instead.
if command -v cygpath >/dev/null 2>&1; then
	wintmp=$(cygpath -m "$tmp")
else
	wintmp=$tmp
fi

if ! "$SYS4C" build --output-dir="$wintmp" --no-debug-info src/roundtrip.pje; then
	echo "roundtrip-v11: FAIL (compilation failed)"
	exit 1
fi

if ! "$SYS4DC" -o "$wintmp/out" "$wintmp/roundtrip.ain"; then
	echo "roundtrip-v11: FAIL (decompilation failed)"
	exit 1
fi
rm -f "$tmp/out/debug_info.json"

if ! diff -ru src "$tmp/out"; then
	echo "roundtrip-v11: FAIL (decompiled project differs from src/)"
	exit 1
fi

echo "roundtrip-v11: PASS"
