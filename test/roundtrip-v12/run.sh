#!/bin/bash
#
# Round-trip test for AIN v12: compile the project under src/, decompile the
# resulting .ain, and verify that the decompiled project is byte-for-byte
# identical to src/. Then patch the .ain with patch/fixes.jaf, and verify that
# the decompiled project is src/ with the files in patch/expected/.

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
	echo "roundtrip-v12: FAIL (compilation failed)"
	exit 1
fi

if ! "$SYS4DC" -o "$wintmp/out" "$wintmp/roundtrip.ain"; then
	echo "roundtrip-v12: FAIL (decompilation failed)"
	exit 1
fi
rm -f "$tmp/out/debug_info.json"

if ! diff -ru src "$tmp/out"; then
	echo "roundtrip-v12: FAIL (decompiled project differs from src/)"
	exit 1
fi

mkdir "$tmp/patched"
if ! "$SYS4C" patch --base-ain="$wintmp/roundtrip.ain" --source=patch/fixes.jaf \
		-o "$wintmp/patched/roundtrip.ain" src/roundtrip.pje; then
	echo "roundtrip-v12: FAIL (patch failed)"
	exit 1
fi
if ! "$SYS4DC" --move-to-original-file -o "$wintmp/patched/out" \
		"$wintmp/patched/roundtrip.ain"; then
	echo "roundtrip-v12: FAIL (decompilation of the patched .ain failed)"
	exit 1
fi
rm -f "$tmp/patched/out/debug_info.json"

cp -r src "$tmp/expected"
cp patch/expected/* "$tmp/expected/"
if ! diff -ru "$tmp/expected" "$tmp/patched/out"; then
	echo "roundtrip-v12: FAIL (decompiled patched project differs from the expected source)"
	exit 1
fi

echo "roundtrip-v12: PASS"
