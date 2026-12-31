#!/usr/bin/env bash
set -eu -o pipefail
cd "$(dirname "$0")"
: "${MATHLIB:?Set MATHLIB to the absolute path of the built mathlib checkout}"
[[ "$(git -C "$MATHLIB" rev-parse HEAD)" == f897ebcf72cd16f89ab4577d0c826cd14afaafc7 ]]
lean --version | grep 'version 4.24.0'
sha256sum -c SOURCES.sha256
out=$(mktemp -d)
trap 'rm -f "$out"/*.olean; rmdir "$out"' EXIT
export LEAN_PATH="$out:$MATHLIB/.lake/build/lib/lean:$(find "$MATHLIB/.lake/packages" -type d -path '*/.lake/build/lib/lean' | sort | paste -sd:)"
for mod in Input Base325 Fits ChildrenAB Count325 Force325 ResidualCover Step325 Audit325 Join325 Check326 Final; do
  echo "compiling $mod"
  lean -o "$out/$mod.olean" "$mod.lean"
done
echo 'all 12 modules passed'
