#!/usr/bin/env bash
set -eu
: "${MATHLIB:?absolute path to cached mathlib for Lean 4.24.0}"
p=$(cd "$(dirname "$0")" && pwd)
w=$(mktemp -d)
cd "$w"
cp "$p"/*.lean .
export LEAN_PATH="$w:$MATHLIB/.lake/build/lib/lean"
for x in "$MATHLIB"/.lake/packages/*/.lake/build/lib/lean; do export LEAN_PATH="$LEAN_PATH:$x"; done
lean --version
for m in Residual42 Matrix43 Residual43 Check; do
  lean -s 65536 -o "$m.olean" "$m.lean"
  echo "$m exit 0"
done
