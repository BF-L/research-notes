#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
: "${LEAN_BIN:?absolute Lean 4.19.0 bin path}"
: "${MATHLIB:?absolute prebuilt mathlib v4.19.0 checkout}"
test "$(git -C "$MATHLIB" rev-parse HEAD)" = c44e0c8ee63ca166450922a373c7409c5d26b00b
export LEAN_PATH="$MATHLIB/.lake/build/lib/lean"
for lib in "$MATHLIB"/.lake/packages/*/.lake/build/lib/lean; do
  if [[ -d "$lib" ]]; then export LEAN_PATH="$LEAN_PATH:$lib"; fi
done
"$LEAN_BIN/lean" --version | grep -F 'version 4.19.0,'
sha256sum -c SHA256SUMS
out="$(mktemp -d)"
trap 'rm -r "$out"' EXIT
for mod in D5 D2 PairLoss Algebra ExponentVertices; do
  "$LEAN_BIN/lean" -s 65536 -o "$out/$mod.olean" "$mod.lean" >"$out/$mod.log" 2>&1
  cat "$out/$mod.log"
  if grep -Eq 'sorryAx|uses .sorry.|^.*: error:' "$out/$mod.log"; then exit 1; fi
  if grep 'depends on axioms:' "$out/$mod.log" | grep -Fv '[propext, Classical.choice, Quot.sound]'; then exit 1; fi
done
test "$(grep -h 'depends on axioms:' "$out"/*.log | wc -l)" -eq 10
echo 'PASS: five modules, ten reported theorem axiom checks'
