#!/usr/bin/env bash
set -euo pipefail
root="$(cd "$(dirname "$0")" && pwd)"
: "${MATHLIB:?Set MATHLIB to the pinned compiled mathlib4 v4.19.0 checkout}"
mathlib="$(cd "$MATHLIB" && pwd)"
[[ "$(git -C "$mathlib" rev-parse HEAD)" = c44e0c8ee63ca166450922a373c7409c5d26b00b ]]
[[ "$(lean --version)" = *"version 4.19.0,"*6caaee842e94* ]]
cd "$root"
sha256sum -c SOURCE-SHA256.txt
# Lake uses only its own configured search path for build jobs. Link the pinned
# Mathlib artifact directories into this local package; no source or Git files
# in the dependency checkout are modified. This Linux wrapper was used with
# the matching cache already downloaded.
mkdir -p .lake/build/lib/lean
for d in "$mathlib/.lake/build/lib/lean" "$mathlib"/.lake/packages/*/.lake/build/lib/lean; do
  [[ -d "$d" ]] || continue
  for f in "$d"/*; do
    [[ -e "$f" ]] || continue
    name=$(basename "$f")
    target=.lake/build/lib/lean/$name
    if [[ ! -e "$target" && ! -L "$target" ]]; then ln -s "$f" "$target"; fi
  done
done
lake build 2>&1 | tee lake-replay.log
lake env lean FullMomentThreshold.lean 2>&1 | tee statements-replay.log
for f in lake-replay.log statements-replay.log; do
  if grep -Eq 'warning:|error:|sorryAx' "$f"; then echo "Unexpected diagnostic in $f"; exit 1; fi
  if grep 'depends on axioms:' "$f" | grep -Ev 'depends on axioms: \[propext, (Classical.choice, )?Quot.sound\]$'; then
    echo "Unexpected axiom dependency in $f"; exit 1
  fi
done
[[ $(grep -c 'depends on axioms:' lake-replay.log) = 186 ]]
[[ $(grep -c 'depends on axioms:' statements-replay.log) = 5 ]]
echo 'PASS: 34 modules, 186 standard axiom reports; four final theorem statements inspected.'
