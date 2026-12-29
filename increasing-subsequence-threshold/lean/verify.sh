#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
: "${MATHLIB:?Set MATHLIB to the mathlib4 v4.19.0 checkout with compiled dependencies}"
mathlib=$(cd "$MATHLIB" && pwd)
cmp lean-toolchain "$mathlib/lean-toolchain"
version=$(lean --version)
echo "$version"
[[ "$version" == *"version 4.19.0,"* ]] || exit 1
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
modules=(R73Sort Band AnalysisBounds Tail Distance Bridge Threshold Conditional Public)
for m in "${modules[@]}"; do cp "$m.lean" "$work/"; done
cp lean-toolchain "$work/"
cd "$work"
export LEAN_PATH="$work:$mathlib/.lake/build/lib/lean"
for dir in "$mathlib"/.lake/packages/*/.lake/build/lib/lean; do
  if [[ -d "$dir" ]]; then LEAN_PATH="$LEAN_PATH:$dir"; fi
done
for m in "${modules[@]}"; do
  echo "Checking $m.lean"
  lean -s 65536 -o "$m.olean" "$m.lean" 2>&1 | tee "$m.log"
done
for thm in weak_necessary supercritical_zero weak_iff_given_smallMoment zero_iff_given_windowMoment; do
  grep -Fq "'R73.$thm' depends on axioms: [propext, Classical.choice, Quot.sound]" Public.log
done
if grep -Eh 'depends on axioms:' ./*.log | grep -Ev 'depends on axioms: \[propext, Classical.choice, Quot.sound\]$'; then
  echo "Unexpected axiom list" >&2
  exit 1
fi
echo "All nine modules checked."
