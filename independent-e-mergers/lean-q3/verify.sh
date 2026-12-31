#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
ROOT="$(pwd)"
: "${MATHLIB_DIR:?Set MATHLIB_DIR to a mathlib v4.19.0 checkout with its cache downloaded}"
ML="$(cd "$MATHLIB_DIR" && pwd)"
PIN=c44e0c8ee63ca166450922a373c7409c5d26b00b
if [ "$(git -C "$ML" rev-parse HEAD)" != "$PIN" ]; then echo "Unexpected mathlib commit"; exit 1; fi
PATHS="$(cd "$ML" && lake env printenv LEAN_PATH)"
export LEAN_PATH="$(python3 -c 'import sys,os; print(os.pathsep.join([sys.argv[1]]+[os.path.abspath(os.path.join(sys.argv[2],p)) for p in sys.argv[3].split(os.pathsep) if p]))' "$ROOT" "$ML" "$PATHS")"
mkdir -p logs
lean --version | tee logs/toolchain.log
git -C "$ML" rev-parse HEAD | tee -a logs/toolchain.log
for m in IncreasingMergers BettingWitness GridValidity ContinuousGrid ProbabilityGrid Q3Counterexample; do
  lean -o "$m.olean" "$m.lean" 2>&1 | tee "logs/$m.log"
  if grep -Eq 'error:|sorryAx|uses the sorry' "logs/$m.log"; then exit 1; fi
done
printf 'All six modules compiled.\n'
