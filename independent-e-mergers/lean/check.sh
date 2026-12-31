#!/usr/bin/env bash
set -euo pipefail
DIR="$(cd "$(dirname "$0")" && pwd)"
cd "${1:?provide path to the mathlib v4.19.0 checkout}"
for f in IncreasingMergers GridValidity BettingWitness; do
  lake env lean "$DIR/$f.lean"
done
