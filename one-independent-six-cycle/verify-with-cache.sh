#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
lean_bin="$1"
mathlib_root="$2"
export LEAN_PATH="$PWD:$mathlib_root/.lake/build/lib/lean:$(echo "$mathlib_root"/.lake/packages/*/.lake/build/lib/lean | tr ' ' :)"
"$lean_bin" --version
"$lean_bin" -M 3500 -j 1 -s 65536 -o R079.olean R079.lean
"$lean_bin" -M 3000 -j 1 -s 65536 -o R079Bridge.olean R079Bridge.lean
"$lean_bin" -M 2750 -j 1 -s 65536 -o R079Graph.olean R079Graph.lean
