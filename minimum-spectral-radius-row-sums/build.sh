#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
ML=$(realpath "${1:?provide path to precompiled mathlib v4.24.0}")
sha256sum -c SOURCES.sha256
lean --version
lean --version | grep -F 'version 4.24.0,' >/dev/null
cmp lean-toolchain "$ML/lean-toolchain"
cmp mathlib-manifest.json "$ML/lake-manifest.json"
tmp=$(mktemp -d)
echo "Clean project build directory: $tmp"
cp *.lean "$tmp/"
cd "$tmp"
export LEAN_PATH=".:$ML/.lake/build/lib/lean"
for lib in "$ML"/.lake/packages/*/.lake/build/lib/lean; do
  LEAN_PATH="$LEAN_PATH:$lib"
done
for mod in Reflected Saddle Minimax34 EveryPair21 Value35 Spectral35 SpectralEndpoint Audit; do
  echo "Building $mod"
  lean -s 65536 -o "$mod.olean" "$mod.lean"
  echo "$mod exit=0"
done
