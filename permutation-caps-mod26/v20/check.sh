#!/usr/bin/env bash
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
(cd "$here" && sha256sum -c SHA256SUMS)
build="$(mktemp -d)"
trap 'rm -rf -- "$build"' EXIT
cp "$here"/{Cap26,Residual,Final,Reduction20,Finite20,Final20,Check20}.lean "$build/"
lake env bash -eu -c '
  export LEAN_PATH="$1:${LEAN_PATH:-}"
  lean --version
  for name in Cap26 Residual Final Reduction20 Finite20 Final20; do
    lean -s 65536 --root="$1" -o "$1/$name.olean" "$1/$name.lean"
  done
  lean -s 65536 --root="$1" "$1/Check20.lean"
' bash "$build"
