#!/usr/bin/env bash
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
lake env lean --version
lake env lean -s 65536 --stdin < "$here/Cap26.lean"
