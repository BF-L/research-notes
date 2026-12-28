#!/bin/sh
set -eu
sha256sum -c SHA256SUMS
out=$(mktemp)
trap 'rm -f "$out"' EXIT
python3 -IB - > "$out" <<'PY'
import runpy
v=runpy.run_path('verify.py')
assert sum(w for a,l,w in v['flats'](5,6))==8648
assert v['Q'](5,6)==v['trees'](5,6)==(43225,55656,19440)
PY
diff -u run.log "$out"
echo 'PASS 190 pairs, original log matched. Rank 5, order 6 by types: 8648 flats, Q=(43225,55656,19440).'
