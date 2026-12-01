#!/usr/bin/env bash
set -euo pipefail

# Regenerate the upper-bound feasibility spike (Python prototypes + Lean kernel slices).
#
# The generated Lean files are scratch: they must never be written inside this
# repository (scripts/check-lean-sources.py walks the whole working tree). So this
# script copies the generators into WORK_DIR, outside the repo, and runs them there.
#
# Usage: tools/upper-bound-spike/run.sh WORK_DIR
# Then, from the repository root, check a slice with e.g.
#   lake env lean WORK_DIR/SatAll.lean

[ $# -eq 1 ] || { echo "Usage: $0 WORK_DIR (outside the repository)" >&2; exit 2; }
here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/../.." && pwd)
mkdir -p "$1"
work=$(cd "$1" && pwd)
case "$work/" in
  "$root"/*) echo "error: WORK_DIR must be outside the repository ($root)" >&2; exit 1 ;;
esac

cp "$here"/*.py "$here"/*.lean.in "$here"/bench.sh "$work"/
cd "$work"

echo "==> Good-functional filter, all three MRD classes (expect 70 / 0 / 0 valid kernels)"
python3 -I proto.py proto_out.json
echo "==> SAT refutation certificates for the 70 surviving field-class kernels"
python3 -I certgen.py proto.py proto_out.json certs.json
echo "==> Lean slices"
python3 -I mksat.py "$work" max SatMax.lean
python3 -I mksat.py "$work" all SatAll.lean
python3 -I mkfilter.py "$work"
python3 -I mkclass.py "$work" 0x125b
echo "==> Optimized slice: orbit representatives, reduced classification with certificates"
python3 -I orbits.py proto.py proto_out.json certs.json orbits.json
python3 -I classcerts.py classcerts.json
python3 -I mkopt.py "$work"
echo "Wrote $work/{SatMax,SatAll,Filter,Class_0x125b,Opt}.lean"
