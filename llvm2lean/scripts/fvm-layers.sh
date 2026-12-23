#!/bin/sh
# FVM's layer gate of a language, on this package: `layers.py --language layers.toml` (FVM's
# CONTRIBUTING, "Language packages"), from FVM's copy in .lake/packages/fvm, over a copy of the
# modules of the row's roots and tests (`R.lean` and `R/**/*.lean` for each). FVM's CI runs the same
# script from the package folder, where it scans every module outside docs/ and scripts/ (the
# property-based tests, a Lake package of their own, are in scripts/pbt/ for that reason); this copy
# keeps the run to the row's modules, and a module at the top that no rule knows is
# scripts/layers.py's to report.
#
#   sh scripts/fvm-layers.sh [--summary]
#
# exit: FVM's layers.py's (0 ok, 1 a violation or a module outside the row, 2 no module or no
# row); 2 without FVM's copy (`lake build` fetches it).
set -u
cd "$(dirname "$0")/.." || exit 2
fvm=.lake/packages/fvm/fvm/scripts/layers.py
[ -f "$fvm" ] || { echo "fvm-layers.sh: no $fvm (lake build fetches FVM)"; exit 2; }
tmp=$(mktemp -d) || exit 2
trap 'rm -rf "$tmp"' EXIT
names=$(python3 -I -c '
import sys
import tomllib
with open("layers.toml", "rb") as fh:
    row = tomllib.load(fh)
print("\n".join(row.get("roots", []) + row.get("tests", [])))
') || exit 2
for n in $names; do
  p=$(printf '%s' "$n" | tr . /)
  [ -f "$p.lean" ] && { mkdir -p "$tmp/$(dirname "$p")" && cp "$p.lean" "$tmp/$p.lean" || exit 2; }
  [ -d "$p" ] && { find "$p" -name '*.lean' -type f | while IFS= read -r f; do
    mkdir -p "$tmp/${f%/*}" && cp "$f" "$tmp/$f" || exit 2
  done || exit 2; }
done
cp layers.toml "$tmp/" || exit 2
python3 -I "$fvm" --language "$tmp/layers.toml" "$@"
