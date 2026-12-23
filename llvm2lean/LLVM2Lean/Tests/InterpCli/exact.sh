#!/bin/sh
# Checks `llvm2lean-run`'s default run on the alias-metadata litmus files (`Interp.lean`, *The
# default run: exact*): each file of `LLVM2Lean/Tests/InterpCli/aliasmd/` gets the verdict of the `exact`
# column of `aliasmd/expected.tsv` (`ub`, `unsupported`, or `ret N` for main's return value N),
# both without a flag and with `--exact`, and under `--relaxed` the verdict of its `relaxed` column
# (`scoped_disjoint_domain.ll` excepted: `unsupported`, as the column's note says, since the front
# end rejects the pin's scope-domain format in both runs).
#
#   sh LLVM2Lean/Tests/InterpCli/exact.sh [-x EXE] [FILE.ll...]
#
# The guards of `LLVM2Lean/Tests/InterpCli/AliasMd.lean` check the same through `runFileExact` and `runFile`;
# this checks the executable, its command line included. EXE defaults to `.lake/build/bin/llvm2lean-run`
# (`lake build llvm2lean-run`). Without FILE, every file the table lists. Prints one line per file
# (PASS, or FAIL with the record) and a summary; exit status 0 when every file passes, 1
# otherwise, 2 when EXE or the table is missing.
set -u
cd "$(dirname "$0")/../../.."
EXE=.lake/build/bin/llvm2lean-run
if [ "${1:-}" = "-x" ]; then EXE=$2; shift 2; fi
DIR=LLVM2Lean/Tests/InterpCli/aliasmd
TSV=$DIR/expected.tsv
[ -x "$EXE" ] || { echo "exact: $EXE not found" >&2; exit 2; }
[ -f "$TSV" ] || { echo "exact: $TSV not found" >&2; exit 2; }
bad=0 n=0
# want FILE COL: column COL of FILE's row (2, `exact`; 4, `relaxed`).
want() { awk -F '\t' -v f="$1" -v c="$2" '!/^#/ && $1 == f { print $c }' "$TSV"; }
# verdict REC, value REC: the record's `verdict` and `value`, which follow `file` and `mode` (the
# `alias` object, rendered last, has a `verdict` of its own).
HEAD='^{"file": "[^"]*", "mode": "[^"]*", "verdict": '
verdict() { printf '%s\n' "$1" | sed -n "s/$HEAD\"\([^\"]*\)\".*/\1/p"; }
value() { printf '%s\n' "$1" | sed -n "s/$HEAD\"[^\"]*\", \"value\": \([^,]*\),.*/\1/p"; }
# one FILE WANT [FLAG]: run FILE (with FLAG, if any) and compare its verdict with WANT.
one() {
  f=$1 w=$2; shift 2
  rec=$(timeout 60 "$EXE" "$@" --fuel 100000 "$f")
  v=$(verdict "$rec")
  got=$v
  if [ "$v" = ret ]; then got="ret $(value "$rec")"; fi
  n=$((n + 1))
  if [ "$got" = "$w" ]; then echo "PASS $(basename "$f") ${*:-default}: $got"
  else echo "FAIL $(basename "$f") ${*:-default}: $got, want $w: $rec"; bad=$((bad + 1)); fi
}
check() {
  f=$1; base=$(basename "$f")
  w=$(want "$base" 2)
  if [ -z "$w" ]; then echo "FAIL $base: not in $TSV"; bad=$((bad + 1)); return; fi
  one "$f" "$w"
  one "$f" "$w" --exact
  r=$(want "$base" 4)
  if [ "$base" = scoped_disjoint_domain.ll ]; then r=unsupported; fi
  one "$f" "$r" --relaxed
}
if [ $# -gt 0 ]; then
  for f in "$@"; do check "$f"; done
else
  for base in $(awk -F '\t' '!/^#/ && $1 != "file" { print $1 }' "$TSV"); do check "$DIR/$base"; done
fi
echo "exact: $n runs, $bad failed"
[ "$bad" -eq 0 ] && [ "$n" -gt 0 ]
