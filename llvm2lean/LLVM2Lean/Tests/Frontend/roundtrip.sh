#!/bin/sh
# Round-trip check of the `.ll` front end (Validation; docs: reading a module, "Checking the parser
# by round trip"). For each FILE.ll: parse and print it with the Lean front end, check that
# `llvm-as` accepts the printed text, and compare the `opt -S` normalisations of the input and of
# the printed text.
#
#   sh LLVM2Lean/Tests/Frontend/roundtrip.sh [-x EXE] FILE.ll...
#   sh LLVM2Lean/Tests/Frontend/roundtrip.sh [-x EXE] --negative FILE.ll...
#
# --negative: the files are inputs LLVM rejects (e.g. the `RUN: not llvm-as` files of
# llvm/test/Assembler); report for each whether the front end rejects it too (REJECTED) or
# accepts it (ACCEPTED, with LLVM's error), and the rejection rate. REJECTED means a parse
# error of our front end: exit status 1 and a first stderr line `FILE: line N: ...`; any other
# failure (a missing or stale EXE, an uncaught exception, a signal) is ERROR. A file llvm-as
# accepts is not a negative input (NOT-NEGATIVE). The round trip only parses, so it accepts
# inputs LLVM rejects for type, symbol-table or verifier reasons; `scripts/neg/neg.py` checks the
# whole pipeline (elaborator and checker) against LLVM's rejections.
#
# EXE is the compiled round-trip executable (`lake build ll-roundtrip`); without it the
# driver runs interpreted via `lake env lean --run MainRoundTrip.lean`.
# Before the files, a self-check round-trips a known-good module and requires PASS (and, with
# --negative, requires REJECTED for a known parse error), so a front end, `llvm-as` or `opt`
# that cannot run fails the run instead of passing or rejecting every file.
# Prints one line per file (PASS, PARSE-FAIL, AS-FAIL, OPT-FAIL when `opt` exits nonzero on
# either side, DIFF, SKIP when the input itself is rejected by llvm-as, ERROR when llvm-as dies
# on it) and a summary; per-file artefacts go to $RT_OUT (default: a temp dir).
#
# Exit status: 0 when every file checked passes and at least one was checked; with --negative,
# when every file is REJECTED; 1 otherwise; 2 when llvm-as or opt is missing ($LLVM, default
# Homebrew's LLVM), the self-check fails, or no file is given: a run that checks nothing does
# not pass.
set -u
cd "$(dirname "$0")/../../.."
LLVM=${LLVM:-$(brew --prefix llvm 2>/dev/null)/bin}
EXE=""
if [ "${1:-}" = "-x" ]; then EXE=$2; shift 2; fi
NEG=0
if [ "${1:-}" = "--negative" ]; then NEG=1; shift; fi
for tool in llvm-as opt; do
  if [ ! -x "$LLVM/$tool" ]; then
    echo "roundtrip: $LLVM/$tool not found (set LLVM to the directory of llvm-as and opt)" >&2
    exit 2
  fi
done
if [ $# -eq 0 ]; then echo "roundtrip: no input file" >&2; exit 2; fi
OUT=${RT_OUT:-$(mktemp -d)}
mkdir -p "$OUT"
run() {
  if [ -n "$EXE" ]; then "$EXE" "$1" "$2"
  else lake env lean --run MainRoundTrip.lean "$1" "$2"; fi
}
# norm IN OUT: the `opt -S` normalisation of IN (read on stdin, so that diagnostics do not
# mention the file name) into OUT, its diagnostics into OUT.err; opt's exit status.
norm() { "$LLVM/opt" -S < "$1" > "$2" 2> "$2.err"; }
# llvm-as on F: 0 accepted, 1 rejected (exit status 1 with an `error:` line), 2 anything else.
as_check() {
  "$LLVM/llvm-as" "$1" -o /dev/null 2> "$2"; rc=$?
  if [ "$rc" -eq 0 ]; then return 0; fi
  if [ "$rc" -eq 1 ] && grep -q 'error:' "$2"; then return 1; fi
  return 2
}
# roundtrip F KEY: round-trip one file; prints its line and sets `res` to its class.
roundtrip() {
  f=$1; k=$2
  as_check "$f" "$k.in.as.err"; arc=$?
  if [ "$arc" -eq 1 ]; then echo "SKIP       $f (rejected by llvm-as)"; res=skip; return; fi
  if [ "$arc" -ne 0 ]; then
    echo "ERROR      $f: llvm-as failed: $(head -1 "$k.in.as.err")"; res=error; return
  fi
  if ! run "$f" "$k.rt.ll" 2> "$k.err"; then
    echo "PARSE-FAIL $f: $(head -1 "$k.err")"; res=parsefail; return
  fi
  if ! "$LLVM/llvm-as" "$k.rt.ll" -o /dev/null 2> "$k.as.err"; then
    echo "AS-FAIL    $f: $(head -1 "$k.as.err")"; res=asfail; return
  fi
  for side in in rt; do
    src=$f; [ "$side" = rt ] && src=$k.rt.ll
    if ! norm "$src" "$k.$side.norm"; then
      echo "OPT-FAIL   $f: opt failed on the $side side: $(head -1 "$k.$side.norm.err")"
      res=optfail; return
    fi
  done
  if cmp -s "$k.in.norm" "$k.rt.norm"; then
    echo "PASS       $f"; res=pass
  else
    echo "DIFF       $f: $(diff "$k.in.norm" "$k.rt.norm" | grep '^[<>]' | head -2 | tr '\n' ' ')"
    res=diff
  fi
}
# negative F KEY: whether the front end rejects F; prints its line and sets `res`.
negative() {
  f=$1; k=$2
  as_check "$f" "$k.as.err"; arc=$?
  if [ "$arc" -eq 0 ]; then
    echo "NOT-NEGATIVE $f (accepted by llvm-as)"; res=notneg; return
  fi
  if [ "$arc" -ne 1 ]; then
    echo "ERROR      $f: llvm-as failed: $(head -1 "$k.as.err")"; res=error; return
  fi
  run "$f" /dev/null > /dev/null 2> "$k.err"; rc=$?
  first=$(head -1 "$k.err")
  if [ "$rc" -eq 0 ]; then
    echo "ACCEPTED   $f: $(grep -m1 -E 'error|verify' "$k.as.err" | sed 's/.*error: //')"
    res=accepted
  elif [ "$rc" -eq 1 ] && case "$first" in "$f: line "[0-9]*) true ;; *) false ;; esac; then
    echo "REJECTED   $f"; res=rejected
  else
    echo "ERROR      $f: the front end failed (status $rc) without a parse error: $first"
    res=error
  fi
}

# Self-check: a known-good module must PASS and, with --negative, a known
# parse error must be REJECTED.
sc="$OUT/selfcheck"; mkdir -p "$sc"
printf 'define i32 @main() {\nentry:\n  %%a = add i32 40, 2\n  ret i32 %%a\n}\n' > "$sc/good.ll"
roundtrip "$sc/good.ll" "$sc/good" > "$sc/good.line"
if [ "$res" != pass ]; then
  echo "roundtrip: self-check failed: a known-good module does not round-trip: $(cat "$sc/good.line")" >&2
  exit 2
fi
if [ $NEG -eq 1 ]; then
  printf 'define i32 @main() {\n  ret i32 %%\n}\n' > "$sc/bad.ll"
  negative "$sc/bad.ll" "$sc/bad" > "$sc/bad.line"
  if [ "$res" != rejected ]; then
    echo "roundtrip: self-check failed: a known parse error is not REJECTED: $(cat "$sc/bad.line")" >&2
    exit 2
  fi
fi

if [ $NEG -eq 1 ]; then
  rej=0; acc=0; notneg=0; err=0; i=0
  for f in "$@"; do
    i=$((i+1)); negative "$f" "$OUT/neg.$i"
    case $res in
      rejected) rej=$((rej+1)) ;; accepted) acc=$((acc+1)) ;;
      notneg) notneg=$((notneg+1)) ;; *) err=$((err+1)) ;;
    esac
  done
  echo "negative summary: $((rej+acc)) files rejected by LLVM: rejected $rej, accepted $acc \
(+$notneg not rejected by llvm-as, $err errors)"
  [ $((acc+notneg+err)) -eq 0 ] && [ "$rej" -gt 0 ]
  exit
fi
pass=0; parsefail=0; asfail=0; optfail=0; diff=0; skip=0; err=0
for f in "$@"; do
  b=$(basename "$f" .ll)
  d=$(basename "$(dirname "$f")")
  roundtrip "$f" "$OUT/$d.$b"
  case $res in
    pass) pass=$((pass+1)) ;; parsefail) parsefail=$((parsefail+1)) ;;
    asfail) asfail=$((asfail+1)) ;; optfail) optfail=$((optfail+1)) ;;
    diff) diff=$((diff+1)) ;; skip) skip=$((skip+1)) ;; *) err=$((err+1)) ;;
  esac
done
total=$((pass+parsefail+asfail+optfail+diff+err))
echo "summary: $total files (+$skip skipped): parsed $((total-parsefail-err)), llvm-as accepted \
$((total-parsefail-asfail-err)), opt-normalised equal $pass (opt failed on $optfail, $err errors)"
echo "artefacts: $OUT"
[ $total -gt 0 ] && [ $((parsefail+asfail+optfail+diff+err)) -eq 0 ]
