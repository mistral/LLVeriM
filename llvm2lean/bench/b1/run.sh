#!/bin/sh
# Benchmark B1, the runs: run each case's buggy and fixed target.ll under a driver.
#   sh run.sh [CASE...]        (default: every drivers/<case>.ll)
# For each case and version v, run/<case>__v.ll = ll/<case>__v.ll + drivers/_common.ll +
# drivers/<case>.ll (or drivers/<case>__v.ll when the versions need different drivers). A driver
# named drivers/<case>.<probe>.ll is an extra run on the same target, e.g. a UB probe.
# One llvm2lean-run process at a time, each under a wall-clock limit (SECS, default 60).
# Output: out/results.jsonl, one JSON record per run (verdicts as in scripts/difftest/run_ours.sh).
set -eu
here=$(cd "$(dirname "$0")" && pwd)
exe=$here/../../.lake/build/bin/llvm2lean-run
secs=${SECS:-60}
cd "$here"
mkdir -p run out
if [ $# -gt 0 ]; then cases=$*; else cases=$(ls drivers | grep -v '^_' | sed -e 's/__buggy\.ll$//' -e 's/__fixed\.ll$//' -e 's/\.ll$//' | sort -u); fi
out=out/results.jsonl
: > "$out"
for c in $cases; do
  for v in buggy fixed; do
    d=drivers/$c.ll
    [ -f "drivers/${c}__$v.ll" ] && d=drivers/${c}__$v.ll
    f=run/${c}__$v.ll
    cat "ll/${c%%.*}__$v.ll" drivers/_common.ll "$d" > "$f"
    if { perl -e 'alarm shift; exec @ARGV; exit 127' "$secs" "$exe" "$f" > out/last.json 2> out/last.err; } 2> /dev/null; then
      cat out/last.json >> "$out"
    else
      rc=$?
      if [ "$rc" -eq 142 ]; then verdict=timeout detail="wall-clock limit ($secs s) exceeded"
      else verdict=crash detail="llvm2lean-run died (status $rc): $(tail -c 200 out/last.err)"; fi
      python3 -I -c 'import json, sys
print(json.dumps({"file": sys.argv[1], "mode": "det", "verdict": sys.argv[2], "value": None,
                  "stdout": "", "ub_message": None, "detail": sys.argv[3]}))' "$f" "$verdict" "$detail" >> "$out"
    fi
  done
done
rm -f out/last.json out/last.err
# Summary: one line per run; value = number of inputs whose result differs from the spec.
python3 -I - "$out" <<'PY'
import json, sys
for line in open(sys.argv[1]):
    r = json.loads(line)
    why = r["ub_message"] or r["detail"] or ""
    print(f'{r["file"][4:-3]:42} {r["verdict"]:11} {str(r["value"]):5} {why}')
PY
