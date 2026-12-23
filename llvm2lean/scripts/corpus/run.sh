#!/bin/sh
# Differential run of one corpus stage: llubi (scripts/difftest/oracle.py), then our interpreter
# (scripts/difftest/run_ours.sh), then compare.py and scripts/corpus/report.py.
#   sh scripts/corpus/run.sh STAGE_DIR [FILE.ll...]        (default: STAGE_DIR/ll/*.ll)
# Writes STAGE_DIR/results/{files.txt,oracle,ours,compare}.jsonl, summary.json, compare.txt,
# report.txt, watchdog.log.
# Resource rules: 2 processes at a time, the oracle first and ours second; llubi with
# --max-mem=256 MiB, --max-steps=10^7 and a 60 s timeout (oracle.py defaults); ours with fuel
# 10^7 and 60 s; scripts/corpus/watchdog.sh kills any of them above 2 GiB RSS.
# run_ours.sh starts with `lake build llvm2lean-run`; a `lake` shim on PATH skips it, so the
# executable already in .lake/build/bin is used and nothing is built.
# SEEDS=K adds llubi's runs seed:0..K-1 (default 0), OSEEDS=K our runs oseed:0..K-1 (default 0);
# ORACLE_ARGS adds other oracle.py flags (not --seeds: compare.py must know the seeds).
# OURS_EXE=PATH runs that llvm2lean-run instead of .lake/build/bin/llvm2lean-run (runner.py --exe),
# e.g. a pinned baseline build; STAGE_DIR/RESULTS/exe.txt records it and its SHA-256 (report.py
# reads it). RESULTS=NAME writes to STAGE_DIR/NAME instead of STAGE_DIR/results (`results*` is
# gitignored), so two builds' runs of one stage sit side by side. ORACLE_JSONL=FILE takes llubi's
# records from FILE (an earlier run's oracle.jsonl, same files and SEEDS) instead of running llubi:
# the oracle does not depend on our build. Its records must carry the llubi flags oracle.py would
# pass now (`oracle.py --check-records`: caps, det defaults, per-file flags), else run.sh stops.
# compare.py gets the file list (`--files`: one record per listed file and mode on each side).
# llubi runs a module's twin STAGE_DIR/ll/oracle/<name> when build.py wrote one (oracle.py
# --twin-dir oracle: the module calls one of the functions our interpreter has as built-ins, and
# the twin links the corpus C library's definitions of them, which llubi lacks); the record keeps
# the module's path, and its `ran` the twin's, which the ORACLE_JSONL check compares.
# Exit status: compare.py's (1 on a failing result or a degenerate run),
# after the report is written; nonzero too if a step before it failed.
set -eu
pkg=$(cd "$(dirname "$0")/../.." && pwd)
[ $# -ge 1 ] || { echo "usage: run.sh STAGE_DIR [FILE.ll...]" >&2; exit 2; }
case " ${ORACLE_ARGS:-} " in
  *" --seeds"*) echo "run.sh: pass SEEDS=K, not --seeds in ORACLE_ARGS" >&2; exit 2 ;;
esac
seeds=${SEEDS:-0}; oseeds=${OSEEDS:-0}
stage=${1%/}; shift
cd "$pkg"
if [ $# -eq 0 ]; then set -- "$stage"/ll/*.ll; fi
res=$stage/${RESULTS:-results}
exe=${OURS_EXE:-$pkg/.lake/build/bin/llvm2lean-run}
[ -f "$exe" ] || { echo "run.sh: no executable $exe" >&2; exit 2; }
mkdir -p "$res"
printf '%s %s\n' "$(shasum -a 256 "$exe" | cut -d' ' -f1)" "$exe" > "$res/exe.txt"
: > "$res/watchdog.log"
# The file list, one path per line, for all three tools (no word splitting).
: > "$res/files.txt"
for f in "$@"; do printf '%s\n' "$f" >> "$res/files.txt"; done
rm -f "$res/summary.json" "$res/compare.jsonl"
tmp=$(mktemp -d)
sh scripts/corpus/watchdog.sh 2097152 "$res/watchdog.log" & wd=$!
trap 'kill $wd 2>/dev/null; rm -rf "$tmp"' EXIT INT TERM
printf '#!/bin/sh\necho "run.sh: lake shim, not building ($*)" >&2\n' > "$tmp/lake"
chmod +x "$tmp/lake"
if [ -n "${ORACLE_JSONL:-}" ]; then
  echo "run.sh: $# files; oracle records from $ORACLE_JSONL" >&2
  # shellcheck disable=SC2086
  python3 -I scripts/difftest/oracle.py --check-records "$ORACLE_JSONL" --twin-dir oracle \
    ${ORACLE_ARGS:-} --files-from "$res/files.txt" ||
    { echo "run.sh: $ORACLE_JSONL was made with other llubi flags or ran another file (twin); rerun the oracle" >&2; exit 2; }
  [ "$(cd "$(dirname "$ORACLE_JSONL")" && pwd)/$(basename "$ORACLE_JSONL")" = "$pkg/$res/oracle.jsonl" ] ||
    cp "$ORACLE_JSONL" "$res/oracle.jsonl"
else
  echo "run.sh: $# files; oracle..." >&2
  # shellcheck disable=SC2086
  python3 -I scripts/difftest/oracle.py --jobs 2 --seeds "$seeds" --twin-dir oracle \
    ${ORACLE_ARGS:-} --files-from "$res/files.txt" > "$res/oracle.jsonl"
fi
echo "run.sh: ours..." >&2
PATH="$tmp:$PATH" sh scripts/difftest/run_ours.sh -j 2 --oracle-seeds "$oseeds" \
  --exe "$exe" -o "$res/ours.jsonl" --files-from "$res/files.txt"
cmp_rc=0
python3 -I scripts/difftest/compare.py "$res/oracle.jsonl" "$res/ours.jsonl" \
  --allowlist corpus/allowlist.txt --jsonl "$res/compare.jsonl" \
  --summary-json "$res/summary.json" --files "$res/files.txt" --seeds "$seeds" \
  --oracle-seeds "$oseeds" > "$res/compare.txt" 2>&1 || cmp_rc=$?
rep_rc=0
python3 -I scripts/corpus/report.py "$stage" --results "${RESULTS:-results}" > "$res/report.txt" \
  || rep_rc=$?
cat "$res/report.txt"
if [ "$cmp_rc" -ne 0 ]; then
  echo "run.sh: compare.py FAILED (status $cmp_rc): see $res/compare.txt" >&2
  exit "$cmp_rc"
fi
exit "$rep_rc"
