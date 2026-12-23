#!/bin/sh
# Run the Lean interpreter (`llvm2lean-run`, docs: fidelity, "Seeded runs of the interpreter") over
# .ll files; one JSON line per run.
#   sh scripts/difftest/run_ours.sh [--no-build] [-o OUT.jsonl] [-j JOBS] [--fuel N] [-t SECS]
#                                   [--max-rss-mb MB] [--oracle-seeds K] [--outcomes K]
#                                   [--files-from LIST] [FILE.ll...]
# Builds the executable (`lake build llvm2lean-run`) unless --no-build, then hands every other
# argument to runner.py: one process per file and mode, JOBS at a time (default 2, bounded by
# memory), records in input order (default output: ours.jsonl). A run over the wall-clock limit
# (default 60 s) or the resident-memory limit (default 2048 MiB), or one that dies of a Lean stack
# overflow or an out-of-memory kill, is a `resource` record; any other death a `crash` record.
# Every run gets llubi's heap cap, `--max-mem 268435456` (runner.py's MAX_MEM): llvm2lean-run has
# none unless asked.
set -eu
here=$(cd "$(dirname "$0")/../.." && pwd)
build=1
for a in "$@"; do
  shift
  if [ "$a" = --no-build ]; then build=0; else set -- "$@" "$a"; fi
done
if [ "$build" = 1 ]; then
  (cd "$here" && lake build llvm2lean-run > /dev/null)
fi
exec python3 -I "$here/scripts/difftest/runner.py" "$@"
