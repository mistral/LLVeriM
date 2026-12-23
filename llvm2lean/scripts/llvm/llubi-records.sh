#!/bin/sh
# Experiment: llubi, LLVM's reference interpreter, on the differential test's corpus, recorded for
# the gate (scripts/check.sh compares our runs with these records and runs no LLVM tool).
#
#   sh scripts/llvm/llubi-records.sh [--check] [--jobs N] [--llubi PATH] [FILE.ll...]
#
# Runs scripts/difftest/oracle.py with the gate's caps (modes det and seed:0..2, --max-steps 10^7,
# --max-mem 256 MiB, 60 s and 2048 MiB of resident memory per run, N runs at a time, default 4)
# on FILE... (default: S0-S2, scripts/difftest/corpus-files.sh), then
#   - without --check, stores them (scripts/difftest/records.py make): the records of FILE... in
#     corpus/expectations/llubi/ (shards by corpus path, each under 400,000 bytes) are replaced
#     and the others kept; without FILE the shards are rewritten, so records of files no longer
#     in the corpus go; corpus/expectations/llubi.meta.json (llubi's version, the caps, the
#     date) is rewritten;
#   - with --check, compares them with the stored records (records.py diff) and exits 1 if an
#     outcome, the flags or a file's contents differ.
# llubi: --llubi PATH, else $LLVM/llubi, else `llubi` on PATH; records.py refuses one that is not the
# pinned release's (scripts/llvm-release.sh --version; on Linux, `sh scripts/llvm-release.sh`
# provisions it).
#
# Rerun it when corpus files are added or changed (give them as FILE, and commit the records with
# them), and at an LLVM bump (without FILE, with the new release's llubi; then
# `sh scripts/check.sh --update-expectations` takes the new expectations). Raw output goes to a
# fresh `mktemp -d` directory, printed. About 3 minutes for S0-S2 on 4 cores.
set -u
cd "$(dirname "$0")/../.." || exit 2
check=0; jobs=4; llubi=""
while [ $# -gt 0 ]; do
  case "$1" in
    --check) check=1; shift ;;
    --jobs) jobs=$2; shift 2 ;;
    --llubi) llubi=$2; shift 2 ;;
    -*) echo "llubi-records.sh: unknown option $1" >&2; exit 2 ;;
    *) break ;;
  esac
done
if [ -z "$llubi" ]; then
  if [ -n "${LLVM:-}" ] && [ -x "$LLVM/llubi" ]; then llubi=$LLVM/llubi
  else llubi=$(command -v llubi) || { echo "llubi-records.sh: no llubi (--llubi PATH)" >&2; exit 2; }
  fi
fi
release=$(sh scripts/llvm-release.sh --version) || exit 2
work=$(mktemp -d "${TMPDIR:-/tmp}/llvm2lean-llubi-records.XXXXXX") || exit 2
replace=""
if [ $# -gt 0 ]; then printf '%s\n' "$@" > "$work/files.txt"
else sh scripts/difftest/corpus-files.sh > "$work/files.txt" || exit 2; replace=--replace
fi
echo "llubi-records: $(wc -l < "$work/files.txt" | tr -d ' ') files, $llubi, outputs in $work"
python3 -I scripts/difftest/oracle.py --llubi "$llubi" --seeds 3 --jobs "$jobs" \
  --max-steps 10000000 --max-mem 268435456 --timeout 60 --max-rss-mb 2048 \
  --files-from "$work/files.txt" > "$work/oracle.jsonl" || exit 1
if [ "$check" = 1 ]; then
  exec python3 -I scripts/difftest/records.py diff corpus/expectations/llubi \
    "$work/oracle.jsonl" --files "$work/files.txt" --seeds 3
fi
# shellcheck disable=SC2086  # an empty or single flag
exec python3 -I scripts/difftest/records.py make "$work/oracle.jsonl" --files "$work/files.txt" \
  --llubi "$llubi" --release "$release" --seeds 3 --jobs "$jobs" $replace
