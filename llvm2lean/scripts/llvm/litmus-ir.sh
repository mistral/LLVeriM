#!/bin/sh
# Experiment: the litmus suites as LLVM programs (LLVM2Lean/Tests/IR/Concurrency/litmus/README.md,
# docs: fidelity, "Litmus suites and threaded C programs"), regenerated from their pinned inputs,
# and optionally run in llvm2lean-run's pool.
#
#   sh scripts/llvm/litmus-ir.sh [--llvm BINDIR] [--diycross7 PATH] [--fvm DIR] [-j N] [--run]
#       WORKDIR
#
# Into WORKDIR (made if missing, kept): Dat3M's `litmus/C11` at the pinned revision (a sparse,
# blob-less clone from GitHub) and the diy families (scripts/litmus/gen_diy.sh with herdtools7's
# diycross7 7.58: --diycross7, else on PATH). The `research34` and `eg` suites are FVM's tests, read
# from the fvm package Lake fetched (.lake/packages/fvm/fvm) or from --fvm DIR, FVM's package
# directory. Then, in the package, scripts/litmus/to_c.py `gen` and `compile` (clang and opt
# from --llvm, default Homebrew's; LLVM's 23.1.6 release made the recorded results)
# write LLVM2Lean/Tests/IR/Concurrency/litmus/{src,ll,manifest.jsonl}, which are not tracked, and with
# --run, run_ll.py (`lake build llvm2lean-run` first) rewrites results.tsv. scripts/litmus/README.md
# gives the pins.
#
# Size (clang 23.1.6): 1,126 programs, 2,252 IR files (`.O0.ll`, `.O2.ll`) of
# 12,095,473 bytes, 1,369,762 bytes of C, a manifest of 522,438 bytes; `gen` reproduces the
# recorded counts (1,126 translated, 3 skipped, 5,405 SC outcomes, 41 racy tests, 183 with fences).
# About 5 minutes for `compile` on 4 cores, 15 for `--run`.
set -u
cd "$(dirname "$0")/../.." || exit 2
DAT3M_URL=https://github.com/hernanponcedeleon/Dat3M.git
DAT3M_REV=b81ec6c55503e824bb0ddc4ebac6c6f0a63d56d8
llvm=/opt/homebrew/opt/llvm/bin; diy=""; fvm=""; jobs=4; run=0
while [ $# -gt 1 ]; do
  case "$1" in
    --llvm) llvm=$2; shift 2 ;;
    --diycross7) diy=$2; shift 2 ;;
    --fvm) fvm=$2; shift 2 ;;
    -j) jobs=$2; shift 2 ;;
    --run) run=1; shift ;;
    *) echo "litmus-ir.sh: unknown argument $1" >&2; exit 2 ;;
  esac
done
[ $# -eq 1 ] || { echo "usage: sh scripts/llvm/litmus-ir.sh [options] WORKDIR" >&2; exit 2; }
w=$1; mkdir -p "$w" || exit 2; w=$(cd "$w" && pwd)
[ -n "$diy" ] || diy=$(command -v diycross7) || { echo "litmus-ir.sh: no diycross7" >&2; exit 2; }
if [ ! -f "$w/dat3m/.fetched" ]; then
  rm -rf "$w/dat3m"; mkdir -p "$w/dat3m"
  git -C "$w/dat3m" init -q && git -C "$w/dat3m" remote add origin "$DAT3M_URL" \
    && git -C "$w/dat3m" sparse-checkout set --no-cone litmus/C11 \
    && git -C "$w/dat3m" fetch -q --depth 1 --filter=blob:none origin "$DAT3M_REV" \
    && git -C "$w/dat3m" -c advice.detachedHead=false checkout -q FETCH_HEAD \
    && git -C "$w/dat3m" rev-parse HEAD > "$w/dat3m/.fetched" || exit 1
fi
[ -d "$w/diy/thr3" ] || bash scripts/litmus/gen_diy.sh "$diy" "$w/diy" || exit 1
if [ -n "$fvm" ]; then
  python3 -I scripts/litmus/to_c.py gen --dat3m "$w/dat3m" --diy "$w/diy" --fvm "$fvm" || exit 1
else
  python3 -I scripts/litmus/to_c.py gen --dat3m "$w/dat3m" --diy "$w/diy" || exit 1
fi
python3 -I scripts/litmus/to_c.py compile --llvm "$llvm" -j "$jobs" || exit 1
if [ "$run" = 1 ]; then
  lake build llvm2lean-run || exit 1
  exec python3 -I scripts/litmus/run_ll.py -j "$jobs" --tsv LLVM2Lean/Tests/IR/Concurrency/litmus/results.tsv
fi
