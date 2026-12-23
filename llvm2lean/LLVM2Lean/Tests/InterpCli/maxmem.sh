#!/bin/sh
# Checks that the command line's heap cap (`llvm2lean-run --max-mem N`, `Cli.maxMem`) reaches each of
# `main`'s six run sites: in the default run `runFileExact`, and `runLaunchExact` under `det` and
# under `--sched-seed`; under `--relaxed` `runFile`, and `runLaunchFile` under both. The guards of
# `LLVM2Lean/Tests/InterpCli/Pure.lean` and `Races.lean` stop at those functions' `heapLimit`.
#
#   sh LLVM2Lean/Tests/InterpCli/maxmem.sh [-x EXE]
#
# A 1000-byte `malloc` returns null under `--max-mem 100`, as llubi's does: `main` returns 1 (0
# without the cap), and the kernel reaches `unreachable` (UB; `ret` without the cap). EXE defaults
# to `.lake/build/bin/llvm2lean-run` (`lake build llvm2lean-run`). Prints one line per check and a
# summary; exit status 0 when every check passes, 1 otherwise, 2 when EXE is missing.
set -u
cd "$(dirname "$0")/../../.."
EXE=.lake/build/bin/llvm2lean-run
if [ "${1:-}" = "-x" ]; then EXE=$2; shift 2; fi
[ -x "$EXE" ] || { echo "maxmem: $EXE not found" >&2; exit 2; }
D=$(mktemp -d)
trap 'rm -f "$D"/*.ll; rmdir "$D"' EXIT
cat > "$D/m.ll" <<'LL'
declare ptr @malloc(i64)
define i32 @main() {
  %p = call ptr @malloc(i64 1000)
  %z = icmp eq ptr %p, null
  %r = zext i1 %z to i32
  ret i32 %r
}
LL
cat > "$D/k.ll" <<'LL'
target datalayout = "e-p6:32:32-i64:64-i128:128-i256:256-v16:16-v32:32-n16:32:64"
target triple = "nvptx64-nvidia-cuda"
define ptx_kernel void @cap(ptr %out) {
  %p = call ptr @malloc(i64 1000)
  %z = icmp eq ptr %p, null
  br i1 %z, label %null, label %ok
null:
  unreachable
ok:
  ret void
}
declare ptr @malloc(i64)
LL
bad=0
# The record's `verdict` and `value` follow `file` and `mode` (the `alias` object of the default
# run, rendered later, has a `verdict` of its own).
HEAD='^{"file": "[^"]*", "mode": "[^"]*", "verdict": '
# check NAME FIELD WANT ARGS...: the record's FIELD (`verdict` or `value`) is WANT.
check() {
  name=$1 field=$2 want=$3; shift 3
  rec=$(timeout 60 "$EXE" --fuel 100000 "$@")
  if [ "$field" = verdict ]; then
    got=$(printf '%s\n' "$rec" | sed -n "s/$HEAD\"\([^\"]*\)\".*/\1/p")
  else
    got=$(printf '%s\n' "$rec" | sed -n "s/$HEAD\"[^\"]*\", \"value\": \([^,]*\),.*/\1/p")
  fi
  if [ "$got" = "$want" ]; then echo "PASS $name"; else echo "FAIL $name: $field $got, want $want: $rec"; bad=$((bad + 1)); fi
}
for run in default --relaxed; do
  if [ "$run" = default ]; then set --; else set -- "$run"; fi
  check "$run main, no cap" value 0 "$@" "$D/m.ll"
  check "$run main, --max-mem 100" value 1 "$@" --max-mem 100 "$D/m.ll"
  check "$run launch det, no cap" verdict ret "$@" --gpu --launch 1:1 "$D/k.ll"
  check "$run launch det, --max-mem 100" verdict ub "$@" --gpu --launch 1:1 --max-mem 100 "$D/k.ll"
  check "$run launch sched, no cap" verdict ret "$@" --gpu --launch 1:1 --sched-seed 1 "$D/k.ll"
  check "$run launch sched, --max-mem 100" verdict ub "$@" --gpu --launch 1:1 --sched-seed 1 \
    --max-mem 100 "$D/k.ll"
done
echo "maxmem: $((12 - bad))/12 passed"
[ "$bad" = 0 ]
