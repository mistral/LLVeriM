#!/bin/sh
# Compile the programs of corpus/os-replay/src/ with LLVM 23.1.6, run them natively under the
# recorder (scripts/difftest/osrec/osrec.c), and keep what `--os-replay` replays:
#   ll/ID.O0.ll, ll/ID.O2.ll   the program's IR at -O0 (then mem2reg) and -O2;
#   rec/ID.LEVEL.rec           the native run's system calls, in the format of `--os-replay`
#                              (LLVM2Lean/IR/Sem/Sys/Replay.lean), its end line from the status;
#   rec/ID.LEVEL.stdout        the native run's standard output.
# Each native run is the IR linked as it is with osrec.c and ld's --wrap of the recorded calls,
# standard input from stdin.txt through a pipe, standard output through a pipe, 10 s. x86-64
# Linux with glibc only. Usage: sh corpus/os-replay/gen.sh (from the package root).
set -eu
dir=corpus/os-replay
rec=scripts/difftest/osrec/osrec.c
wrap="-Wl,--wrap=read,--wrap=write,--wrap=close,--wrap=lseek,--wrap=fstat"
wrap="$wrap,--wrap=clock_gettime,--wrap=getrandom,--wrap=getpid,--wrap=getppid"
tmp=$(mktemp -d)
mkdir -p "$dir/ll" "$dir/rec"
for src in "$dir"/src/*.c; do
  id=$(basename "$src" .c)
  clang -S -emit-llvm --target=x86_64-unknown-linux-gnu -O0 -Xclang -disable-O0-optnone \
    "$src" -o "$tmp/$id.ll"
  opt -S -passes=mem2reg "$tmp/$id.ll" -o "$dir/ll/$id.O0.ll"
  clang -S -emit-llvm --target=x86_64-unknown-linux-gnu -O2 "$src" -o "$dir/ll/$id.O2.ll"
  for lvl in O0 O2; do
    clang "$dir/ll/$id.$lvl.ll" "$rec" $wrap -o "$tmp/$id"
    { cat "$dir/stdin.txt" | OSREC_FILE="$dir/rec/$id.$lvl.rec" timeout 10 "$tmp/$id"
      echo $? > "$tmp/status"; } | cat > "$dir/rec/$id.$lvl.stdout"
    status=$(cat "$tmp/status")
    if [ "$status" -gt 128 ]; then
      echo "signal $((status - 128))" >> "$dir/rec/$id.$lvl.rec"
    else
      echo "exit $status" >> "$dir/rec/$id.$lvl.rec"
    fi
  done
done
rm -rf "$tmp"
