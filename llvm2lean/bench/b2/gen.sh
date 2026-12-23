#!/bin/sh
# Compile the B2 C sources (bench/b2/src/*.c) to LLVM IR for x86_64-unknown-linux-gnu, into
# bench/b2/ll/:
#   NAME.O1.ll    -O1                                   (the version proved)
#   NAME.O2.ll    -O2                                   (default: vectorizes some loops)
#   NAME.O2nv.ll  -O2 -fno-vectorize -fno-slp-vectorize -fno-unroll-loops
#
# Flags common to all: none beyond the target and the IR output. Clang's default `-O1` infers
#   `readonly`/`writeonly`/`captures(none)`/`nofree` parameter attributes and `memory(argmem: …)`/
#   `norecurse` function attributes; the program logic handles them ("based on" roots:
#   `Module.call_of_body_rooted`, `EffectOK`, `EffectNoted`), so no flag stops that inference
#   (`-fPIC -fsemantic-interposition` would).
#   -fno-builtin for str_len, copy and writers only: otherwise -O1's LoopIdiomRecognize replaces the
#     loop by a call to `strlen` / `llvm.memcpy` (writers.c holds a copy of copy.c's function).
#   -fno-unroll-loops -fno-vectorize -fno-slp-vectorize: no effect at -O1 on these functions.
#
# twice.c, writers.c and main_sum.c are callers of B2's functions (LLVM2Lean/Tests/Bench/B2/SumCaller.lean,
# WriterCaller.lean, Main.lean), each with its callees' C copied in. The callees are marked
# `noinline` there: -O1 inlines them otherwise (and folds main_sum.c's `main` to `ret i32 10`),
# which leaves no call to prove with the callee's contract. With it, each callee's instructions are
# those compiled from its own file; its attribute group gains `noinline` (and, in writers.c,
# `"no-builtins"`), and metadata numbers differ.
#
# push.c links the list of ListLen.lean's executable check (`pushMod` is its NAME.O1.ll).
#
# Usage: sh bench/b2/gen.sh     (LLVM=<bindir> to override the toolchain; Homebrew clang 23.1.3)
set -eu
HERE=$(cd "$(dirname "$0")" && pwd)
LLVM=${LLVM:-$(brew --prefix llvm)/bin}
OUT="$HERE/ll"
mkdir -p "$OUT"
COMMON="--target=x86_64-unknown-linux-gnu -std=c11 -S -emit-llvm -fno-discard-value-names"
NOVEC="-fno-unroll-loops -fno-vectorize -fno-slp-vectorize"
# Compile from src/ with relative names, so that the IR's `source_filename` is `NAME.c`.
cd "$HERE/src"
for src in *.c; do
  name=$(basename "$src" .c)
  case "$name" in str_len|copy|writers) EXTRA="-fno-builtin" ;; *) EXTRA="" ;; esac
  "$LLVM/clang" $COMMON $EXTRA $NOVEC -O1 "$src" -o "$OUT/$name.O1.ll"
  "$LLVM/clang" $COMMON $EXTRA -O2 "$src" -o "$OUT/$name.O2.ll"
  "$LLVM/clang" $COMMON $EXTRA $NOVEC -O2 "$src" -o "$OUT/$name.O2nv.ll"
done
echo "gen.sh: $(ls "$OUT"/*.ll | wc -l | tr -d ' ') files in $OUT"
