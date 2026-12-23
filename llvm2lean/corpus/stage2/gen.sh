#!/bin/sh
# Compile every C/C++ program in corpus/stage2/src/ to LLVM IR for x86_64-unknown-linux-gnu:
#   NAME.O0.ll  -O0 -Xclang -disable-O0-optnone, then `opt -passes=mem2reg`
#   NAME.O1.ll  -O1
#   NAME.O2.ll  -O2
# into corpus/stage2/ll/ (or $1).
#
# Headers: the programs include only src/rt.h, which declares the libc subset llubi implements
# (printf, puts, malloc, calloc, free, exit, abort). They are compiled with -nostdlibinc, so no
# host or SDK libc header is used. Clang's own builtin headers (stdarg.h) remain available, so the
# IR is the same as on a Linux host. C++ uses -nostdinc++ and no standard-library headers.
# This avoids the libc++ __config_site workaround of LLVM2Lean/Tests/Frontend/gen_corpus.sh.
#
# The tools run in corpus/stage2/ on relative paths, so the `source_filename` the files record is
# `src/NAME.c` and the `ModuleID` of NAME.O0.ll is `ll/NAME.O0raw.ll` (with the default OUTDIR),
# the same from every checkout, as in scripts/difftest/threads.py.
#
# Usage: sh corpus/stage2/gen.sh [OUTDIR]     (LLVM=<bindir> to override the toolchain)
set -eu
HERE=$(cd "$(dirname "$0")" && pwd)
LLVM=$(cd "${LLVM:-$(brew --prefix llvm)/bin}" && pwd)
if [ $# -gt 0 ]; then mkdir -p "$1"; OUT=$(cd "$1" && pwd); else OUT=ll; fi
cd "$HERE"
mkdir -p "$OUT"
TGT="--target=x86_64-unknown-linux-gnu"
COMMON="$TGT -nostdlibinc -Isrc -S -emit-llvm -fno-discard-value-names"
n=0
for src in src/*.c src/*.cpp; do
  [ -e "$src" ] || continue
  base=$(basename "$src"); name=${base%.*}
  case "$src" in
    # -fno-sized-deallocation: llubi implements _ZdlPv/_ZdaPv but not sized _ZdlPvm.
    *.cpp) CC="$LLVM/clang++ -std=c++17 -nostdinc++ -fno-rtti -fno-sized-deallocation" ;;
    *) CC="$LLVM/clang -std=c11" ;;
  esac
  # cxx_exceptions needs EH; everything else is compiled the same way.
  case "$name" in cxx_exceptions) EH="-fexceptions -fcxx-exceptions" ;; *) EH="" ;; esac
  $CC $COMMON $EH -O0 -Xclang -disable-O0-optnone "$src" -o "$OUT/$name.O0raw.ll"
  "$LLVM/opt" -S -passes=mem2reg "$OUT/$name.O0raw.ll" -o "$OUT/$name.O0.ll"
  rm "$OUT/$name.O0raw.ll"
  $CC $COMMON $EH -O1 "$src" -o "$OUT/$name.O1.ll"
  $CC $COMMON $EH -O2 "$src" -o "$OUT/$name.O2.ll"
  n=$((n + 1))
done
echo "gen.sh: $n programs -> $(ls "$OUT"/*.ll | wc -l | tr -d ' ') files in $OUT"
