#!/bin/sh
# Generate the round-trip corpus: every C/C++ program of LLVM2Lean/Tests/Frontend/corpus/ compiled by the
# installed Clang for x86_64-unknown-linux-gnu at
#   O0:  -O0 -Xclang -disable-O0-optnone, then `opt -passes=mem2reg`
#   O1:  -O1
#   O2:  -O2
# and (O0g) -O0 -g + mem2reg, to exercise debug records and debug-info metadata.
# Output: $1 (default LLVM2Lean/Tests/Frontend/corpus/ll/), one NAME.LEVEL.ll per program and level.
#
# C++ needs a C++ standard library for the target. The Homebrew LLVM ships libc++ headers whose
# vendor-availability markup only works for Apple targets, so this script uses a copy of
# `__config_site` with `_LIBCPP_HAS_VENDOR_AVAILABILITY_ANNOTATIONS` set to 0 (generated into
# the output directory) and the macOS SDK for the C library headers. The IR is the
# x86-64 Linux IR of the program; only the header set differs from a Linux host.
set -eu
cd "$(dirname "$0")"
LLVM=${LLVM:-$(brew --prefix llvm)/bin}
OUT=${1:-corpus/ll}
mkdir -p "$OUT/cfg"
SDK=$(xcrun --show-sdk-path)
LIBCXX=$(brew --prefix llvm)/include/c++/v1
sed 's/#define _LIBCPP_HAS_VENDOR_AVAILABILITY_ANNOTATIONS 1/#define _LIBCPP_HAS_VENDOR_AVAILABILITY_ANNOTATIONS 0/' \
  "$LIBCXX/__config_site" > "$OUT/cfg/__config_site"
TGT="--target=x86_64-unknown-linux-gnu"
CINC="-isysroot $SDK -isystem $SDK/usr/include"
CXXINC="-nostdinc++ -isystem $OUT/cfg -isystem $LIBCXX $CINC"
for src in corpus/*.c corpus/*.cpp; do
  base=$(basename "$src"); name=${base%.*}
  case "$src" in
    *.cpp) CC="$LLVM/clang++ -std=c++17 $CXXINC" ;;
    *) CC="$LLVM/clang $CINC" ;;
  esac
  $CC $TGT -S -emit-llvm -O0 -Xclang -disable-O0-optnone "$src" -o "$OUT/$name.O0raw.ll"
  "$LLVM/opt" -S -passes=mem2reg "$OUT/$name.O0raw.ll" -o "$OUT/$name.O0.ll"
  rm "$OUT/$name.O0raw.ll"
  $CC $TGT -S -emit-llvm -O0 -g -Xclang -disable-O0-optnone "$src" -o "$OUT/$name.O0graw.ll"
  "$LLVM/opt" -S -passes=mem2reg "$OUT/$name.O0graw.ll" -o "$OUT/$name.O0g.ll"
  rm "$OUT/$name.O0graw.ll"
  $CC $TGT -S -emit-llvm -O1 "$src" -o "$OUT/$name.O1.ll"
  $CC $TGT -S -emit-llvm -O2 "$src" -o "$OUT/$name.O2.ll"
done
rm -r "$OUT/cfg"
ls "$OUT"/*.ll | wc -l | sed 's/^ */generated /; s/$/ files/'
