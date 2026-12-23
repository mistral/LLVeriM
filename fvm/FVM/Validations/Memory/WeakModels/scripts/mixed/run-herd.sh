#!/bin/sh
# Runs herd7's AArch64 mixed-size model on every litmus test under tests/ and prints herd7's
# output: `herd7 -model aarch64.cat -variant mixed -endian little <test>`, from tests/.
#
# tests/MS*.litmus: one test per outcome asked about, for the shapes MS1-MS5 and MS7 (halves of a
# 32-bit word; each write has its own value per half), plus MS4 with DMB SY and MS4 without its
# fence (MS4NF). `~exists` marks an outcome expected forbidden, `exists` one expected allowed,
# so `Ok` agrees with the expectation. The other four tests are copied unchanged from herdtools7
# catalogue/aarch64-mixed/tests; their expected verdicts are in that folder's kinds.txt.
#
# Pins: herdtools7 1ae595498c7a (`herd7 -version` 7.58+1), built from source with Ubuntu 24.04's
# OCaml 4.14.1, dune 3.14.0, menhir 20231231, zarith 1.13 and logs 0.7.0. herd7.txt beside this
# script is its recorded output (the `Time` lines vary between runs).
#
# Usage: sh run-herd.sh [HERD7]    (default: herd7 on PATH)
set -eu
herd=${1:-herd7}
here=$(cd "$(dirname "$0")" && pwd)
# herd7 then reads aarch64.cat and its includes from its own library directory.
unset HERDLIB
LC_ALL=C
export LC_ALL
if command -v sha256sum >/dev/null 2>&1; then sum=sha256sum; else sum='shasum -a 256'; fi
echo "herd7 -version: $("$herd" -version)"
lib=$("$herd" -libdir)
[ -f "$lib/aarch64.cat" ] || lib=$lib/herd
for f in aarch64.cat aarch64util.cat aarch64hwreqs.cat; do
  echo "sha256 $($sum "$lib/$f" | cut -d' ' -f1)  $f"
done
cd "$here/tests"
for t in *.litmus; do
  echo
  "$herd" -model aarch64.cat -variant mixed -endian little "$t" 2>&1 \
    || echo "herd7 exit $? on $t"
done
