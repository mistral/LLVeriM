#!/bin/sh
# Build and run the native probe `probe.c` on x86-64 Linux, in a scratch folder of its own, and
# print its facts on stdout, the text that `FVM/Validations/OS/Recorded.lean` records.
#
# Usage, from FVM's folder, `fvm/`, on a Linux machine with a system compiler `cc`:
#
#     sh FVM/Validations/OS/scripts/run-probe.sh > probe.out
#
# The probe takes under a second. It runs within `timeout 60`, and its scratch folder is removed
# at the end. Never on a machine whose kernel is not Linux: the probe calls the kernel directly.
set -eu
here=$(cd "$(dirname "$0")" && pwd)
[ "$(uname -s)" = Linux ] || { echo "run-probe.sh: needs Linux, not $(uname -s)" >&2; exit 2; }
[ "$(uname -m)" = x86_64 ] || { echo "run-probe.sh: needs x86-64, not $(uname -m)" >&2; exit 2; }
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cc -O0 -Wall -Wno-unused-result -o "$tmp/probe" "$here/probe.c"
cd "$tmp"
timeout 60 ./probe
