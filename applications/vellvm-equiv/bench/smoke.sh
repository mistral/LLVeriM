#!/bin/sh
# Smoke-test the existing interpreter on ret1. The caller builds vellvm-lean first.
set -u

script_dir=$(CDPATH= cd "$(dirname "$0")" && pwd) || exit 1
package_root=$(CDPATH= cd "$script_dir/.." && pwd) || exit 1
cd "$package_root" || exit 1

output=$(mktemp "${TMPDIR:-/tmp}/vellvm-lean-smoke.XXXXXX") || exit 1
trap 'rm -f "$output"' 0
trap 'exit 1' 1 2 15

.lake/build/bin/vellvm-lean \
  --source third_party/llvm2lean/corpus/stage0/fidelity/ret1.ll \
  data/vellvm-ocaml/third_party/llvm2lean/corpus/stage0/fidelity/ret1.ll.v.ast \
  >"$output" 2>&1
status=$?
cat "$output"

if [ "$status" -ne 0 ]; then
  printf 'vellvm-lean smoke failed with exit status %s\n' "$status" >&2
  exit "$status"
fi

terminations=$(grep -c '^Program terminated with:' "$output")
if [ "$terminations" -ne 1 ]; then
  printf 'vellvm-lean smoke expected one Program terminated with: line, got %s\n' \
    "$terminations" >&2
  exit 1
fi

if ! grep -F -x -q '(* -------- Vellvm Test Harness -------- *)' "$output"; then
  printf 'vellvm-lean smoke did not print the harness header\n' >&2
  exit 1
fi

printf 'VELLVM-LEAN-SMOKE-OK\n'
