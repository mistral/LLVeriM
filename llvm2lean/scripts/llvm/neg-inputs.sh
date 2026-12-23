#!/bin/sh
# Experiment: the negative corpus's inputs from LLVM's Verifier tests, with LLVM's pinned release
# (corpus/neg/llvm/README.md; the gate's `neg` stage reads them from the package).
#
#   sh scripts/llvm/neg-inputs.sh [--check] [--llvm-bin DIR] [--cache DIR]
#
# Fetches llvm/test/Verifier and llvm/LICENSE.TXT at the release's tag into the tools cache
# (--cache, default $LLVM2LEAN_TOOLS or ~/.cache/llvm2lean-tools; `scripts/neg/neg.py fetch`, network)
# unless they are there, then runs `neg.py build` with the release's tools (--llvm-bin DIR, else
# $LLVM, else the directory of `llvm-as` on PATH):
#   - without --check, into the package: rewrites corpus/neg/manifest.tsv and corpus/neg/llvm/ (an
#     LLVM bump; review the manifest's diff and corpus/neg/known.tsv, then commit both);
#   - with --check, into a fresh `mktemp -d` directory, and compares the manifest and the inputs
#     with the package's (README.md aside): exit 1 on a difference.
# The release: scripts/llvm-release.sh --version. About 2 minutes (each input is confirmed by
# `llvm-as` or `opt`).
set -u
cd "$(dirname "$0")/../.." || exit 2
check=0; bin=""; cache=${LLVM2LEAN_TOOLS:-$HOME/.cache/llvm2lean-tools}
while [ $# -gt 0 ]; do
  case "$1" in
    --check) check=1; shift ;;
    --llvm-bin) bin=$2; shift 2 ;;
    --cache) cache=$2; shift 2 ;;
    *) echo "neg-inputs.sh: unknown argument $1" >&2; exit 2 ;;
  esac
done
if [ -z "$bin" ]; then
  if [ -n "${LLVM:-}" ]; then bin=$LLVM
  else bin=$(dirname "$(command -v llvm-as)") || { echo "neg-inputs.sh: no llvm-as" >&2; exit 2; }
  fi
fi
tag=llvmorg-$(sh scripts/llvm-release.sh --version) || exit 2
if [ ! -f "$cache/$tag/Verifier/MANIFEST.json" ] || [ ! -f "$cache/$tag/LICENSE.TXT" ]; then
  python3 -I scripts/neg/neg.py fetch --cache "$cache" --tag "$tag" || exit 1
fi
if [ "$check" = 0 ]; then
  exec python3 -I scripts/neg/neg.py build --cache "$cache" --tag "$tag" --llvm-bin "$bin"
fi
out=$(mktemp -d "${TMPDIR:-/tmp}/llvm2lean-neg-inputs.XXXXXX") || exit 2
echo "neg-inputs: neg.py build with $bin into $out"
python3 -I scripts/neg/neg.py build --cache "$cache" --tag "$tag" --llvm-bin "$bin" --out "$out" \
  || exit 1
rc=0
diff corpus/neg/manifest.tsv "$out/corpus/neg/manifest.tsv" || rc=1
diff -r -x README.md corpus/neg/llvm "$out/corpus/neg/llvm" || rc=1
if [ "$rc" = 0 ]; then
  echo "neg-inputs: the rebuilt manifest and inputs are the package's"
else
  echo "neg-inputs: the rebuild differs from the package (above)" >&2
fi
exit "$rc"
