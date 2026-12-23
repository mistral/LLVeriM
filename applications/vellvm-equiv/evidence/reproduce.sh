#!/bin/sh
# From the package root, with its Lake dependencies available:
#   sh evidence/reproduce.sh                         check and summarize the published verdicts
#   sh evidence/reproduce.sh --extract RECORDS DIR   pair the runner's JSONL into a new directory
#   sh evidence/reproduce.sh --rerun DIR             build and run both interpreters, then pair
set -eu
case "$#:${1-}" in
    0:)
        out=evidence
        python3 -I evidence/scripts/verdicts.py "$out"
        if test -f evidence/disagreements.tsv; then
            python3 -I evidence/scripts/check_disagreements.py
        fi
        ;;
    3:--extract)
        out=$3
        python3 -I evidence/scripts/verdicts.py "$2" "$out"
        ;;
    2:--rerun)
        out=${2:?Specify a new output directory}
        if test -e "$out" || test -L "$out"; then echo 'Specify a new output directory' >&2; exit 1; fi
        work=$(mktemp -d)
        trap 'rm -rf "$work"' EXIT
        trap 'exit 1' HUP INT TERM
        LLVM2LEAN_RUN=$(lake query @llvm2lean/llvm2lean-run)
        export LLVM2LEAN_RUN
        export VELLVM_LEAN="$work/vellvm-lean" OCAML_ROOT="$work/ocaml"
        python3 -I harness/check_corpus.py
        python3 -I evidence/scripts/ocaml_data.py extract --dest "$OCAML_ROOT"
        python3 -I evidence/scripts/runtime.py "$VELLVM_LEAN"
        python3 -I harness/run_cli.py -j 8 -o "$work/records.jsonl" --table "$work/agreement.tsv"
        python3 -I evidence/scripts/verdicts.py "$work/records.jsonl" "$out"
        cmp "$work/agreement.tsv" "$out/agreement.tsv"
        ;;
    *) echo 'usage: sh evidence/reproduce.sh [--extract RECORDS DIR | --rerun DIR]' >&2; exit 2 ;;
esac
python3 -I harness/run_cli.py --counts "$out/agreement.tsv"
