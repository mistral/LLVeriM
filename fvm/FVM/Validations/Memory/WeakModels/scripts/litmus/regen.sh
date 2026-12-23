#!/usr/bin/env bash
# Regenerate the litmus modules FVM/Validations/Memory/WeakModels/LitmusSuite/<Suite>.lean from the
# litmus files and the verdicts recorded in results/ beside this script, and print the agreement
# report (FVM/Validations/Memory/WeakModels/scripts/litmus/README.md has the whole procedure).
#   usage (from FVM's folder, fvm/):
#     bash FVM/Validations/Memory/WeakModels/scripts/litmus/regen.sh <dat3m> <diy> <work>
# The research34 and eg suites are the repository's, in tests/ beside this script (README.md);
# <dat3m>: a Dat3M checkout at the pinned revision (only its litmus/C11/ is read here);
# <diy>: the output directory of gen_diy.sh; <work>: receives the translated suites
# (<suite>.json), the unpacked results and the agreement report (compare.txt).
set -eu
if [ $# -ne 3 ]; then
  echo "usage: bash FVM/Validations/Memory/WeakModels/scripts/litmus/regen.sh <dat3m> <diy> <work>" >&2
  exit 2
fi
DAT3M="$1"; DIY="$2"; WORK="$3"
export LC_ALL=C  # file order, hence the split of a suite into modules, is byte order
HERE="$(cd "$(dirname "$0")" && pwd)"
mkdir -p "$WORK/results"
for f in "$HERE"/results/*.tsv.gz; do gzip -dc "$f" > "$WORK/results/$(basename "${f%.gz}")"; done
c11() { python3 -I "$HERE/c11_to_lean.py" "$@"; }
ROOTS=(--root "Dat3M=$DAT3M" --root "diy=$DIY")
T="$HERE/tests"

files() {
  case "$1" in
    research34) printf '%s\n' "$T"/research34/c11/*.litmus "$T"/research34/relseq/*.litmus ;;
    eg) printf '%s\n' "$T"/eg/*.litmus ;;
    dat3m) printf '%s\n' "$DAT3M"/litmus/C11/*/*.litmus ;;
    diy-pod) printf '%s\n' "$DIY"/pod/*.litmus ;;
    diy-fence) printf '%s\n' "$DIY"/fence/*.litmus ;;
    diy-rmw) printf '%s\n' "$DIY"/rmw/*.litmus ;;
    diy-thr3s) sed "s#^diy:#$DIY/#" "$HERE/results/thr3-sample.txt" ;;
  esac
}

# suite <suite> <module> <title> <source>: translate the suite and emit its modules
ALL=()
suite() {
  local s="$1" mod="$2" title="$3" src="$4" args f
  files "$s" > "$WORK/$s.files"
  FILES=()
  while IFS= read -r f; do FILES+=("$f"); done < "$WORK/$s.files"
  c11 translate "${ROOTS[@]}" -o "$WORK/$s.json" "${FILES[@]}"
  args=(--verdicts "$WORK/results/lib-$s.tsv" --tool "$WORK/results/dat3m-$s.tsv"
        --herd "$WORK/results/herd-$s.tsv")
  ALL+=("${args[@]}")
  c11 emit "$WORK/$s.json" "${args[@]}" "${ROOTS[@]}" \
    --module "FVM.Validations.Memory.WeakModels.LitmusSuite.$mod" --chunk 60 --title "$title" \
    --source "$src"
}

suite research34 Research "C11 litmus tests: coherence, load buffering, idioms, release sequences" \
  "\`scripts/litmus/tests/research34/\` (\`c11/\`, \`relseq/\`)"
suite eg EventGraphs "C11 litmus tests of the classic shapes, by access order" \
  "\`scripts/litmus/tests/eg/\`"
suite dat3m Dat3M "Dat3M's C11 litmus suite" \
  "Dat3M's \`litmus/C11/\` (\`auto/\`, \`manual/\`; revision \`b81ec6c5\`), under the CeCILL-B \
licence (\`fvm/LICENSES/CeCILL-B.txt\`)"
suite diy-pod DiyPod "diy: two-thread shapes, every order" \
  "the \`pod\` family of \`scripts/litmus/gen_diy.sh\` (MP, SB, LB, S, R, 2+2W with every C11 \
order on every access)"
suite diy-fence DiyFence "diy: two-thread shapes with fences" \
  "the \`fence\` family of \`scripts/litmus/gen_diy.sh\` (MP, SB, LB, S, R, 2+2W, relaxed \
accesses separated by nothing or a release, acquire, acq_rel or seq_cst fence)"
suite diy-rmw DiyRmw "diy: message passing through release sequences" \
  "the \`rmw\` family of \`scripts/litmus/gen_diy.sh\` (the flag write followed by a same-thread \
write, an update of another thread or a same-thread update, every order)"
suite diy-thr3s DiyThreads "diy: three- and four-thread shapes, every order (sampled)" \
  "the \`thr3\` family of \`scripts/litmus/gen_diy.sh\` (WRC, RWC, ISA2, IRIW, 3.SB, 3.LB; 40 of \
each, \`c11_to_lean.py sample 40 2026\`)"

c11 compare "$WORK"/research34.json "$WORK"/eg.json "$WORK"/dat3m.json "$WORK"/diy-pod.json \
  "$WORK"/diy-fence.json "$WORK"/diy-rmw.json "$WORK"/diy-thr3s.json "${ALL[@]}" "${ROOTS[@]}" \
  | tee "$WORK/compare.txt"
