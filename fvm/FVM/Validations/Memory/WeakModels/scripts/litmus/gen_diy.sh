#!/usr/bin/env bash
# Generate the diy C11 litmus families into <out>/{pod,fence,thr3,rmw}/, with herdtools7's
# diycross7 (version 7.58, FVM/Validations/Memory/WeakModels/scripts/litmus/README.md).
#   usage: bash FVM/Validations/Memory/WeakModels/scripts/litmus/gen_diy.sh <diycross7> <out>
# Families (accesses annotated with C11 orders; W in Rlx/Rel/Sc, R in Rlx/Acq/Sc):
#   pod    the two-thread shapes MP, SB, LB, S, R, 2+2W, every order on every access;
#   fence  the same shapes, relaxed accesses, each thread's pair separated by nothing or by a
#          release, acquire, acq_rel or seq_cst fence;
#   thr3   WRC, RWC, ISA2, IRIW, 3.SB, 3.LB, every order on every access (sampled by the caller);
#   rmw    message passing through a release sequence: the flag write followed by a same-thread
#          write, an update of another thread, or a same-thread update, with every order.
set -eu
if [ $# -ne 2 ]; then echo "usage: bash $0 <diycross7> <out>" >&2; exit 2; fi
DIY="$1"
OUT="$2"
W="Rlx Rel Sc"; R="Rlx Acq Sc"
# all annotations of an edge from an access of kind $2 to one of kind $3: "<edge><a><b>,..."
ann() {
  local e="$1" s="$2" t="$3" out="" a b
  local A B
  if [ "$s" = W ]; then A="$W"; else A="$R"; fi
  if [ "$t" = W ]; then B="$W"; else B="$R"; fi
  for a in $A; do for b in $B; do out="$out,$e$a$b"; done; done
  echo "${out#,}"
}
gen() { # family name edge-alternatives...
  local fam="$1" name="$2"; shift 2
  mkdir -p "$OUT/$fam"
  (cd "$OUT/$fam" && "$DIY" -arch C -name "$name" "$@" 2>&1 \
    | grep -v -e Warning -e 'Generator produced' || true)
}
# pod
gen pod MP "$(ann PodWW W W)" "$(ann Rfe W R)" "$(ann PodRR R R)" "$(ann Fre R W)"
gen pod SB "$(ann PodWR W R)" "$(ann Fre R W)" "$(ann PodWR W R)" "$(ann Fre R W)"
gen pod LB "$(ann PodRW R W)" "$(ann Rfe W R)" "$(ann PodRW R W)" "$(ann Rfe W R)"
gen pod S "$(ann PodWW W W)" "$(ann Rfe W R)" "$(ann PodRW R W)" "$(ann Coe W W)"
gen pod R "$(ann PodWW W W)" "$(ann Coe W W)" "$(ann PodWR W R)" "$(ann Fre R W)"
gen pod 2+2W "$(ann PodWW W W)" "$(ann Coe W W)" "$(ann PodWW W W)" "$(ann Coe W W)"
# fence
sep() { echo "Pod$1RlxRlx,FenceReld$1RlxRlx,FenceAcqd$1RlxRlx,FenceARd$1RlxRlx,FenceScd$1RlxRlx"; }
gen fence MP "$(sep WW)" RfeRlxRlx "$(sep RR)" FreRlxRlx
gen fence SB "$(sep WR)" FreRlxRlx "$(sep WR)" FreRlxRlx
gen fence LB "$(sep RW)" RfeRlxRlx "$(sep RW)" RfeRlxRlx
gen fence S "$(sep WW)" RfeRlxRlx "$(sep RW)" CoeRlxRlx
gen fence R "$(sep WW)" CoeRlxRlx "$(sep WR)" FreRlxRlx
gen fence 2+2W "$(sep WW)" CoeRlxRlx "$(sep WW)" CoeRlxRlx
# thr3
gen thr3 WRC "$(ann Rfe W R)" "$(ann PodRW R W)" "$(ann Rfe W R)" "$(ann PodRR R R)" \
  "$(ann Fre R W)"
gen thr3 RWC "$(ann Rfe W R)" "$(ann PodRR R R)" "$(ann Fre R W)" "$(ann PodWR W R)" \
  "$(ann Fre R W)"
gen thr3 ISA2 "$(ann PodWW W W)" "$(ann Rfe W R)" "$(ann PodRW R W)" "$(ann Rfe W R)" \
  "$(ann PodRR R R)" "$(ann Fre R W)"
gen thr3 IRIW "$(ann Rfe W R)" "$(ann PodRR R R)" "$(ann Fre R W)" "$(ann Rfe W R)" \
  "$(ann PodRR R R)" "$(ann Fre R W)"
gen thr3 3.SB "$(ann PodWR W R)" "$(ann Fre R W)" "$(ann PodWR W R)" "$(ann Fre R W)" \
  "$(ann PodWR W R)" "$(ann Fre R W)"
gen thr3 3.LB "$(ann PodRW R W)" "$(ann Rfe W R)" "$(ann PodRW R W)" "$(ann Rfe W R)" \
  "$(ann PodRW R W)" "$(ann Rfe W R)"
# rmw: x := 1; y := 1 (flag), then a same-thread write, a remote update or a same-thread update
# of y, read with acquire (or relaxed then an acquire fence) by the observer.
FLAG="PodWWRlxRel,PodWWRlxSc,PodWWRlxRlx"
OBS="PodRRAcqRlx,FenceAcqdRRRlxRlx,PodRRRlxRlx"
# an update's annotation is its read part then its write part: relaxed RlxRlx, acquire AcqRlx,
# release RlxRel, acq_rel AcqRel, seq_cst ScSc
U="RlxRlx AcqRlx RlxRel AcqRel ScSc"
upd() { local out="" a; for a in $U; do out="$out,$1$a"; done; echo "${out#,}"; }
gen rmw MPws "$FLAG" "WsiRelRlx,WsiScRlx,WsiRlxRlx" "RfeRlxAcq,RfeRlxRlx" "$OBS" FreRlxRlx
gen rmw MPrmw "$FLAG" "$(ann Rfe W R)" "$(upd Rmw),$(upd Fetch.Add)" "$(ann Rfe W R)" "$OBS" \
  FreRlxRlx
gen rmw MPrmwi "$FLAG" "$(ann Rfi W R)" "$(upd Rmw),$(upd Fetch.Add)" "$(ann Rfe W R)" "$OBS" \
  FreRlxRlx
# diy7 spells a seq_cst update `atomic_fetch_add(y,2)` / `atomic_exchange(y,2)`: Dat3M reads the
# former as the Linux kernel's operation and herd7 as an unknown macro. Spell them explicitly.
for f in "$OUT"/rmw/*.litmus; do
  sed -E 's/atomic_(fetch_add|exchange)\(([a-z]+),([0-9]+)\)/'\
'atomic_\1_explicit(\2,\3,memory_order_seq_cst)/' "$f" > "$f.tmp"
  mv "$f.tmp" "$f"
done
