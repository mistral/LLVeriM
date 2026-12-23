import LLVM2Lean.IR.Concurrency.Bind.Lawful
import FVM.Libraries.Memory.Binding.Check
import FVM.Libraries.Concurrency.Model.Extension.Fit
import FVM.Libraries.Concurrency.Model.Extension.JointUpd
import FVM.Libraries.Concurrency.Model.Check

/-!
# Torn exchanges: one coherence key per atomic request (`IR/Concurrency/Bind/{Req,Extend}`)

LangRef gives a set of perfectly overlapping `monotonic` (or stronger) accesses one modification
order, and puts an update immediately after such a write it reads in it (`c46feed:4217-4227`;
`unordered` accesses get no order, `c46feed:4247-4248`, and are unsupported in spawning modules,
`Bind/Guess.lean`). Judged byte by byte, the
models order each byte alone: two 2-byte exchanges may be ordered one way at byte 0 and the other
way at byte 1, and an exchange may read its two bytes from two writes of that set.

The LLVM bindings give every byte of an atomic request one coherence key (`keyIx`), so two atomic
requests are in one order at all the bytes they share (`akey_sibling_of_greaches`):

* `tornW`: two 2-byte `seq_cst` exchanges of `x2` after an atomic write of `0`, each reading one
  byte from the other's write (byte 0: `W < A < B`, byte 1: `W < B < A`). SC on bytes accepts its
  log as a whole (`tornW_wcons`), but the guessing memory does not reach it (`tornW_not_greaches`):
  `A`'s two bytes have different keys.
* `tornY`: in order, an atomic store `S`, an exchange `X` reading it, then an exchange `Y` reading
  `X`'s byte 0 and `W`'s byte 1, at keys `21` and `5` (byte 0: `W < S < X < Y`, byte 1:
  `W < Y < S < X`). SC on bytes accepts it in order (`tornY_cons`), the guessing memory does not
  reach it (`tornY_not_greaches`). `Y`'s per-byte accesses are a `pre`-consistent extension of the
  log before it with `Y`'s labels, admissible when every list is (`preExtY_perByte`), not with one
  key per atomic request (`accsY_not_oneKey`), which is why decoder completeness
  (`Binding.Lawful.choose_onto`) is over admissible accesses: with one key `K`, `Y` must follow `X`
  at byte 0 (`K > 20`) and sit between `W` and `S` at byte 1 (`K < 10`), update atomicity at both.
* `logAB`, `logBA`: the two exchanges of `x2` after `W`, one key each, in either order, are
  consistent in order and reached (`logAB_ok`, `logBA_ok`); each reads the other's or `W`'s write
  at both bytes.

With a key per byte for atomic requests too (byte `i` at `k.getD i 0`), the guessing memory would
reach `tornW` and `tornY`, with the choices `([(0, W), (2, B)], [1, 2])` for `A` and
`([(4, X), (0, W)], [21, 5])` for `Y`.
**An exchange reading plain bytes** (`logW3 k`, update atomicity among joint sources): thread `[]`
stores `1` and `2` to the two bytes of `x2` with plain `i8` stores `W0`, `W1`, spawns `[0]`, stores
`0x0303` to `x2` with an `i16` store `X` (key `5`), then loads `x2` (`Ra`); `[0]` exchanges `x2` for
`0x0404` (`U`, key `k`), reading `W0` and `W1`, and `Ra` reads `U`. With `U` after `X` in the
modification order (`k = 6`), `X` comes between `U`'s sources and `U`. LangRef forbids it:
`atomicrmw` is atomic towards whatever write it reads (`c46feed:12805-12807`, read through C++'s
rule, `c46feed:4192-4195`), not only a perfectly overlapping one (`c46feed:4224-4227`, the special
case). `llvmSC` and `llvmRC11` drop it alike (`logW3_sc`, `logW3_rc11`), as LLVM's default does
(every source joint, `JointRel.any`); the bindings with update atomicity among joint sources, read
per event, keep it, reached and consistent in order (`logW3_greaches`, `logW3_scJ`,
`logW3_rc11J`), an over-approximation those instruments make. With `U` before `X` (`k = 4`) `Ra`
reads a write earlier than `X`, which happens before it (`c46feed:4243-4245`), which all of them
reject (`logW3_early`).
-/

namespace LLVM2Lean.Tests.IR.Concurrency.Bind.Key

open LLVM2Lean FVM LLVM2Lean.IR FVM.Concurrency FVM.Memory.Binding FVM.Memory.WeakModels FVM.Memory.Races
open FVM.Concurrency.Check (mkG wfB okB consB coOf coOf_iff wfB_iff cons_of_check)
open FVM.Memory.Binding (rfList coList poolGraph_eq_mkG)
open FVM.Concurrency.Check (not_cons_of_check)

/-! ## Deciding the SC binding's judgement of a log -/

/-- The SC binding judging the pool's events with no observation. -/
abbrev bSC := llvmSC (O := Empty) (fun _ : Event => none)

/-- The graph of a log, as lists. -/
def graphL (L : BLog Event) : Graph ByteMode ByteLoc Byte Empty :=
  mkG (poolLabels bSC.plab (bSC.mlog L) (numThr (bSC.mlog L))).thr
    (rfList bSC.plab (PoolEv.src bSC.rsrc) (PoolEv.key bSC.wkey) (bSC.mlog L) (numThr (bSC.mlog L)))
    (coList bSC.plab (PoolEv.key bSC.wkey) (bSC.mlog L) (numThr (bSC.mlog L)))

theorem graph_eq (L : BLog Event) : bSC.graph L = graphL L :=
  poolGraph_eq_mkG _ _ _ fun _ h => lt_nthr h

/-- Every sourceless read reads its byte's initial value (`llvmInit`), decided on the events. -/
def initPB (G : Graph ByteMode ByteLoc Byte Empty) : Bool :=
  G.events.all fun r => match G.rf r, G.loc? r, (G.lab r).bind Lab.rval? with
    | none, some x, some v => decide (v = llvmInit x)
    | _, _, _ => true

theorem initVal_of_initPB {G : Graph ByteMode ByteLoc Byte Empty} (h : initPB G = true) :
    G.InitVal llvmInit := by
  intro r x v hrf hloc hv
  have hm : G.mem r := by
    cases hl : G.lab r with
    | none => rw [hl] at hv; cases hv
    | some l => exact Graph.mem_of_lab hl
  have := List.all_eq_true.mp h r ((Graph.mem_events r).mpr hm)
  simp only [hrf, hloc, hv, decide_eq_true_eq] at this
  exact this

/-- SC over the initial values `llvmInit` accepts the graph of the log, decided. -/
def cgB (L : BLog Event) : Bool :=
  let thr := (poolLabels bSC.plab (bSC.mlog L) (numThr (bSC.mlog L))).thr
  let rfL := rfList bSC.plab (PoolEv.src bSC.rsrc) (PoolEv.key bSC.wkey) (bSC.mlog L)
    (numThr (bSC.mlog L))
  let coL := coList bSC.plab (PoolEv.key bSC.wkey) (bSC.mlog L) (numThr (bSC.mlog L))
  wfB thr rfL coL && (okB (mkG thr rfL coL) (mkG thr rfL coL) (coOf coL) (mkG thr rfL coL).events
    SC.cat && consB (mkG thr rfL coL) (mkG thr rfL coL) (coOf coL) (mkG thr rfL coL).events
      .anyValue SC.cat && initPB (mkG thr rfL coL))

theorem cg_of_cgB {L : BLog Event} (h : cgB L = true) : bSC.CG bSC.model.toModel L := by
  simp only [cgB, Bool.and_eq_true] at h
  rw [Binding.CG, graph_eq]
  exact ⟨wfB_iff.mp h.1, ⟨cons_of_check h.1 (by rw [FVM.Concurrency.Check.checkB_eq]; simp [h.2.1.1, h.2.1.2]),
    initVal_of_initPB h.2.2⟩, trivial⟩

/-- The in-order judgement of a log, decided on each prefix. -/
def consB' (L : BLog Event) : Bool := (List.range (L.length + 1)).all fun n => cgB (L.take n)

theorem cons_of_consB {L : BLog Event} (h : consB' L = true) : bSC.Cons L := by
  intro n
  by_cases hn : n ≤ L.length
  · exact cg_of_cgB (List.all_eq_true.mp h n (List.mem_range.mpr (by omega)))
  · rw [List.take_of_length_le (by omega)]
    have := cg_of_cgB (List.all_eq_true.mp h L.length (List.mem_range.mpr (by omega)))
    rwa [List.take_length] at this

/-! ## The accesses -/

/-- `seq_cst` at the system scope. -/
abbrev scM : AccMode := .atom .seqCst .system

/-- An `i16` at offset 0 of block 3. -/
def x2 : AccLoc := { blk := 3, off := 0, size := 2 }

/-- A byte with value `v`. -/
def b8 (v : BitVec 8) : Byte := .bits v 0

/-- Byte `i` of an `i16` `seq_cst` access of `x2` in group `g`. -/
def bm (g i : Nat) : ByteMode := { md := scM, grp := g, acc := x2, idx := i }

/-- Byte `i` of a write in group `g`: value `v`, key `k`. -/
def wr (g i : Nat) (v : Byte) (k : Nat) : BAcc := .write (x2.byte i) v (bm g i, none, some k)

/-- Byte `i` of an update in group `g`: reads `vr` from the write of key `s`, writes `vw` at key
`k`. -/
def up (g i : Nat) (vr vw : Byte) (s k : Nat) : BAcc :=
  .update (x2.byte i) vr vw (bm g i, some s, some k)

/-- An access of thread `t`. -/
def ev (t : Tid) (a : BAcc) : Ev Event BAcc := (t, .mem a)

/-- The write request of `W`: `0` to `x2`, in group `0`. -/
def wQ : BReq Unit := .write scM 0 x2 [b8 0, b8 0]

/-- An exchange of `x2` writing `v` at both bytes, in group `g`. -/
def xQ (g : Nat) (v : BitVec 8) : BReq (List Byte) := .upd scM scM g x2 fun _ => some [b8 v, b8 v]

/-! ## Two exchanges ordered oppositely at the two bytes, judged as a whole -/

/-- `W` writes `0` (key `0`); `A` (thread `[0]`, group `1`) reads byte 0 from `W` and byte 1 from
`B`, writes `1` at keys `1`, `2`; `B` (thread `[1]`, group `2`) reads byte 0 from `A` and byte 1
from `W`, writes `2` at keys `2`, `1`. -/
def tornW : BLog Event :=
  [ev [] (wr 0 0 (b8 0) 0), ev [] (wr 0 1 (b8 0) 0),
   ev [0] (up 1 0 (b8 0) (b8 1) 0 1), ev [0] (up 1 1 (b8 2) (b8 1) 1 2),
   ev [1] (up 2 0 (b8 1) (b8 2) 1 2), ev [1] (up 2 1 (b8 0) (b8 2) 0 1)]

/-- **SC on bytes accepts the torn exchange as a whole.** -/
theorem tornW_wcons : bSC.WCons tornW := cg_of_cgB (by decide +kernel)

/-- **The two exchanges are ordered oppositely**: `A` before `B` at byte 0, after it at byte 1. -/
theorem tornW_co : (bSC.graph tornW).co ⟨1, 0⟩ ⟨2, 0⟩ ∧ (bSC.graph tornW).co ⟨2, 1⟩ ⟨1, 1⟩ := by
  rw [graph_eq]
  exact ⟨(coOf_iff _ _).mp (by decide +kernel), (coOf_iff _ _).mp (by decide +kernel)⟩

/-- **Each exchange reads its two bytes from two different writes**: `A` from `W` and `B`, `B`
from `A` and `W`. -/
theorem tornW_rf : (bSC.graph tornW).rf ⟨1, 0⟩ = some ⟨0, 0⟩ ∧
    (bSC.graph tornW).rf ⟨1, 1⟩ = some ⟨2, 1⟩ ∧ (bSC.graph tornW).rf ⟨2, 0⟩ = some ⟨1, 0⟩ ∧
    (bSC.graph tornW).rf ⟨2, 1⟩ = some ⟨0, 1⟩ := by
  rw [graph_eq]; decide +kernel

/-- No access of thread `u` in `L` has atomic key `k` and byte mode `mb`, decided. -/
theorem no_sibling {L : BLog Event} {u : Tid} {k : Nat} {mb : ByteMode}
    (h : L.all (fun e => match e.2 with
      | .mem a' => !(decide (e.1 = u) && decide (a'.akey = some k) && decide (a'.bmode = mb))
      | _ => true) = true) :
    ¬ ∃ a', (u, .mem a') ∈ L ∧ a'.akey = some k ∧ a'.bmode = mb := by
  rintro ⟨a', ha, hk, hm⟩
  have := List.all_eq_true.mp h _ ha
  simp [hk, hm] at this

/-- **The guessing memory does not reach the torn log**: byte 0 of `A` has key `1`, so byte 1 of
`A` would have it too (`akey_sibling_of_greaches`), but it has key `2`. -/
theorem tornW_not_greaches : ¬ bSC.GReaches tornW () := fun h => by
  obtain ⟨a', ha', hk, hm, -⟩ := akey_sibling_of_greaches h
    (a := up 1 0 (b8 0) (b8 1) 0 1) (u := [0]) (by simp [tornW, ev]) (k := 1) (by decide)
    (i := 1) (by decide)
  exact no_sibling (by decide) ⟨a', ha', hk, hm⟩

/-! ## An exchange that tears, in order -/

/-- `W` writes `0` (key `0`); `S` (thread `[0]`, group `1`) stores `3` at key `10`; `X` (thread
`[1]`, group `2`) reads `S` and writes `4` at key `20`. -/
def logS : BLog Event :=
  [ev [] (wr 0 0 (b8 0) 0), ev [] (wr 0 1 (b8 0) 0),
   ev [0] (wr 1 0 (b8 3) 10), ev [0] (wr 1 1 (b8 3) 10),
   ev [1] (up 2 0 (b8 3) (b8 4) 10 20), ev [1] (up 2 1 (b8 3) (b8 4) 10 20)]

/-- `Y`'s accesses (thread `[0, 0]`, group `3`): byte 0 reads `X`'s `4` and writes `5` at key `21`,
byte 1 reads `W`'s `0` and writes `5` at key `5`, between `W` and `S`. -/
def accsY : List BAcc := [up 3 0 (b8 4) (b8 5) 20 21, up 3 1 (b8 0) (b8 5) 0 5]

/-- The log with `Y`. -/
def tornY : BLog Event := logS ++ tagAccs [0, 0] accsY

/-- **SC on bytes accepts the torn exchange `Y` in order.** -/
theorem tornY_cons : bSC.Cons tornY := cons_of_consB (by decide +kernel)

/-- **`Y` is ordered after `X` at byte 0 and before `S` at byte 1.** -/
theorem tornY_co : (bSC.graph tornY).co ⟨2, 0⟩ ⟨3, 0⟩ ∧ (bSC.graph tornY).co ⟨3, 1⟩ ⟨1, 1⟩ := by
  rw [graph_eq]
  exact ⟨(coOf_iff _ _).mp (by decide +kernel), (coOf_iff _ _).mp (by decide +kernel)⟩

/-- **The guessing memory does not reach the torn log**: `Y`'s byte 0 has key `21`, its byte 1
key `5`. -/
theorem tornY_not_greaches : ¬ bSC.GReaches tornY () := fun h => by
  obtain ⟨a', ha', hk, hm, -⟩ := akey_sibling_of_greaches h
    (a := up 3 0 (b8 4) (b8 5) 20 21) (u := [0, 0]) (by simp [tornY, logS, ev, tagAccs, accsY])
    (k := 21) (by decide) (i := 1) (by decide)
  exact no_sibling (by decide) ⟨a', ha', hk, hm⟩

/-- **But the log before `Y` is reached**, with one key per request. -/
theorem logS_greaches : bSC.GReaches logS () := by
  have h := greaches_req (sm := llvmSCModel (O := Empty)) (race := RaceRule.none)
    (obs := fun _ : Event => none) [1] (xQ 2 4) ([(b8 3, some 10), (b8 3, some 10)], [20])
    (greaches_req [0] (.write scM 1 x2 [b8 3, b8 3]) [10]
      (greaches_req [] wQ [0] .nil))
  exact h

/-! ## Admissibility: why decoder completeness is over one key per atomic request -/

/-- The SC binding with every list of accesses admissible. -/
abbrev bSCAll : Binding BReq Empty Event ByteMode ByteLoc Byte Empty :=
  { bSC with adm := fun _ => True }

/-- `Y`'s answer: the bytes `4` and `0`. -/
def ansY : List Byte := [b8 4, b8 0]

/-- **`Y`'s per-byte accesses are a `pre`-consistent extension with `Y`'s labels**, admissible when
every list is. -/
theorem preExtY_perByte : bSCAll.PreExt logS [0, 0] (bSCAll.qlab (xQ 3 5) ansY) :=
  ⟨accsY, by decide, tornY_cons.pre, trivial⟩

/-- **They are not admissible with one key per atomic request**: keys `21` and `5`. -/
theorem accsY_not_oneKey : ¬ bSC.adm accsY := fun h => by
  have := h (up 3 0 (b8 4) (b8 5) 20 21) (by simp [accsY]) (up 3 1 (b8 0) (b8 5) 0 5)
    (by simp [accsY]) 21 5 (by decide) (by decide)
  exact absurd this (by decide)

/-- **The guessing memory's accesses are admissible**: `Y`'s with one key `21`. -/
example : bSC.adm ((xQ 3 5).accs ([(b8 4, some 20), (b8 0, some 0)], [21, 5])) :=
  oneKey_accs _ _

/-! ## Two exchanges, one key each, in either order -/

/-- `A`'s choice: reads `W` at both bytes (key `0`), one key `1`. -/
def cA : (xQ 1 1).Ch := ([(b8 0, some 0), (b8 0, some 0)], [1])
/-- `B`'s choice after `A`: reads `A` at both bytes (key `1`), one key `2`. -/
def cB : (xQ 2 2).Ch := ([(b8 1, some 1), (b8 1, some 1)], [2])
/-- `B`'s choice first: reads `W` at both bytes, one key `1`. -/
def cB' : (xQ 2 2).Ch := ([(b8 0, some 0), (b8 0, some 0)], [1])
/-- `A`'s choice after `B`: reads `B` at both bytes (key `1`), one key `2`. -/
def cA' : (xQ 1 1).Ch := ([(b8 2, some 1), (b8 2, some 1)], [2])

/-- `W`, then `A` (thread `[0]`), then `B` (thread `[1]`). -/
def logAB : BLog Event :=
  [] ++ tagAccs [] (wQ.accs [0]) ++ tagAccs [0] ((xQ 1 1).accs cA) ++ tagAccs [1] ((xQ 2 2).accs cB)

/-- `W`, then `B`, then `A`. -/
def logBA : BLog Event :=
  [] ++ tagAccs [] (wQ.accs [0]) ++ tagAccs [1] ((xQ 2 2).accs cB') ++
    tagAccs [0] ((xQ 1 1).accs cA')

/-- **`A` then `B`: reached, consistent in order, `A` before `B` at both bytes.** -/
theorem logAB_ok : bSC.GReaches logAB () ∧ bSC.Cons logAB ∧
    (bSC.graph logAB).co ⟨1, 0⟩ ⟨2, 0⟩ ∧ (bSC.graph logAB).co ⟨1, 1⟩ ⟨2, 1⟩ := by
  refine ⟨greaches_req [1] _ cB (greaches_req [0] _ cA (greaches_req [] wQ [0] .nil)),
    cons_of_consB (by decide +kernel), ?_⟩
  rw [graph_eq]
  exact ⟨(coOf_iff _ _).mp (by decide +kernel), (coOf_iff _ _).mp (by decide +kernel)⟩

/-- **`B` then `A`: reached, consistent in order, `B` before `A` at both bytes.** -/
theorem logBA_ok : bSC.GReaches logBA () ∧ bSC.Cons logBA ∧
    (bSC.graph logBA).co ⟨2, 0⟩ ⟨1, 0⟩ ∧ (bSC.graph logBA).co ⟨2, 1⟩ ⟨1, 1⟩ := by
  refine ⟨greaches_req [0] _ cA' (greaches_req [1] _ cB' (greaches_req [] wQ [0] .nil)),
    cons_of_consB (by decide +kernel), ?_⟩
  rw [graph_eq]
  exact ⟨(coOf_iff _ _).mp (by decide +kernel), (coOf_iff _ _).mp (by decide +kernel)⟩

/-- **Each exchange reads the other's or `W`'s write at both bytes**: in `logAB`, `B` reads `A`
at both. -/
theorem logAB_rf : (bSC.graph logAB).rf ⟨2, 0⟩ = some ⟨1, 0⟩ ∧
    (bSC.graph logAB).rf ⟨2, 1⟩ = some ⟨1, 1⟩ := by
  rw [graph_eq]; decide +kernel

/-! ## An exchange reading plain bytes: update atomicity among joint sources -/

/-- The SC binding with update atomicity among joint sources. -/
abbrev bSCJ := llvmSCJ (O := Empty) (fun _ : Event => none)

/-- The RC11 bindings, C++11 release sequence, with and without it. -/
abbrev bRC := llvmRC11 (O := Empty) RC11.rs11 (fun _ : Event => none)
abbrev bRCJ := llvmRC11J (O := Empty) RC11.rs11 (fun _ : Event => none)

/-- A cat model with initial value poison accepts the graph of the log, decided (`cgB` for any
cat). -/
def cgC (c : Cat ByteMode ByteLoc Byte Empty) (L : BLog Event) : Bool :=
  let thr := (poolLabels bSC.plab (bSC.mlog L) (numThr (bSC.mlog L))).thr
  let rfL := rfList bSC.plab (PoolEv.src bSC.rsrc) (PoolEv.key bSC.wkey) (bSC.mlog L)
    (numThr (bSC.mlog L))
  let coL := coList bSC.plab (PoolEv.key bSC.wkey) (bSC.mlog L) (numThr (bSC.mlog L))
  wfB thr rfL coL && (okB (mkG thr rfL coL) (mkG thr rfL coL) (coOf coL) (mkG thr rfL coL).events
    c && consB (mkG thr rfL coL) (mkG thr rfL coL) (coOf coL) (mkG thr rfL coL).events
      .anyValue c && initPB (mkG thr rfL coL))

/-- The graph of a log under any LLVM binding with no observation is `graphL`'s. -/
theorem graph_eq' (sm : SplitModel ByteMode ByteLoc Byte Empty) (race : LlvmRule Empty)
    (L : BLog Event) : (llvmBinding sm race (fun _ : Event => none)).graph L = graphL L :=
  poolGraph_eq_mkG _ _ _ fun _ h => lt_nthr h

/-- **The binding to the cat `c` over the initial values `llvmInit` accepts a log `cgC` accepts.** -/
theorem cg_of_cgC {c : Cat ByteMode ByteLoc Byte Empty} {race : LlvmRule Empty} {L : BLog Event}
    (h : cgC c L = true) :
    (llvmBinding ((SplitModel.ofCat .anyValue c trueFin).withInit llvmInit) race
      (fun _ : Event => none)).CG
      (llvmBinding ((SplitModel.ofCat .anyValue c trueFin).withInit llvmInit) race
        (fun _ : Event => none)).model.toModel L := by
  simp only [cgC, Bool.and_eq_true] at h
  rw [Binding.CG, graph_eq']
  exact ⟨wfB_iff.mp h.1, ⟨cons_of_check h.1 (by rw [FVM.Concurrency.Check.checkB_eq]; simp [h.2.1.1, h.2.1.2]), initVal_of_initPB h.2.2⟩,
    trivial⟩

/-- **And in order** when it accepts each prefix. -/
theorem cons_of_cgC {c : Cat ByteMode ByteLoc Byte Empty} {race : LlvmRule Empty} {L : BLog Event}
    (h : ((List.range (L.length + 1)).all fun n => cgC c (L.take n)) = true) :
    (llvmBinding ((SplitModel.ofCat .anyValue c trueFin).withInit llvmInit) race
      (fun _ : Event => none)).Cons L := by
  intro n
  by_cases hn : n ≤ L.length
  · exact cg_of_cgC (List.all_eq_true.mp h n (List.mem_range.mpr (by omega)))
  · rw [List.take_of_length_le (by omega)]
    have := cg_of_cgC (race := race)
      (List.all_eq_true.mp h L.length (List.mem_range.mpr (by omega)))
    rwa [List.take_length] at this

/-- **The binding to the cat `c` rejects the whole log** when `c`'s checks fail on its graph. -/
theorem not_cg_of_check {c : Cat ByteMode ByteLoc Byte Empty} {race : LlvmRule Empty}
    {L : BLog Event}
    (h : ¬ c.cons .anyValue (graphL L)) :
    ¬ (llvmBinding ((SplitModel.ofCat .anyValue c trueFin).withInit llvmInit) race
      (fun _ : Event => none)).CG
      (llvmBinding ((SplitModel.ofCat .anyValue c trueFin).withInit llvmInit) race
        (fun _ : Event => none)).model.toModel L := fun hc => by
  rw [Binding.CG, graph_eq'] at hc
  exact h hc.2.1.1

/-- `W0`, `W1`: plain `i8` stores of `1`, `2` to the bytes of `x2`, in groups `0` and `1`. -/
def w0Q : BReq Unit := .write .na 0 { blk := 3, off := 0, size := 1 } [b8 1]
def w1Q : BReq Unit := .write .na 1 { blk := 3, off := 1, size := 1 } [b8 2]

/-- `X`: an `i16` `seq_cst` store of `0x0303` to `x2`, in group `3`. -/
def xsQ : BReq Unit := .write scM 3 x2 [b8 3, b8 3]

/-- `Ra`: an `i16` `seq_cst` load of `x2`, in group `4`. -/
def raQ : BReq (List Byte) := .read scM 4 x2

/-- `U`'s choice: it reads `W0` and `W1` (keys `0`, `1`), and takes key `k`. -/
def cU (k : Nat) : (xQ 2 4).Ch := ([(b8 1, some 0), (b8 2, some 1)], [k])

/-- `Ra`'s choice: it reads `U`'s `0x0404` (key `k`). -/
def cRa (k : Nat) : raQ.Ch := [(b8 4, some k), (b8 4, some k)]

/-- The run, in an order of `po ∪ rf`: `W0`, `W1`, the spawn of `[0]`, `X` (key `5`), `U` (key
`k`), `Ra`. The spawn makes `W0` and `W1` happen before `U`, so neither races with it. -/
def logW3 (k : Nat) : BLog Event :=
  [] ++ tagAccs [] (w0Q.accs [0]) ++ tagAccs [] (w1Q.accs [1]) ++ [([], .spawn [0])] ++
    tagAccs [] (xsQ.accs [5]) ++ tagAccs [0] ((xQ 2 4).accs (cU k)) ++ tagAccs [] (raQ.accs (cRa k))

/-- **The guessing memory reaches it.** -/
theorem logW3_greaches (k : Nat) : bSCJ.GReaches (logW3 k) () :=
  greaches_req (sm := llvmSCModelJ) (race := RaceRule.none) (obs := fun _ : Event => none) [] raQ (cRa k)
    (greaches_req [0] (xQ 2 4) (cU k) (greaches_req [] xsQ [5]
      (.pool [] (.spawn [0]) (greaches_req [] w1Q [1] (greaches_req [] w0Q [0] .nil))
        fun _ h => by cases h)))

/-- **SC rejects it** with `U` after `X`: `U`, one atomic step at each byte, from-reads `X`, which
is coherence-before it. -/
theorem logW3_sc : ¬ bSC.WCons (logW3 6) := fun hc => by
  rw [Binding.WCons, Binding.CG, graph_eq] at hc
  exact not_cons_of_check (c := SC.cat) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) hc.2.1.1

/-- **So does RC11.** -/
theorem logW3_rc11 : ¬ bRC.WCons (logW3 6) :=
  not_cg_of_check (not_cons_of_check (by decide +kernel) (by decide +kernel)
    (by decide +kernel))

/-- **SC with update atomicity among joint sources accepts it in order**: `U` is read in two parts,
its read before `X`, its write after it. -/
theorem logW3_scJ : bSCJ.Cons (logW3 6) := cons_of_cgC (by decide +kernel)

/-- **So does RC11 with update atomicity among joint sources.** -/
theorem logW3_rc11J : bRCJ.Cons (logW3 6) := cons_of_cgC (by decide +kernel)

/-- **With `U` before `X`, `Ra` reads a write coherence-before `X`, which happens before it**: all
four reject it. -/
theorem logW3_early : ¬ bSCJ.WCons (logW3 4) ∧ ¬ bRCJ.WCons (logW3 4) :=
  ⟨not_cg_of_check (not_cons_of_check (by decide +kernel) (by decide +kernel)
      (by decide +kernel)),
    not_cg_of_check (not_cons_of_check (by decide +kernel) (by decide +kernel)
      (by decide +kernel))⟩

end LLVM2Lean.Tests.IR.Concurrency.Bind.Key
