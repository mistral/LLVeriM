import FVM.Tests.Core.Memory.VCGen
import FVM.Tests.Core.Memory.ProgTotal
import FVM.Core.Logic.Measure

/-!
# Tests for `FVM.Core.Memory.ProgTotal`: the well-founded total rules of the local triple

The `_wf` rules of `FVM.Core.Memory.ProgTotal` on a loop that needs them, on the toy memory
of `FVM.Tests.Core.Memory.VCGen` (the memory as the whole state, its store and load as
`@[lspec]`s):

* **a two-phase loop whose inner counter is reset to an unbounded value**: on `(x, y)`, while
  `y > 0` the step stores `y` into the cell `l` and goes round at `(x, y - 1)`; at `y = 0` and
  `x > 0` it loads the cell and goes round at `(x - 1, v)`, `v` whatever the cell holds, which
  the invariant leaves arbitrary (`∃ v`). From `(x, 0)` the loop runs at least `v` rounds, so no
  `Nat` measure of the loop state bounds them; the lexicographic order on `(x, y)`
  (`Measure.lexNat`) decreases on every back edge. Proved total (`DivPost.total`):
  * as a loop (`lexLoop_total`, `LTriple.iter_total_wf`), its step walked by `lvcgen`
    (`lexStep_total`);
  * as a control-flow graph, its block proved apart at `BlockTripleWF` and assembled by
    `LTriple.runBM_total_of_wf` (`lexBlock_total`, `lexCfg_total`), and by the rule with a
    `match` postcondition (`lexCfg_total_match`, `LTriple.runBM_total_wf`);
  * as a recursive function, the contract assumed at every call of smaller measure
    (`lexRec_total`, `LTriple.rec_total_wf`);
* **through the walk** (`lvcgen … invariants [step => (I, m, hwf)]`): the loop
  (`lexLoop_total_walk`, `vc_iter_total_wf_fr`), the same with a positional entry
  (`lexLoop_total_walk_pos`) and the graph (`lexCfg_total_walk`, `vc_runBM_total_wf_fr`), each
  proved by `lvcgen` alone, the decreases in `Measure.lexNat` closed as arithmetic
  (`Measure.lexNat_rel_iff`);
* **a measure read from memory** (`memCfg_total`): a one-label graph whose counter lives in a cell
  and whose jump carries nothing, its block proved by `lvcgen` at `BlockTripleG` (the cell's
  content as the ghost index, the new index found from the cell after the store) and assembled by
  `LTriple.runBM_total_of_ghost`;
* **a ghost index in a well-founded order** (`lexLoop_total_ghost`, `LTriple.iter_total_ghost_wf`):
  the same loop, the invariant indexed by the pair;
* **the `Nat` rules are instances** of the `_wf` rules: their proofs go through them
  (`checkRoute`), and their own tests (`FVM.Tests.Core.Memory.ProgTotal`) are unchanged.
-/

open Lean.Order Std.WP

namespace FVM.Tests.Core.Memory.ProgTotalWF

open FVM FVM.SemM FVM.Memory FVM.Tests.Core.Memory.Toy FVM.Tests.Core.Memory.Bridge
  FVM.Tests.Core.Memory.VCGen MemModel MProp

/-- The cell `l` owned in full, at some value: every test's invariant. -/
abbrev cellAny (l : Nat × Nat) : SAssn Nat (Nat × Nat) Nat Nat TM Unit :=
  fun _ _ _ r => ∃ v, cellPt l Perm.full v r

/-! ## A loop -/

/-- One round of the two-phase loop: the inner counter `y` counts down, storing into `l`; when it
is spent, the outer counter `x` drops by one and `y` is reset to the cell's content. -/
def lexStep (l : Nat × Nat) (s : Nat × Nat) : SemM TErr TM Unit ((Nat × Nat) ⊕ Unit) :=
  if s.2 > 0 then op (.store l s.2) >>= fun _ => pure (.inl (s.1, s.2 - 1))
  else if s.1 > 0 then op (.load l) >>= fun v => pure (.inl (s.1 - 1, v))
  else pure (.inr ())

/-- One round: the cell stays owned, and the back edge goes down in `Measure.lexNat`. -/
theorem lexStep_total (l : Nat × Nat) (s : Nat × Nat) (QE : QA) (D : DivPost Unit) :
    LTriple L (lexStep l s) (cellAny l)
      (fun r => match r with
        | .inl s' => fun o st hi r => Measure.lexNat.rel s' s ∧ cellAny l o st hi r
        | .inr _ => cellAny l) QE D := by
  obtain ⟨x, y⟩ := s
  unfold lexStep
  lvcgen [cellAny]
  all_goals first
    | exact Measure.lexNat_right (by omega)
    | exact Measure.lexNat_left (by omega)

/-- **The two-phase loop, total** (`LTriple.iter_total_wf` at `Measure.lexNat`, the measure the
loop state itself). -/
theorem lexLoop_total (l : Nat × Nat) (s : Nat × Nat) (QE : QA) :
    LTriple L (iter (lexStep l) s) (cellAny l) (fun _ => cellAny l) QE DivPost.total :=
  LTriple.iter_total_wf Measure.lexNat_wf (fun _ => cellAny l) (fun s => s) (fun _ => cellAny l)
    (fun s => (lexStep_total l s QE _).post fun r _ _ _ _ h => by cases r <;> exact h) s

/-- **The same loop with a ghost index** (`LTriple.iter_total_ghost_wf`): the invariant indexed by a
pair, equal to the loop state. -/
theorem lexLoop_total_ghost (l : Nat × Nat) (s : Nat × Nat) (QE : QA) :
    LTriple L (iter (lexStep l) s) (fun o st hi r => s = s ∧ cellAny l o st hi r)
      (fun _ => cellAny l) QE DivPost.total :=
  LTriple.iter_total_ghost_wf Measure.lexNat_wf
    (fun s n o st hi r => s = n ∧ cellAny l o st hi r) (fun _ => cellAny l)
    (fun s n => LTriple.pure_pre fun hn => ((lexStep_total l s QE _).pre
      fun _ _ _ _ h => h).post fun r _ _ _ _ h => by
        cases r with
        | inl s' => exact ⟨s', hn ▸ h.1, rfl, h.2⟩
        | inr _ => exact h) s s
    |>.pre fun _ _ _ _ h => h

/-! ## A control-flow graph -/

/-- The loop as a one-label graph: the block jumps to itself with the new pair, or returns. -/
def lexBlock (l : Nat × Nat) (j : Unit × (Nat × Nat)) :
    BM Unit (Nat × Nat) (SemM TErr TM Unit) Unit :=
  ExceptT.mk (
    if j.2.2 > 0 then op (.store l j.2.2) >>= fun _ => Pure.pure (.error ((), (j.2.1, j.2.2 - 1)))
    else if j.2.1 > 0 then op (.load l) >>= fun v => Pure.pure (.error ((), (j.2.1 - 1, v)))
    else Pure.pure (.ok ()))

/-- The graph's block contract, named once (`BlockTripleWF`): the measure on jumps is the pair of
arguments, in `Measure.lexNat`. -/
abbrev BT (l : Nat × Nat) (QE : QA) (D : DivPost Unit) (j : Unit × (Nat × Nat)) : Prop :=
  BlockTripleWF L (lexBlock l) (fun _ => cellAny l) Measure.lexNat.rel (fun j => j.2)
    (fun _ => cellAny l) QE D j

/-- **The block, proved apart** at `BlockTripleWF`, its postcondition `blockPostWF` seen through by
`lvcgen`. -/
theorem lexBlock_total (l : Nat × Nat) (QE : QA) (D : DivPost Unit) (j : Unit × (Nat × Nat)) :
    BT l QE D j := by
  obtain ⟨⟨⟩, x, y⟩ := j
  unfold BT BlockTripleWF lexBlock
  lvcgen [cellAny]
  all_goals first
    | exact Measure.lexNat_right (by omega)
    | exact Measure.lexNat_left (by omega)

/-- **The graph, total, from its block** (`LTriple.runBM_total_of_wf`). -/
theorem lexCfg_total (l : Nat × Nat) (QE : QA) (j : Unit × (Nat × Nat)) :
    LTriple L (runBM (lexBlock l) j) (cellAny l) (fun _ => cellAny l) QE DivPost.total :=
  LTriple.runBM_total_of_wf Measure.lexNat_wf _ _ _ (lexBlock_total l QE _) j

/-- **The graph, total, by the rule with its `match` postcondition**
(`LTriple.runBM_total_wf`), the block's triple converted from `blockPostWF`. -/
theorem lexCfg_total_match (l : Nat × Nat) (QE : QA) (j : Unit × (Nat × Nat)) :
    LTriple L (runBM (lexBlock l) j) (cellAny l) (fun _ => cellAny l) QE DivPost.total :=
  LTriple.runBM_total_wf Measure.lexNat_wf (fun _ => cellAny l) (fun j => j.2)
    (fun _ => cellAny l)
    (fun j => (lexBlock_total l QE _ j).post fun r _ _ _ _ h => by cases r <;> exact h) j

/-! ## Through the walk: `invariants [step => (I, m, hwf)]` -/

/-- **The loop, total, by `lvcgen` alone** (`vc_iter_total_wf_fr`): the loop's entry gives the
invariant, the measure into pairs and the proof that `Measure.lexNat` is well founded; the walk
takes the loop, walks its step and proves each decrease as arithmetic. -/
theorem lexLoop_total_walk (l : Nat × Nat) (s : Nat × Nat) (QE : QA) :
    LTriple L (iter (lexStep l) s) (cellAny l) (fun _ => cellAny l) QE DivPost.total := by
  lvcgen [cellAny, Measure.lexNat_rel_iff]
    invariants [lexStep l => (fun _ => cellAny l, fun s => (s.1, s.2), Measure.lexNat_wf)]

/-- The same, the entry positional (`invariants [(I, m, hwf)]`). -/
theorem lexLoop_total_walk_pos (l : Nat × Nat) (s : Nat × Nat) (QE : QA) :
    LTriple L (iter (lexStep l) s) (cellAny l) (fun _ => cellAny l) QE DivPost.total := by
  lvcgen [cellAny, Measure.lexNat_rel_iff]
    invariants [(fun _ => cellAny l, fun s => (s.1, s.2), Measure.lexNat_wf)]

/-- **The graph, total, by `lvcgen` alone** (`vc_runBM_total_wf_fr`): the cut map, the measure on
jumps (the pair of arguments) and its order's proof, keyed by the graph's body. -/
theorem lexCfg_total_walk (l : Nat × Nat) (QE : QA) (j : Unit × (Nat × Nat)) :
    LTriple L (runBM (lexBlock l) j) (cellAny l) (fun _ => cellAny l) QE DivPost.total := by
  lvcgen [cellAny, lexBlock, Measure.lexNat_rel_iff]
    invariants [lexBlock l => (fun _ => cellAny l, fun j => (j.2.1, j.2.2), Measure.lexNat_wf)]

/-- Without the proof, the measure into pairs is not a `Nat` measure: the walk stops at the loop. -/
example (l : Nat × Nat) (s : Nat × Nat) (QE : QA) :
    LTriple L (iter (lexStep l) s) (cellAny l) (fun _ => cellAny l) QE DivPost.total := by
  fail_if_success
    lvcgen [cellAny, Measure.lexNat_rel_iff]
      invariants [lexStep l => (fun _ => cellAny l, fun s => (s.1, s.2))]
  exact lexLoop_total_walk l s QE

/-! ## A measure read from memory: a ghost block contract -/

/-- A graph whose counter lives in the cell `l`: the block loads it and, while it is positive,
stores it decremented and jumps back. The jump carries nothing, so no measure on jumps bounds the
rounds; the cell's content does, as the cut map's ghost index. -/
def memBlock (l : Nat × Nat) (_ : Unit × Unit) : BM Unit Unit (SemM TErr TM Unit) Unit :=
  ExceptT.mk (op (.load l) >>= fun v =>
    if v > 0 then op (.store l (v - 1)) >>= fun _ => Pure.pure (.error ((), ()))
    else Pure.pure (.ok ()))

/-- The cut map at the index `n`: the cell holds `n`. -/
abbrev memCut (l : Nat × Nat) (_ : Unit × Unit) (n : Nat) : SAssn Nat (Nat × Nat) Nat Nat TM Unit :=
  fun _ _ _ r => cellPt l Perm.full n r

/-- **The block at the ghost index `n`** (`BlockTripleG`, its postcondition `blockPostG` seen
through by `lvcgen`): the new index is the cell's content after the store, below `n`. -/
theorem memBlock_total (l : Nat × Nat) (QE : QA) (D : DivPost Unit) (j : Unit × Unit) (n : Nat) :
    BlockTripleG L (memBlock l) (memCut l) (· < ·) (fun _ => cellAny l) QE D j n := by
  unfold BlockTripleG memBlock
  lvcgen [memCut, cellAny]

/-- **The graph, total, its measure read from memory** (`LTriple.runBM_total_of_ghost`). -/
theorem memCfg_total (l : Nat × Nat) (QE : QA) (j : Unit × Unit) (n : Nat) :
    LTriple L (runBM (memBlock l) j) (memCut l j n) (fun _ => cellAny l) QE DivPost.total :=
  LTriple.runBM_total_of_ghost (memCut l) _ (memBlock_total l QE _) j n

/-! ## A recursive function -/

/-- The loop as a recursive function. -/
def lexRec (l : Nat × Nat) (p : Nat × Nat) : SemM TErr TM Unit Unit :=
  if p.2 > 0 then op (.store l p.2) >>= fun _ => lexRec l (p.1, p.2 - 1)
  else if p.1 > 0 then op (.load l) >>= fun v => lexRec l (p.1 - 1, v)
  else pure ()
partial_fixpoint

/-- **The recursive function, total** (`LTriple.rec_total_wf` at `Measure.lexNat`): the contract
assumed at every call whose pair is below in the lexicographic order. -/
theorem lexRec_total (l : Nat × Nat) (QE : QA) :
    ∀ p, LTriple L (lexRec l p) (cellAny l) (fun _ => cellAny l) QE DivPost.total :=
  LTriple.rec_total_wf Measure.lexNat_wf (F := fun g p =>
      if p.2 > 0 then op (.store l p.2) >>= fun _ => g (p.1, p.2 - 1)
      else if p.1 > 0 then op (.load l) >>= fun v => g (p.1 - 1, v)
      else pure ())
    (fun p => lexRec.eq_1 l p) (fun _ _ _ _ r => ∃ v, cellPt l Perm.full v r)
    (fun _ _ _ _ _ r => ∃ v, cellPt l Perm.full v r) (fun p => p)
    fun ⟨x, y⟩ ih => by
      lvcgen [cellAny, Measure.lexNat_rel_iff] specs [ih]

/-! ## The `Nat` rules are instances -/

open FVM.Tests.Core.Memory.ProgTotal (checkRoute)

#eval checkRoute ``LTriple.iter_total [``LTriple.iter_total_wf] []
#eval checkRoute ``LTriple.iter_total_ghost [``LTriple.iter_total_ghost_wf] []
#eval checkRoute ``LTriple.runBM_total [``LTriple.runBM_total_wf] []
#eval checkRoute ``LTriple.runBM_total_ghost [``LTriple.runBM_total_ghost_wf] []
#eval checkRoute ``LTriple.runBM_total_of [``LTriple.runBM_total_of_wf] []
#eval checkRoute ``LTriple.rec_total [``LTriple.rec_total_wf] []
#eval checkRoute ``LTriple.rec_total_ghostMeasure [``LTriple.rec_total_ghostMeasure_wf] []

end FVM.Tests.Core.Memory.ProgTotalWF
