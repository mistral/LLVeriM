import FVM.Tests.Core.Memory.ProgTotal

/-!
# Tests for `FVM.Core.Memory.ProgPartial`

The partial-correctness forms of the local triple on the toy language of
`FVM.Tests.Core.Memory.ProgUnknown` (the toy memory behind the lens `memL`; the store's
specification for `lvcgen`, `store_fr`, from `FVM.Tests.Core.Memory.ProgTotal`), with the programs
of `FVM.Tests.Core.Memory.Prog`:

* **a loop**: the countdown's loop keeps the cell owned (`loop_partial`, `LTriple.iter_partial`);
* **a control-flow graph from its blocks proved apart**: each block of `cfg2` at `BlockTripleP`
  (its postcondition `blockPostP`, which `lvcgen` sees through, `Config.make`), proved by `lvcgen`
  (`cfg2_blockP`); the graph from them (`cfg2_partial_of`, `LTriple.runBM_partial_of`), from its
  entry (`cfg2_partial_entry`, `LTriple.runBM_partial_entry`), and through the `match` form
  (`cfg2_partial`, `LTriple.runBM_partial`);
* **a recursive function with a ghost**: the countdown as a recursive function, its contracts
  indexed by the call and a ghost history that its postcondition gives back
  (`countdownRec_ghost`, `LTriple.rec_partial_ghost`), and without the ghost
  (`countdownRec_partial`, `LTriple.rec_partial`);
* **trace safety through a recursive function**: a recursion that emits `true` and stores, under
  `DivPost.always Gt`, with a safe history in its precondition (`beatRec_safe`,
  `LTriple.rec_ghost` with `always_adm_of_inv`);
* **a program below another**: the program that never ends, `⊥`, meets every partial triple that a
  store meets (`LTriple.of_le_partial`).
-/

open Lean.Order Std.WP

namespace FVM.Tests.Core.Memory.ProgPartial

open FVM FVM.SemM FVM.Memory FVM.Tests.Core.Memory.Toy FVM.Tests.Core.Memory.Bridge
  FVM.Tests.Core.Memory.ProgUnknown FVM.Tests.Core.Memory.Prog MemModel MProp

abbrev QA := SEAssn Nat (Nat × Nat) Nat Nat LErr TS Unit

/-- The cell `l` owned in full, at some value: the tests' invariant. -/
abbrev cellAny {E : Type} (l : Nat × Nat) : SAssn Nat (Nat × Nat) Nat Nat TS E :=
  fun _ _ _ r => ∃ v, cellPt l Perm.full v r

/-! ## A loop -/

/-- **The loop rule at `DivPost.partial`**: the countdown's loop keeps the cell owned. -/
theorem loop_partial (l : Nat × Nat) (k : Nat) (QE : QA) :
    LTriple memL (iter (countdown l) k) (cellAny l) (fun _ => cellAny l) QE DivPost.partial :=
  LTriple.iter_partial (fun _ => cellAny l) (fun _ => cellAny l)
    (fun j => (countdown_ltriple l j QE _).conseq (fun _ _ _ _ h => h)
      (fun r _ _ _ _ h => by cases r <;> exact h) (fun _ _ _ _ h => h)) k

/-! ## A control-flow graph from its blocks -/

/-- **A block of `cfg2` at `BlockTripleP`**, through `lvcgen`: `blockPostP` is unfolded by the
walk. -/
theorem cfg2_blockP (l : Nat × Nat) (QE : QA) (j : Bool × Unit) :
    BlockTripleP memL (cfg2 l) (fun _ => cellAny l) (fun _ => cellAny l) QE DivPost.partial j := by
  obtain ⟨b, ⟨⟩⟩ := j
  cases b <;> lvcgen [cellAny]

/-- **The graph from its blocks** (`LTriple.runBM_partial_of`): no measure. -/
theorem cfg2_partial_of (l : Nat × Nat) (QE : QA) (j : Bool × Unit) :
    LTriple memL (runBM (cfg2 l) j) (cellAny l) (fun _ => cellAny l) QE DivPost.partial :=
  LTriple.runBM_partial_of _ _ (cfg2_blockP l QE) j

/-- **The graph from its entry** (`LTriple.runBM_partial_entry`): the cell holding `0`. -/
theorem cfg2_partial_entry (l : Nat × Nat) (QE : QA) :
    LTriple memL (runBM (cfg2 l) (false, ())) (fun _ _ _ r => cellPt l Perm.full 0 r)
      (fun _ => cellAny l) QE DivPost.partial :=
  LTriple.runBM_partial_entry (fun _ => cellAny l) _ (false, ()) (fun _ _ _ _ h => ⟨0, h⟩)
    (cfg2_blockP l QE)

/-- **The `match` form** (`LTriple.runBM_partial`), from the same blocks. -/
theorem cfg2_partial (l : Nat × Nat) (QE : QA) (j : Bool × Unit) :
    LTriple memL (runBM (cfg2 l) j) (cellAny l) (fun _ => cellAny l) QE DivPost.partial :=
  LTriple.runBM_partial (fun _ => cellAny l) _
    (fun j => (cfg2_blockP l QE j).post fun r _ _ _ _ h => by cases r <;> exact h) j

/-! ## A recursive function with a ghost -/

/-- **A recursive function, its contracts indexed by the call and a ghost history**
(`LTriple.rec_partial_ghost`): from the history `h₀`, the countdown ends with the cell owned and
the history `h₀` (it emits nothing). The logical call `(n, h₀)` runs `countdownRec l n`. -/
theorem countdownRec_ghost (l : Nat × Nat) (QE : QA) :
    ∀ a : Nat × List Unit, LTriple memL (countdownRec l a.1)
      (fun _ _ h r => h = a.2 ∧ ∃ v, cellPt l Perm.full v r)
      (fun _ _ _ h r => h = a.2 ∧ ∃ v, cellPt l Perm.full v r) QE DivPost.partial :=
  LTriple.rec_partial_ghost (countdownRec.fixpoint_induct l) (fun a : Nat × List Unit => a.1)
    _ _
    fun g ih ⟨n, h₀⟩ => by
      try dsimp only
      split
      · exact LTriple.ret fun _ _ _ _ h => h
      · refine LTriple.bind (Q := fun _ _ _ h r => h = h₀ ∧ cellPt l Perm.full n r)
          ((LTriple.exists (P := fun v _ _ h r => h = h₀ ∧ cellPt l Perm.full v r) fun v =>
            LTriple.memOp (L := memL) (ι := LErr.mem) (QE := QE) (D := DivPost.partial)
              (store_localG l v n) (fun _ _ h => h = h₀) (fun _ _ _ h => h = h₀)
              (fun _ _ _ _ => trivial) (fun _ _ _ _ _ h _ => h) (fun _ h => h.elim)).conseq
            (fun _ _ _ _ ⟨hh, v, hc⟩ => ⟨v, hh, hc⟩) (fun _ _ _ _ _ h => h)
            (fun _ _ _ _ h => h)) fun _ => ?_
        exact (ih (n - 1, h₀)).pre fun _ _ _ _ ⟨hh, hc⟩ => ⟨hh, n, hc⟩

/-- **A recursive function at `DivPost.partial`** (`LTriple.rec_partial`), no ghost. -/
theorem countdownRec_partial (l : Nat × Nat) (QE : QA) :
    ∀ n, LTriple memL (countdownRec l n) (cellAny l) (fun _ => cellAny l) QE DivPost.partial :=
  LTriple.rec_partial (countdownRec.fixpoint_induct l) (fun _ => cellAny l)
    (fun _ _ => cellAny l) fun g ih n => by
      try dsimp only
      split
      · exact LTriple.pure (Q := fun _ => cellAny l) _
      · exact LTriple.bind (Q := fun _ => cellAny l)
          ((store_any l n QE _).post fun _ _ _ _ _ h => ⟨n, h⟩) fun _ => ih (n - 1)

/-! ## Trace safety through a recursive function -/

/-- A recursion that emits `true`, stores its counter, and recurs on one less, down to `0`. -/
def beatRec (l : Nat × Nat) (k : Nat) : SemM LErr TS Bool Unit :=
  if k = 0 then pure ()
  else SemM.emit true >>= fun _ => memOp memL LErr.mem (.store l k) >>= fun _ => beatRec l (k - 1)
partial_fixpoint

/-- The cell owned at some value, with a safe history. -/
abbrev safeCell (l : Nat × Nat) : SAssn Nat (Nat × Nat) Nat Nat TS Bool :=
  fun o s h r => SafeHist Gt h ∧ cellAny l o s h r

/-- **Trace safety through a recursive function** (`LTriple.rec_ghost` at `DivPost.always Gt`):
from a safe history, every run keeps the cell and a safe history, and a run that never ends has a
safe trace; the divergence side condition is `always_adm_of_inv`, the safe history being in the
precondition. -/
theorem beatRec_safe (l : Nat × Nat) (QE : SEAssn Nat (Nat × Nat) Nat Nat LErr TS Bool) :
    ∀ k, LTriple memL (beatRec l k) (safeCell l) (fun _ => safeCell l) QE (DivPost.always Gt) :=
  LTriple.rec_ghost (beatRec.fixpoint_induct l) id (fun _ => safeCell l) (fun _ _ => safeCell l)
    (always_adm_of_inv Gt fun _ => cellAny l) fun g ih k => by
      try dsimp only
      split
      · exact LTriple.pure (Q := fun _ => safeCell l) _
      · refine LTriple.bind (Q := fun _ => safeCell l)
          ((LTriple.emit (L := memL) (QE := QE) (D := DivPost.always Gt)
            (Q := fun _ => safeCell l) true).conseq ?_
            (fun _ _ _ _ _ h => h) (fun _ _ _ _ h => h)) fun _ => ?_
        · rintro _ _ h r ⟨hs, hc⟩
          exact ⟨(SafeHist.append_singleton h true).2 ⟨hs, rfl⟩, hc⟩
        refine LTriple.bind (Q := fun _ _ _ h r => SafeHist Gt h ∧ cellPt l Perm.full k r)
          ((LTriple.exists (P := fun v _ _ h r => SafeHist Gt h ∧ cellPt l Perm.full v r)
            fun v => LTriple.memOp (L := memL) (ι := LErr.mem) (QE := QE)
              (D := DivPost.always Gt) (store_localG l v k) (fun _ _ h => SafeHist Gt h)
              (fun _ _ _ h => SafeHist Gt h) (fun _ _ _ _ => trivial)
              (fun _ _ _ _ _ h _ => h) (fun _ h => h.elim)).conseq
            (fun _ _ _ _ ⟨hs, v, hc⟩ => ⟨v, hs, hc⟩) (fun _ _ _ _ _ h => h)
            (fun _ _ _ _ h => h)) fun _ => ?_
        exact (ih (k - 1)).pre fun _ _ _ _ ⟨hs, hc⟩ => ⟨hs, k, hc⟩

/-! ## A program below another -/

/-- **`⊥` meets every partial triple** (`LTriple.of_le_partial` at `bot_le`): here a store's. -/
example (l : Nat × Nat) (w : Nat) (QE : QA) :
    LTriple memL (Lean.Order.bot : SemM LErr TS Unit Unit) (cellAny l)
      (fun _ _ _ _ r => cellPt l Perm.full w r) QE DivPost.partial :=
  LTriple.of_le_partial (Lean.Order.bot_le _) (store_any l w QE _)

end FVM.Tests.Core.Memory.ProgPartial
