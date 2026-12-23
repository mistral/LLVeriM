import FVM.Tests.Core.Memory.Bridge
import FVM.Tests.Core.Memory.ProgUnknown
import FVM.Core.Memory.Prog

/-!
# Tests for `FVM.Core.Memory.Prog`

The local triple `LTriple` and its rules on the toy memory of `FVM.Tests.Core.Memory.Toy`, with the
requests' `LocalG`s of `FVM.Tests.Core.Memory.Bridge` and the language state `TS`, the lens `memL`
and the programs of `FVM.Tests.Core.Memory.ProgUnknown`:

1. **A trap keeps the assertion beside the triple**: a store, then a checked load past the end of
   a block (`loadChecked_oob_localG`). The error assertion owns the stored cell with its new value
   and the block's record (`store_then_trap`), for any lens and error injection; at the identity
   lens it is the bare program `memOpBare _ >>= memOpBare _` (`store_then_trap_bare`), and read as
   an `LTripleBare` (`LTriple.toLTripleBare`). An error handler that catches the trap recovers with
   what the program stored still owned (`store_then_trap_caught`, `LTriple.tryCatch`). A language
   error raised after a store keeps the stored cell as well (`store_then_exit`, `LTriple.throw`).
2. **Oracle reads, events and loops**: an environment answer, read at the counter and stored
   (`read_then_store`, `LTriple.decode` and `memOpF` with the counter fact as a fact on the other
   fields); an event then a store, the history fact passing the store (`emit_then_store`); a loop
   that stores into a cell until a counter reaches `0` (`loop_ltriple`, the loop rule). A plain
   triple's facts joined to a local triple: the loop's owned cell with the capacity the loop keeps
   as unknown code (`loop_cell_cap`, `LTriple.andTripleWf`), an event's local triple with the
   state it keeps (`LTriple.andTriple`); a check that cannot fail where its condition holds drops
   its error assertion (`checkExit`, `LTriple.noErr`); an event under a plain triple passes the
   owned cell (`LTriple.ofPres`).
3. **Trace safety through a loop**: a loop that emits `true` and stores, under
   `DivPost.always Gt` (only `true` events), by the loop rule `LTriple.iter_inv` with a safe history
   in the invariant (`beat_loop_safe`).
4. **A global value named in an owned assertion**: after an allocation whose result is dropped,
   the new block is the one before `next` in `glob`, `∃ b, next = b + 1 ∧ blockPt b n`
   (`alloc_named`, by `LTriple.memOpK` with the injection keeping kinds, `LErr.kind_mem`); a
   second allocation consumes that existential through `LTriple.exists` and returns the next
   block number, `b + 1` (`alloc_alloc`). An error that ends the allocation is not `ub` (`no_ub`,
   `no_ub_mem`).
5. **A load whose `ub` the precondition excludes**: owning the cell, a load under `kindQE`
   (`load_kindQE`) ends in no error of kind `ub` (`no_ub`).
6. **A recursive function and a control-flow graph**: the countdown written as a recursive
   function keeps the cell owned (`countdownRec_ltriple`, `LTriple.rec` from its fixpoint
   induction principle); a two-block graph whose first block stores and jumps to the second,
   which returns, leaves the stored value (`cfg2_ltriple`, `LTriple.runBM`).
7. **A specification that reads the state**: a load whose pre- and postcondition also name the
   environment counter, a fact on the state outside the memory, through `LTriple.ofSpec`
   (`load_ofSpec`).
-/

open Lean.Order Std.WP

namespace FVM.Tests.Core.Memory.Prog

open FVM FVM.SemM FVM.Memory FVM.Tests.Core.Memory.Toy FVM.Tests.Core.Memory.Bridge
  FVM.Tests.Core.Memory.ProgUnknown MemModel MProp

/-! ## A trap keeps the assertion beside the triple -/

/-- **A checked load past the end** of a block whose record is owned (at any permission): it
traps, the only failure it admits, and changes nothing. -/
theorem loadChecked_oob_localG (b o n : Nat) (p : Perm) (h : n ≤ o) :
    LocalG TM (.loadChecked (b, o)) (fun _ => True) (recPt b p n) (fun _ _ => False)
      (fun _ _ _ => True) (· = TErr.trap) := by
  apply LocalG.of_spec
  rintro m r c - - hj ⟨hb, -, -⟩
  have hlen : m.len b = some n := Res.info_of_join hj hb
  refine ⟨⟨fun k ⟨_, n', hn', hlt⟩ => ?_, fun _ h => h.elim, fun k hk => ?_,
    fun _ h => h.elim⟩, ?_⟩
  · exfalso
    have hn'' : m.len b = some n' := hn'
    rw [hlen] at hn''; cases hn''; exact absurd hlt (by omega)
  · have : k = b := hk
    subst this; rw [hb]; rfl
  · have hno : ¬ o < n := by omega
    have hrun : MemModel.run (μ := TM) (TOp.loadChecked (b, o)) m = .error .trap := by
      show TOp.run _ _ = _; simp [TOp.run, hlen, hno]
    rw [hrun]

/-- **A store, then a trap; the error assertion owns what the program stored**: the stored cell
with its new value `5`, and the record of the block. For any lens `L` onto the toy memory and any
error injection `ι`. -/
theorem store_then_trap {σ ε : Type} (L : Lens σ TM) (ι : TErr → ε) (l : Nat × Nat)
    (x b o n : Nat) (p : Perm) (h : n ≤ o) (D : DivPost Unit) :
    LTriple L (memOp L ι (.store l 5) >>= fun _ => memOp L ι (.loadChecked (b, o)) :
        SemM ε σ Unit Nat)
      (fun _ _ _ => cellPt l Perm.full x ∗ recPt b p n) (fun _ _ _ _ _ => False)
      (fun e _ _ r => e = ι .trap ∧ (cellPt l Perm.full 5 ∗ recPt b p n) r) D := by
  have hS := (LTriple.memOp (L := L) (ι := ι) (E := Unit) (D := D)
    (QE := fun _ _ _ _ => False) (store_localG l x 5) (fun _ _ _ => True) (fun _ _ _ _ => True)
    (fun _ _ _ _ => trivial) (fun _ _ _ _ _ _ _ => trivial) (fun _ h => h.elim)).frame
    (recPt b p n)
  have hL := (LTriple.memOp (L := L) (ι := ι) (E := Unit) (D := D)
    (QE := fun e _ _ r => e = ι .trap ∧ recPt b p n r) (loadChecked_oob_localG b o n p h)
    (fun _ _ _ => True) (fun _ _ _ _ => True) (fun _ _ _ _ => trivial)
    (fun _ _ _ _ _ _ _ => trivial) (fun e he _ _ _ _ _ hp => ⟨congrArg ι he, hp⟩)).frame
    (cellPt l Perm.full 5)
  refine LTriple.bind (Q := fun _ _ _ _ => cellPt l Perm.full 5 ∗ recPt b p n)
    (hS.conseq ?_ ?_ ?_) fun _ => hL.conseq ?_ ?_ ?_
  · intro _ _ _ r h
    rw [sep_comm] at h
    exact sep_mono (fun _ hc => ⟨trivial, hc⟩) r h
  · intro _ _ _ _ r h
    have := sep_mono (fun _ (hc : True ∧ _) => hc.2) r h
    rwa [sep_comm] at this
  · rintro _ _ _ _ ⟨_, _, _, _, ⟨⟩⟩
  · intro _ _ _ r h
    exact sep_mono (fun _ hc => ⟨trivial, hc⟩) r h
  · rintro _ _ _ _ _ ⟨_, _, _, _, ⟨_, ⟨⟩⟩⟩
  · rintro e _ _ r ⟨r₁, r₂, hr, hc, he, hp⟩
    exact ⟨he, r₁, r₂, hr, hc, hp⟩

/-- At the identity lens: the bare program, whose error assertion owns the stored cell and the
record. -/
theorem store_then_trap_bare (l : Nat × Nat) (x b o n : Nat) (p : Perm) (h : n ≤ o)
    (D : DivPost Unit) :
    LTriple (Lens.self TM) (memOpBare (.store l 5) >>= fun _ => memOpBare (.loadChecked (b, o)) :
        SemM TErr TM Unit Nat)
      (fun _ _ _ => cellPt l Perm.full x ∗ recPt b p n) (fun _ _ _ _ _ => False)
      (fun e _ _ r => e = .trap ∧ (cellPt l Perm.full 5 ∗ recPt b p n) r) D :=
  store_then_trap (Lens.self TM) id l x b o n p h D

/-- **At the identity lens, a bare triple** (`LTriple.toLTripleBare`): the store-then-trap program
read as an `LTripleBare`, whose outcome postcondition keeps only that the error is the trap. -/
example (l : Nat × Nat) (x b o n : Nat) (p : Perm) (h : n ≤ o) (D : DivPost Unit) :
    LTripleBare
      (memOpBare (.store l 5) >>= fun _ => memOpBare (.loadChecked (b, o)) : SemM TErr TM Unit Nat)
      (fun _ => True) (cellPt l Perm.full x ∗ recPt b p n) (fun _ _ => True) (fun _ _ => False)
      (fun e _ _ => e = .trap, D) :=
  LTriple.toLTripleBare ((store_then_trap_bare l x b o n p h D).conseq (fun _ _ _ _ h => h.2)
    (fun _ _ _ _ _ h => h.elim) (fun _ _ _ _ h => h)) fun _ _ _ _ h => h.1

/-- **An error handler recovers from the trap** (`LTriple.tryCatch`): the store-then-trap
program, caught by an error handler that returns `0`, returns `0` and still owns the stored cell
and the record; the guarded program's error assertion is the error handler's precondition. -/
theorem store_then_trap_caught {σ ε : Type} (L : Lens σ TM) (ι : TErr → ε) (l : Nat × Nat)
    (x b o n : Nat) (p : Perm) (h : n ≤ o) (D : DivPost Unit) :
    LTriple L (tryCatch (memOp L ι (.store l 5) >>= fun _ => memOp L ι (.loadChecked (b, o)))
        (fun _ => pure 0) : SemM ε σ Unit Nat)
      (fun _ _ _ => cellPt l Perm.full x ∗ recPt b p n)
      (fun v _ _ _ r => v = 0 ∧ (cellPt l Perm.full 5 ∗ recPt b p n) r)
      (fun _ _ _ _ => False) D :=
  LTriple.tryCatch
    ((store_then_trap L ι l x b o n p h D).conseq (fun _ _ _ _ h => h)
      (fun _ _ _ _ _ h => h.elim) (fun _ _ _ _ h => h))
    fun _ => (LTriple.pure
      (Q := fun v _ _ _ r => v = 0 ∧ (cellPt l Perm.full 5 ∗ recPt b p n) r) 0).conseq
      (fun _ _ _ _ ⟨_, hr⟩ => ⟨rfl, hr⟩) (fun _ _ _ _ _ h => h) (fun _ _ _ _ h => h)

/-- **A language error keeps what was stored too** (`LTriple.throw`): a store, then an exit; the
error assertion owns the stored cell with its new value. -/
theorem store_then_exit (l : Nat × Nat) (x : Nat) (D : DivPost Unit) :
    LTriple memL (memOp memL LErr.mem (.store l 5) >>= fun _ =>
        (throw (LErr.exit 3) : SemM LErr TS Unit Unit))
      (fun _ _ _ => cellPt l Perm.full x) (fun _ _ _ _ _ => False)
      (fun e _ _ r => e = .exit 3 ∧ cellPt l Perm.full 5 r) D :=
  LTriple.bind (Q := fun _ _ _ _ => cellPt l Perm.full 5)
    ((LTriple.memOp (L := memL) (ι := LErr.mem) (D := D)
      (QE := fun e _ _ r => e = .exit 3 ∧ cellPt l Perm.full 5 r) (store_localG l x 5)
      (fun _ _ _ => True) (fun _ _ _ _ => True) (fun _ _ _ _ => trivial)
      (fun _ _ _ _ _ _ _ => trivial) (fun _ h => h.elim)).conseq
      (fun _ _ _ _ h => ⟨trivial, h⟩) (fun _ _ _ _ _ h => h.2) (fun _ _ _ _ h => h))
    fun _ => LTriple.throw (LErr.exit 3) fun _ _ _ _ h => ⟨rfl, h⟩

/-! ## Oracle reads and loops -/

/-- **An environment answer, read and stored.** From counter `n`, the answer at index `n` of
the environment oracle is stored into `l`, and the counter moves to `n + 1`; the counter fact
passes the store through `memIndep_ticks`. -/
theorem read_then_store (l : Nat × Nat) (x n : Nat)
    (QE : SEAssn Nat (Nat × Nat) Nat Nat LErr TS Unit) (D : DivPost Unit) :
    LTriple memL (decode .env id >>= fun v => memOp memL LErr.mem (.store l v) :
        SemM LErr TS Unit Unit)
      (fun _ s _ r => s.ticks.env = n ∧ cellPt l Perm.full x r)
      (fun _ o s _ r => s.ticks.env = n + 1 ∧ cellPt l Perm.full (o.env n) r) QE D := by
  have hR := LTriple.decode (L := memL) (ε := LErr) (E := Unit) (QE := QE) (D := D)
    (Q := fun v o s _ r => ((fun _ => True) (glob s.mem) ∧ (s.ticks.env = n + 1 ∧ v = o.env n)) ∧
      cellPt l Perm.full x r) memL_setTicks .env id
  refine LTriple.bind (hR.conseq ?_ (fun _ _ _ _ _ h => h) (fun _ _ _ _ h => h)) fun v => ?_
  · rintro o s _ r ⟨hn, hc⟩
    refine ⟨⟨trivial, ?_, ?_⟩, hc⟩
    · show s.ticks.env + 1 = n + 1; rw [hn]
    · show o.env s.ticks.env = o.env n; rw [hn]
  · refine (LTriple.memOpF (L := memL) (ι := LErr.mem) (QE := QE) (D := D) (store_localG l x v)
      (φ := fun _ => True) (ψ := fun _ _ => True)
      (memIndep_ticks fun o t _ => t.env = n + 1 ∧ v = o.env n) (fun _ _ => trivial)
      (fun _ _ _ _ _ => trivial) (fun _ h => h.elim)).conseq (fun _ _ _ _ h => h) ?_
      (fun _ _ _ _ h => h)
    rintro _ o s _ r ⟨⟨-, hn, hv⟩, hc⟩
    exact ⟨hn, hv ▸ hc⟩

/-- **An event, then a store**: the history grows by the event; the history fact passes the
request (`MemIndep` holds trivially: the history is not part of the state). -/
theorem emit_then_store (l : Nat × Nat) (x : Nat) (h₀ : List Unit)
    (QE : SEAssn Nat (Nat × Nat) Nat Nat LErr TS Unit) (D : DivPost Unit) :
    LTriple memL (emit () >>= fun _ => memOp memL LErr.mem (.store l 1) :
        SemM LErr TS Unit Unit)
      (fun _ _ h r => h = h₀ ∧ cellPt l Perm.full x r)
      (fun _ _ _ h r => h = h₀ ++ [()] ∧ cellPt l Perm.full 1 r) QE D := by
  have hS := LTriple.memOpF (L := memL) (ι := LErr.mem) (QE := QE) (D := D)
    (store_localG l x 1) (φ := fun _ => True) (ψ := fun _ _ => True)
    (F := fun _ _ h => h = h₀ ++ [()]) (fun _ _ _ _ h => h) (fun _ _ => trivial)
    (fun _ _ _ _ _ => trivial) (fun _ h => h.elim)
  refine LTriple.bind ((LTriple.emit (L := memL) (QE := QE) (D := D) ()).conseq ?_
    (fun _ _ _ _ _ h => h) (fun _ _ _ _ h => h)) fun _ => hS.conseq (fun _ _ _ _ h => h) ?_
    (fun _ _ _ _ h => h)
  · rintro _ _ h r ⟨rfl, hc⟩
    exact ⟨⟨trivial, rfl⟩, hc⟩
  · rintro _ _ _ _ _ ⟨⟨-, hh⟩, hc⟩
    exact ⟨hh, hc⟩

/-- One round keeps the cell `l` owned, at some value. -/
theorem countdown_ltriple (l : Nat × Nat) (j : Nat)
    (QE : SEAssn Nat (Nat × Nat) Nat Nat LErr TS Unit) (D : DivPost Unit) :
    LTriple memL (countdown l j) (fun _ _ _ r => ∃ v, cellPt l Perm.full v r)
      (fun _ _ _ _ r => ∃ v, cellPt l Perm.full v r) QE D := by
  unfold countdown
  split
  · exact LTriple.pure (Q := fun _ _ _ _ r => ∃ v, cellPt l Perm.full v r) _
  · refine LTriple.bind (Q := fun _ _ _ _ r => cellPt l Perm.full j r)
      (LTriple.exists fun v => ?_) fun _ => ?_
    · exact (LTriple.memOp (L := memL) (ι := LErr.mem) (QE := QE) (D := D)
        (store_localG l v j) (fun _ _ _ => True) (fun _ _ _ _ => True) (fun _ _ _ _ => trivial)
        (fun _ _ _ _ _ _ _ => trivial) (fun _ h => h.elim)).conseq
        (fun _ _ _ _ h => ⟨trivial, h⟩) (fun _ _ _ _ _ h => h.2) (fun _ _ _ _ h => h)
    · exact (LTriple.pure (Q := fun _ _ _ _ r => ∃ v, cellPt l Perm.full v r) _).conseq
        (fun _ _ _ _ h => ⟨j, h⟩) (fun _ _ _ _ _ h => h) (fun _ _ _ _ h => h)

/-- **The loop rule on the toy**: the cell `l` stays owned (some value) round after round
(partial correctness). -/
theorem loop_ltriple (l : Nat × Nat) (k : Nat)
    (QE : SEAssn Nat (Nat × Nat) Nat Nat LErr TS Unit) :
    LTriple memL (iter (countdown l) k) (fun _ _ _ r => ∃ v, cellPt l Perm.full v r)
      (fun _ _ _ _ r => ∃ v, cellPt l Perm.full v r) QE DivPost.partial :=
  LTriple.iter (fun _ _ _ _ r => ∃ v, cellPt l Perm.full v r)
    (fun _ _ _ _ r => ∃ v, cellPt l Perm.full v r) (fun _ => admissible_const_true)
    (fun j => (countdown_ltriple l j QE _).conseq (fun _ _ _ _ h => h)
      (fun r _ _ _ _ h => by cases r <;> exact h) (fun _ _ _ _ h => h)) k

/-- **A plain triple's fact joins a local triple** (`LTriple.andTripleWf`). The loop's local
triple owns the cell `l` but says nothing of the global part; the loop, as unknown code, keeps the
capacity `c` (`loop_keeps_cap`, a plain triple that needs the invariant `Wf`). Together: the cell
and the capacity, beside any assertion. -/
theorem loop_cell_cap (l : Nat × Nat) (k c : Nat)
    (QE : SEAssn Nat (Nat × Nat) Nat Nat LErr TS Unit) :
    LTriple memL (iter (countdown l) k)
      (fun _ s _ r => (∃ v, cellPt l Perm.full v r) ∧ (glob s.mem).2 = c)
      (fun _ _ s _ r => (∃ v, cellPt l Perm.full v r) ∧ (glob s.mem).2 = c) QE DivPost.partial :=
  (loop_ltriple l k QE).andTripleWf (Φ := fun _ s _ => (glob s.mem).2 = c)
    (Ψ := fun _ _ s _ => (glob s.mem).2 = c) (D' := DivPost.partial)
    ⟨fun o s hi hp => wp_mono (fun _ _ _ _ h => h.2) (fun _ _ _ _ => trivial)
      ((loop_keeps_cap l k c).le_wp o s hi hp)⟩

/-- **`LTriple.andTriple`**, with a plain triple that needs no invariant: an event leaves the
whole state as it was (`emit_spec`). -/
example (s₀ : TS) (Q : Unit → SAssn Nat (Nat × Nat) Nat Nat TS Unit)
    (QE : SEAssn Nat (Nat × Nat) Nat Nat LErr TS Unit) (D : DivPost Unit) :
    LTriple memL (emit () : SemM LErr TS Unit Unit)
      (fun o s hi r => Q () o s (hi ++ [()]) r ∧ s = s₀) (fun v o s hi r => Q v o s hi r ∧ s = s₀)
      QE D :=
  (LTriple.emit ()).andTriple (D' := DivPost.partial) (emit_spec () (fun _ _ s _ => s = s₀) _)

/-- A check that exits unless `b`. -/
def checkExit (b : Bool) : SemM LErr TS Unit Unit := if b then pure () else throw (.exit 1)

/-- The check's local triple, read rule by rule: the exit keeps the owned memory `A`. -/
theorem checkExit_ltriple (b : Bool) (A : MProp Nat (Nat × Nat) Nat Nat) (D : DivPost Unit) :
    LTriple memL (checkExit b) (fun _ _ _ => A) (fun _ _ _ _ => A)
      (fun e _ _ r => e = .exit 1 ∧ A r) D := by
  unfold checkExit
  split
  · exact LTriple.pure (Q := fun _ _ _ _ => A) ()
  · exact LTriple.throw _ fun _ _ _ _ h => ⟨rfl, h⟩

/-- **`LTriple.noErr`**: where `b` holds, the check cannot exit (a plain triple whose error
assertion is `False`), so its local triple takes the error assertion `False`. -/
example (b : Bool) (A : MProp Nat (Nat × Nat) Nat Nat) (D : DivPost Unit) :
    LTriple memL (checkExit b) (fun _ _ _ r => A r ∧ b = true) (fun _ _ _ _ => A)
      (fun _ _ _ _ => False) D := by
  refine (checkExit_ltriple b A D).noErr (Φ := fun _ _ _ => b = true)
    (Ψ := fun _ _ _ _ => True) (D' := DivPost.partial) ?_
  cases b
  · exact ⟨fun _ _ _ h => nomatch h⟩
  · exact Triple.pure () fun _ _ _ _ => trivial

/-- **A step that leaves the memory alone passes the owned memory** (`LTriple.ofPres`): an
event, under the plain triple `emit_spec` (the history grows by the event), keeps the owned
cell. -/
example (l : Nat × Nat) (x : Nat) (h₀ : List Unit) (D : DivPost Unit) :
    LTriple memL (emit () : SemM LErr TS Unit Unit)
      (fun _ _ h r => h = h₀ ∧ cellPt l Perm.full x r)
      (fun _ _ _ h r => h = h₀ ++ [()] ∧ cellPt l Perm.full x r) (fun _ _ _ _ => False) D := by
  refine (LTriple.ofPres (L := memL) (memPres_emit ())
    (emit_spec () (fun _ _ _ h => h = h₀ ++ [()]) (fun _ _ _ => False, D))
    (cellPt l Perm.full x)).conseq ?_ (fun _ _ _ _ _ h => h) (fun _ _ _ _ h => h.1)
  rintro _ _ h _ ⟨rfl, hc⟩
  exact ⟨rfl, hc⟩

/-! ## Trace safety through a loop -/

/-- One round keeps a safe history and the cell `l`. -/
theorem beat_ltriple (l : Nat × Nat) (j : Nat)
    (QE : SEAssn Nat (Nat × Nat) Nat Nat LErr TS Bool) (D : DivPost Bool) :
    LTriple memL (beat l j) (fun _ _ h r => SafeHist Gt h ∧ ∃ v, cellPt l Perm.full v r)
      (fun _ _ _ h r => SafeHist Gt h ∧ ∃ v, cellPt l Perm.full v r) QE D := by
  unfold beat
  split
  · exact LTriple.pure (Q := fun _ _ _ h r => SafeHist Gt h ∧ ∃ v, cellPt l Perm.full v r) _
  · refine LTriple.bind (Q := fun _ _ _ h r => SafeHist Gt h ∧ ∃ v, cellPt l Perm.full v r)
      ((LTriple.emit (L := memL) (QE := QE) (D := D)
        (Q := fun _ _ _ h r => SafeHist Gt h ∧ ∃ v, cellPt l Perm.full v r) true).conseq ?_
        (fun _ _ _ _ _ h => h) (fun _ _ _ _ h => h)) fun _ => ?_
    · rintro _ _ h r ⟨hs, hc⟩
      exact ⟨(SafeHist.append_singleton h true).2 ⟨hs, rfl⟩, hc⟩
    refine LTriple.bind (Q := fun _ _ _ h r => SafeHist Gt h ∧ cellPt l Perm.full j r)
      ((LTriple.exists (P := fun v _ _ h r => SafeHist Gt h ∧ cellPt l Perm.full v r)
        fun v => LTriple.memOp (L := memL) (ι := LErr.mem) (QE := QE) (D := D)
          (store_localG l v j) (fun _ _ h => SafeHist Gt h) (fun _ _ _ h => SafeHist Gt h)
          (fun _ _ _ _ => trivial) (fun _ _ _ _ _ h _ => h) (fun _ h => h.elim)).conseq
        (fun _ _ _ _ ⟨hs, v, hc⟩ => ⟨v, hs, hc⟩) (fun _ _ _ _ _ h => h) (fun _ _ _ _ h => h))
      fun _ => ?_
    exact (LTriple.pure (Q := fun _ _ _ h r => SafeHist Gt h ∧ ∃ v, cellPt l Perm.full v r)
      _).conseq (fun _ _ _ _ ⟨hs, hc⟩ => ⟨hs, j, hc⟩) (fun _ _ _ _ _ h => h) (fun _ _ _ _ h => h)

/-- **Trace safety through a loop**: from a safe history, every run of the loop keeps the
cell and a safe history, and a diverging run's whole trace is safe (`DivPost.always Gt`), through
`LTriple.iter_inv` and `always_adm_of_inv`. -/
theorem beat_loop_safe (l : Nat × Nat) (k : Nat)
    (QE : SEAssn Nat (Nat × Nat) Nat Nat LErr TS Bool) :
    LTriple memL (iter (beat l) k) (fun _ _ h r => SafeHist Gt h ∧ ∃ v, cellPt l Perm.full v r)
      (fun _ _ _ h r => SafeHist Gt h ∧ ∃ v, cellPt l Perm.full v r) QE (DivPost.always Gt) :=
  LTriple.iter_inv (fun _ _ _ h r => SafeHist Gt h ∧ ∃ v, cellPt l Perm.full v r)
    (fun _ _ _ h r => SafeHist Gt h ∧ ∃ v, cellPt l Perm.full v r)
    (always_adm_of_inv Gt fun _ _ _ _ r => ∃ v, cellPt l Perm.full v r)
    (fun j => (beat_ltriple l j QE _).conseq (fun _ _ _ _ h => h)
      (fun r _ _ _ _ h => by cases r <;> exact h) (fun _ _ _ _ h => h)) k

/-! ## A global value named in an owned assertion -/

/-- **An address in `glob` names an owned block**: after an allocation whose result is dropped,
the new block is the one before `next` (`next = b + 1`). Exhaustion is accepted, `ub` excluded
(`kindQE`). -/
theorem alloc_named (n : Nat) (tp : SEAssn Nat (Nat × Nat) Nat Nat LErr TS Unit)
    (D : DivPost Unit) :
    LTriple memL (memOp memL LErr.mem (.alloc n) >>= fun _ => pure () : SemM LErr TS Unit Unit)
      (fun _ _ _ => MProp.emp) (fun _ _ s _ r => ∃ b, (glob s.mem).1 = b + 1 ∧ blockPt b n r)
      (kindQE LErr.kind tp) D := by
  refine LTriple.bind (Q := fun v _ s _ r => (glob s.mem).1 = v + 1 ∧ blockPt v n r)
    ((LTriple.memOpK (L := memL) (ι := LErr.mem) (κ := LErr.kind) (tp := tp) (D := D)
      (alloc_localG n) (fun _ _ _ => True) (fun v _ s _ => (glob s.mem).1 = v + 1)
      (fun _ _ _ _ => trivial) ?_ LErr.kind_mem
      (fun e he => by show (TErr.kind e).allowed = true; rw [he]; rfl)
      (fun e he ht => by have h' : TErr.kind e = .trap := ht; rw [he] at h'; cases h')).conseq
      (fun _ _ _ _ h => ⟨trivial, h⟩)
      (fun _ _ _ _ _ h => h) (fun _ _ _ _ h => h)) fun v => ?_
  · rintro v _ s _ m' - ⟨hv, hg'⟩
    show (glob m').1 = v + 1
    rw [hg', hv]
  · exact (LTriple.pure ()).conseq (fun _ _ _ _ h => ⟨v, h⟩) (fun _ _ _ _ _ h => h)
      (fun _ _ _ _ h => h)

/-- **The existential rule at work**: a second allocation, from the existential of `alloc_named`;
the new block is the next block number after the first, both named through `next`. -/
theorem alloc_alloc (n k : Nat) (tp : SEAssn Nat (Nat × Nat) Nat Nat LErr TS Unit)
    (D : DivPost Unit) :
    LTriple memL ((memOp memL LErr.mem (.alloc n) >>= fun _ => pure ()) >>= fun _ =>
        memOp memL LErr.mem (.alloc k) : SemM LErr TS Unit Nat)
      (fun _ _ _ => MProp.emp)
      (fun w _ s _ r => ∃ b, w = b + 1 ∧ (glob s.mem).1 = b + 2 ∧ (blockPt b n ∗ blockPt w k) r)
      (kindQE LErr.kind tp) D := by
  refine LTriple.bind (alloc_named n tp D) fun _ => LTriple.exists fun b => ?_
  refine ((LTriple.memOp (L := memL) (ι := LErr.mem) (D := D)
    (QE := fun e _ _ _ => ∃ e', e = LErr.mem e' ∧ TErr.kind e' = .exhausted) (alloc_localG k)
    (fun _ s _ => (glob s.mem).1 = b + 1) (fun w _ s _ => w = b + 1 ∧ (glob s.mem).1 = b + 2)
    (fun _ _ _ _ => trivial) ?_ (fun e he _ _ _ _ _ _ => ⟨e, rfl, he⟩)).frame
    (blockPt b n)).conseq ?_ ?_ ?_
  · rintro w _ s _ m' hb ⟨hv, hg'⟩
    have hb' : (glob s.mem).1 = b + 1 := hb
    refine ⟨by rw [hv]; exact hb', ?_⟩
    show (glob m').1 = b + 2
    rw [hg']; show (glob s.mem).1 + 1 = b + 2; rw [hb']
  · rintro _ s _ r ⟨hg, hb⟩
    exact ⟨r, Res.emp, (Res.Join.emp_left_iff.2 rfl).comm, hb, hg, rfl⟩
  · rintro w _ s _ r ⟨r₁, r₂, hr, hb, ⟨hw, hg⟩, hk⟩
    exact ⟨b, hw, hg, r₁, r₂, hr, hb, hk⟩
  · rintro e s hi r ⟨-, -, -, -, e', rfl, he⟩
    exact kindQE_exhausted (κ := LErr.kind) (e := .mem e') ((LErr.kind_mem e').trans he) s hi r

/-- **`no_ub`**: an error that ends `alloc_named`'s program is not `ub`. -/
example (n : Nat) (tp : SEAssn Nat (Nat × Nat) Nat Nat LErr TS Unit) (D : DivPost Unit) {o : Orc}
    {s s' : TS} {h l : List Unit} {e : LErr} (hpre : Wf s.mem ∧ own MProp.emp s.mem)
    (hrun : (memOp memL LErr.mem (.alloc n) >>= fun _ => pure () :
      SemM LErr TS Unit Unit).run o s =
      .ret l (.error e, s')) :
    LErr.kind e ≠ .ub :=
  ErrKind.ne_ub_of_allowed (no_ub (alloc_named n tp D) (h := h) hpre hrun)

/-- **`no_ub_mem`**: a memory error that ends it is not `ub` in the memory's own classification,
since the injection keeps kinds (`LErr.kind_mem`). -/
example (n : Nat) (tp : SEAssn Nat (Nat × Nat) Nat Nat LErr TS Unit) (D : DivPost Unit) {o : Orc}
    {s s' : TS} {h l : List Unit} {e : TErr} (hpre : Wf s.mem ∧ own MProp.emp s.mem)
    (hrun : (memOp memL LErr.mem (.alloc n) >>= fun _ => pure () :
      SemM LErr TS Unit Unit).run o s =
      .ret l (.error (.mem e), s')) :
    TErr.kind e ≠ .ub :=
  ErrKind.ne_ub_of_allowed (no_ub_mem (alloc_named n tp D) LErr.kind_mem (h := h) hpre hrun)

/-! ## A load whose `ub` the precondition excludes -/

/-- **A load under `kindQE`**: owning the cell excludes the load's only error, `ub` (no cell);
the request rule under `kindQE` (`LTriple.memOpK`) with no failure admitted. -/
theorem load_kindQE (l : Nat × Nat) (p : Perm) (x : Nat)
    (tp : SEAssn Nat (Nat × Nat) Nat Nat LErr TS Unit) (D : DivPost Unit) :
    LTriple memL (memOp memL LErr.mem (.load l) : SemM LErr TS Unit Nat)
      (fun _ _ _ => cellPt l p x) (fun v _ _ _ r => v = x ∧ cellPt l p x r)
      (kindQE LErr.kind tp) D :=
  (LTriple.memOpK (L := memL) (ι := LErr.mem) (κ := LErr.kind) (tp := tp) (D := D)
    (load_localG l p x) (fun _ _ _ => True) (fun _ _ _ _ => True) (fun _ _ _ _ => trivial)
    (fun _ _ _ _ _ _ _ => trivial) LErr.kind_mem (fun _ h => h.elim) (fun _ h => h.elim)).conseq
    (fun _ _ _ _ h => ⟨trivial, h⟩) (fun _ _ _ _ _ h => h.2) (fun _ _ _ _ h => h)

/-- **`no_ub` on a load whose `ub` the precondition excludes**: the toy's load fails only with
`ub` (no cell); from a state owning the cell, no run ends in an error of kind `ub`. -/
example (l : Nat × Nat) (p : Perm) (x : Nat) (tp : SEAssn Nat (Nat × Nat) Nat Nat LErr TS Unit)
    (D : DivPost Unit) {o : Orc} {s s' : TS} {h t : List Unit} {e : LErr}
    (hpre : Wf s.mem ∧ own (cellPt l p x) s.mem)
    (hrun : (memOp memL LErr.mem (.load l) : SemM LErr TS Unit Nat).run o s =
      .ret t (.error e, s')) :
    LErr.kind e ≠ .ub :=
  ErrKind.ne_ub_of_allowed (no_ub (load_kindQE l p x tp D) (h := h) hpre hrun)

/-! ## A recursive function and a control-flow graph -/

/-- A store into a cell owned in full, at any value. -/
theorem store_any (l : Nat × Nat) (w : Nat) (QE : SEAssn Nat (Nat × Nat) Nat Nat LErr TS Unit)
    (D : DivPost Unit) :
    LTriple memL (memOp memL LErr.mem (.store l w) : SemM LErr TS Unit Unit)
      (fun _ _ _ r => ∃ v, cellPt l Perm.full v r) (fun _ _ _ _ r => cellPt l Perm.full w r)
      QE D :=
  LTriple.exists fun v => (LTriple.memOp (L := memL) (ι := LErr.mem) (QE := QE) (D := D)
    (store_localG l v w) (fun _ _ _ => True) (fun _ _ _ _ => True) (fun _ _ _ _ => trivial)
    (fun _ _ _ _ _ _ _ => trivial) (fun _ h => h.elim)).conseq
    (fun _ _ _ _ h => ⟨trivial, h⟩) (fun _ _ _ _ _ h => h.2) (fun _ _ _ _ h => h)

/-- The countdown as a recursive function: stores `n`, then recurs at `n - 1`, down to `0`. -/
def countdownRec (l : Nat × Nat) (n : Nat) : SemM LErr TS Unit Unit :=
  if n = 0 then pure ()
  else memOp memL LErr.mem (.store l n) >>= fun _ => countdownRec l (n - 1)
partial_fixpoint

/-- **A recursive function** (`LTriple.rec`): the cell `l` stays owned, at some value, from
every call; the body is proved with the contract assumed at the recursive call. -/
theorem countdownRec_ltriple (l : Nat × Nat) (QE : SEAssn Nat (Nat × Nat) Nat Nat LErr TS Unit) :
    ∀ n, LTriple memL (countdownRec l n) (fun _ _ _ r => ∃ v, cellPt l Perm.full v r)
      (fun _ _ _ _ r => ∃ v, cellPt l Perm.full v r) QE DivPost.partial :=
  LTriple.rec (countdownRec.fixpoint_induct l) (fun _ _ _ _ r => ∃ v, cellPt l Perm.full v r)
    (fun _ _ _ _ _ r => ∃ v, cellPt l Perm.full v r) (fun _ _ _ _ _ _ => admissible_const_true)
    fun g ih n => by
      split
      · exact LTriple.pure (Q := fun _ _ _ _ r => ∃ v, cellPt l Perm.full v r) _
      · exact LTriple.bind (Q := fun _ _ _ _ r => ∃ v, cellPt l Perm.full v r)
          ((store_any l n QE _).post fun _ _ _ _ _ h => ⟨n, h⟩) fun _ => ih (n - 1)

/-- A two-block control-flow graph: block `false` stores `1` into `l` and jumps to block `true`,
which returns. -/
def cfg2 (l : Nat × Nat) : Bool × Unit → BM Bool Unit (SemM LErr TS Unit) Unit
  | (b, ()) => ExceptT.mk (if b then Pure.pure (.ok ())
      else memOp memL LErr.mem (.store l 1) >>= fun _ => Pure.pure (.error (true, ())))

/-- **A control-flow graph** (`LTriple.runBM`): from the cell owned at any value, the graph
returns with the cell owned, at any value, from every block. -/
theorem cfg2_ltriple (l : Nat × Nat) (QE : SEAssn Nat (Nat × Nat) Nat Nat LErr TS Unit)
    (j : Bool × Unit) :
    LTriple memL (runBM (cfg2 l) j) (fun _ _ _ r => ∃ v, cellPt l Perm.full v r)
      (fun _ _ _ _ r => ∃ v, cellPt l Perm.full v r) QE DivPost.partial :=
  LTriple.runBM (fun _ _ _ _ r => ∃ v, cellPt l Perm.full v r)
    (fun _ _ _ _ r => ∃ v, cellPt l Perm.full v r) (fun _ _ _ _ _ _ => admissible_const_true)
    (fun ⟨b, ()⟩ => by
      cases b
      · show LTriple memL (memOp memL LErr.mem (.store l 1) >>= fun _ =>
          Pure.pure (Except.error (true, ()) : Except (Bool × Unit) Unit)) _ _ _ _
        exact LTriple.bind_ret (f := fun _ => (.error (true, ()) : Except (Bool × Unit) Unit))
          (store_any l 1 QE _) fun _ _ _ _ _ h => ⟨1, h⟩
      · show LTriple memL (Pure.pure (Except.ok () : Except (Bool × Unit) Unit)) _ _ _ _
        exact LTriple.ret fun _ _ _ _ h => h) j

/-! ## A specification that reads the state -/

/-- **A request's rule from a specification that reads the state** (`LTriple.ofSpec`): a load of
an owned cell, whose pre- and postcondition also name the environment counter `n`. The hypothesis
of `ofSpec` is met at every state: the load writes nothing, answers the owned cell's value, and
leaves the state and the owned part as they were. -/
theorem load_ofSpec (l : Nat × Nat) (p : Perm) (x n : Nat)
    (QE : SEAssn Nat (Nat × Nat) Nat Nat LErr TS Unit) (D : DivPost Unit) :
    LTriple memL (memOp memL LErr.mem (.load l) : SemM LErr TS Unit Nat)
      (fun _ s _ r => cellPt l p x r ∧ s.ticks.env = n)
      (fun v _ s _ r => v = x ∧ cellPt l p x r ∧ s.ticks.env = n) QE D := by
  refine LTriple.ofSpec fun orc s hi b _ ⟨c, hj⟩ ⟨hc, hn⟩ =>
    ⟨fun _ h => h.elim, fun _ h => h.elim, ?_⟩
  have hx : (memL.get s).cell l = some x := Res.cell_of_join hj hc.1
  have hrun : MemModel.run (μ := TM) (TOp.load l) (memL.get s) = .ok (x, memL.get s) := by
    show TOp.run _ _ = _; simp [TOp.run, hx]
  rw [hrun]
  refine ⟨rfl, ?_, hn⟩
  rw [Res.after_self hj]
  exact hc

end FVM.Tests.Core.Memory.Prog
