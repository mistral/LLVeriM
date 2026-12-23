import FVM.Core.Effects.Terminates
import FVM.Core.Machine.Contracts
import FVM.Core.Logic.Measure
import Std.Tactic.Do

/-!
# Tests for `FVM.Core.Effects.Terminates`

Small frame semantics over the semantic monad, one per program, whose frames are a block and two
variables and whose state holds the oracle counters and a heap count. Each is proved to terminate
from a total-correctness triple of its big step, by `vcgen` with the total rules, and the triple
becomes the judgement at every oracle (`Terminates.of_triple`):

* **a counting loop**, `i` from `0` to `10`, its measure the rounds left;
* **a loop bounded by a choice**, `x = choose; while (x > 0) x--`, terminating at every oracle;
* **a recursion on a choice**, `main` calling `f (choose)`, where `f n` calls `f (n - 1)` down to
  `0`: a measure on calls at the lexicographic order, `main` above every call of `f`;
* **the two-phase loop**, `while (x > 0 || y > 0) { if (y > 0) y-- else { x--; y = choose } }`,
  whose reset of `y` by the oracle leaves no `Nat` measure: the lexicographic order on `(x, y)`.

Then the refutations, at one oracle, by the check of the trace layer:

* a silent loop and a loop that emits forever: each run is a lasso, so neither terminates, even
  with no outcome counted bad;
* a program that ends with undefined behaviour when the oracle answers `3`: it halts well at the
  oracle that answers `0`, which proves nothing for the others, and its run at the oracle that
  answers `3` refutes termination;
* a loop that allocates at every round until the heap is full: every run ends with `oom`. It
  terminates when `oom` is not bad, at every oracle, by the check, since the program reads no
  oracle; counting `oom` bad, as a termination claim should, refutes it.

The judgement's relations: total correctness from a terminating call (`Terminates.wp_total`), at
one oracle from any history in both directions (`machineStep_terminates_iff_wp_total`), and a safe
run from termination (`SafeRun.of_terminates`); and `BadOutcome.mono`.
-/

open Lean.Order Std.WP

set_option experimental.vcgen true

namespace FVM.Tests.Core.Effects.Terminates

open FVM

/-! ## The tests' language -/

/-- Outcomes: undefined behaviour, and a heap that runs out. -/
inductive Out where
  | ub
  | oom
  deriving DecidableEq, Repr

/-- The state: the oracle counters and the number of heap blocks in use. -/
structure St where
  ticks : Ticks := {}
  heap : Nat := 0
  deriving DecidableEq, Repr

instance : HasTicks St where
  ticks := St.ticks
  setTicks s t := { s with ticks := t }
  ticks_setTicks _ _ := rfl
  setTicks_ticks _ := rfl
  setTicks_setTicks _ _ _ := rfl

abbrev M := SemM Out St Nat

/-- A frame: the block it is at, and two variables. -/
structure Fr where
  blk : Nat
  x : Nat
  y : Nat
  deriving DecidableEq, Repr

/-- Every outcome is bad: the claim of a terminating program with no error. -/
abbrev anyBad : Out → Prop := fun _ => True

/-- The outcome postcondition of a triple that excludes every outcome. -/
abbrev noOut : Out → St → List Nat → Prop := fun _ _ _ => False

theorem noOut_bad : ∀ e s t, noOut e s t → ¬ anyBad e := fun _ _ _ h => h.elim

/-- The start state. -/
def s₀ : St := {}

/-! ## A counting loop -/

/-- `i = 0; L1: if (i < 10) { L2: i++; br L1 } else ret i` -/
def countF : FrameSem M Unit Fr Nat where
  init _ := pure ⟨1, 0, 0⟩
  fstep fr := pure (if fr.blk = 1 then (if fr.x < 10 then .inl ⟨2, fr.x, 0⟩ else .inr (.inl fr.x))
    else .inl ⟨1, fr.x + 1, 0⟩)
  resume fr _ := pure (.inl fr)

theorem countF_noDiv : countF.PrimsNoDivAll :=
  ⟨fun _ _ _ => ⟨_, _, rfl⟩, fun _ _ _ => ⟨_, _, rfl⟩, fun _ _ _ _ => ⟨_, _, rfl⟩⟩

@[spec] theorem countF_init (c : Unit) (Q : Fr → SemM.Assn St Nat) (E : SemM.EPost Out St Nat) :
    Triple (countF.init c) (wp (pure ⟨1, 0, 0⟩ : M Fr) Q E) Q E :=
  triple_of_eq rfl Q E

@[spec] theorem countF_fstep (fr : Fr) (Q : Fr ⊕ (Nat ⊕ (Unit × Fr)) → SemM.Assn St Nat)
    (E : SemM.EPost Out St Nat) :
    Triple (countF.fstep fr) (wp (pure (if fr.blk = 1 then
      (if fr.x < 10 then .inl ⟨2, fr.x, 0⟩ else .inr (.inl fr.x)) else .inl ⟨1, fr.x + 1, 0⟩) :
        M (Fr ⊕ (Nat ⊕ (Unit × Fr)))) Q E) Q E :=
  triple_of_eq rfl Q E

@[spec] theorem countF_resume (fr : Fr) (r : Nat) (Q : Fr ⊕ Nat → SemM.Assn St Nat)
    (E : SemM.EPost Out St Nat) :
    Triple (countF.resume fr r) (wp (pure (.inl fr) : M (Fr ⊕ Nat)) Q E) Q E :=
  triple_of_eq rfl Q E

/-- The loop returns `10`, with no outcome and no divergence: the measure is twice the rounds
left, plus one at the header. -/
theorem countF_total :
    Triple (callBig countF ()) (fun _ _ _ => True) (fun r _ _ _ => r = 10)
      (noOut, DivPost.total) := by
  refine callBig_rec_total countF (fun _ _ _ _ => True) (fun _ r _ _ _ => r = 10) (fun _ => 0)
    (fun c ih => ?_) ()
  vcgen [bigStep, bigK, ih, Spec.iter_total] invariants
  | inv1 => fun fr _ _ _ => fr.x ≤ 10 ∧ (fr.blk = 1 ∨ fr.blk = 2 ∧ fr.x < 10)
  | inv2 => fun fr => 2 * (10 - fr.x) + (if fr.blk = 1 then 1 else 0)
  all_goals grind

theorem countF_terminates : Terminates countF anyBad (.call () [], s₀) :=
  Terminates.of_triple countF_noDiv countF_total (fun _ => trivial) noOut_bad

-- The check at the zero oracle sees the run end with `10`.
#guard match (SemM.machineStep countF Orc.zero).check 100 (.call () [], s₀) with
  | .halts (.ok 10, _) => true
  | _ => false

/-- A terminating call meets the total-correctness `wp` at every oracle. -/
example (o : Orc) :
    wp (callBig countF ()) (fun _ _ _ _ => True) ((fun e _ _ => ¬ anyBad e), DivPost.total)
      o s₀ [] :=
  countF_terminates.wp_total countF_noDiv o

/-- At one oracle, from a history: the events `[7]` of something that ran before the call change
nothing, in either direction. -/
example (o : Orc) : (SemM.machineStep countF o).Terminates (BadOutcome anyBad) (.call () [], s₀) :=
  machineStep_terminates_of_wp_total countF_noDiv noOut_bad (countF_total.le_wp o s₀ [7] trivial)

example (o : Orc) :
    wp (callBig countF ()) (fun _ _ _ _ => True) ((fun e _ _ => ¬ anyBad e), DivPost.total)
      o s₀ [7] :=
  wp_total_of_machineStep_terminates countF_noDiv [7] (countF_terminates o)

/-- So the `wp` at the empty history gives it after `[7]`. -/
example (o : Orc)
    (hw : wp (callBig countF ()) (fun _ _ _ _ => True) ((fun e _ _ => ¬ anyBad e), DivPost.total)
      o s₀ []) :
    wp (callBig countF ()) (fun _ _ _ _ => True) ((fun e _ _ => ¬ anyBad e), DivPost.total)
      o s₀ [7] :=
  (machineStep_terminates_iff_wp_total countF_noDiv [7]).mp
    ((machineStep_terminates_iff_wp_total countF_noDiv []).mpr hw)

/-- An end that is bad when only `ub` is counted bad is bad when every outcome is. -/
example : BadOutcome (R := Nat) anyBad (.error .ub, s₀) :=
  BadOutcome.mono (bad' := (· = Out.ub)) (fun _ _ => trivial) _ (show Out.ub = Out.ub from rfl)

/-- A terminating run is safe, for any requirements of its activations, when no end leaves live
activations. -/
example (owes owesReturn : Nat → MState Unit Fr Nat × St → Bool) :
    SafeRun countF anyBad owes owesReturn (fun _ => False) (.call () [], s₀) :=
  SafeRun.of_terminates countF_terminates (fun _ h => h) (fun _ h => h.elim)

/-! ## A loop bounded by a choice -/

/-- `x = choose; L1: if (x > 0) { L2: x--; br L1 } else ret 0` -/
def nondetF : FrameSem M Unit Fr Nat where
  init _ := do
    let v ← chooseInt
    pure ⟨1, v, 0⟩
  fstep fr := pure (if fr.blk = 1 then (if 0 < fr.x then .inl ⟨2, fr.x, 0⟩ else .inr (.inl 0))
    else .inl ⟨1, fr.x - 1, 0⟩)
  resume fr _ := pure (.inl fr)

theorem nondetF_noDiv : nondetF.PrimsNoDivAll :=
  ⟨fun _ _ _ => ⟨_, _, rfl⟩, fun _ _ _ => ⟨_, _, rfl⟩, fun _ _ _ _ => ⟨_, _, rfl⟩⟩

@[spec] theorem nondetF_init (c : Unit) (Q : Fr → SemM.Assn St Nat) (E : SemM.EPost Out St Nat) :
    Triple (nondetF.init c) (wp (do let v ← chooseInt; pure ⟨1, v, 0⟩ : M Fr) Q E) Q E :=
  triple_of_eq rfl Q E

@[spec] theorem nondetF_fstep (fr : Fr) (Q : Fr ⊕ (Nat ⊕ (Unit × Fr)) → SemM.Assn St Nat)
    (E : SemM.EPost Out St Nat) :
    Triple (nondetF.fstep fr) (wp (pure (if fr.blk = 1 then
      (if 0 < fr.x then .inl ⟨2, fr.x, 0⟩ else .inr (.inl 0)) else .inl ⟨1, fr.x - 1, 0⟩) :
        M (Fr ⊕ (Nat ⊕ (Unit × Fr)))) Q E) Q E :=
  triple_of_eq rfl Q E

@[spec] theorem nondetF_resume (fr : Fr) (r : Nat) (Q : Fr ⊕ Nat → SemM.Assn St Nat)
    (E : SemM.EPost Out St Nat) :
    Triple (nondetF.resume fr r) (wp (pure (.inl fr) : M (Fr ⊕ Nat)) Q E) Q E :=
  triple_of_eq rfl Q E

/-- Whatever the oracle answers, the loop returns `0`: the measure is twice `x`, plus one at the
header. -/
theorem nondetF_total :
    Triple (callBig nondetF ()) (fun _ _ _ => True) (fun r _ _ _ => r = 0)
      (noOut, DivPost.total) := by
  refine callBig_rec_total nondetF (fun _ _ _ _ => True) (fun _ r _ _ _ => r = 0) (fun _ => 0)
    (fun c ih => ?_) ()
  vcgen [bigStep, bigK, ih, Spec.iter_total] invariants
  | inv1 => fun fr _ _ _ => fr.blk = 1 ∨ fr.blk = 2 ∧ 0 < fr.x
  | inv2 => fun fr => 2 * fr.x + (if fr.blk = 1 then 1 else 0)
  all_goals grind

theorem nondetF_terminates : Terminates nondetF anyBad (.call () [], s₀) :=
  Terminates.of_triple nondetF_noDiv nondetF_total (fun _ => trivial) noOut_bad

-- At the oracle that answers `3`, the run counts down from `3`.
#guard match (SemM.machineStep nondetF (Orc.ofList [3] [])).check 100 (.call () [], s₀) with
  | .halts (.ok 0, s) => s.ticks.int == 1
  | _ => false

/-! ## A recursion on a choice -/

/-- The calls: `main`, and `f n`. -/
inductive Call where
  | main
  | f (n : Nat)
  deriving DecidableEq, Repr

/-- `main() { return f(choose) }` (blocks `0`, `1`) and
`f(n) { if (n > 0) return f(n - 1) + 1; else return 0 }` (blocks `10`, `11`): a callee's result
goes to `y`. -/
def recF : FrameSem M Call Fr Nat where
  init c := pure (match c with
    | .main => ⟨0, 0, 0⟩
    | .f n => ⟨10, n, 0⟩)
  fstep fr :=
    if fr.blk = 0 then do
      let v ← chooseInt
      pure (.inr (.inr (.f v, ⟨1, 0, 0⟩)))
    else if fr.blk = 10 then
      if 0 < fr.x then pure (.inr (.inr (.f (fr.x - 1), ⟨11, fr.x, 0⟩))) else pure (.inr (.inl 0))
    else if fr.blk = 11 then pure (.inr (.inl (fr.y + 1)))
    else pure (.inr (.inl fr.y))
  resume fr r := pure (.inl { fr with y := r })

theorem recF_noDiv : recF.PrimsNoDivAll where
  init _ _ _ := ⟨_, _, rfl⟩
  fstep fr _ s := by
    show ∃ l y, (if fr.blk = 0 then _ else _ : M _).run _ s = .ret l y
    repeat' split
    all_goals exact ⟨_, _, rfl⟩
  resume _ _ _ _ := ⟨_, _, rfl⟩

@[spec] theorem recF_init (c : Call) (Q : Fr → SemM.Assn St Nat) (E : SemM.EPost Out St Nat) :
    Triple (recF.init c) (wp (pure (match c with
      | .main => ⟨0, 0, 0⟩
      | .f n => ⟨10, n, 0⟩) : M Fr) Q E) Q E :=
  triple_of_eq rfl Q E

@[spec] theorem recF_fstep (fr : Fr) (Q : Fr ⊕ (Nat ⊕ (Call × Fr)) → SemM.Assn St Nat)
    (E : SemM.EPost Out St Nat) :
    Triple (recF.fstep fr) (wp (if fr.blk = 0 then do
      let v ← chooseInt
      pure (.inr (.inr (.f v, ⟨1, 0, 0⟩)))
    else if fr.blk = 10 then
      if 0 < fr.x then pure (.inr (.inr (.f (fr.x - 1), ⟨11, fr.x, 0⟩))) else pure (.inr (.inl 0))
    else if fr.blk = 11 then pure (.inr (.inl (fr.y + 1)))
    else pure (.inr (.inl fr.y)) :
        M (Fr ⊕ (Nat ⊕ (Call × Fr)))) Q E) Q E :=
  triple_of_eq rfl Q E

@[spec] theorem recF_resume (fr : Fr) (r : Nat) (Q : Fr ⊕ Nat → SemM.Assn St Nat)
    (E : SemM.EPost Out St Nat) :
    Triple (recF.resume fr r) (wp (pure (.inl { fr with y := r }) : M (Fr ⊕ Nat)) Q E) Q E :=
  triple_of_eq rfl Q E

/-- `f n` returns `n`. -/
def recQ : Call → Nat → SemM.Assn St Nat
  | .main, _ => fun _ _ _ => True
  | .f n, r => fun _ _ _ => r = n

/-- The measure on calls: `main` above every call of `f`, whose argument the oracle chooses, so at
the lexicographic order; a call of `f` below its caller. -/
def recμ : Call → Nat × Nat
  | .main => (1, 0)
  | .f n => (0, n)

/-- Every call returns, at every oracle (`callBig_rec_total_wf` at `Measure.lexNat`); inside an
activation, the frame before its call is above the frame after. -/
theorem recF_total :
    ∀ c, Triple (callBig recF c) (fun _ _ _ => True) (recQ c) (noOut, DivPost.total) := by
  refine callBig_rec_total_wf (rel := Measure.lexNat.rel) Measure.lexNat_wf recF
    (fun _ _ _ _ => True) recQ recμ ?_
  intro c ih
  cases c with
  | main =>
    vcgen [bigStep, bigK, ih, Spec.iter_total] invariants
    | inv1 => fun fr _ _ _ => fr.blk = 0 ∨ fr.blk = 1
    | inv2 => fun fr => if fr.blk = 0 then 1 else 0
    all_goals
      simp only [meet_apply_3, CompleteLattice.ofProp_apply_3, Prod.lex_def, recμ, recQ] at *
    all_goals grind
  | f n =>
    vcgen [bigStep, bigK, ih, Spec.iter_total] invariants
    | inv1 => fun fr _ _ _ => fr.x = n ∧ (fr.blk = 10 ∨ fr.blk = 11 ∧ 0 < n ∧ fr.y = n - 1)
    | inv2 => fun fr => if fr.blk = 10 then 1 else 0
    all_goals
      simp only [meet_apply_3, CompleteLattice.ofProp_apply_3, Prod.lex_def, recμ, recQ] at *
    all_goals grind

theorem recF_terminates : Terminates recF anyBad (.call .main [], s₀) :=
  Terminates.of_triple recF_noDiv (recF_total .main) (fun _ => trivial) noOut_bad

/-! ## The two-phase loop -/

/-- `x = choose; y = choose; L1: if (y > 0) y-- else if (x > 0) { x--; y = choose } else ret 0` -/
def lexF : FrameSem M Unit Fr Nat where
  init _ := do
    let x ← chooseInt
    let y ← chooseInt
    pure ⟨1, x, y⟩
  fstep fr :=
    if 0 < fr.y then pure (.inl ⟨1, fr.x, fr.y - 1⟩)
    else if 0 < fr.x then do
      let v ← chooseInt
      pure (.inl ⟨1, fr.x - 1, v⟩)
    else pure (.inr (.inl 0))
  resume fr _ := pure (.inl fr)

theorem lexF_noDiv : lexF.PrimsNoDivAll where
  init _ _ _ := ⟨_, _, rfl⟩
  fstep fr _ s := by
    show ∃ l y, (if 0 < fr.y then _ else _ : M _).run _ s = .ret l y
    split
    · exact ⟨_, _, rfl⟩
    · show ∃ l y, (if 0 < fr.x then _ else _ : M _).run _ s = .ret l y
      split <;> exact ⟨_, _, rfl⟩
  resume _ _ _ _ := ⟨_, _, rfl⟩

@[spec] theorem lexF_init (c : Unit) (Q : Fr → SemM.Assn St Nat) (E : SemM.EPost Out St Nat) :
    Triple (lexF.init c)
      (wp (do let x ← chooseInt; let y ← chooseInt; pure ⟨1, x, y⟩ : M Fr) Q E) Q E :=
  triple_of_eq rfl Q E

@[spec] theorem lexF_fstep (fr : Fr) (Q : Fr ⊕ (Nat ⊕ (Unit × Fr)) → SemM.Assn St Nat)
    (E : SemM.EPost Out St Nat) :
    Triple (lexF.fstep fr) (wp (if 0 < fr.y then pure (.inl ⟨1, fr.x, fr.y - 1⟩)
      else if 0 < fr.x then do
        let v ← chooseInt
        pure (.inl ⟨1, fr.x - 1, v⟩)
      else pure (.inr (.inl 0)) : M (Fr ⊕ (Nat ⊕ (Unit × Fr)))) Q E) Q E :=
  triple_of_eq rfl Q E

@[spec] theorem lexF_resume (fr : Fr) (r : Nat) (Q : Fr ⊕ Nat → SemM.Assn St Nat)
    (E : SemM.EPost Out St Nat) :
    Triple (lexF.resume fr r) (wp (pure (.inl fr) : M (Fr ⊕ Nat)) Q E) Q E :=
  triple_of_eq rfl Q E

/-- The loop returns at every oracle: `(x, y)` decreases lexicographically on every round
(`Spec.iter_total_wf` at `Measure.lexNat`), though the reset of `y` raises it to any value. -/
theorem lexF_total :
    Triple (callBig lexF ()) (fun _ _ _ => True) (fun r _ _ _ => r = 0) (noOut, DivPost.total) := by
  refine callBig_rec_total lexF (fun _ _ _ _ => True) (fun _ r _ _ _ => r = 0) (fun _ => 0)
    (fun c ih => ?_) ()
  vcgen [bigStep, bigK, ih, Spec.iter_total_wf Measure.lexNat_wf] invariants
  | inv1 => fun _ _ _ _ => True
  | inv2 => fun fr => (fr.x, fr.y)
  all_goals simp only [meet_apply_3, CompleteLattice.ofProp_apply_3, Prod.lex_def, and_true] at *
  all_goals grind

theorem lexF_terminates : Terminates lexF anyBad (.call () [], s₀) :=
  Terminates.of_triple lexF_noDiv lexF_total (fun _ => trivial) noOut_bad

/-! ## Refutations at one oracle -/

/-- `L1: br L1` -/
def spinF : FrameSem M Unit Fr Nat where
  init _ := pure ⟨1, 0, 0⟩
  fstep fr := pure (.inl fr)
  resume fr _ := pure (.inl fr)

/-- `L1: emit 1; br L1` -/
def beatF : FrameSem M Unit Fr Nat where
  init _ := pure ⟨1, 0, 0⟩
  fstep fr := do
    SemM.emit 1
    pure (.inl fr)
  resume fr _ := pure (.inl fr)

/-- The silent loop comes back to its running frame after one step: a lasso. -/
example : (SemM.machineStep spinF Orc.zero).check 5 (.call () [], s₀) = .lasso 1 1 := rfl

/-- Neither loop terminates, even with no outcome counted bad: one oracle's lasso refutes it. -/
example : ¬ Terminates spinF (fun _ => False) (.call () [], s₀) :=
  not_terminates_of_check_lasso (o := Orc.zero) (fuel := 5) (lead := 1) (n := 1) rfl

example : ¬ Terminates beatF (fun _ => False) (.call () [], s₀) :=
  not_terminates_of_check_lasso (o := Orc.zero) (fuel := 5) (lead := 1) (n := 1) rfl

/-- `x = choose; if (x = 3) ub; ret x` -/
def badF : FrameSem M Unit Fr Nat where
  init _ := do
    let v ← chooseInt
    pure ⟨1, v, 0⟩
  fstep fr := if fr.x = 3 then throw .ub else pure (.inr (.inl fr.x))
  resume fr _ := pure (.inl fr)

-- At the zero oracle the run returns `0`: that proves nothing for the other oracles...
#guard match (SemM.machineStep badF Orc.zero).check 10 (.call () [], s₀) with
  | .halts (.ok 0, _) => true
  | _ => false

/-- ...and at the oracle that answers `3` it ends with undefined behaviour, which refutes
termination. -/
example : ¬ Terminates badF (· = .ub) (.call () [], s₀) :=
  not_terminates_of_check_bad (o := Orc.ofList [3] []) (fuel := 10) (s := { ticks := { int := 1 } })
    rfl rfl

/-- `L1: if (heap = 4) oom; heap++; br L1`: a loop that allocates at every round. -/
def allocF : FrameSem M Unit Fr Nat where
  init _ := pure ⟨1, 0, 0⟩
  fstep fr := do
    let s ← get
    if s.heap = 4 then throw .oom
    set { s with heap := s.heap + 1 }
    pure (.inl fr)
  resume fr _ := pure (.inl fr)

/-- With running out of heap allowed, the loop terminates at every oracle: it reads no oracle, so
the check runs the same steps whatever `o` is. -/
example : Terminates allocF (· = .ub) (.call () [], s₀) := fun _ =>
  TStep.terminates_of_check (fuel := 10) (r := (.error .oom, { heap := 4 })) rfl (by decide)

/-- Counting it bad, the same run refutes termination: what a termination claim should count. -/
example : ¬ Terminates allocF anyBad (.call () [], s₀) :=
  not_terminates_of_check_bad (o := Orc.zero) (fuel := 10) (s := { heap := 4 }) rfl trivial

end FVM.Tests.Core.Effects.Terminates
