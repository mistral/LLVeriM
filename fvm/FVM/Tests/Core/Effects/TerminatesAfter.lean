import FVM.Core.Effects.TerminatesAfter
import FVM.Core.Effects.Bounded
import FVM.Core.Machine.Contracts
import Std.Tactic.Do

/-!
# Tests for `FVM.Core.Effects.TerminatesAfter`

Small frame semantics over the semantic monad whose frames are a block and two variables, and
whose state holds the oracle counters and a heap count, each run after a setup computation that
computes its first call:

* **a setup that chooses and allocates**: it reads a number from the oracle, takes one heap block
  and returns the call of a countdown from that number. Termination after it follows from a
  total-correctness triple of the setup and one of the call from the setup's postcondition
  (`TerminatesAfter.of_triple`), and also from `Terminates` of each call it may return
  (`TerminatesAfter.of_terminates`); it reads as the setup's run (`terminatesAfter_iff`) and as
  total correctness of the setup followed by the call (`terminatesAfter_iff_wp_total`);
* **a setup that calls a function of the program**, as a constructor does: it runs a countdown
  from `2` by the big step, then returns the call of the countdown from what it returned plus
  `5`;
* **a setup that only returns a call** gives `Terminates` from that call back, and back again
  (`terminatesAfter_pure`); the judgement from the setup's run (`terminatesAfter_iff`), and from
  a total-correctness triple of the setup followed by the call (`terminatesAfter_iff_wp_total`).

Then the refutations at one oracle:

* a setup that ends with undefined behaviour when the oracle answers `3`, by the check;
* a setup that allocates five blocks in a heap of four: it ends with `oom` at every oracle, so the
  program terminates when that outcome is allowed (by checks with the oracle left as a variable)
  and does not when it is bad;
* a setup that diverges;
* a call that ends with undefined behaviour after the setup, and a countdown from `9` that stalls
  at `7`, diverging after it (`not_terminatesAfter_of_halts`, `not_terminatesAfter_of_diverges`);
* a countdown that stalls at `7`, after a setup that chooses where it starts: the check halts well
  from `5` and finds a lasso from `9`;
* the same countdown, whose call chooses where it starts after a setup that chooses too: at the
  same oracle, the call reads the answer after the setup's, so the oracle that answers `5`, then
  `9` gives a lasso and the one that answers `9`, then `5` halts well.

Then from a start stack (`TerminatesAfterFrom`, `checkAfterFrom`): the countdown called above a
root frame, which receives its result and returns it, terminates by checks with the oracle left as a
variable and from `Terminates` of the call (`TerminatesAfterFrom.of_terminates`); the check halts
after the root's return and refutes it at the oracle where the setup ends with undefined behaviour.
Above a root that stalls once resumed, the stalling countdown's check finds a lasso, though on the
empty stack the same program terminates. On the empty stack, the judgement and the check are those
of `TerminatesAfter`.
-/

open Lean.Order Std.WP

set_option experimental.vcgen true

namespace FVM.Tests.Core.Effects.TerminatesAfter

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

/-- Every outcome is bad. -/
abbrev anyBad : Out → Prop := fun _ => True

/-- The outcome postcondition of a triple that excludes every outcome. -/
abbrev noOut : Out → St → List Nat → Prop := fun _ _ _ => False

theorem noOut_bad : ∀ e s t, noOut e s t → ¬ anyBad e := fun _ _ _ h => h.elim

/-- The start state. -/
def s₀ : St := {}

/-- A choice leaves the heap as it is. -/
@[simp] theorem heap_bump (s : St) (k : ChoiceKind) : (HasTicks.bump s k).heap = s.heap := rfl

/-- Take one heap block, or run out when four are in use. -/
def alloc : M Unit := do
  let s ← get
  if s.heap = 4 then throw .oom
  set { s with heap := s.heap + 1 }

/-! ## The entry: a countdown from its argument -/

/-- `down(n) { x = n; L1: if (x > 0) { L2: x--; br L1 } else ret 0 }` -/
def downF : FrameSem M Nat Fr Nat where
  init n := pure ⟨1, n, 0⟩
  fstep fr := pure (if fr.blk = 1 then (if 0 < fr.x then .inl ⟨2, fr.x, 0⟩ else .inr (.inl 0))
    else .inl ⟨1, fr.x - 1, 0⟩)
  resume fr _ := pure (.inl fr)

theorem downF_noDiv : downF.PrimsNoDivAll :=
  ⟨fun _ _ _ => ⟨_, _, rfl⟩, fun _ _ _ => ⟨_, _, rfl⟩, fun _ _ _ _ => ⟨_, _, rfl⟩⟩

@[spec] theorem downF_init (n : Nat) (Q : Fr → SemM.Assn St Nat) (E : SemM.EPost Out St Nat) :
    Triple (downF.init n) (wp (pure ⟨1, n, 0⟩ : M Fr) Q E) Q E :=
  triple_of_eq rfl Q E

@[spec] theorem downF_fstep (fr : Fr) (Q : Fr ⊕ (Nat ⊕ (Nat × Fr)) → SemM.Assn St Nat)
    (E : SemM.EPost Out St Nat) :
    Triple (downF.fstep fr) (wp (pure (if fr.blk = 1 then
      (if 0 < fr.x then .inl ⟨2, fr.x, 0⟩ else .inr (.inl 0)) else .inl ⟨1, fr.x - 1, 0⟩) :
        M (Fr ⊕ (Nat ⊕ (Nat × Fr)))) Q E) Q E :=
  triple_of_eq rfl Q E

@[spec] theorem downF_resume (fr : Fr) (r : Nat) (Q : Fr ⊕ Nat → SemM.Assn St Nat)
    (E : SemM.EPost Out St Nat) :
    Triple (downF.resume fr r) (wp (pure (.inl fr) : M (Fr ⊕ Nat)) Q E) Q E :=
  triple_of_eq rfl Q E

/-- Every countdown returns `0`: the measure is twice `x`, plus one at the header. -/
theorem downF_total (n : Nat) :
    Triple (callBig downF n) (fun _ _ _ => True) (fun r _ _ _ => r = 0) (noOut, DivPost.total) := by
  refine callBig_rec_total downF (fun _ _ _ _ => True) (fun _ r _ _ _ => r = 0) (fun _ => 0)
    (fun c ih => ?_) n
  vcgen [bigStep, bigK, ih, Spec.iter_total] invariants
  | inv1 => fun fr _ _ _ => fr.blk = 1 ∨ fr.blk = 2 ∧ 0 < fr.x
  | inv2 => fun fr => 2 * fr.x + (if fr.blk = 1 then 1 else 0)
  all_goals grind

/-! ## A setup that chooses and allocates -/

/-- `n = choose; alloc(); down(n)`: the setup reads the oracle and takes a heap block. -/
def chooseAlloc : M Nat := do
  let n ← chooseInt
  alloc
  pure n

/-- From an empty heap, the setup returns, with no outcome. -/
theorem chooseAlloc_total :
    Triple chooseAlloc (fun _ s _ => s.heap = 0) (fun _ _ _ _ => True) (noOut, DivPost.total) := by
  vcgen [chooseAlloc, alloc]
  all_goals simp_all

/-- **Termination after the setup, from two total triples.** -/
theorem chooseAlloc_terminates : TerminatesAfter downF anyBad chooseAlloc s₀ :=
  TerminatesAfter.of_triple downF_noDiv chooseAlloc_total (fun _ => rfl) noOut_bad
    (fun c => downF_total c) noOut_bad

/-- The same, from `Terminates` of each call the setup may return. -/
example : TerminatesAfter downF anyBad chooseAlloc s₀ :=
  TerminatesAfter.of_terminates chooseAlloc_total (fun _ => rfl) noOut_bad
    fun c _ _ _ _ => Terminates.of_triple downF_noDiv (downF_total c) (fun _ => trivial) noOut_bad

-- At the oracle that answers `3`, the setup takes a block and the countdown starts from `3`.
#guard match checkAfter downF chooseAlloc (Orc.ofList [3] []) 100 s₀ with
  | .halts (.ok 0, s) => s.heap == 1 && s.ticks.int == 1
  | _ => false

/-- On the setup's run: at the oracle that answers `3`, the setup reaches the call `3` with one
block taken, and the step sequence at that oracle terminates from there. -/
example : (SemM.machineStep downF (Orc.ofList [3] [])).Terminates (BadOutcome anyBad)
    (.call 3 [], { ticks := { int := 1 }, heap := 1 }) :=
  (terminatesAfter_iff.mp chooseAlloc_terminates (Orc.ofList [3] [])).2 [] _ _ rfl

/-- As total correctness of the setup followed by the big-step call, at every oracle. -/
example (o : Orc) :
    wp (chooseAlloc >>= callBig downF) (fun _ _ _ _ => True)
      ((fun e _ _ => ¬ anyBad e), DivPost.total) o s₀ [] :=
  (terminatesAfter_iff_wp_total downF_noDiv).mp chooseAlloc_terminates o

/-- With fewer outcomes counted bad. -/
example : TerminatesAfter downF (· = .ub) chooseAlloc s₀ :=
  chooseAlloc_terminates.mono fun _ _ => trivial

/-! ## A setup that calls a function of the program -/

/-- `k = down(2); down(k + 5)`: the setup runs a function of the program, as a constructor does. -/
def ctorSetup : M Nat := do
  let k ← callBig downF 2
  pure (k + 5)

theorem ctorSetup_total :
    Triple ctorSetup (fun _ _ _ => True) (fun _ _ _ _ => True) (noOut, DivPost.total) := by
  vcgen [ctorSetup, downF_total]
  all_goals grind

theorem ctorSetup_terminates : TerminatesAfter downF anyBad ctorSetup s₀ :=
  TerminatesAfter.of_triple downF_noDiv ctorSetup_total (fun _ => trivial) noOut_bad
    (fun c => downF_total c) noOut_bad

/-! ## A setup that only returns a call -/

theorem down4_terminates : Terminates downF anyBad (.call 4 [], s₀) :=
  Terminates.of_triple downF_noDiv (downF_total 4) (fun _ => trivial) noOut_bad

example : TerminatesAfter downF anyBad (pure 4) s₀ :=
  terminatesAfter_pure.mpr down4_terminates

/-- Back: the check after the setup, with the oracle left as a variable, gives `Terminates`
from the call. -/
example : Terminates downF anyBad (.call 4 [], s₀) :=
  terminatesAfter_pure.mp (TerminatesAfter.of_check fun _ => ⟨30, (.ok 0, s₀), rfl, id⟩)

/-- On the setup's run: at every oracle it returns the call `4` and the step sequence terminates
from there. -/
example : TerminatesAfter downF anyBad (pure 4) s₀ :=
  terminatesAfter_iff.mpr fun o => ⟨⟨[], (.ok 4, s₀), rfl, id⟩, fun _ _ _ h => by
    rw [SemM.run_pure] at h
    cases h
    exact down4_terminates o⟩

/-- From a total-correctness triple of the constructor's setup followed by the call. -/
theorem ctorRun_total :
    Triple (ctorSetup >>= callBig downF) (fun _ _ _ => True) (fun _ _ _ _ => True)
      (noOut, DivPost.total) := by
  vcgen [ctorSetup, downF_total]
  all_goals grind

example : TerminatesAfter downF anyBad ctorSetup s₀ :=
  (terminatesAfter_iff_wp_total downF_noDiv).mpr fun o =>
    SemM.wp_mono_at (fun _ _ _ _ => trivial) (fun _ _ _ h => h.elim)
      (ctorRun_total.le_wp o s₀ [] trivial)

/-! ## Refutations at one oracle -/

/-- `n = choose; if (n = 3) ub; down(n)` -/
def ubSetup : M Nat := do
  let n ← chooseInt
  if n = 3 then throw .ub
  pure n

-- At the zero oracle the run returns `0`: that proves nothing for the other oracles...
#guard match checkAfter downF ubSetup Orc.zero 10 s₀ with
  | .halts (.ok 0, _) => true
  | _ => false

/-- ...and at the oracle that answers `3` the setup ends with undefined behaviour, which refutes
termination after it. -/
example : ¬ TerminatesAfter downF (· = .ub) ubSetup s₀ :=
  not_terminatesAfter_of_check_bad (o := Orc.ofList [3] []) (fuel := 10)
    (s := { ticks := { int := 1 } }) rfl rfl

/-- `alloc() five times; down(0)`: the fifth block runs out. -/
def heapSetup : M Nat := do
  alloc; alloc; alloc; alloc; alloc
  pure 0

/-- With running out of heap allowed, the program terminates at every oracle: the setup reads no
oracle, so the check runs the same steps whatever `o` is. -/
example : TerminatesAfter downF (· = .ub) heapSetup s₀ :=
  TerminatesAfter.of_check fun _ => ⟨10, (.error .oom, { heap := 4 }), rfl, by decide⟩

/-- Counting it bad, the setup's outcome refutes termination after it. -/
example : ¬ TerminatesAfter downF anyBad heapSetup s₀ :=
  not_terminatesAfter_of_setup_bad (o := Orc.zero) (t := []) (s := { heap := 4 }) rfl trivial

/-- A setup that diverges refutes termination after it, whatever counts as bad. -/
example : ¬ TerminatesAfter downF (fun _ => False) (stuck : M Nat) s₀ :=
  not_terminatesAfter_of_setup_div (o := Orc.zero) (SemM.run_stuck _ _)

/-- `down7(n)`: the countdown, stalling at `7`. -/
def stallF : FrameSem M Nat Fr Nat where
  init n := pure ⟨1, n, 0⟩
  fstep fr := pure (if fr.blk = 1 then
      (if fr.x = 7 then .inl fr else if 0 < fr.x then .inl ⟨2, fr.x, 0⟩ else .inr (.inl 0))
    else .inl ⟨1, fr.x - 1, 0⟩)
  resume fr _ := pure (.inl fr)

-- From `5`, chosen by the setup, the countdown ends...
#guard match checkAfter stallF (chooseInt : M Nat) (Orc.ofList [5] []) 30 s₀ with
  | .halts (.ok 0, _) => true
  | _ => false

/-- ...and from `9` it reaches `7` and stalls: a lasso after the setup, which refutes termination
after it, even with no outcome counted bad. -/
example : checkAfter stallF (chooseInt : M Nat) (Orc.ofList [9] []) 30 s₀ = .lasso 5 1 := rfl

example : ¬ TerminatesAfter stallF (fun _ => False) (chooseInt : M Nat) s₀ :=
  not_terminatesAfter_of_check_lasso (o := Orc.ofList [9] []) (fuel := 30) (lead := 5) (n := 1)
    rfl

/-- After a setup that returns `9`, the step sequence diverges: refuted without the check. -/
example : ¬ TerminatesAfter stallF (fun _ => False) (pure 9 : M Nat) s₀ :=
  not_terminatesAfter_of_diverges (o := Orc.zero) (t := []) rfl
    (TStep.check_lasso (show (SemM.machineStep stallF Orc.zero).check 30 (.call 9 [], s₀) =
      .lasso 5 1 from rfl))

/-- `ub0(n)`: undefined behaviour at entry. -/
def ubF : FrameSem M Nat Fr Nat where
  init _ := throw .ub
  fstep _ := pure (.inr (.inl 0))
  resume fr _ := pure (.inl fr)

/-- After a setup that returns `0`, the step sequence halts with undefined behaviour. -/
example : ¬ TerminatesAfter ubF anyBad (pure 0 : M Nat) s₀ := by
  obtain ⟨_, hh⟩ := TStep.check_halts
    (show (SemM.machineStep ubF Orc.zero).check 5 (.call 0 [], s₀) = .halts (.error .ub, s₀)
      from rfl)
  exact not_terminatesAfter_of_halts (o := Orc.zero) (t := []) rfl hh trivial

/-! ## The call reads the oracle after the setup -/

/-- `down7c()`: the stalling countdown, from a number that the call chooses. -/
def chooseF : FrameSem M Nat Fr Nat where
  init _ := do let m ← chooseInt; pure ⟨1, m, 0⟩
  fstep := stallF.fstep
  resume := stallF.resume

-- The setup reads the first answer, `5`, and the call the second, `9`: it stalls at `7`...
#guard match checkAfter chooseF (chooseInt : M Nat) (Orc.ofList [5, 9] []) 40 s₀ with
  | .lasso _ _ => true
  | _ => false

-- ...and with the answers the other way round, the call starts from `5` and ends.
#guard match checkAfter chooseF (chooseInt : M Nat) (Orc.ofList [9, 5] []) 40 s₀ with
  | .halts (.ok 0, _) => true
  | _ => false

example : ¬ TerminatesAfter chooseF (fun _ => False) (chooseInt : M Nat) s₀ := by
  obtain ⟨lead, n, h⟩ : ∃ lead n,
      checkAfter chooseF (chooseInt : M Nat) (Orc.ofList [5, 9] []) 40 s₀ = .lasso lead n :=
    ⟨_, _, rfl⟩
  exact not_terminatesAfter_of_check_lasso h

/-! ## From a start stack -/

/-- A root frame at the header with `x = 0`: resumed when the call returns, it returns `0`. -/
def rootFr : Fr := ⟨1, 0, 0⟩

-- At the oracle that answers `3`, the countdown returns to the root frame, which returns `0`.
#guard match checkAfterFrom downF chooseAlloc (Orc.ofList [3] []) 100 [rootFr] s₀ with
  | .halts (.ok 0, s) => s.heap == 1
  | _ => false

/-- The setup ends with undefined behaviour at the oracle that answers `3`, also above the root. -/
example : ¬ TerminatesAfterFrom downF (· = .ub) ubSetup [rootFr] s₀ :=
  not_terminatesAfterFrom_of_check_bad (o := Orc.ofList [3] []) (fuel := 10)
    (s := { ticks := { int := 1 } }) rfl rfl

/-- **Checks that halt well at every oracle prove termination from the start stack**: the setup
reads no oracle. -/
theorem ctorRoot_terminates : TerminatesAfterFrom downF anyBad (pure 4) [rootFr] s₀ :=
  TerminatesAfterFrom.of_check fun _ => ⟨100, _, rfl, id⟩

/-- A setup that only returns a call gives termination from that call above the root. -/
example : Terminates downF anyBad (.call 4 [rootFr], s₀) :=
  terminatesAfterFrom_pure.mp ctorRoot_terminates

/-- On the setup's run, at each oracle. -/
example (o : Orc) : (SemM.machineStep downF o).Terminates (BadOutcome anyBad)
    (.call 4 [rootFr], s₀) :=
  (terminatesAfterFrom_iff.mp ctorRoot_terminates o).2 [] _ _ rfl

/-- On the empty stack, the judgement and the check are those of `TerminatesAfter`. -/
example : TerminatesAfterFrom downF anyBad chooseAlloc [] s₀ :=
  terminatesAfterFrom_nil.mpr chooseAlloc_terminates

example (o : Orc) (fuel : Nat) :
    checkAfterFrom downF chooseAlloc o fuel [] s₀ = checkAfter downF chooseAlloc o fuel s₀ :=
  checkAfterFrom_nil

/-- The same, from `Terminates` of the call the setup returns above the root. -/
example : TerminatesAfterFrom downF anyBad (pure 4) [rootFr] s₀ :=
  TerminatesAfterFrom.of_terminates
    (triple_wp (pure 4 : M Nat) (fun c _ s _ => c = 4 ∧ s = s₀) (noOut, DivPost.total))
    (fun _ => by rw [SemM.wp_eq, SemM.run_pure]; exact ⟨rfl, rfl⟩) noOut_bad
    (fun _ _ _ _ ⟨hc, hs⟩ => hc ▸ hs ▸ terminatesAfterFrom_pure.mp ctorRoot_terminates)

/-- A root frame of the stalling countdown at `7`: resumed, it stalls. -/
def stallRoot : Fr := ⟨1, 7, 0⟩

/-- Above the stalling root, the countdown from `3` returns to it, and the run stalls there: the
check finds a lasso, which depends on the start stack. -/
example : ¬ TerminatesAfterFrom stallF anyBad (pure 3 : M Nat) [stallRoot] s₀ := by
  obtain ⟨lead, n, h⟩ : ∃ lead n,
      checkAfterFrom stallF (pure 3 : M Nat) Orc.zero 40 [stallRoot] s₀ = .lasso lead n :=
    ⟨_, _, rfl⟩
  exact not_terminatesAfterFrom_of_check_lasso h

/-- On the empty stack, the same program terminates. -/
example : TerminatesAfter stallF anyBad (pure 3 : M Nat) s₀ :=
  TerminatesAfter.of_check fun _ => ⟨40, _, rfl, id⟩

end FVM.Tests.Core.Effects.TerminatesAfter
