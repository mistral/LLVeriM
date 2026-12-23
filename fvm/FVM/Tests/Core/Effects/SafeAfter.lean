import FVM.Core.Effects.SafeAfter
import FVM.Core.Effects.Bounded
import FVM.Core.Logic.Contracts

/-!
# Tests for `FVM.Core.Effects.SafeAfter`

A small frame semantics over the semantic monad whose entry returns its argument to a root frame,
which the machine starts above: the start stack is `[root]`, and the root, resumed with the entry's
result, returns it in turn. The setup chooses the entry's argument from the oracle, or takes a heap
block first.

* **The invariant rule** (`SafeAfter.of_inv`): after a setup that takes one heap block, every
  configuration has one block in use, since no machine step changes the state; the same claim is a
  run within the budget `1` (`SemM.runWithin_iff_always`), and, for a setup that only returns a
  call, safety from that call (`safeAfter_pure`); the rule is exact (`safeAfter_iff_inv`), a
  triple of a setup gives the judgement (`SafeAfter.of_triple`), and a claim with two parts splits
  (`safeAfter_and`).
* **The search** (`findReachAfter`): the root frame running with the result `7` is reached at the
  oracle that answers `7`, and only above the root frame, so a search hits it there and is clear on
  the empty stack and at the oracle that answers `3`; the hit refutes safety. With the oracle left
  as a variable, a setup that reads no oracle gives clear searches at every oracle, which prove
  safety.
-/

namespace FVM.Tests.Core.Effects.SafeAfter

open FVM Std.WP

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

/-- A frame: `0` for the root, `1` for the entry, and its value. -/
structure Fr where
  blk : Nat
  x : Nat
  deriving DecidableEq, Repr

/-- The start state. -/
def s₀ : St := {}

/-- Take one heap block, or run out when four are in use. -/
def alloc : M Unit := do
  let s ← get
  if s.heap = 4 then throw .oom
  set { s with heap := s.heap + 1 }

/-- `entry(n) { ret n }`, called by the root frame `root(r) { ret r }`. -/
def retF : FrameSem M Nat Fr Nat where
  init n := pure ⟨1, n⟩
  fstep fr := pure (.inr (.inl fr.x))
  resume fr r := pure (.inl ⟨fr.blk, r⟩)

/-- The root frame, which the machine starts above. -/
def root : Fr := ⟨0, 0⟩

/-- `n = choose; if (n = 9) ub; entry(n)`. -/
def chooseSetup : M Nat := do
  let n ← chooseInt
  if n = 9 then throw .ub
  pure n

/-- `alloc(); entry(2)`. -/
def allocSetup : M Nat := do
  alloc
  pure 2

/-! ## The invariant rule -/

/-- No machine step of `retF` changes the state. -/
theorem retF_keeps (o : Orc) (x y : MState Nat Fr Nat × St) (es : List Nat)
    (hs : SemM.cstep (mstep retF) o x = .ret es (.inl y)) : y.2 = x.2 := by
  rcases x with ⟨_ | _ | ⟨_, _ | _⟩, s⟩ <;> cases hs <;> rfl

/-- **Safety after a setup, by the invariant rule**: after `allocSetup`, every configuration that
the machine reaches above the root frame has one heap block in use. -/
theorem allocSetup_safe : SafeAfter retF (fun _ x => x.2.heap = 1) allocSetup [root] s₀ :=
  SafeAfter.of_inv (fun _ x => x.2.heap = 1)
    (fun _ _ _ _ h => by cases h; rfl)
    (fun o x y es hx hs => (retF_keeps o x y es hs).symm ▸ hx)
    (fun _ _ h => h)

/-- **A run within the budget is a safe one** (`SemM.runWithin_iff_always`): from the call `2`
above the root, with one block in use, the run stays within the budget `1`. -/
example (o : Orc) : SemM.RunWithin St.heap 1 retF o (.call 2 [root], { heap := 1 }) := by
  refine SemM.runWithin_iff_always.mpr (TStep.Always.of_inv (fun x => x.2.heap = 1) rfl ?_ ?_)
  · intro x y es hx hs
    rcases SemM.machineStep_inl_iff.mp hs with hc | ⟨-, -, rfl⟩
    · exact (retF_keeps o x y es hc).symm ▸ hx
    · exact hx
  · refine fun x hx => ⟨Nat.le_of_eq hx, fun es r h => ?_⟩
    rcases x with ⟨_ | _ | ⟨_, _ | _⟩, s⟩ <;> cases h
    exact Nat.le_of_eq hx

/-- **A setup that only returns a call** gives safety from that call at every oracle. -/
example (o : Orc) : (SemM.machineStep retF o).Always (fun x => x.2.heap = 1)
    (.call 2 [root], { heap := 1 }) := by
  have h : SafeAfter retF (fun _ x => x.2.heap = 1) (pure 2) [root] { heap := 1 } :=
    SafeAfter.of_inv (fun _ x => x.2.heap = 1) (fun _ _ _ _ h => by cases h; rfl)
      (fun o x y es hx hs => (retF_keeps o x y es hs).symm ▸ hx) (fun _ _ h => h)
  exact safeAfter_pure.mp h o

/-- The invariant rule is exact: safety gives an invariant. -/
example : ∃ Inv : Orc → MState Nat Fr Nat × St → Prop,
    (∀ o t c s, allocSetup.run o s₀ = .ret t (.ok c, s) → Inv o (.call c [root], s)) ∧
    (∀ o x y es, Inv o x → SemM.cstep (mstep retF) o x = .ret es (.inl y) → Inv o y) ∧
    ∀ o x, Inv o x → x.2.heap = 1 :=
  safeAfter_iff_inv.mp allocSetup_safe

/-- From one block in use, every configuration that the machine reaches has one block in use. -/
theorem retF_always (o : Orc) (c : Nat) (s : St) (h : s.heap = 1) :
    (SemM.machineStep retF o).Always (fun x => x.2.heap = 1) (.call c [root], s) :=
  TStep.Always.of_inv (fun x => x.2.heap = 1) h
    (fun x y es hx hs => by
      rcases SemM.machineStep_inl_iff.mp hs with hc | ⟨-, -, rfl⟩
      · exact (retF_keeps o x y es hc).symm ▸ hx
      · exact hx)
    (fun _ h => h)

/-- From a triple of the setup, whose postcondition gives safety from the call it returns. -/
example : SafeAfter retF (fun _ x => x.2.heap = 1) (pure 2) [root] { heap := 1 } :=
  SafeAfter.of_triple
    (triple_wp (pure 2 : M Nat) (fun c _ s _ => c = 2 ∧ s.heap = 1)
      ((fun _ _ _ => False), DivPost.total))
    (fun o => by rw [SemM.wp_eq, SemM.run_pure]; exact ⟨rfl, rfl⟩)
    (fun c o s _ ⟨_, hs⟩ => retF_always o c s hs)

/-- A claim with two parts splits. -/
example : SafeAfter retF (fun _ x => x.2.heap = 1) allocSetup [root] s₀ ∧
    SafeAfter retF (fun _ x => x.2.heap ≤ 1) allocSetup [root] s₀ :=
  safeAfter_and.mp (allocSetup_safe.mono fun _ _ h => ⟨h, Nat.le_of_eq h⟩)

/-! ## The search -/

/-- The root frame runs with the result `7`, on the empty stack. -/
def rootSeven (_ : Orc) (x : MState Nat Fr Nat × St) : Bool :=
  match x.1 with
  | .exec ⟨0, 7⟩ [] => true
  | _ => false

-- At the oracle that answers `7`, the root frame is reached with `7`, after no event.
#guard match findReachAfter retF rootSeven chooseSetup (Orc.ofList [7] []) 10 [root] s₀ with
  | .hit [] (.exec ⟨0, 7⟩ [], _) => true
  | _ => false

-- On the empty stack, the entry returns with no root frame to resume: the search is clear, with
-- the entry's result.
#guard match findReachAfter retF rootSeven chooseSetup (Orc.ofList [7] []) 10 [] s₀ with
  | .clear (.ok 7, _) => true
  | _ => false

-- At the oracle that answers `3`, the root runs with `3`.
#guard match findReachAfter retF rootSeven chooseSetup (Orc.ofList [3] []) 10 [root] s₀ with
  | .clear (.ok 3, _) => true
  | _ => false

-- Too little fuel to reach the root.
#guard match findReachAfter retF rootSeven chooseSetup (Orc.ofList [7] []) 2 [root] s₀ with
  | .unknown => true
  | _ => false

-- A setup that ends with an outcome reaches no configuration: clear, with that end.
#guard match findReachAfter retF rootSeven chooseSetup (Orc.ofList [9] []) 10 [root] s₀ with
  | .clear (.error .ub, _) => true
  | _ => false

/-- A setup that diverges gives `unknown`. -/
example (o : Orc) : findReachAfter retF rootSeven (stuck : M Nat) o 10 [root] s₀ = .unknown := by
  unfold findReachAfter; rw [SemM.run_stuck]

/-- **A hit refutes safety**: the program is not safe for the root never running with `7`. -/
example : ¬ SafeAfter retF (fun o x => rootSeven o x = false) chooseSetup [root] s₀ :=
  not_safeAfter_of_findReachAfter (o := Orc.ofList [7] []) (fuel := 10)
    (t := []) (y := (.exec ⟨0, 7⟩ [], { ticks := { int := 1 } })) rfl fun _ h => h

/-- **Clear searches at every oracle prove safety**: the setup reads no oracle, so the search is
evaluated with the oracle left as a variable. -/
example : SafeAfter retF (fun o x => rootSeven o x = false) allocSetup [root] s₀ :=
  SafeAfter.of_findReachAfter fun _ => ⟨10, _, rfl⟩

end FVM.Tests.Core.Effects.SafeAfter
