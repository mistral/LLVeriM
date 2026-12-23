import FVM.Tests.Core.Memory.VCGen
import FVM.Core.Memory.Concrete

/-!
# Tests for `FVM.Core.Memory.Concrete`

Tests at a concrete state, on the toy memory as the whole state (`FVM.Tests.Core.Memory.VCGen`):

* a memory built in steps, two creations of a block from the empty memory (`buildFrom`), evaluated
  (`built_eq`), and its invariant from the steps' (`built_wf`, `buildFrom_keep`, with the toy's
  `toy_wf_run`); a build whose step fails gives `none`;
* guards and answers decided by evaluation: a lookup and a property of what it finds
  (`decExistsSomeAnd`), a run's success (`decExistsOk`) and its answer (`decEqOk`), with the
  controls that a wrong property, a wrong answer and a failing run are refuted;
* a triple that applies at a concrete state, by `concrete_applies` (`ret_applies`), with the toy's
  closers added by `macro_rules`, for the invariant at `m1` and for owning nothing, and a fact on
  the state closed by evaluation; what it gives, the run's postcondition from that state
  (`Applies.toWp`);
* the control that `concrete_applies` does not prove a precondition false at the state.
-/

namespace FVM.Tests.Core.Memory.Concrete

open FVM FVM.SemM FVM.Memory FVM.Tests.Core.Memory.Toy FVM.Tests.Core.Memory.VCGen MemModel MProp

/-- The empty toy memory, with room for two blocks. -/
def m0 : TM := ⟨fun _ => none, fun _ _ => 0, 0, 2⟩

/-- A step of a build: run a request, keep the memory it leaves; `none` when it fails. -/
def stepOf {β : Type} (o : TOp β) : TM → Option TM := fun m =>
  match TOp.run o m with
  | .ok (_, m') => some m'
  | .error _ => none

/-- Two blocks, of one and of two cells. -/
def built : Option TM := buildFrom m0 [stepOf (.alloc 1), stepOf (.alloc 2)]

/-! ## A memory built in steps -/

/-- **The build, evaluated**: two blocks, block `1` with two cells. -/
theorem built_eq :
    (built.map fun m => (m.next, m.len 1, m.cell (1, 1))) = some (2, some 2, some 0) := by
  decide +kernel

/-- A third block exceeds the capacity: the build gives `none`. -/
example : buildFrom m0 [stepOf (.alloc 1), stepOf (.alloc 2), stepOf (.alloc 3)] = none := by
  decide +kernel

/-- **The invariant of a built memory, from the steps'** (`buildFrom_keep`): each step keeps the
toy's invariant (`toy_wf_run`). -/
theorem built_wf {m : TM} (h : built = some m) : TWf m := by
  refine buildFrom_keep (I := TWf) ?_ (m := m0) (fun _ _ => rfl) h
  intro f hf m m' hm hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl <;>
  · simp only [stepOf] at hs
    split at hs
    · cases hs; exact toy_wf_run _ _ _ _ hm (by assumption)
    · cases hs

/-! ## Guards by evaluation -/

/-- A lookup and a property of what it finds (`decExistsSomeAnd`), and the control. -/
example : ∃ k, (built.bind fun m => m.cell (1, 0)) = some k ∧ k = 0 := by decide +kernel

example : ¬ ∃ k, (built.bind fun m => m.cell (1, 0)) = some k ∧ k = 1 := by decide +kernel

/-- A run's success (`decExistsOk`) and its answer (`decEqOk`). -/
example : ∃ v, TOp.run (.alloc 3) m0 = .ok v := by decide +kernel

example : (TOp.run (.alloc 3) m0).map Prod.fst = .ok 0 := by decide +kernel

/-- The controls: a wrong answer, and a failing run. -/
example : ¬ (TOp.run (.alloc 3) m0).map Prod.fst = .ok 1 := by decide +kernel

example : ¬ ∃ v, TOp.run (.load (0, 0)) m0 = .ok v := by decide +kernel

/-! ## A triple that applies -/

/-- The toy memory with one block of one cell. -/
def m1 : TM := ⟨fun b => if b = 0 then some 1 else none, fun _ _ => 5, 1, 1⟩

/-- The toy's invariant at `m1`, a closer for `concrete_leaf`. -/
theorem m1_wf : Wf m1 := by
  intro b hb
  have hb0 : b ≠ 0 := by change 1 ≤ b at hb; omega
  show (if b = 0 then some 1 else none) = none
  simp [hb0]

/-- Owning nothing, at any toy memory: a closer for `concrete_leaf`. -/
theorem own_emp (m : TM) : own (MProp.emp : MP) m :=
  ⟨Res.emp, view m, (Res.Join.emp_left_iff.2 rfl).comm, rfl⟩

macro_rules | `(tactic| concrete_leaf) => `(tactic| exact m1_wf)
macro_rules | `(tactic| concrete_leaf) => `(tactic| exact own_emp _)

/-- A triple whose precondition reads the state and owns nothing: `pure 0` from a state with one
block. -/
theorem ret_triple (QE : QA) (D : DivPost Unit) :
    LTriple L (pure 0 : SemM TErr TM Unit Nat) (fun _ s _ r => s.next = 1 ∧ MProp.emp r)
      (fun v _ s _ r => v = 0 ∧ s.next = 1 ∧ MProp.emp r) QE D :=
  LTriple.ret fun _ _ _ _ h => ⟨rfl, h⟩

/-- **The triple applies at `m1`** (`concrete_applies`): the invariant and the owned `emp`, each
closed by a closer added for the toy, and the fact on the state by evaluation. -/
theorem ret_applies (QE : QA) (D : DivPost Unit) : Applies (ret_triple QE D) m1 := by
  concrete_applies

/-- What it gives: the run from `m1` meets the postcondition (`Applies.toWp`). -/
example (QE : QA) (D : DivPost Unit) (o : Orc) (hi : List Unit) :=
  (ret_applies QE D).toWp o hi

/-- The control: `m1` has one block, not two; the side fact is not proved. -/
example (QE : QA) (D : DivPost Unit)
    (_h : LTriple L (pure 0 : SemM TErr TM Unit Nat) (fun _ s _ r => s.next = 2 ∧ MProp.emp r)
      (fun _ _ _ _ _ => True) QE D) : True := by
  fail_if_success
    have : Applies _h m1 := by concrete_applies; done
  trivial

end FVM.Tests.Core.Memory.Concrete
