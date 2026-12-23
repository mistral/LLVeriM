import LLVM2Lean.IR.Own.Call

/-!
# Native total contracts force and refute

A bug theorem says that no contract of a property holds of a function (`¬ Property f`): the run
from one start state has one result, which a total contract of the function fixes, so a property
asking another result fails (`SemM.total_forces_at`), and a run that ends in an outcome refutes
every outcome-free property (`SemM.outcome_refutes_at`). With the function's contract proved as a
local triple owning nothing, the start state needs a well-formed memory (`Mem.Wf`), which the
empty state has (`Mem.Wf.empty`): `ltripleL_forces`, `ltripleL_refutes`.
-/

open Std.WP

namespace LLVM2Lean.IR.Own

open LLVM2Lean FVM LLVM2Lean.IR FVM.SemM FVM.Memory MemModel MemInst MProp

section
variable {w : Who}

/-- Owning nothing holds of every memory. -/
theorem own_emp (mm : Mem) :
    own (MProp.emp : MProp BlockId (BlockId × Nat) (Option Byte) Live) mm :=
  ⟨Res.emp, FVM.Memory.view mm, (Res.Join.emp_left_iff.2 rfl).comm, rfl⟩

/-- **A native total contract forces every partial one**: from a start state `s₀` of `A` with a
well-formed memory, the result `r₁` of a local triple owning nothing satisfies the
postcondition of any whole-state triple from `A`. -/
theorem ltripleL_forces {α : Type} {x : M α} {A : St → Prop} {r₁ : α} {Q : α → Prop}
    {E₂ : SemM.EPost Outcome St Event} (s₀ : St) (hw : s₀.mem.Wf) (hA : A s₀)
    (h₁ : LTriple stL x (fun _ s _ r => A s ∧ MProp.emp r)
      (fun v _ _ _ r => v = r₁ ∧ MProp.emp r) (fun _ _ _ _ => False) DivPost.total)
    (h₂ : Triple x (fun _ s _ => A s) (fun r _ _ _ => Q r) E₂) : Q r₁ := by
  refine SemM.total_forces_at (P := fun _ s _ => s.mem.Wf ∧ A s) Orc.zero s₀ [] ⟨hw, hA⟩ ?_
    ⟨fun o s hi hp => h₂.le_wp o s hi hp.2⟩
  refine ⟨fun o s hi ⟨hw, ha⟩ => ?_⟩
  have h := h₁.toTriple.le_wp o s hi ⟨hw, own_mono (fun _ h => ⟨ha, h⟩) (own_emp s.mem)⟩
  rw [wp_eq] at h ⊢
  revert h
  cases x.run o s with
  | ret l p =>
    obtain ⟨res, s'⟩ := p
    cases res with
    | ok a => exact fun ⟨_, hown⟩ => own_elim hown fun _ h => h.1
    | error e => exact fun ⟨_, hown⟩ => own_elim hown fun _ h => h
  | div t => exact fun h => h

/-- **A native contract that ends in an outcome refutes every outcome-free one**: from a start
state `s₀` of `A` with a well-formed memory, a local triple owning nothing whose every run ends in
an outcome of `U` leaves no whole-state triple from `A` without outcomes. -/
theorem ltripleL_refutes {α : Type} {x : M α} {A : St → Prop} {U : Outcome → Prop}
    {Q : α → Prop} {D₂ : DivPost Event} (s₀ : St) (hw : s₀.mem.Wf) (hA : A s₀)
    (h₁ : LTriple stL x (fun _ s _ r => A s ∧ MProp.emp r) (fun _ _ _ _ _ => False)
      (fun e _ _ r => U e ∧ MProp.emp r) DivPost.total)
    (h₂ : Triple x (fun _ s _ => A s) (fun r _ _ _ => Q r) ((fun _ _ _ => False), D₂)) :
    False := by
  refine SemM.outcome_refutes_at (P := fun _ s _ => s.mem.Wf ∧ A s) (EU₁ := fun e _ _ => U e)
    Orc.zero s₀ [] ⟨hw, hA⟩ ?_ ⟨fun o s hi hp => h₂.le_wp o s hi hp.2⟩
  refine ⟨fun o s hi ⟨hw, ha⟩ => ?_⟩
  have h := h₁.toTriple.le_wp o s hi ⟨hw, own_mono (fun _ h => ⟨ha, h⟩) (own_emp s.mem)⟩
  rw [wp_eq] at h ⊢
  revert h
  cases x.run o s with
  | ret l p =>
    obtain ⟨res, s'⟩ := p
    cases res with
    | ok a => exact fun ⟨_, hown⟩ => own_elim hown fun _ h => h
    | error e => exact fun ⟨_, hown⟩ => own_elim hown fun _ h => h.1
  | div t => exact fun h => h

end

end LLVM2Lean.IR.Own
