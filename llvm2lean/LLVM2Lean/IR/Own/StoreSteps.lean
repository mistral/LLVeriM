import LLVM2Lean.IR.Own.Arr

/-!
# A plain `store`'s steps, for `llvm_lvcgen`

The steps of a plain `store` that keep the state or are the `wp` of a smaller program, tagged
`@[lspec_pres]` as `Arr.lean`'s for a `load`:

* the effect check on the fast path (`triple_checkInstEffect_store_fast`, guard `StG.accessFree`:
  no activation restricts an access), by `lvcgen`'s guarded route; under an activation that
  restricts accesses the check is the policy's, specified in `IR/Own/Policy.lean`;
* the instruction (`Spec.exec_store`): the value, the pointer, then `memWrite` of the memory's
  `Mem.store`, which the walk runs through a local specification of the store over owned cells.
-/

open Std.WP Lean.Order

namespace LLVM2Lean.IR.Own

open LLVM2Lean FVM FVM.SemM FVM.Memory MemModel MProp

section
variable {w : Who}
open LLVM2Lean.IR MemInst

/-- The effect check of a plain `store` on the fast path (no activation restricts an access,
`StG.accessFree`): nothing masked, nothing to poison, the state as it was. -/
theorem triple_checkInstEffect_store_fast (ρ : Env) (t : Ty) (v p : Opd) (al : Nat) (vol : Bool)
    (sp : AccSpace) (Q : List Nat × Option InitPz → SemM.Assn St Event)
    (EP : SemM.EPost Outcome St Event) :
    Triple (checkInstEffect ρ (.store t v p al vol none sp) : M (List Nat × Option InitPz))
      ((fun _ (s : St) _ => s.accessFree = true) ⊓ Q ([], none)) Q EP := by
  obtain ⟨EU, D⟩ := EP
  refine ⟨fun o s h hp => ?_⟩
  rw [meet_apply_3] at hp
  rw [wp_eq]
  have hr : (checkInstEffect ρ (.store t v p al vol none sp) : M _).run o s =
      .ret [] (.ok ([], none), s) := by
    cases vol <;> (simp only [checkInstEffect, run_bind, FVM.SemM.run_get,
      FVM.T.ret_bind, hp.1, ↓reduceIte]; rfl)
  rw [hr]; simpa using hp.2

attribute [lspec_pres] triple_checkInstEffect_store_fast Spec.exec_store

end

end LLVM2Lean.IR.Own
