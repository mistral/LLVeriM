import LLVM2Lean.IR.Own.VCGen
import LLVM2Lean.IR.Spec.Mem

/-!
# Steps that read the state and keep it, for `llvm_lvcgen`

A step whose whole-state specification is guarded by a fact on the state and then deterministic
(`Triple x ((fun _ s _ => R s) ⊓ Q a) Q E` at every postcondition) returns `a` and keeps the
state wherever the guard holds. Tagged `@[lspec_pres]`, `lvcgen` takes it by its guarded route
(`LTriple.ofWPGuard`, `vc_guard_det`): the guard is entailed from the precondition, whose other
facts on the state stay. A local specification would lose them: its frame is a resource, which
holds no fact on the state. The steps:

* `getelementptr` on one 64-bit index (`Spec.gep_val64`, guard `Room`), and into an array with the
  indices `0, i`, Clang's `-O0` form of `a[i]` (`Spec.gep_arr_val64`, the same guard);
* the effect check of a plain `load` on the fast path (`triple_checkInstEffect_load_fast`, guard
  `StG.accessFree`: no pointer carries a root, no activation restricts an access, and no other
  thread's activation limits this thread's). The check under an activation that
  restricts accesses (a `memory(argmem: read)` callee) is the policy's (`checkRead_eq_policy`,
  `IR/Spec/MemModel/Policy.lean`), specified with the fast path as a special case in
  `IR/Own/Policy.lean`; that specification is a local triple, not a guarded `@[lspec_pres]` one
  (for a load, `ltripleL_checkInstEffect_load_policed`, `IR/Own/LoadCheck.lean`).
-/

open Std.WP Lean.Order

namespace LLVM2Lean.IR.Own

open LLVM2Lean FVM FVM.SemM FVM.Memory MemModel MProp

section
variable {w : Who}
open LLVM2Lean.IR MemInst

/-- The effect check of a plain `load` on the fast path (no pointer carries a root, no activation
restricts an access, no other thread's activation limits this thread's, `StG.accessFree`): nothing
masked, nothing to poison, the state as it was. -/
theorem triple_checkInstEffect_load_fast (ρ : Env) (t : Ty) (p : Opd) (al : Nat) (vol : Bool)
    (md : ValMd) (sp : AccSpace) (Q : List Nat × Option InitPz → SemM.Assn St Event)
    (EP : SemM.EPost Outcome St Event) :
    Triple (checkInstEffect ρ (.load t p al vol md none sp) : M (List Nat × Option InitPz))
      ((fun _ (s : St) _ => s.accessFree = true) ⊓ Q ([], none)) Q EP := by
  obtain ⟨EU, D⟩ := EP
  refine ⟨fun o s h hp => ?_⟩
  rw [meet_apply_3] at hp
  rw [wp_eq]
  have hr : (checkInstEffect ρ (.load t p al vol md none sp) : M _).run o s =
      .ret [] (.ok ([], none), s) := by
    simp only [checkInstEffect, run_bind, FVM.SemM.run_get, FVM.T.ret_bind, hp.1,
      ↓reduceIte]
    rfl
  rw [hr]; simpa using hp.2

attribute [lspec_pres] Spec.gep_val64 Spec.gep_arr_val64 triple_checkInstEffect_load_fast

end

end LLVM2Lean.IR.Own
