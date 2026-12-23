import LLVM2Lean.Tests.IR.Own.Body.OneBlock
import LLVM2Lean.Frontend.LLDef

/-!
# A call without arguments, by the entry rule

`seven () = 7`, a one-block function without parameters, walked by `llvm_bwalk` in body mode
(`LLVM2Lean/Tests/IR/Own/Body/OneBlock.lean`), the body by `LTriple.runBM_body`, the call by
`ltripleL_call_of_body_nil` (`IR/Own/CallOfBody.lean`): from a caller state in which `seven` is not
active (the entry call of a program, nothing active yet), with no argument to root and no
hypothesis on the module's `norecurse` functions.
-/

open Lean.Order Std.WP LLVM2Lean FVM LLVM2Lean.IR FVM.Memory LLVM2Lean.IR.MemInst LLVM2Lean.IR.Own MProp

namespace LLVM2Lean.Tests.IR.Own.Body.CallNil

open OneBlock

section
variable {w : Who}

ll_def sevenMod "
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"
define i32 @seven() norecurse {
  ret i32 7
}"

/-- `seven`'s block: it returns `7`. -/
theorem seven_blk (s₀ : St) (call : CallTarget → M Ret) (R : LProp) :
    BB1 sevenMod 0 sevenMod.f0 s₀ #[] (.int 32 (.val 7#32)) call R := by
  llvm_bwalk [LTriple.bodySpec0 (body_popFrame_keptU s₀ (Fr s₀) (fun _ h => h) DivPost.total)
    R []]
  all_goals rename_i hb
  exact hb.toPost rfl

/-- `seven`'s body. -/
theorem seven_body (s₀ : St) (call : CallTarget → M Ret) :
    Body1 sevenMod 0 sevenMod.f0 s₀ #[] (.int 32 (.val 7#32)) call :=
  body1 fun R => seven_blk s₀ call R

/-- **`seven`, total correctness, from a caller state in which it is not active**: the call
returns `7` and gives the caller its state back; any owned memory passes it. `seven` is
`norecurse`, which `NorecOK.of_module` would refuse; `f ∉ s.active` covers it. -/
theorem seven_call (tys : List Ty) :
    CallSpec (Module.call {} sevenMod ⟨.fn 0, [], tys, {}⟩) (fun s => 0 ∉ s.active)
      (fun v => v = .ret (.int 32 (.val 7#32))) St.Kept MProp.emp (fun _ => MProp.emp)
      DivPost.total := fun s₀ =>
  ltripleL_call_of_body_nil (cfg := {}) (f := 0) (fn := sevenMod.f0) rfl rfl rfl
    (A := fun s => s = s₀ ∧ 0 ∉ s.active) (fun _ hs => ⟨hs.2, trivial⟩)
    fun s₂ ⟨hs₂, _⟩ => by
      subst hs₂
      exact (seven_body s₂ _).pre fun _ _ _ _ ⟨hs, he⟩ => ⟨hs ▸ fr_enter 0 _ s₂, he⟩

/-- `seven_call`'s precondition holds at the start state: nothing active. -/
example (tys : List Ty) :
    Applies (seven_call (w := w) tys { mem := Mem.empty }) { mem := Mem.empty } :=
  fun _ _ => ⟨Mem.Wf.empty, own_mono (fun _ h => ⟨⟨rfl, fun hg => by simp at hg⟩, h⟩)
    (own_emp _)⟩

/-! ## The facts of a body that allocates nothing -/

/-- `InBody` (`IR/Own/BodyWalk.lean`) is this folder's `Fr`, and `inBody_enter` its `fr_enter`. -/
example : @Fr = @InBody := rfl

example (g : FnId) (a : FnAttrs) (s₀ : St) : Fr s₀ (enterSt {} g a s₀) := inBody_enter {} g a s₀

/-- An environment answer inside `seven`'s body keeps its facts (`body_chooseEnv`, `InBody.bump`). -/
example (s₀ : St) (D : DivPost Event) (F : LProp) :
    LTriple stL (chooseEnv : M Nat) (fun _ s _ r => (InBody s₀ s ∧ True) ∧ F r)
      (fun _ _ s _ r => InBody s₀ s ∧ F r) (fun _ _ _ _ => False) D :=
  body_chooseEnv (InBody s₀) (fun _ h => h.bump .env) D F

end

end LLVM2Lean.Tests.IR.Own.Body.CallNil
