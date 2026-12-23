import LLVM2Lean.Kit.Calls.Rec

/-!
# Tests of `LLVM2Lean.Kit.Calls.Rec`

`RelContract` is `RelContractE` with no outcome allowed. The recursion rules that prove such a
family are tested at any call of the semantic monad in `LLVM2Lean/Tests/ProofKit/Calls/Rel.lean`.
-/

open Lean.Order Std.WP LLVM2Lean FVM LLVM2Lean.IR LLVMKit

namespace LLVMKitTests.Calls.Rec

section
variable {w : Who}

/-- `RelContract` is `RelContractE` with no outcome allowed. -/
example {A : Type} (cfg : SemCfg) (m : Module) (call : A → CallTarget) (P : A → SemM.Assn St Event)
    (R : A → Ret) (Rel : A → St → St → Prop) (a : A) (s₀ : St) :
    RelContractE cfg m call P R Rel (fun _ _ _ => False) a s₀ = RelContract cfg m call P R Rel a s₀ :=
  rfl

end

end LLVMKitTests.Calls.Rec
