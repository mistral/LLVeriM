import LLVM2Lean.ProofKit.Calls.Rel
import LLVM2Lean.IR.Spec.Call

/-!
# Recursive calls: relational contracts at LLVM's call

A relational contract pins the caller's state `s₀` as a ghost, so that the postcondition relates
the final state to it. This module gives its forms at LLVM's call `Module.call cfg m (call a)`, for
a logical call `a : A` (arguments and logical ghosts) mapped to its target by
`call : A → CallTarget`:

* `RelContract`: from `s₀` meeting `P a`, the call returns `R a` and relates its final state to
  `s₀` by `Rel a`, with no outcome and no divergence;
* `RelContractE`: the same with allowed outcomes, such as `oom` at an `alloca`, which a
  stack-bound contract of a function with `alloca`s must admit.

They are the generic `ProofKit.RelContract` of `LLVM2Lean/ProofKit/Calls/Rel.lean` at LLVM's call, whose
recursion rules (`ProofKit.call_rec_rel`, `ProofKit.call_rec_rel_eu`, by a well-founded measure that
may read the state) prove such a family.
-/

namespace LLVMKit

open Lean.Order Std.WP LLVM2Lean FVM LLVM2Lean.IR

section
variable [Who]

/-- **The relational total contract of the logical call `a` from the pinned state `s₀`**: from
`s₀` meeting `P a`, the call returns `R a` and relates its final state to `s₀` by `Rel a`, with no
outcome and no divergence (`ET`). -/
abbrev RelContract {A : Type} (cfg : SemCfg) (m : Module) (call : A → CallTarget)
    (P : A → SemM.Assn St Event) (R : A → Ret) (Rel : A → St → St → Prop) (a : A) (s₀ : St) :
    Prop :=
  ProofKit.RelContract (fun a => Module.call cfg m (call a)) P R Rel (fun _ _ _ => False) a s₀

/-- **`RelContract` with outcomes `EUc` allowed** (total correctness still): for a function whose
`alloca`s may end in `oom` (not a bad outcome, and not provable away), `EUc := fun e _ _ => e = .oom`;
`safeCallWithinAt_of_triple_eu` accepts it. -/
abbrev RelContractE {A : Type} (cfg : SemCfg) (m : Module) (call : A → CallTarget)
    (P : A → SemM.Assn St Event) (R : A → Ret) (Rel : A → St → St → Prop)
    (EUc : Outcome → St → List Event → Prop) (a : A) (s₀ : St) : Prop :=
  ProofKit.RelContract (fun a => Module.call cfg m (call a)) P R Rel EUc a s₀

end

end LLVMKit
