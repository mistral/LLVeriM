import LLVM2Lean.ProofKit.Calls.Rel

/-!
# Tests of `LLVM2Lean.ProofKit.Calls.Rel`

The relational recursion rules at any call of the semantic monad: a measure that reads only the
state (ghost state), outcome-free; a lexicographic measure on the logical call, with outcomes
allowed; and the call-site rule used at a call below the bound. LLVMKit's contract forms at LLVM's
call (`RelContract`, `RelContractE`) are one example in `LLVM2Lean/Tests/Kit/Calls/Rec.lean`.
-/

open Lean.Order Std.WP FVM ProofKit

namespace ProofKitTests.Calls.Rel

variable {ε σ E A R : Type}

/-- A measure that reads only the state (a counter it holds): every contract holds if each does
assuming the call-site rule below its own pre-state's measure. -/
example {f : A → SemM ε σ E R} (cnt : σ → Nat) (P : A → SemM.Assn σ E) (Rv : A → R)
    (Rel : A → σ → σ → Prop)
    (h : ∀ a s₀, RecRule f (· < ·) (fun _ s => cnt s) P Rv Rel (cnt s₀) →
      RelContract f P Rv Rel (fun _ _ _ => False) a s₀) :
    ∀ a s₀, RelContract f P Rv Rel (fun _ _ _ => False) a s₀ :=
  call_rec_rel Nat.lt_wfRel.wf (fun _ s => cnt s) P Rv Rel h

/-- A lexicographic measure on the logical call, with the outcomes `EUc` allowed. -/
example {f : Nat × Nat → SemM ε σ E R} (P : Nat × Nat → SemM.Assn σ E) (Rv : Nat × Nat → R)
    (Rel : Nat × Nat → σ → σ → Prop) (EUc : ε → σ → List E → Prop)
    (h : ∀ a s₀, RecRuleE f (LexNat Prod.fst Prod.snd) (fun a _ => a) P Rv Rel EUc a →
      RelContract f P Rv Rel EUc a s₀) :
    ∀ a s₀, RelContract f P Rv Rel EUc a s₀ :=
  call_rec_rel_eu (LexNat.wf Prod.fst Prod.snd) (fun a _ => a) P Rv Rel EUc h

/-- The call-site rule at a call below the bound: the caller's continuation at the pinned result,
from every related state, is the call's postcondition. -/
example {f : A → SemM ε σ E R} {r : Nat → Nat → Prop} {μ : A → σ → Nat} {P : A → SemM.Assn σ E}
    {Rv : A → R} {Rel : A → σ → σ → Prop} {b : Nat} (ih : RecRule f r μ P Rv Rel b) (a : A)
    (Q : R → SemM.Assn σ E) :
    Triple (f a)
      ((fun o s h => r (μ a s) b ∧ P a o s h) ⊓
        fun o s _ => ∀ s' h', Rel a s s' → Q (Rv a) o s' h')
      Q ((fun _ _ _ => False), DivPost.total) :=
  ih a Q _

end ProofKitTests.Calls.Rel
