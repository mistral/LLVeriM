import LLVM2Lean.ProofKit.Calls.WF
import FVM.Core.Effects.Contracts
import FVM.Core.Trace.Step

/-!
# Recursive calls with relational contracts, for any call of the semantic monad

A relational contract pins the caller's state `s₀` as a ghost, so that the postcondition relates
the final state to it; a recursion rule for such contracts takes a well-founded measure that may
read the state. Nothing here is about a language: the call is any family `f : A → SemM ε σ E R`
indexed by a logical call `a : A` (arguments and logical ghosts), such as an instance's big-step
call of a frame semantics at the target `a` names.

* `RelContract f P Rv Rel EUc a s₀`: from `s₀` meeting `P a`, the call `f a` returns `Rv a` and
  relates its final state to `s₀` by `Rel a`, with the outcomes `EUc` allowed and no divergence.
* `RecRule`: the call-site rule of a recursive call below a bound, the shape of
  `SemM.spec_of_contract_rel` (for an outcome-free contract, under every outcome postcondition of
  the caller); `RecRuleE`: the same with the callee's allowed outcomes `EUc` the caller's.
* `call_rec_rel`, `call_rec_rel_eu`: **the rule for relational contracts.** A family of total
  contracts holds if each holds when every call whose measure, at its own pre-state, is below the
  current one's at `s₀` meets the call-site rule. The measure `μ a s` may read the state (ghost
  state); the decrease is a VC at each recursive call site, next to the callee's precondition. The
  proof is `triple_wf_ghost` with the Core's `SemM.spec_of_contract_rel`.

An instance keeps one-line forms at its own call (LLVM: `LLVMKit.RelContract`,
`LLVMKit.RelContractE`, over `Module.call cfg m (call a)`), which a VC generator can match as
local specs.
-/

open Lean.Order Std.WP

namespace ProofKit

open FVM

variable {ε σ E A R α : Type}

/-- **The relational total contract of the logical call `a` from the pinned state `s₀`**: from
`s₀` meeting `P a`, the call returns `Rv a` and relates its final state to `s₀` by `Rel a`, with
the outcomes `EUc` allowed (none: `fun _ _ _ => False`) and no divergence. -/
abbrev RelContract (f : A → SemM ε σ E R) (P : A → SemM.Assn σ E) (Rv : A → R)
    (Rel : A → σ → σ → Prop) (EUc : ε → σ → List E → Prop) (a : A) (s₀ : σ) : Prop :=
  Triple (f a) (fun o s h => s = s₀ ∧ P a o s h) (fun ret _ s _ => ret = Rv a ∧ Rel a s₀ s)
    (EUc, DivPost.total)

/-- **The call-site rule of a recursive call below `bound`**, for outcome-free contracts: for
every logical call `a` whose measure at the call's state is below `bound` and whose precondition
holds, the caller continues at the result `Rv a` from every state related to its own by `Rel a`,
under every outcome postcondition `EU` of the caller (`SemM.spec_of_contract_rel`'s shape). -/
abbrev RecRule (f : A → SemM ε σ E R) (r : α → α → Prop) (μ : A → σ → α)
    (P : A → SemM.Assn σ E) (Rv : A → R) (Rel : A → σ → σ → Prop) (bound : α) : Prop :=
  ∀ (a : A) (Q : R → SemM.Assn σ E) (EU : ε → σ → List E → Prop),
    Triple (f a)
      ((fun o s h => r (μ a s) bound ∧ P a o s h) ⊓
        fun o s _ => ∀ s' h', Rel a s s' → Q (Rv a) o s' h')
      Q (EU, DivPost.total)

/-- **`RecRule` with the outcomes `EUc` allowed**: the callee's allowed outcomes are the
caller's. -/
abbrev RecRuleE (f : A → SemM ε σ E R) (r : α → α → Prop) (μ : A → σ → α)
    (P : A → SemM.Assn σ E) (Rv : A → R) (Rel : A → σ → σ → Prop)
    (EUc : ε → σ → List E → Prop) (bound : α) : Prop :=
  ∀ (a : A) (Q : R → SemM.Assn σ E),
    Triple (f a)
      ((fun o s h => r (μ a s) bound ∧ P a o s h) ⊓
        fun o s _ => ∀ s' h', Rel a s s' → Q (Rv a) o s' h')
      Q (EUc, DivPost.total)

/-- **Recursive calls with relational contracts, by a well-founded measure on the logical call
and the state**: every outcome-free `RelContract … a s₀` holds if each one does assuming the
call-site rule `RecRule` for the calls below `μ a s₀`. -/
theorem call_rec_rel {f : A → SemM ε σ E R} {r : α → α → Prop} (hwf : WellFounded r)
    (μ : A → σ → α) (P : A → SemM.Assn σ E) (Rv : A → R) (Rel : A → σ → σ → Prop)
    (hbody : ∀ a s₀, RecRule f r μ P Rv Rel (μ a s₀) →
      RelContract f P Rv Rel (fun _ _ _ => False) a s₀) :
    ∀ a s₀, RelContract f P Rv Rel (fun _ _ _ => False) a s₀ :=
  triple_wf_ghost (f := f) hwf μ
    (fun a s₀ o s h => s = s₀ ∧ P a o s h) (fun a s₀ ret _ s _ => ret = Rv a ∧ Rel a s₀ s)
    fun a s₀ ih => hbody a s₀ fun a' Q EU =>
      SemM.spec_of_contract_rel (P := fun o s h => r (μ a' s) (μ a s₀) ∧ P a' o s h)
        (R := Rv a') (Rel := Rel a')
        (fun s₁ => ⟨fun o s h ⟨hs, hr, hp⟩ => (ih a' s₁ (hs ▸ hr)).le_wp o s h ⟨hs, hp⟩⟩)
        Q EU DivPost.total (fun _ _ _ h => h.elim) (fun _ h => h)

/-- **`call_rec_rel` with the outcomes `EUc` allowed** (such as running out of memory at a stack
allocation), through `SemM.spec_of_contract_rel`, which takes any outcome postcondition. -/
theorem call_rec_rel_eu {f : A → SemM ε σ E R} {r : α → α → Prop} (hwf : WellFounded r)
    (μ : A → σ → α) (P : A → SemM.Assn σ E) (Rv : A → R) (Rel : A → σ → σ → Prop)
    (EUc : ε → σ → List E → Prop)
    (hbody : ∀ a s₀, RecRuleE f r μ P Rv Rel EUc (μ a s₀) → RelContract f P Rv Rel EUc a s₀) :
    ∀ a s₀, RelContract f P Rv Rel EUc a s₀ :=
  triple_wf_ghost (f := f) hwf μ
    (fun a s₀ o s h => s = s₀ ∧ P a o s h) (fun a s₀ ret _ s _ => ret = Rv a ∧ Rel a s₀ s)
    fun a s₀ ih => hbody a s₀ fun a' Q =>
      SemM.spec_of_contract_rel (P := fun o s h => r (μ a' s) (μ a s₀) ∧ P a' o s h)
        (R := Rv a') (Rel := Rel a')
        (fun s₁ => ⟨fun o s h ⟨hs, hr, hp⟩ => (ih a' s₁ (hs ▸ hr)).le_wp o s h ⟨hs, hp⟩⟩)
        Q EUc DivPost.total (fun _ _ _ h => h) (fun _ h => h)

end ProofKit
