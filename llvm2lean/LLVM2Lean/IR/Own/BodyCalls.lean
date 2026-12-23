import FVM.Core.Memory.BodyCall
import LLVM2Lean.IR.Own.CallBody
import LLVM2Lean.IR.Own.BodyWalk
import FVM.Core.Choice.Partial
import FVM.Core.Memory.ProgTotal
import FVM.Core.Trace.Step

/-!
# Calls in the body view

A call inside a body goes through the callee's contract (`LTriple.bodySpecCallAt`, Core): the
atom the callee needs named by its position in the body's atoms, the other atoms and the frame `R`
its frame, its postcondition's atom put back at the same position. The contract is used from the
call's entry state `s₀`; this module gives the LLVM glue that keeps the caller's facts across it:

* `body_call_keep`: a contract relative to its entry state (`s = s₀ ∧ A s` before, `B v ∧ Rel s₀ s`
  after: the shape `sum_call_bytes` and the other `IR/Own` call contracts have, and that
  `ltripleL_call_keep` takes for `llvm_lvcgen`) in the body view's shape, for a caller whose facts
  `Φ` give `A` and are kept by `Rel`: the facts `Φ` come back after the call, so the caller's
  access facts survive it (the trials' `a callee's return losing the caller's access facts`);
* `body_call_keepE`: the same with the answer fixed (`B v := v = e`), for `bodySpecCallAt`.

For `llvm_bwalk` the call site's argument checks, which it unfolds (`checkArg`), go through the
originals' `Spec.checkAttrsAll_ptrArgs` (tagged `@[bwalk_spec]` here; its side condition
`PtrArgsOK` a VC) and `triple_checkAbi_noAction`: a pointer argument whose sources ask no ABI action
(`abiAction`: no `byval`, `sret`, dereferenceable bytes, …) passes as it is, the side condition a VC
the walk closes by `rfl` when the attributes are closed terms.
-/

open Std.WP Lean.Order

namespace LLVM2Lean.IR.Own

open LLVM2Lean FVM FVM.SemM FVM.Memory MemModel MProp LLVM2Lean.IR LLVM2Lean.IR.MemInst

section
variable {w : Who}

/-- **The ABI check of a pointer argument whose sources ask no ABI action** (`llvm_bwalk`'s form): it
passes the pointer as it is (a pointer with provenance is never refused here, `argPre`; an integer
takes `Spec.checkAbi_int`). -/
theorem triple_checkAbi_noAction (what : String) (as : List ParamAttrs) (p : Ptr)
    (Q : ArgPre → SemM.Assn St Event) (E : SemM.EPost Outcome St Event) :
    Triple (checkAbi what as (.ptr (.val p)) : M ArgPre)
      ((fun _ _ _ => as.any (·.abiAction) = false) ⊓ Q (.val (.ptr (.val p)))) Q E :=
  ⟨fun o s h hp => by
    rw [meet_apply_3] at hp
    obtain ⟨ha, hq⟩ := hp
    simp only [checkAbi, ha, Bool.false_eq_true, ↓reduceIte]
    rw [M.wp_pure]; exact hq⟩

end

attribute [bwalk_spec] Spec.checkAttrsAll_ptrArgs triple_checkAbi_noAction

section
variable {w : Who}

/-- **A relative call contract in the body view's shape**: from the caller's facts `Φ` at the
call's entry `s₀` (which give the contract's `A`), the callee's postcondition `B v` and the caller's
facts again (kept by the contract's `Rel s₀`, `hΦ`). -/
theorem body_call_keep {α : Type} {x : M α} {Φ A : St → Prop} {Rel : St → St → Prop}
    {B : α → Prop} {F : MProp BlockId (BlockId × Nat) (Option Byte) Live}
    {F' : α → MProp BlockId (BlockId × Nat) (Option Byte) Live} {D : DivPost Event}
    (hA : ∀ s, Φ s → A s) (hΦ : ∀ s s', Φ s → Rel s s' → Φ s')
    (h : ∀ s₀, LTriple stL x (fun _ s _ r => (s = s₀ ∧ A s) ∧ F r)
      (fun v _ s _ r => (B v ∧ Rel s₀ s) ∧ F' v r) (fun _ _ _ _ => False) D)
    (s₀ : St) (h₀ : Φ s₀) (_ : True) :
    LTriple stL x (fun _ s _ r => s = s₀ ∧ F r) (fun v _ s _ r => (B v ∧ Φ s) ∧ F' v r)
      (fun _ _ _ _ => False) D :=
  (h s₀).conseq (fun _ s _ _ ⟨hs, hF⟩ => ⟨⟨hs, by subst hs; exact hA _ h₀⟩, hF⟩)
    (fun _ _ s _ _ ⟨⟨hB, hR⟩, hF⟩ => ⟨⟨hB, hΦ s₀ s h₀ hR⟩, hF⟩) (fun _ _ _ _ h => h)

/-- `body_call_keep` with the answer fixed, its atom after the call independent of it. -/
theorem body_call_keepE {α : Type} {x : M α} {Φ A : St → Prop} {Rel : St → St → Prop}
    {e : α} {F F' : MProp BlockId (BlockId × Nat) (Option Byte) Live} {D : DivPost Event}
    (hA : ∀ s, Φ s → A s) (hΦ : ∀ s s', Φ s → Rel s s' → Φ s')
    (h : ∀ s₀, LTriple stL x (fun _ s _ r => (s = s₀ ∧ A s) ∧ F r)
      (fun v _ s _ r => (v = e ∧ Rel s₀ s) ∧ F' r) (fun _ _ _ _ => False) D)
    (s₀ : St) (h₀ : Φ s₀) (ht : True) :
    LTriple stL x (fun _ s _ r => s = s₀ ∧ F r) (fun v _ s _ r => (v = e ∧ Φ s) ∧ F' r)
      (fun _ _ _ _ => False) D :=
  body_call_keep (B := fun v => v = e) (F' := fun _ => F') hA hΦ h s₀ h₀ ht

end

end LLVM2Lean.IR.Own
