import LLVM2Lean.IR.Own
import LLVM2Lean.IR.Own.BodyWalk
import LLVM2Lean.IR.Own.CallOfBody
import LLVM2Lean.IR.Own.Bridge

/-!
# One-block functions with no atom, in body mode: the shared statement forms

A function of one block that touches no memory, walked in body mode: the body's state has no atom,
its facts `Fr s₀` (inside the call from `s₀`, an innermost frame owning no block), the `ret` by
`body_popFrame_keptU` (the caller's state back, `St.Kept s₀`). `BB1` is the block's statement for
`llvm_bwalk`, `Body1` the body's, `body1` assembles the second from the first
(`LTriple.runBM_body`, one block, no jump). `triple_partial_of_total` reads a total triple as a
partial one. Used by the arithmetic, call and recursion tests of this folder.
-/

open Lean.Order Std.WP LLVM2Lean FVM LLVM2Lean.IR FVM.Memory LLVM2Lean.IR.MemInst LLVM2Lean.IR.Own MProp

namespace LLVM2Lean.Tests.IR.Own.Body.OneBlock

/-- What every block keeps: inside the call from `s₀`, an innermost frame owning no block. -/
abbrev Fr (s₀ s : St) : Prop := InCall s₀ s ∧ TopFrameEmpty s.mem

/-- The measure: one block, no jump. -/
def μ (_ : Label × Env) : Nat := 0

section
variable [Who]

/-- The cut map of a one-block function: its entry only, the body's state with no atom. -/
abbrev cut1 (s₀ : St) (ρ : Env) (R : LProp) : Label × Env → SemM.Assn St Event :=
  fun j _ s _ => j = (0, ρ) ∧ Body stL R [] (Fr s₀) s

/-- **The block of a one-block function `g` in body mode**, at the frame `R`: from the body's state
with no atom, inside the call from `s₀`, it returns `v₀` and gives the caller its state back
(`St.Kept s₀`); no error. -/
abbrev BB1 (m : Module) (g : FnId) (fn : Func) (s₀ : St) (ρ : Env) (v₀ : Val)
    (call : CallTarget → M Ret) (R : LProp) : Prop :=
  ⦃fun _ s _ => Body stL R [] (Fr s₀) s⦄ fnBody {} m call g fn (0, ρ)
  ⦃fun v _ s _ => MemModel.Wf (stL.get s) ∧ FVM.Memory.own (R ∗ fun r =>
      (v = .ret v₀ ∧ St.Kept s₀ s) ∧ sepList [] r) (stL.get s);
    (fun j' => ⌜μ j' < μ (0, ρ)⌝ ⊓ cut1 s₀ ρ R j',
      (fun _ s _ => MemModel.Wf (stL.get s) ∧ FVM.Memory.own (R ∗ fun _ => False) (stL.get s),
        DivPost.total))⦄

/-- **The body of a one-block function `g`**, entered from `s₀`: it returns `v₀` and gives the
caller its state back; no error, no divergence. -/
abbrev Body1 (m : Module) (g : FnId) (fn : Func) (s₀ : St) (ρ : Env) (v₀ : Val)
    (call : CallTarget → M Ret) : Prop :=
  LTriple stL (runBM (fnBody {} m call g fn) (0, ρ))
    (fun _ s _ r => Fr s₀ s ∧ sepList [] r)
    (fun v _ s _ r => (v = .ret v₀ ∧ St.Kept s₀ s) ∧ sepList [] r)
    (fun _ _ _ _ => False) DivPost.total

end

section
variable {w : Who}

/-- **A one-block function's body** from its block at every frame (`LTriple.runBM_body`). -/
theorem body1 {m : Module} {g : FnId} {fn : Func} {s₀ : St} {ρ : Env} {v₀ : Val}
    {call : CallTarget → M Ret} (h : ∀ R, BB1 m g fn s₀ ρ v₀ call R) :
    Body1 m g fn s₀ ρ v₀ call := by
  refine LTriple.runBM_body (cut1 s₀ ρ) μ _ (fun R _ _ _ h => ⟨rfl, Body.ofPre h⟩)
    fun R ⟨l, ρ'⟩ => ⟨fun o s hi ⟨hj, hb⟩ => ?_⟩
  cases hj
  exact (h R).le_wp o s hi hb

/-- A total-correctness triple is a partial-correctness one (`DivPost.total` refuses every
divergence, `DivPost.partial` accepts it). -/
theorem triple_partial_of_total {α : Type} {x : M α} {P : SemM.Assn St Event}
    {Q : α → SemM.Assn St Event} {EU : Outcome → St → List Event → Prop}
    (h : Triple x P Q (EU, DivPost.total)) : Triple x P Q (EU, DivPost.partial) :=
  ⟨fun o s hi hp => by
    have := h.le_wp o s hi hp
    revert this
    rw [SemM.wp_eq, SemM.wp_eq]
    cases x.run o s with
    | ret l p => obtain ⟨r, s'⟩ := p; cases r <;> exact id
    | div t => exact fun _ => trivial⟩

/-- The facts of a body entered from `s₀`. -/
theorem fr_enter (g : FnId) (a : FnAttrs) (s₀ : St) : Fr s₀ (enterSt {} g a s₀) :=
  ⟨InCall.enter .., enterSt_topFrameEmpty ..⟩

end

end LLVM2Lean.Tests.IR.Own.Body.OneBlock
