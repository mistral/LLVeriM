import LLVM2Lean.Frontend.LLDef
import LLVM2Lean.IR.Own
import LLVM2Lean.IR.Own.BodyWalk

/-!
# Tests of the body walk's specification handling (`llvm_bwalk`)

On a one-block function that returns its argument (`ret`: the frame pop, then the return), stated
as `runBM_body`'s block (`BB`): a specification that does not elaborate, or holds a `sorry`, stops
the walk with an error naming it; local specifications are tried in the order given; an atom list a
specification leaves open comes from the `Body` hypothesis.
-/

open Lean.Order Std.WP LLVM2Lean FVM LLVM2Lean.IR FVM.Memory LLVM2Lean.IR.MemInst LLVM2Lean.IR.Own MProp

namespace LLVM2Lean.Tests.IR.Own.Body.BWalkSpecs

ll_def idMod "target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"

define i32 @id(i32 %x) {
entry:
  ret i32 %x
}
"

/-- The measure: one block. -/
def μ (_ : Label × Env) : Nat := 0

section
variable [Who]

/-- **`id`'s block in body mode**, at the frame `R`, function `g` of any module, inside the call from
`s₀`: it returns `x`, the caller its state (`St.KeptR s₀`), the atom `S` given back. -/
abbrev BB (g : FnId) (s₀ : St) (x : BitVec 32) (Φ : St → Prop) (S : LProp)
    (call : CallTarget → M Ret) (R : LProp) : Prop :=
  ⦃fun _ s _ => Body stL R [S] Φ s⦄ fnBody {} idMod call g idMod.f0 (0, #[.int 32 (.val x)])
  ⦃fun v _ s _ => MemModel.Wf (stL.get s) ∧ FVM.Memory.own (R ∗ fun r =>
      (v = .ret (.int 32 (.val x)) ∧ St.KeptR s₀ s) ∧ S r) (stL.get s);
    (fun j' => ⌜μ j' < μ (0, #[.int 32 (.val x)])⌝ ⊓ fun _ _ _ => False,
      (fun _ s _ => MemModel.Wf (stL.get s) ∧ FVM.Memory.own (R ∗ fun _ => False) (stL.get s),
        DivPost.total))⦄

end

section
variable {w : Who} (g : FnId) (s₀ : St) (x : BitVec 32) (call : CallTarget → M Ret)
  (Φ : St → Prop) (S R : LProp) (hkept : ∀ s, Φ s → InCallKept g s₀ s)

include hkept in
/-- The block, walked through the body form of the frame pop. -/
theorem blk0 : BB g s₀ x Φ S call R := by
  llvm_bwalk [LTriple.bodySpec0 (body_popFrame_kept s₀ Φ hkept DivPost.total) R [S]]
  rename_i hb
  exact hb.toPost1 rfl

/--
error: bwalk: specification 1 `LTriple.bodySpec0 notASpec R [S]` does not elaborate: Unknown identifier `notASpec`
-/
#guard_msgs in
/-- A specification that does not elaborate stops the walk with an error naming it, instead of a
walk over `sorry`. -/
example : BB g s₀ x Φ S call R := by
  llvm_bwalk [LTriple.bodySpec0 notASpec R [S]]

/-- error: bwalk: specification 1 `sorry` elaborates to a term with `sorry` -/
#guard_msgs in
/-- A specification that holds a `sorry` stops the walk too. -/
example : BB g s₀ x Φ S call R := by
  llvm_bwalk [sorry]

include hkept in
/-- Local specifications are tried in the order given: a weaker frame pop (its facts `True`) listed
first is the one taken, and the return's postcondition is then out of reach; listed second, the
exact one is taken. -/
example : BB g s₀ x Φ S call R := by
  have weak := fun Q EU => LTriple.bodySpec0 (L := stL) (Ψ := fun _ => True)
    (fun F => (body_popFrame_kept (w := w) s₀ Φ hkept DivPost.total F).conseq
      (fun _ _ _ _ h => h) (fun _ _ _ _ _ ⟨⟨hv, _⟩, hF⟩ => ⟨⟨hv, trivial⟩, hF⟩)
      (fun _ _ _ _ h => h)) R [S] Q EU
  have exact' := fun Q EU => LTriple.bodySpec0 (L := stL)
    (body_popFrame_kept (w := w) s₀ Φ hkept DivPost.total) R [S] Q EU
  fail_if_success (llvm_bwalk [weak, exact']; rename_i hb; exact hb.toPost1 rfl)
  llvm_bwalk [exact', weak]
  rename_i hb
  exact hb.toPost1 rfl

include hkept in
/-- An atom list a specification leaves open (`_`) is taken from the `Body` hypothesis at the step,
instead of "a specification left an argument undetermined". -/
example : BB g s₀ x Φ S call R := by
  llvm_bwalk [LTriple.bodySpec0 (L := stL)
    (body_popFrame_kept (w := w) s₀ Φ hkept DivPost.total) R _]
  rename_i hb
  exact hb.toPost1 rfl

end

end LLVM2Lean.Tests.IR.Own.Body.BWalkSpecs
