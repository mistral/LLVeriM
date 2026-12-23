import LLVM2Lean.Frontend.LLDef
import LLVM2Lean.IR.Own
import LLVM2Lean.IR.Own.BodyAlloca
import LLVM2Lean.IR.Own.BodyWalk

/-!
# A flagless cast in the walk's form

`ext` widens its argument (`zext` without `nneg`). Walked by `llvm_bwalk` in body mode (no atom;
the facts `SlotsΦ []`, the pop by `body_popFrame_slots_k`), the returned value is the cast as the
walk carries it; `cast_zext_none` states it by `rfl`.
-/

open Lean.Order Std.WP LLVM2Lean FVM LLVM2Lean.IR FVM.Memory LLVM2Lean.IR.MemInst LLVM2Lean.IR.Own
open MemModel MProp

namespace LLVM2Lean.Tests.IR.Own.Body.Cast

ll_def extMod "target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"

define i64 @ext(i32 %x) {
entry:
  %y = zext i32 %x to i64
  ret i64 %y
}
"

/-- The measure: one block. -/
def μ (_ : Label × Env) : Nat := 0

variable {w : Who} (x : BitVec 32) (call : CallTarget → M Ret) (R : LProp)

theorem blk0 :
    ⦃fun _ s _ => Body stL R [] (SlotsΦ []) s⦄ fnBody {} extMod call 0 extMod.f0
      (0, #[.int 32 (.val x)])
    ⦃fun v _ s _ => MemModel.Wf (stL.get s) ∧ FVM.Memory.own (R ∗ fun r =>
        (v = .ret (.int 64 (.val (x.setWidth 64))) ∧ True) ∧ sepList [] r) (stL.get s);
      (fun j' => ⌜μ j' < μ (0, #[.int 32 (.val x)])⌝ ⊓ fun _ _ _ => False,
        (fun _ s _ => MemModel.Wf (stL.get s) ∧
          FVM.Memory.own (R ∗ fun _ => False) (stL.get s), DivPost.total))⦄ := by
  llvm_bwalk [LTriple.bodySpecDropLit (body_popFrame_slots_k [] [] trivial DivPost.total) R
    [] [] [] [] rfl rfl]
  all_goals rename_i hb
  -- `Logic.cast_zext` alone stops at `poisonIf (false && x.msb)`; the `rfl` lemma finishes
  fail_if_success (refine hb.toPost ?_; simp only [Logic.cast_zext]; done)
  exact hb.toPost (by simp only [cast_zext_none])

end LLVM2Lean.Tests.IR.Own.Body.Cast
