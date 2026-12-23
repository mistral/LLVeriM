import LLVM2Lean.Tests.IR.Refine.Support

/-!
# (c) An `odr` function replaced by an equivalent body

`linkonce_odr` lets the linker keep any one of the definitions of `@g` (all equivalent by the
One Definition Rule), so the optimiser may replace `@g`'s body by an equivalent one, which every
caller then sees.

**What the semantics has.** The AST records no linkage: the front end accepts `linkonce_odr` and
drops it, so `@g` has one definition and a call runs it (`Module.call_fn`). The refinement library
makes the choice among `odr` definitions an internal choice (`Decoders.chooseDef`, docs: modules and
global values, "odr definitions"), which `sem` does not use. So the closest honest version is in two
parts:

* `odr_body`: on real IR, the module whose `@g` is `mul %x, 2` refines the module whose `@g` is
  `add %x, %x`, at a caller `@f`. The two bodies compute the same value on defined inputs; the
  callee is reached through `Module.call` from inside `@f`'s block, so the refinement goes through
  a real call.
* `odr_choice`: the refinement library's `odr` semantics, the internal choice between the two
  definitions of `@g`, is refined by either one (`refines_odrCall`).
-/

open LLVM2Lean FVM LLVM2Lean.IR FVM.SemM LLVM2Lean.Tests.IR.Logic LLVM2Lean.IR.Logic

namespace LLVM2Lean.Tests.IR.Refine.Odr
variable {w : Who}

ll_def odrSrc "
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"
define linkonce_odr i32 @g(i32 noundef %x) {
  %r = add i32 %x, %x
  ret i32 %r
}
define i32 @f(i32 noundef %x) {
  %r = call i32 @g(i32 %x)
  ret i32 %r
}"

ll_def odrTgt "
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"
define linkonce_odr i32 @g(i32 noundef %x) {
  %r = mul i32 %x, 2
  ret i32 %r
}
define i32 @f(i32 noundef %x) {
  %r = call i32 @g(i32 %x)
  ret i32 %r
}"

theorem add_eval (x : BitVec 32) : IBinOp.add.eval {} (.val x) (.val x) = .val (x * 2#32) := by
  rw [IBinOp.eval_val_val]
  simp [IBinOp.evalBits, IBinOp.poisonCond, IBinOp.bits, PVal.poisonIf]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
  omega

theorem mul_eval (x : BitVec 32) : IBinOp.mul.eval {} (.val x) (.val 2#32) = .val (x * 2#32) := by
  rw [IBinOp.eval_val_val]
  simp [IBinOp.evalBits, IBinOp.poisonCond, IBinOp.bits, PVal.poisonIf]

/-- The call of `@g` in the source. -/
theorem g_src (cfg : SemCfg) (x : BitVec 32) :
    Module.call cfg odrSrc ⟨.fn 0, [.int 32 (.val x)], [Ty.int 32], {}⟩ =
      (enterActive odrSrc 0 >>= fun _ => pushAct (({ noInfer := true } : FnAttrs).meet {}) >>= fun _ =>
        memWrite (·.pushFrameB cfg 0) >>= fun _ => popFrame >>=
        fun _ => pure (.ret (.int 32 (IBinOp.add.eval {} (.val x) (.val x))))) := by
  rw [Module.call_fn_entry odrSrc.get_f0 rfl, runBM_unfold]
  refine_norm

/-- The call of `@g` in the target. -/
theorem g_tgt (cfg : SemCfg) (x : BitVec 32) :
    Module.call cfg odrTgt ⟨.fn 0, [.int 32 (.val x)], [Ty.int 32], {}⟩ =
      (enterActive odrTgt 0 >>= fun _ => pushAct (({ noInfer := true } : FnAttrs).meet {}) >>= fun _ =>
        memWrite (·.pushFrameB cfg 0) >>= fun _ => popFrame >>=
        fun _ => pure (.ret (.int 32 (IBinOp.mul.eval {} (.val x) (.val 2#32))))) := by
  rw [Module.call_fn_entry odrTgt.get_f0 rfl, runBM_unfold]
  refine_norm

theorem headers : odrSrc.SameHeaders odrTgt :=
  ⟨rfl, fun g hs _ => by
    have : g < 2 := by simp [odrSrc] at hs; omega
    match g, this with
    | 0, _ => rfl
    | 1, _ => rfl⟩

/-- **Body replacement refines**, at the caller `@f`, for every defined argument. -/
theorem odr_body (cfg : SemCfg) (x : BitVec 32) :
    RefinedBy Outcome.IsUB Eq IntEqv (Module.call cfg odrSrc ⟨.fn 1, [.int 32 (.val x)], [], {}⟩)
      (Module.call cfg odrTgt ⟨.fn 1, [.int 32 (.val x)], [], {}⟩) := by
  rw [Module.call_fn_entry odrSrc.get_f1 rfl, runBM_unfold, Module.call_fn_entry odrTgt.get_f1 rfl,
    runBM_unfold]
  refine_norm
  refine_norm_calls [Module.func?, odrSrc.get_f0, odrTgt.get_f0, ValMd.apply_empty_int, g_src, g_tgt,
    add_eval, mul_eval, Code.siteAttrs]
  rw [headers.enterActive_eq, headers.enterActive_eq]
  exact refines_refl (fun _ => rfl) (by reloc)

/-- **The refinement library's `odr` call** (an internal choice between the definitions; docs:
modules and global values, "odr definitions") is refined by the target's definition of `@g`. -/
theorem odr_choice (cfg : SemCfg) (x : BitVec 32) :
    RefinedBy Outcome.IsUB Eq IntEqv
      (chooseDef .int [Module.call cfg odrSrc ⟨.fn 0, [.int 32 (.val x)], [Ty.int 32], {}⟩,
        Module.call cfg odrTgt ⟨.fn 0, [.int 32 (.val x)], [Ty.int 32], {}⟩] (by simp))
      (Module.call cfg odrTgt ⟨.fn 0, [.int 32 (.val x)], [Ty.int 32], {}⟩) := by
  refine refines_odrCall _ 1 (by simp) ?_
  show Reloc (Module.call cfg odrTgt _)
  rw [g_tgt]
  reloc

end LLVM2Lean.Tests.IR.Refine.Odr
