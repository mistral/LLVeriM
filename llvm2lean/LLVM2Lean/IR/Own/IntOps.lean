import LLVM2Lean.IR.Own.Intrinsic

/-!
# The integer min/max and `abs` intrinsics, for the walk

`llvm.smax`, `llvm.smin`, `llvm.umax`, `llvm.umin` and `llvm.abs` on scalars touch no memory.
Their whole-state specifications (`Spec.exec_smax`, …, `IR/Spec/Inst.lean`) are deterministic
steps that keep the state, at the lane-wise value (poison-propagating), so `llvm_lvcgen` takes them
by its second route (`vc_det_wp`, the `wp` of `pure a`) once tagged `@[lspec_pres]`; a call to one
goes through `IR/Own/Intrinsic.lean` (`Spec.beginCall_intrinsic`).

On defined operands the walk's simplification set gives the value (`Logic.smax_val`, …). `abs`
keeps its poison: on `INT_MIN` under `is_int_min_poison` (`Logic.abs_val`, `PVal.poisonIf`), so the
walk leaves a poison result where LangRef has one.
-/

namespace LLVM2Lean.IR.Own

open LLVM2Lean FVM LLVM2Lean.IR

attribute [lspec_pres] Spec.exec_smax Spec.exec_smin Spec.exec_umax Spec.exec_umin Spec.exec_abs

end LLVM2Lean.IR.Own
