import LLVM2Lean.IR.Own.VCGen
import LLVM2Lean.IR.Own.CallBody

/-!
# A call to an intrinsic, for the walk

An intrinsic is not an activation: its call (`beginCall` on `.intrinsic i`) evaluates the
arguments, runs the intrinsic and checks the result inline, with no frame (`Step.lean`). Its
whole-state step specification (`Spec.beginCall_intrinsic`, the static checks decided on the
literal call) replaces the step by that program, which `llvm_lvcgen` walks as any other: the
arguments' and the result's checks through `IR/Own/CallBody.lean`, the intrinsic through its own
specification. An intrinsic that touches memory needs a local specification of that step; a
memory-free one takes its whole-state specification, tagged `@[lspec_pres]`.
-/

namespace LLVM2Lean.IR.Own

open LLVM2Lean FVM LLVM2Lean.IR

attribute [lspec_pres] Spec.beginCall_intrinsic

end LLVM2Lean.IR.Own
