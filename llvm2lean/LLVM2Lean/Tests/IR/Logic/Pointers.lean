import LLVM2Lean.Tests.IR.Logic.Support
import Std.Tactic.Do

/-!
# (h) A pointer argument passed `byval`

`byvalMod`: a `byval` parameter enters through the pointer entry rule (`entryOKp`,
`Spec.enterFn_args`, its side conditions decided by `rfl`); the push charges the frame only, the
copy being the caller's (`chargeCopies`), and the copy's pointer passes the entry check.
-/

open Lean.Order Std.WP LLVM2Lean FVM LLVM2Lean.IR LLVM2Lean.Tests.IR.Logic
set_option experimental.vcgen true

namespace LLVM2Lean.Tests.IR.Logic.Pointers
variable {w : Who}

/-! ## A `byval` parameter through the pointer entry rule

`entryOKp` allows `byval` parameters: entering `g` pushes its frame as for any function, the
entered state `enterSt {} …`; the 8-byte copy of its argument is the caller's, charged by the call
before the callee is entered (`chargeCopies`). -/

ll_def byvalMod "
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"
define void @g(ptr byval([8 x i8]) align 8 %p) {
  ret void
}"

/-- **Entering a function with a `byval` parameter** (`Spec.enterFn_args`): its side conditions
decided by `rfl`, the copy's pointer passing the entry check under `PtrArgOK`. -/
example (p : Ptr) (Q : Env → SemM.Assn St Event) (E : SemM.EPost Outcome St Event) :
    Triple (LLVM2Lean.IR.enterFn {} byvalMod 0 [.ptr (.val p)] {})
      (fun o s h => activeOK byvalMod s ∧
        ArgsOK s.mem
          ([.ptr (.val p)].zip (byvalMod.f0.paramAttrs ++ List.replicate 1 ({} : ParamAttrs))) ∧
        FrameRoom {} 0 s.mem ∧ Q #[.ptr (.val p)] o (enterSt {} 0 (byvalMod.f0.attrs.meet {}) s) h)
      Q E :=
  Spec.enterFn_args byvalMod.get_f0 rfl Q E

/-- Under `FrameCost.ir` a frame push costs nothing, so entering `g` (above) charges no stack: its
copy is charged by the call (`chargeCopies`), not by the push. -/
example (mem : Mem) : (pushMem {} 0 mem).used = mem.used := rfl

/-- The copy's pointer passes the entry check (`ptrOK`: `byval` is no "based on" attribute). -/
example : (byvalMod.f0.paramAttrs.map (·.ptrOK)) = [true] := rfl

end LLVM2Lean.Tests.IR.Logic.Pointers
