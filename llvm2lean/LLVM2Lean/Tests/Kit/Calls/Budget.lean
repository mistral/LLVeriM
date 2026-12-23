import LLVM2Lean.Kit.Calls.Budget
import LLVM2Lean.Frontend.LLDef

/-!
# Tests of `LLVM2Lean.Kit.Calls.Budget`

A leaf function `f(x) = x` under a stack budget: with 16-byte frames, a budget of 15 bytes overflows
at the zero oracle. Also the `StackRoom` arithmetic on its own.
-/

open Lean.Order Std.WP LLVM2Lean FVM LLVM2Lean.IR LLVMKit

namespace LLVMKitTests.Calls.Budget

ll_def leafMod "
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"

define i32 @f(i32 %x) {
entry:
  ret i32 %x
}
"

section
variable [Who]

/-- The empty state: no memory, no active function. -/
def st0 : St := { mem := Mem.empty }

end

section
variable {w : Who}

/-- With 16-byte frames, 15 bytes are not enough for the leaf from the empty state: the frame
push overflows at the zero oracle. -/
example : ¬ SafeCallWithinAt { cost := FrameCost.x86 (fun _ => 8) (fun _ => 0) } 15 leafMod
    ⟨.fn 0, [.int 32 (.val 7#32)], [], {}⟩ st0 := by
  intro h; apply h.2 Orc.zero; apply Exists.intro; apply Exists.intro
  repeat (first | exact .ret _ _ _ rfl | apply TStep.Halts.next _ _ _ _ _ rfl)

/-! `StackRoom` arithmetic. -/

example (b k d : Nat) (s : St) (h : StackRoom b k (d + 2) s) : StackRoom b k d s :=
  h.mono (Nat.le_add_right d 2)

example (cfg : SemCfg) (b : Nat) (s₀ : St) (h : StackRoom b (cfg.cost.push 3) 2 s₀) :
    StackRoom b (cfg.cost.push 3) 1 (enterSt cfg 3 {} s₀) :=
  (BudgetFrame.enter cfg 3 {} s₀).room h (Nat.le_refl _)

end

end LLVMKitTests.Calls.Budget
