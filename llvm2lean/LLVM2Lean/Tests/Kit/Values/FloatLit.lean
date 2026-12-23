import LLVM2Lean.Frontend.LLDef
import LLVM2Lean.Kit.Values.FloatLit
import LLVM2Lean.IR.Own.TopFrame
import LLVM2Lean.IR.Own.Concrete
import Std.Tactic.Do

/-!
# Tests of `LLVM2Lean.Kit.Values.FloatLit`

`llvm_lvcgen` steps through a `double` literal and a scalar `bitcast` of a `float` with no spec in
this file, over owned memory: each block from its innermost frame's block records, which the `ret`
frees, its triple applying at a concrete state.
-/

open Lean.Order Std.WP LLVM2Lean FVM LLVM2Lean.IR LLVMKit.Values

namespace LLVMKitTests.Values.FloatLit

ll_def litMod "target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"

define i64 @f() {
entry:
  %b = bitcast double -1.239000e+02 to i64
  ret i64 %b
}

define i32 @g(float noundef %x) {
entry:
  %b = bitcast float %x to i32
  ret i32 %b
}
"

/-! ## Over owned memory -/

section Own
variable {w : Who}
open FVM.Memory LLVM2Lean.IR.MemInst LLVM2Lean.IR.Own MProp

/-- A `double` literal is its bits, over owned memory. -/
theorem f_run (mdl : Module) (g : FnId) (call : CallTarget → M Ret) (bs : List BlockId)
    (lv : BlockId → Live) (D : DivPost Event) :
    LTriple stL (fnBody {} mdl call g litMod.f0 (0, #[])).run
      (fun _ s _ r => TopIs bs s.mem ∧ recsPt bs lv r)
      (fun v _ _ _ _ => v = .ok (.ret (.int 64 (.val 0xC05EF9999999999A#64))))
      (fun _ _ _ _ => False) D := by
  llvm_lvcgen specs [ltripleL_popFrame_top bs lv]

/-- A `bitcast` of a `float` argument is its bits, over owned memory. -/
theorem g_run (mdl : Module) (g : FnId) (x : BitVec 32) (call : CallTarget → M Ret)
    (bs : List BlockId) (lv : BlockId → Live) (D : DivPost Event) :
    LTriple stL (fnBody {} mdl call g litMod.f1 (0, #[.int 32 (.val x)])).run
      (fun _ s _ r => TopIs bs s.mem ∧ recsPt bs lv r)
      (fun v _ _ _ _ => v = .ok (.ret (.int 32 (.val x))))
      (fun _ _ _ _ => False) D := by
  llvm_lvcgen specs [ltripleL_popFrame_top bs lv]

/-- One frame pushed on the empty memory, owning no block. -/
def st1 : St := { mem := globalsMem [] 1 }

/-- `f_run` applies at `st1`. -/
example (call : CallTarget → M Ret) :
    Applies (f_run (w := w) litMod 0 call [] (fun _ => .alive) DivPost.total) st1 :=
  fun _ _ => ⟨globalsMem_wf _ _,
    own_mono (fun _ hr => ⟨⟨_, _, rfl, rfl⟩, by rw [recsPt_nil]; exact hr⟩) (own_emp _)⟩

/-- `g_run` applies at `st1`. -/
example (x : BitVec 32) (call : CallTarget → M Ret) :
    Applies (g_run (w := w) litMod 1 x call [] (fun _ => .alive) DivPost.total) st1 :=
  fun _ _ => ⟨globalsMem_wf _ _,
    own_mono (fun _ hr => ⟨⟨_, _, rfl, rfl⟩, by rw [recsPt_nil]; exact hr⟩) (own_emp _)⟩

end Own

end LLVMKitTests.Values.FloatLit
