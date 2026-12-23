import LLVM2Lean
import LLVM2Lean.Kit.Eval.Tactic
import LLVM2Lean.Frontend.LLDef
import Equiv.Differences.MemKit

/-! # D-0027: the padding of a global's initialiser is poison in Vellvm, zero in LLVM2Lean (DIFFERENCES.md)

Program `differences/D-0027.ll`, comments removed and the target lines `ll_def` requires added
; the rest is unchanged. Form: whole program.

- LLVM2Lean's side is proved: at the entry point `IR.runAt`, at `Orc.zero`, the program (branch on the
  padding byte of `@g`) returns 0, no UB (`D0027_llvm2lean`). E3 (both-allowed): not applicable; the
  padding is not an oracle choice in LLVM2Lean, and Vellvm's outcome is UB.
- Vellvm's side is proved by symbolic execution of `TopLevel.interpreter`: `obs_D0027` (`Equiv/Differences/Vellvm/D0027.lean`).
-/

namespace Equiv.Differences.D0027
open LLVM2Lean FVM LLVM2Lean.IR Equiv.Differences.MemKit

-- The program.
ll_def prog "target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"
%s = type { i8, i32 }
@g = global %s { i8 1, i32 2 }
define i32 @main(i32 %argc, ptr %argv) {
  %q = getelementptr i8, ptr @g, i64 1
  %b = load i8, ptr %q
  %c = icmp eq i8 %b, 0
  br i1 %c, label %z, label %nz
z:
  ret i32 0
nz:
  ret i32 1
}
"

set_option maxRecDepth 100000

/-- The run, evaluated in the kernel. -/
theorem prog_run : retOf (Exec.run {} prog (Exec.callSetup prog 0 argsI32) (Orc.zero)
    (fun _ _ _ => ()) 1000 ()) = some (.int 32 (.val 0)) := by decide +kernel

/-- **LLVM2Lean**: the program returns 0, no UB, at the entry point. -/
theorem D0027_llvm2lean :
    ∃ evs s, runAt {} prog 0 argsI32 (Orc.zero) = .ret evs (.ok (.ret (.int 32 (.val 0))), s) :=
  runAt_ret prog_run

end Equiv.Differences.D0027
