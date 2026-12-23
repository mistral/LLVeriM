import LLVM2Lean
import LLVM2Lean.Kit.Eval.Tactic
import LLVM2Lean.Frontend.LLDef
import Equiv.Differences.MemKit

/-! # D-0002: a global's explicit `align` is dropped by Vellvm (DIFFERENCES.md)

Program `differences/D-0002.ll`, comments removed and the target lines `ll_def` requires added
; the rest is unchanged. Form: whole program.

- LLVM2Lean's side is proved: at the entry point `IR.runAt`, at `Orc.zero`, the `align 16` load of `@b`
  returns 7, no UB (`D0002_llvm2lean`).
- Vellvm's side is proved by symbolic execution of `TopLevel.interpreter`: `obs_D0002` (`Equiv/Differences/Vellvm/D0002.lean`).
-/

namespace Equiv.Differences.D0002
open LLVM2Lean FVM LLVM2Lean.IR Equiv.Differences.MemKit

-- The program.
ll_def prog "target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"
@a = global i8 1
@b = global i32 7, align 16
define i32 @main(i32 %argc, ptr %argv) {
  %v = load i32, ptr @b, align 16
  ret i32 %v
}
"

set_option maxRecDepth 100000

/-- The run, evaluated in the kernel. -/
theorem prog_run : retOf (Exec.run {} prog (Exec.callSetup prog 0 argsI32) (Orc.zero)
    (fun _ _ _ => ()) 1000 ()) = some (.int 32 (.val 7)) := by decide +kernel

/-- **LLVM2Lean**: the program returns 7, no UB, at the entry point. -/
theorem D0002_llvm2lean :
    ∃ evs s, runAt {} prog 0 argsI32 (Orc.zero) = .ret evs (.ok (.ret (.int 32 (.val 7))), s) :=
  runAt_ret prog_run

end Equiv.Differences.D0002
