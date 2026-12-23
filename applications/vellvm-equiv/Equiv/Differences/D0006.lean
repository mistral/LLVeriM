import LLVM2Lean
import LLVM2Lean.Kit.Eval.Tactic
import LLVM2Lean.Frontend.LLDef
import Equiv.Differences.MemKit

/-! # D-0006: `{i8, i128}` layout ignores the module's `target datalayout` in Vellvm (DIFFERENCES.md)

Program `differences/D-0006.ll`, comments removed and the target lines `ll_def` requires added
; the rest is unchanged. Form: whole program.

- LLVM2Lean's side is proved: at the entry point `IR.runAt`, at `Orc.zero`, the program returns 16 (the
  offset of the `i128` field), no UB (`D0006_llvm2lean`).
- Vellvm's side is proved by symbolic execution of `TopLevel.interpreter`: `obs_D0006` (`Equiv/Differences/Vellvm/D0006.lean`).
-/

namespace Equiv.Differences.D0006
open LLVM2Lean FVM LLVM2Lean.IR Equiv.Differences.MemKit

-- The program.
ll_def prog "target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"
define i32 @main(i32 %argc, ptr %argv) {
  %g = getelementptr {i8, i128}, ptr null, i64 0, i32 1
  %x = ptrtoint ptr %g to i64
  %r = trunc i64 %x to i32
  ret i32 %r
}
"

set_option maxRecDepth 100000

/-- The run, evaluated in the kernel. -/
theorem prog_run : retOf (Exec.run {} prog (Exec.callSetup prog 0 argsI32) (Orc.zero)
    (fun _ _ _ => ()) 1000 ()) = some (.int 32 (.val 16)) := by decide +kernel

/-- **LLVM2Lean**: the program returns 16, no UB, at the entry point. -/
theorem D0006_llvm2lean :
    ∃ evs s, runAt {} prog 0 argsI32 (Orc.zero) = .ret evs (.ok (.ret (.int 32 (.val 16))), s) :=
  runAt_ret prog_run

end Equiv.Differences.D0006
