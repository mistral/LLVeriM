import LLVM2Lean
import LLVM2Lean.Kit.Eval.Tactic
import LLVM2Lean.Frontend.LLDef
import Equiv.Differences.MemKit

/-! # D-0005: two `malloc(0)` return the same pointer in Vellvm, distinct ones in LLVM2Lean (DIFFERENCES.md)

Program `differences/D-0005.ll`, comments removed and the target lines `ll_def` requires added
; the rest is unchanged. Form: whole program.

- LLVM2Lean's side is proved: at the entry point `IR.runAt`, at `Orc.zero`, the program returns 0 (the
  two pointers distinct and non-null), no UB (`D0005_llvm2lean`).
- Vellvm's side is proved by symbolic execution of `TopLevel.interpreter`: `obs_D0005` (`Equiv/Differences/Vellvm/D0005.lean`).
-/

namespace Equiv.Differences.D0005
open LLVM2Lean FVM LLVM2Lean.IR Equiv.Differences.MemKit

-- The program.
ll_def prog "target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"
declare ptr @malloc(i64)
define i32 @main(i32 %argc, ptr %argv) {
  %p = call ptr @malloc(i64 0)
  %q = call ptr @malloc(i64 0)
  %c = icmp eq ptr %p, %q
  %z = zext i1 %c to i32
  %n = icmp eq ptr %p, null
  %nz = zext i1 %n to i32
  %nz2 = mul i32 %nz, 2
  %r = add i32 %z, %nz2
  ret i32 %r
}
"

set_option maxRecDepth 100000

/-- The run, evaluated in the kernel. -/
theorem prog_run : retOf (Exec.run {} prog (Exec.callSetup prog 0 argsI32) (Orc.zero)
    (fun _ _ _ => ()) 1000 ()) = some (.int 32 (.val 0)) := by decide +kernel

/-- **LLVM2Lean**: the program returns 0, no UB, at the entry point. -/
theorem D0005_llvm2lean :
    ∃ evs s, runAt {} prog 0 argsI32 (Orc.zero) = .ret evs (.ok (.ret (.int 32 (.val 0))), s) :=
  runAt_ret prog_run

end Equiv.Differences.D0005
