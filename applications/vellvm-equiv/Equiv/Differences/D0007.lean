import LLVM2Lean
import LLVM2Lean.Kit.Eval.Tactic
import LLVM2Lean.Frontend.LLDef
import Equiv.Differences.MemKit

/-! # D-0007: `getelementptr inbounds` out of its object is not poison in Vellvm (DIFFERENCES.md)

Program `differences/D-0007.ll`, comments removed and the target lines `ll_def` requires added
; the rest is unchanged. Form: whole program.

- LLVM2Lean's side is proved: at the entry point `IR.runAt`, at `Orc.zero`, the run is UB "memory
  access through a poison pointer" (`D0007_llvm2lean`).
- Vellvm's side is proved by symbolic execution of `TopLevel.interpreter`: `obs_D0007` (`Equiv/Differences/Vellvm/D0007.lean`).
-/

namespace Equiv.Differences.D0007
open LLVM2Lean FVM LLVM2Lean.IR Equiv.Differences.MemKit

-- The program.
ll_def prog "target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"
define i32 @main() {
  %p = alloca [2 x i32]
  %q = getelementptr inbounds i32, ptr %p, i64 5
  %r = getelementptr inbounds i32, ptr %q, i64 -5
  store i32 3, ptr %r
  %v = load i32, ptr %r
  ret i32 %v
}
"

set_option maxRecDepth 100000

/-- The run, evaluated in the kernel. -/
theorem prog_run : ubOf (Exec.run {} prog (Exec.callSetup prog 0 []) (Orc.zero)
    (fun _ _ _ => ()) 1000 ()) = some "memory access through a poison pointer" := by decide +kernel

/-- **LLVM2Lean**: UB "memory access through a poison pointer" at the entry point. -/
theorem D0007_llvm2lean :
    ∃ evs s, runAt {} prog 0 [] (Orc.zero) = .ret evs (.error (.ub "memory access through a poison pointer"), s) :=
  runAt_ub prog_run

end Equiv.Differences.D0007
