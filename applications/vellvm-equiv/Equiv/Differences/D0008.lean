import LLVM2Lean
import LLVM2Lean.Kit.Eval.Tactic
import LLVM2Lean.Frontend.LLDef
import Equiv.Differences.MemKit

/-! # D-0008: a store to a `constant` global is defined in Vellvm, UB in LLVM2Lean (DIFFERENCES.md)

Program `differences/D-0008.ll`, comments removed and the target lines `ll_def` requires added
; the rest is unchanged. Form: whole program.

- LLVM2Lean's side is proved: at the entry point `IR.runAt`, at `Orc.zero`, the run is UB "store to
  read-only memory" (`D0008_llvm2lean`).
- Vellvm's side is proved by symbolic execution of `TopLevel.interpreter`: `obs_D0008`, `obs_D0008_align` (`Equiv/Differences/Vellvm/D0008.lean`, `Equiv/Differences/Vellvm/Variants.lean`).
-/

namespace Equiv.Differences.D0008
open LLVM2Lean FVM LLVM2Lean.IR Equiv.Differences.MemKit

-- The program.
ll_def prog "target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"
@c = constant i32 5
define i32 @main(i32 %argc, ptr %argv) {
  store i32 0, ptr @c
  %v = load i32, ptr @c
  ret i32 %v
}
"

set_option maxRecDepth 100000

/-- The run, evaluated in the kernel. -/
theorem prog_run : ubOf (Exec.run {} prog (Exec.callSetup prog 0 argsI32) (Orc.zero)
    (fun _ _ _ => ()) 1000 ()) = some "store to read-only memory" := by decide +kernel

/-- **LLVM2Lean**: UB "store to read-only memory" at the entry point. -/
theorem D0008_llvm2lean :
    ∃ evs s, runAt {} prog 0 argsI32 (Orc.zero) = .ret evs (.error (.ub "store to read-only memory"), s) :=
  runAt_ub prog_run

end Equiv.Differences.D0008
