import LLVM2Lean
import LLVM2Lean.Kit.Eval.Tactic
import LLVM2Lean.Frontend.LLDef
import Equiv.Differences.MemKit

/-! # D-0003: an access without `align` is not checked by Vellvm; LLVM2Lean checks the ABI alignment (DIFFERENCES.md)

Program `differences/D-0003.ll`, comments removed and the target lines `ll_def` requires added
; the rest is unchanged. Form: whole program.

- LLVM2Lean's side is proved: at the entry point `IR.runAt` (`@main` is function 1, `main(i64, i8**)`),
  at `Orc.zero`, the run is UB "misaligned access" (`D0003_llvm2lean`).
- Vellvm's side is proved by symbolic execution of `TopLevel.interpreter`: `obs_D0003` (`Equiv/Differences/Vellvm/D0003.lean`).
-/

namespace Equiv.Differences.D0003
open LLVM2Lean FVM LLVM2Lean.IR Equiv.Differences.MemKit

-- The program (Vellvm's tests/memory/memcasts.ll form).
ll_def prog "target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"
define i32 @casts() {
  %arr_ptr = alloca [2 x i32], align 8
  %i64_ptr = bitcast [2 x i32]* %arr_ptr to i64*
  store i64 4294967303, i64* %i64_ptr
  %ind1 = getelementptr [2 x i32], [2 x i32]* %arr_ptr, i32 0, i32 0
  %ind2 = getelementptr [2 x i32], [2 x i32]* %arr_ptr, i32 0, i32 1
  %v1 = load i32, i32* %ind1
  %v2 = load i32, i32* %ind2
  %sum = add i32 %v1, %v2
  %iptr = ptrtoint i64* %i64_ptr to i64
  %iptr2 = add i64 %iptr, 3
  %ptr = inttoptr i64 %iptr2 to i32*
  %v3 = load i32, i32* %ptr
  %sum2 = add i32 %sum, %v3
  ret i32 %sum2
}
define i32 @main(i64 %argc, i8** %arcv) {
  %1 = call i32 @casts()
  ret i32 %1
}
"

set_option maxRecDepth 100000

/-- The run, evaluated in the kernel. -/
theorem prog_run : ubOf (Exec.run {} prog (Exec.callSetup prog 1 argsI64) (Orc.zero)
    (fun _ _ _ => ()) 1000 ()) = some "misaligned access" := by decide +kernel

/-- **LLVM2Lean**: UB "misaligned access" at the entry point. -/
theorem D0003_llvm2lean :
    ∃ evs s, runAt {} prog 1 argsI64 (Orc.zero) = .ret evs (.error (.ub "misaligned access"), s) :=
  runAt_ub prog_run

end Equiv.Differences.D0003
