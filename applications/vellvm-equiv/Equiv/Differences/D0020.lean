import LLVM2Lean
import LLVM2Lean.Kit.Eval.Tactic
import LLVM2Lean.Frontend.LLDef
import Equiv.Differences.MemKit

/-! # D-0020: values computed from addresses differ; E3 reached (DIFFERENCES.md)

Program `differences/D-0020.ll`, comments removed and the target lines `ll_def` requires added
; the rest is unchanged. Form: whole program.

- LLVM2Lean's side is proved: at the entry point `IR.runAt`, at `Orc.zero`, the program returns 48
  (`D0020_llvm2lean`); at the oracle `Orc.ofList [0,0,44] []` (`--oracle-list 0,0,44`) it returns
  44, Vellvm's value (`D0020_e3`: E3 reached). The same for bench ptr_cmp_objects.O0 (`pco`):
  1 at `Orc.zero`, 3 (Vellvm's value) at `Orc.ofList [0,0,0,0,0,0,4096,4100] []`.
- Vellvm's side is proved by symbolic execution of `TopLevel.interpreter`: `obs_D0020` (`Equiv/Differences/Vellvm/D0020.lean`).
-/

namespace Equiv.Differences.D0020
open LLVM2Lean FVM LLVM2Lean.IR Equiv.Differences.MemKit

-- The program.
ll_def prog "target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"
define i32 @main() {
entry:
  %p = alloca i32
  %i = ptrtoint ptr %p to i64
  %t = trunc i64 %i to i32
  ret i32 %t
}
"

-- bench ptr_cmp_objects.O0 (llvm2lean bench/cases/f2/ll), comments, metadata and attributes removed.
ll_def pco "target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"
define dso_local i32 @before(ptr %p, ptr %q) {
entry:
  %cmp = icmp ult ptr %p, %q
  %conv = zext i1 %cmp to i32
  ret i32 %conv
}
define dso_local i32 @adjacent(ptr %p, ptr %q) {
entry:
  %add.ptr = getelementptr inbounds i32, ptr %p, i64 1
  %cmp = icmp eq ptr %add.ptr, %q
  %conv = zext i1 %cmp to i32
  ret i32 %conv
}
define dso_local i32 @main() {
entry:
  %a = alloca i32, align 4
  %b = alloca i32, align 4
  store i32 1, ptr %a, align 4
  store i32 2, ptr %b, align 4
  %call = call i32 @before(ptr %a, ptr %b)
  %call1 = call i32 @adjacent(ptr %a, ptr %b)
  %mul = mul nsw i32 2, %call1
  %add = add nsw i32 %call, %mul
  ret i32 %add
}
"

set_option maxRecDepth 100000

/-- The run, evaluated in the kernel. -/
theorem prog_run : retOf (Exec.run {} prog (Exec.callSetup prog 0 []) (Orc.zero)
    (fun _ _ _ => ()) 1000 ()) = some (.int 32 (.val 48)) := by decide +kernel

/-- **LLVM2Lean** at `Orc.zero`: the program returns 48. -/
theorem D0020_llvm2lean :
    ∃ evs s, runAt {} prog 0 [] (Orc.zero) = .ret evs (.ok (.ret (.int 32 (.val 48))), s) :=
  runAt_ret prog_run

/-- The run, evaluated in the kernel. -/
theorem prog_run44 : retOf (Exec.run {} prog (Exec.callSetup prog 0 []) (Orc.ofList [0,0,44] [])
    (fun _ _ _ => ()) 1000 ()) = some (.int 32 (.val 44)) := by decide +kernel

/-- **E3**: at the oracle `[0,0,44]` LLVM2Lean returns 44, Vellvm's value. -/
theorem D0020_e3 :
    ∃ evs s, runAt {} prog 0 [] (Orc.ofList [0,0,44] []) = .ret evs (.ok (.ret (.int 32 (.val 44))), s) :=
  runAt_ret prog_run44

/-- The run, evaluated in the kernel. -/
theorem pco_run : retOf (Exec.run {} pco (Exec.callSetup pco 2 []) (Orc.zero)
    (fun _ _ _ => ()) 1000 ()) = some (.int 32 (.val 1)) := by decide +kernel

/-- **LLVM2Lean** at `Orc.zero`: ptr_cmp_objects returns 1. -/
theorem D0020_pco_llvm2lean :
    ∃ evs s, runAt {} pco 2 [] (Orc.zero) = .ret evs (.ok (.ret (.int 32 (.val 1))), s) :=
  runAt_ret pco_run

/-- The run, evaluated in the kernel. -/
theorem pco_run3 : retOf (Exec.run {} pco (Exec.callSetup pco 2 []) (Orc.ofList [0,0,0,0,0,0,4096,4100] [])
    (fun _ _ _ => ()) 1000 ()) = some (.int 32 (.val 3)) := by decide +kernel

/-- **E3**: at the oracle `[0,0,0,0,0,0,4096,4100]` ptr_cmp_objects returns 3, Vellvm's value. -/
theorem D0020_pco_e3 :
    ∃ evs s, runAt {} pco 2 [] (Orc.ofList [0,0,0,0,0,0,4096,4100] []) = .ret evs (.ok (.ret (.int 32 (.val 3))), s) :=
  runAt_ret pco_run3

end Equiv.Differences.D0020
