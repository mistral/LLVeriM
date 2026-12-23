import LLVM2Lean
import LLVM2Lean.Kit.Eval.Tactic
import LLVM2Lean.Frontend.LLDef
import Equiv.Differences.MemKit

/-! # D-0009: alignment is checked on Vellvm's one address, over every layout by LLVM2Lean (DIFFERENCES.md)

Program `differences/D-0009.ll`. Form: whole program.

- LLVM2Lean's side is proved: at the entry point `IR.runAt`, at `Orc.zero`, the run is UB "misaligned
  access" (`D0009_llvm2lean`). E3 (both-allowed): not reached, proved for every oracle in
  `D0009AllOracle.D0009_llvm2lean_all` (Equiv/Differences/D0009AllOracle.lean). At
  `Orc.ofList [0,0,32] []` the `alloca` is placed at Vellvm's address 32 (`D0009_addr`, on the probe
  `probe`, which returns the address: Vellvm in Lean gives `i32 32` on the same probe), and the
  program is still UB (`D0009_llvm2lean_at_vellvm_address`): LLVM2Lean checks the `align 8` load against the
  block's declared alignment over every layout (allowlist rule 4, LLVM2Lean/IR/Memory/Mem.lean:779),
  not against the one address; so no oracle reaches Vellvm's `ret 5` (`D0009_llvm2lean_all`).
- Vellvm's side is proved by symbolic execution of `TopLevel.interpreter`: `obs_D0009` (`Equiv/Differences/Vellvm/D0009.lean`).
-/

namespace Equiv.Differences.D0009
open LLVM2Lean FVM LLVM2Lean.IR Equiv.Differences.MemKit

-- The program.
ll_def prog "target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"
define i32 @main(i32 %argc, ptr %argv) {
  %p = alloca i32, align 4
  store i32 5, ptr %p, align 4
  %v = load i32, ptr %p, align 8
  ret i32 %v
}
"

-- The probe: the same `alloca`, its address returned.
ll_def probe "target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"
define i32 @main(i32 %argc, ptr %argv) {
  %p = alloca i32, align 4
  %i = ptrtoint ptr %p to i64
  %t = trunc i64 %i to i32
  ret i32 %t
}
"

set_option maxRecDepth 100000

/-- The run, evaluated in the kernel. -/
theorem prog_run : ubOf (Exec.run {} prog (Exec.callSetup prog 0 argsI32) (Orc.zero)
    (fun _ _ _ => ()) 1000 ()) = some "misaligned access" := by decide +kernel

/-- **LLVM2Lean**: UB "misaligned access" at the entry point, at `Orc.zero`. -/
theorem D0009_llvm2lean :
    ∃ evs s, runAt {} prog 0 argsI32 (Orc.zero) = .ret evs (.error (.ub "misaligned access"), s) :=
  runAt_ub prog_run

/-- The run, evaluated in the kernel. -/
theorem probe_run : retOf (Exec.run {} probe (Exec.callSetup probe 0 argsI32) (Orc.ofList [0,0,32] [])
    (fun _ _ _ => ()) 1000 ()) = some (.int 32 (.val 32)) := by decide +kernel

/-- At the oracle `[0,0,32]`, the `alloca` is at address 32, Vellvm's address. -/
theorem D0009_addr :
    ∃ evs s, runAt {} probe 0 argsI32 (Orc.ofList [0,0,32] []) = .ret evs (.ok (.ret (.int 32 (.val 32))), s) :=
  runAt_ret probe_run

/-- The run, evaluated in the kernel. -/
theorem prog_run32 : ubOf (Exec.run {} prog (Exec.callSetup prog 0 argsI32) (Orc.ofList [0,0,32] [])
    (fun _ _ _ => ()) 1000 ()) = some "misaligned access" := by decide +kernel

/-- At Vellvm's address the program is still UB in LLVM2Lean (one oracle; every oracle is
    `D0009AllOracle.D0009_llvm2lean_all`). -/
theorem D0009_llvm2lean_at_vellvm_address :
    ∃ evs s, runAt {} prog 0 argsI32 (Orc.ofList [0,0,32] []) = .ret evs (.error (.ub "misaligned access"), s) :=
  runAt_ub prog_run32

end Equiv.Differences.D0009
