import LLVM2Lean
import LLVM2Lean.Kit.Eval.Tactic
import LLVM2Lean.Frontend.LLDef
import Equiv.Differences.MemKit

/-! # D-0028: `llvm.lifetime.start`/`end` are not interpreted by Vellvm (scope) (DIFFERENCES.md)

Program `differences/D-0028.ll`, comments removed and the target lines `ll_def` requires added;
the rest is unchanged. Form: whole program.

- LLVM2Lean's side is proved: at the entry point `IR.runAt`, at `Orc.zero`, the program (load after
  `lifetime.end`) returns poison (`D0028_llvm2lean`), and the variant `store_after_end` (a store
  after `lifetime.end`) is UB "store to a stack object outside its lifetime"
  (`D0028_store_after_end`).
- Vellvm's side is proved by symbolic execution in `Equiv/Differences/Vellvm/D0028.lean`
  (`obs_D0028`): the run stops at the first `lifetime.start` call, an external call, so Vellvm
  makes no claim (`noClaim .vExternalCall`, class scope). For `store_after_end`
  (`differences/D-0028-b.ll`) the same holds: `obs_D0028_sae`.
-/

namespace Equiv.Differences.D0028
open LLVM2Lean FVM LLVM2Lean.IR Equiv.Differences.MemKit

-- The program.
ll_def prog "target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"
declare void @llvm.lifetime.start.p0(ptr captures(none))
declare void @llvm.lifetime.end.p0(ptr captures(none))
define i32 @main(i32 %argc, ptr %argv) {
  %p = alloca i32
  call void @llvm.lifetime.start.p0(ptr %p)
  store i32 5, ptr %p
  call void @llvm.lifetime.end.p0(ptr %p)
  %v = load i32, ptr %p
  ret i32 %v
}
"

-- Variant: a store after `lifetime.end` (a28s.ll; `differences/D-0028-b.ll`).
ll_def store_after_end "target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"
declare void @llvm.lifetime.start.p0(ptr captures(none))
declare void @llvm.lifetime.end.p0(ptr captures(none))
define i32 @main(i32 %argc, ptr %argv) {
  %p = alloca i32
  call void @llvm.lifetime.start.p0(ptr %p)
  store i32 5, ptr %p
  call void @llvm.lifetime.end.p0(ptr %p)
  store i32 6, ptr %p
  %v = load i32, ptr %p
  ret i32 %v
}
"

set_option maxRecDepth 100000

/-- The run, evaluated in the kernel. -/
theorem prog_run : retOf (Exec.run {} prog (Exec.callSetup prog 0 argsI32) (Orc.zero)
    (fun _ _ _ => ()) 1000 ()) = some (.int 32 .poison) := by decide +kernel

/-- **LLVM2Lean**: the program returns poison, no UB, at the entry point. -/
theorem D0028_llvm2lean :
    ∃ evs s, runAt {} prog 0 argsI32 (Orc.zero) = .ret evs (.ok (.ret (.int 32 .poison)), s) :=
  runAt_ret prog_run

/-- The run, evaluated in the kernel. -/
theorem sae_run : ubOf (Exec.run {} store_after_end (Exec.callSetup store_after_end 0 argsI32) (Orc.zero)
    (fun _ _ _ => ()) 1000 ()) = some "store to a stack object outside its lifetime" := by decide +kernel

/-- **LLVM2Lean**: a store after `lifetime.end` is UB at the entry point. -/
theorem D0028_store_after_end :
    ∃ evs s, runAt {} store_after_end 0 argsI32 (Orc.zero) = .ret evs (.error (.ub "store to a stack object outside its lifetime"), s) :=
  runAt_ub sae_run

end Equiv.Differences.D0028
