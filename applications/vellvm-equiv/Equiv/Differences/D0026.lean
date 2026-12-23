import LLVM2Lean
import LLVM2Lean.Kit.Eval.Tactic
import LLVM2Lean.Frontend.LLDef
import Equiv.Differences.MemKit

/-! # D-0026: `alloca` allocates the store size in Vellvm, the alloc size in LLVM2Lean (DIFFERENCES.md)

Program `differences/D-0026.ll`, comments removed and the target lines `ll_def` requires added
; the rest is unchanged. Form: whole program.

- LLVM2Lean's side is proved: at the entry point `IR.runAt`, at `Orc.zero`, the program (`alloca i24, i32 2`,
  store and load of element 1) returns 7, no UB (`D0026_llvm2lean`).
- Vellvm's side is proved by symbolic execution in `Equiv/Differences/Vellvm/D0026.lean`
  (`obs_D0026`, UB; `obs_D0026_b`, UB).
- D-0026-b (`differences/D-0026-b.ll`, the global case): LLVM2Lean's side is proved below,
  `D0026_b_llvm2lean` (`ret 7`), with the control `D0026_b_ctl` (`global i32`) and the mutation
  `progBOut_run`/`D0026_b_out` (byte 4 of the `i24` global: UB "out-of-bounds access").
-/

namespace Equiv.Differences.D0026
open LLVM2Lean FVM LLVM2Lean.IR Equiv.Differences.MemKit

-- The program.
ll_def prog "target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"
define i32 @main(i32 %argc, ptr %argv) {
  %p = alloca i24, i32 2
  %q = getelementptr i24, ptr %p, i64 1
  store i24 7, ptr %q
  %v = load i24, ptr %q
  %r = zext i24 %v to i32
  ret i32 %r
}
"

set_option maxRecDepth 100000

/-- The run, evaluated in the kernel. -/
theorem prog_run : retOf (Exec.run {} prog (Exec.callSetup prog 0 argsI32) (Orc.zero)
    (fun _ _ _ => ()) 1000 ()) = some (.int 32 (.val 7)) := by decide +kernel

/-- **LLVM2Lean**: the program returns 7, no UB, at the entry point. -/
theorem D0026_llvm2lean :
    ∃ evs s, runAt {} prog 0 argsI32 (Orc.zero) = .ret evs (.ok (.ret (.int 32 (.val 7))), s) :=
  runAt_ret prog_run

/-! ## D-0026-b: the global case (`differences/D-0026-b.ll`)

`@g = global i24 0`; a store and a load of byte 3. LLVM2Lean allocates the global's alloc size
(4 bytes), so byte 3 is inside and the program returns 7; Vellvm allocates the store size (3 bytes)
and gives UB (`Vellvm.D0026.obs_D0026_b`). -/

-- The program, comments removed and the target lines added.
ll_def progB "target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"
@g = global i24 0
define i32 @main() {
  %p = getelementptr i8, ptr @g, i64 3
  store i8 7, ptr %p
  %v = load i8, ptr %p
  %r = zext i8 %v to i32
  ret i32 %r
}
"

/-- The run, evaluated in the kernel. -/
theorem progB_run : retOf (Exec.run {} progB (Exec.callSetup progB 0 []) (Orc.zero)
    (fun _ _ _ => ()) 1000 ()) = some (.int 32 (.val 7)) := by decide +kernel

/-- **LLVM2Lean**: D-0026-b returns 7, no UB, at the entry point. -/
theorem D0026_b_llvm2lean :
    ∃ evs s, runAt {} progB 0 [] (Orc.zero) = .ret evs (.ok (.ret (.int 32 (.val 7))), s) :=
  runAt_ret progB_run

-- Control (`byte3_i32_ctl.ll`): `global i32`, where the store
-- size is 4 too; both sides return 7.
ll_def progBCtl "target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"
@g = global i32 0
define i32 @main() {
  %p = getelementptr i8, ptr @g, i64 3
  store i8 7, ptr %p
  %v = load i8, ptr %p
  %r = zext i8 %v to i32
  ret i32 %r
}
"

/-- **Control**: the `i32` global returns 7 as well. -/
theorem D0026_b_ctl :
    ∃ evs s, runAt {} progBCtl 0 [] (Orc.zero) = .ret evs (.ok (.ret (.int 32 (.val 7))), s) :=
  runAt_ret (by decide +kernel : retOf (Exec.run {} progBCtl (Exec.callSetup progBCtl 0 [])
    (Orc.zero) (fun _ _ _ => ()) 1000 ()) = some (.int 32 (.val 7)))

-- Mutation: byte 4, one past the alloc size of `i24`.
ll_def progBOut "target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"
@g = global i24 0
define i32 @main() {
  %p = getelementptr i8, ptr @g, i64 4
  store i8 7, ptr %p
  %v = load i8, ptr %p
  %r = zext i8 %v to i32
  ret i32 %r
}
"

/-- **Mutation**: byte 4 of the `i24` global is outside its 4-byte allocation, so LLVM2Lean does
not return 7. The store there is UB "out-of-bounds access", which is UB and not fuel exhaustion. The
bound that makes `D0026_b_llvm2lean` hold is the alloc size and nothing beyond it. -/
theorem progBOut_run : ubOf (Exec.run {} progBOut (Exec.callSetup progBOut 0 []) (Orc.zero)
    (fun _ _ _ => ()) 1000 ()) = some "out-of-bounds access" := by decide +kernel

/-- **LLVM2Lean** (mutation lifted): byte 4 of the `i24` global is UB at the entry point. -/
theorem D0026_b_out :
    ∃ evs s, runAt {} progBOut 0 [] (Orc.zero) = .ret evs (.error (.ub "out-of-bounds access"), s) :=
  runAt_ub progBOut_run

end Equiv.Differences.D0026
