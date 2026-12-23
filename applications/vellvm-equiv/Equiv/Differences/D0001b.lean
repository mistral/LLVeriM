import Equiv.Differences.D0001

/-! # D-0001-b: a returned callee's `alloca` passed to a `dereferenceable(4)` parameter (DIFFERENCES.md)

Program `differences/D-0001-b.ll`, with the target lines `ll_def` requires; the rest is
unchanged. Form: whole program, as for
D-0001 (`Equiv/Differences/D0001.lean`, whose `retOf`/`isUB` this file reuses).

- LLVM2Lean's side is proved: at the entry point `IR.runAt`, at `Orc.zero`, the program returns
  `i32 0` with no UB (`D0001b_llvm2lean`): `checkDerefBytes` accepts the dead block. The freed-block
  control (`D0001b_llvm2lean_free`: `malloc`, `free`, then the same call) is UB: the attribute's
  check does reject a freed block, so the difference is confined to dead stack objects.
- Vellvm's side is `Equiv.Sim.Examples.D0001b.obs_D0001b` (Equiv/Sim/Examples/D0001b.lean), with
  its rule-6 mutation `obs_D0001bNoAttr`.
-/

namespace Equiv.Differences.D0001
open LLVM2Lean FVM LLVM2Lean.IR

ll_def progB "target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"
define i32 @take_deref4(ptr dereferenceable(4) %p) {
  ret i32 0
}
define ptr @escape_local() {
  %p = alloca i32
  ret ptr %p
}
define i32 @main() {
  %p = call ptr @escape_local()
  %r = call i32 @take_deref4(ptr %p)
  ret i32 %r
}
"

-- The freed-block control: the same call on a `malloc`'d then `free`d block.
ll_def progBFree "target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"
declare ptr @malloc(i64)
declare void @free(ptr)
define i32 @take_deref4(ptr dereferenceable(4) %p) {
  ret i32 0
}
define i32 @main() {
  %p = call ptr @malloc(i64 4)
  call void @free(ptr %p)
  %r = call i32 @take_deref4(ptr %p)
  ret i32 %r
}
"

/-- `@main` is function 2 of `progB` (after `@take_deref4` and `@escape_local`). -/
abbrev mainFnB : FnId := 2
/-- `@main` is function 1 of `progBFree` (declarations are not functions of the module). -/
abbrev mainFnBFree : FnId := 1

set_option maxRecDepth 100000

/-- The run of `progB`, evaluated in the kernel. -/
theorem progB_run : retOf (Exec.run {} progB (Exec.callSetup progB mainFnB []) Orc.zero
    (fun _ _ _ => ()) 1000 ()) = some (.int 32 (.val 0#32)) := by decide +kernel

/-- The run of `progBFree`, evaluated in the kernel. -/
theorem progBFree_run : isUB (Exec.run {} progBFree (Exec.callSetup progBFree mainFnBFree [])
    Orc.zero (fun _ _ _ => ()) 1000 ()) = true := by decide +kernel

/-- **LLVM2Lean**: D-0001-b returns `i32 0`, no UB, at the entry point. -/
theorem D0001b_llvm2lean :
    ∃ evs s, runAt {} progB mainFnB [] Orc.zero = .ret evs (.ok (.ret (.int 32 (.val 0#32))), s) := by
  obtain ⟨out, s, hr⟩ := retOf_some progB_run
  exact ⟨out.toList, s, Exec.runAt_of_done {} progB mainFnB [] Orc.zero _ 1000 () () out _ hr⟩

/-- **LLVM2Lean**, the control: on a freed block the `dereferenceable(4)` check is UB. -/
theorem D0001b_llvm2lean_free :
    ∃ evs why s, runAt {} progBFree mainFnBFree [] Orc.zero = .ret evs (.error (.ub why), s) := by
  obtain ⟨out, why, s, hr⟩ := isUB_true progBFree_run
  exact ⟨out.toList, why, s,
    Exec.runAt_of_done {} progBFree mainFnBFree [] Orc.zero _ 1000 () () out _ hr⟩

end Equiv.Differences.D0001
