import LLVM2Lean
import LLVM2Lean.Kit.Eval.Tactic
import LLVM2Lean.Frontend.LLDef

/-! # D-0041: a load or store through a function's address, LLVM2Lean's side (DIFFERENCES.md)

Programs `differences/D-0041.ll` (`load i8, ptr @f`, then `ret i32 0`) and `D-0041-b.ll`
(`store i64 0, ptr @f`, then `call @f`, `ret` its result). Form: whole program, as D-0043.

- LLVM2Lean's side is proved at the entry point `IR.runAt`, at `Orc.zero`, through the fuelled
  driver and `Exec.runAt_of_done`, evaluated in the kernel (`decide +kernel`):
  - D-0041.ll ends in UB "out-of-bounds access" (`D0041_llvm2lean`): `@f`'s code block is
    zero bytes long (`.func`, LLVM2Lean/IR/Memory/Mem.lean:1482-1487), so `Mem.check`'s bounds
    clause fails for the 1-byte load;
  - D-0041-b.ll ends in UB "store to read-only memory" (`D0041_llvm2lean_b`): the code block is
    read-only (`BlockMeta.readOnly`), which `Mem.check` tests before the bounds (:777).
  Each has a value mutation: the run's end is not the other UB, nor a return (`*_not_*`).
  This file proves `Orc.zero`; the recorded runs give the same results in det and seeds 1-8.
  D0041AllOracle.lean proves the UB for every oracle (`D0041_llvm2lean_all`, `_b_all`).
- Vellvm's side: Equiv/Differences/Vellvm/D0041.lean, `obs_D0041` (`ret 0`) and `obs_D0041_b`
  (`ret 7`).
-/

namespace Equiv.Differences.D0041
open LLVM2Lean FVM LLVM2Lean.IR

ll_def prog "target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"
define i32 @f() {
  ret i32 7
}
define i32 @main() {
  %b = load i8, ptr @f
  ret i32 0
}
"

ll_def progB "target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"
define i32 @f() {
  ret i32 7
}
define i32 @main() {
  store i64 0, ptr @f
  %r = call i32 @f()
  ret i32 %r
}
"

/-- `@main` is function 1 (`@f` is function 0). -/
abbrev mainFn : FnId := 1

/-- The UB reason of a finished run of the fuelled driver, if it ended in UB. -/
def whyOf : Exec.Halt Event MCfg MEnd × Unit → Option String
  | (.done _ (.error (.ub why), _), _) => some why
  | _ => none

theorem whyOf_some {r : Exec.Halt Event MCfg MEnd × Unit} {w : String} (h : whyOf r = some w) :
    ∃ out s, r = (.done out (.error (.ub w), s), ()) := by
  obtain ⟨h1, ⟨⟩⟩ := r
  cases h1 with
  | done out y =>
    obtain ⟨e, s⟩ := y
    cases e with
    | ok _ => simp [whyOf] at h
    | error o =>
      cases o with
      | ub why => simp only [whyOf, Option.some.injEq] at h; subst h; exact ⟨out, s, rfl⟩
      | _ => simp [whyOf] at h
  | _ => simp [whyOf] at h

set_option maxRecDepth 100000

theorem prog_run : whyOf (Exec.run {} prog (Exec.callSetup prog mainFn []) Orc.zero
    (fun _ _ _ => ()) 1000 ()) = some "out-of-bounds access" := by
  decide +kernel

/-- **LLVM2Lean**, D-0041.ll: the load through `@f` is UB (Vellvm reads its 8-byte slot and
returns 0). -/
theorem D0041_llvm2lean : ∃ evs s, runAt {} prog mainFn [] Orc.zero =
    .ret evs (.error (.ub "out-of-bounds access"), s) := by
  obtain ⟨out, s, hr⟩ := whyOf_some prog_run
  exact ⟨out.toList, s, Exec.runAt_of_done {} prog mainFn [] Orc.zero _ 1000 () () out _ hr⟩

/-- Mutation: the reason is not D-0041-b's. -/
theorem prog_not_ro : whyOf (Exec.run {} prog (Exec.callSetup prog mainFn []) Orc.zero
    (fun _ _ _ => ()) 1000 ()) ≠ some "store to read-only memory" := by
  rw [prog_run]; decide

theorem progB_run : whyOf (Exec.run {} progB (Exec.callSetup progB mainFn []) Orc.zero
    (fun _ _ _ => ()) 1000 ()) = some "store to read-only memory" := by
  decide +kernel

/-- **LLVM2Lean**, D-0041-b.ll: the store through `@f` is UB (Vellvm writes its slot, calls `@f`
and returns 7). -/
theorem D0041_llvm2lean_b : ∃ evs s, runAt {} progB mainFn [] Orc.zero =
    .ret evs (.error (.ub "store to read-only memory"), s) := by
  obtain ⟨out, s, hr⟩ := whyOf_some progB_run
  exact ⟨out.toList, s, Exec.runAt_of_done {} progB mainFn [] Orc.zero _ 1000 () () out _ hr⟩

/-- Mutation: the reason is not D-0041's. -/
theorem progB_not_oob : whyOf (Exec.run {} progB (Exec.callSetup progB mainFn []) Orc.zero
    (fun _ _ _ => ()) 1000 ()) ≠ some "out-of-bounds access" := by
  rw [progB_run]; decide

end Equiv.Differences.D0041
