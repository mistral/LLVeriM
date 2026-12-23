import LLVM2Lean
import LLVM2Lean.Kit.Eval.Tactic
import LLVM2Lean.Frontend.LLDef

/-! # D-0042: `free` of a pointer that is not the start of a live `malloc` block (DIFFERENCES.md)

Programs `differences/D-0042.ll` (`free(p + 16)` where a second `malloc(16)` block starts),
and `dfree_direct.ll` and the control `free_start.ll`, with the target lines `ll_def` requires
added. Form: whole program, as D-0001.

- LLVM2Lean's side is proved at the entry point `IR.runAt`, at `Orc.zero`, through the fuelled
  driver and `Exec.runAt_of_done`, evaluated in the kernel (`decide +kernel`):
  - D-0042.ll ends in UB "free of a pointer that is not the start of its block"
    (`D0042_llvm2lean`): `Mem.free` looks the pointer up by its provenance
    and requires offset 0 (LLVM2Lean/IR/Memory/Mem.lean:1312-1324);
  - dfree_direct.ll ends in UB "double free" (`D0042_llvm2lean_dfree`);
  - the control returns 0 (`D0042_llvm2lean_start`).
  Only `Orc.zero` is proved; the recorded runs give the same results in det and seeds 1-8.
- Vellvm's side is proved by symbolic execution of `TopLevel.interpreter`: `obs_D0042`, `obs_D0042_free_oob16`, `obs_D0042_dfree`, `obs_D0042_dfree_direct`
  (`Equiv/Differences/Vellvm/D0042.lean`).
-/

namespace Equiv.Differences.D0042
open LLVM2Lean FVM LLVM2Lean.IR

ll_def prog "target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"
declare ptr @malloc(i64)
declare void @free(ptr)
define i32 @main() {
  %p = call ptr @malloc(i64 16)
  %q = call ptr @malloc(i64 16)
  %r = getelementptr i8, ptr %p, i64 16
  call void @free(ptr %r)
  ret i32 1
}
"

ll_def progDfree "target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"
declare ptr @malloc(i64)
declare void @free(ptr)
define i32 @main() {
  %p = call ptr @malloc(i64 16)
  call void @free(ptr %p)
  %q = call ptr @malloc(i64 16)
  call void @free(ptr %p)
  ret i32 1
}
"

ll_def progStart "target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"
declare ptr @malloc(i64)
declare void @free(ptr)
define i32 @main() {
  %p = call ptr @malloc(i64 16)
  %q = call ptr @malloc(i64 16)
  call void @free(ptr %q)
  call void @free(ptr %p)
  ret i32 0
}
"

/-- `@main` is function 0 (the declarations of `@malloc` and `@free` are not function bodies). -/
abbrev mainFn : FnId := 0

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

/-- The returned value of a finished run of the fuelled driver, if it returned. -/
def retOf : Exec.Halt Event MCfg MEnd × Unit → Option Val
  | (.done _ (.ok (.ret v), _), _) => some v
  | _ => none

theorem retOf_some {r : Exec.Halt Event MCfg MEnd × Unit} {v : Val} (h : retOf r = some v) :
    ∃ out s, r = (.done out (.ok (.ret v), s), ()) := by
  obtain ⟨h1, ⟨⟩⟩ := r
  cases h1 with
  | done out y =>
    obtain ⟨e, s⟩ := y
    cases e with
    | ok rr =>
      cases rr with
      | ret w => simp only [retOf, Option.some.injEq] at h; subst h; exact ⟨out, s, rfl⟩
      | _ => simp [retOf] at h
    | error _ => simp [retOf] at h
  | _ => simp [retOf] at h

set_option maxRecDepth 100000

theorem prog_run : whyOf (Exec.run {} prog (Exec.callSetup prog mainFn []) Orc.zero
    (fun _ _ _ => ()) 1000 ()) = some "free of a pointer that is not the start of its block" := by
  decide +kernel

/-- **LLVM2Lean**, D-0042.ll: `free(p + 16)` is UB, although a block starts at that address
(Vellvm frees it and returns 1). -/
theorem D0042_llvm2lean : ∃ evs s, runAt {} prog mainFn [] Orc.zero =
    .ret evs (.error (.ub "free of a pointer that is not the start of its block"), s) := by
  obtain ⟨out, s, hr⟩ := whyOf_some prog_run
  exact ⟨out.toList, s, Exec.runAt_of_done {} prog mainFn [] Orc.zero _ 1000 () () out _ hr⟩

theorem progDfree_run : whyOf (Exec.run {} progDfree (Exec.callSetup progDfree mainFn []) Orc.zero
    (fun _ _ _ => ()) 1000 ()) = some "double free" := by decide +kernel

/-- **LLVM2Lean**, dfree_direct.ll: the second `free(p)` is a double free, wherever the second
`malloc` put its block (Vellvm reuses `p`'s address for it, frees it, and returns 1). -/
theorem D0042_llvm2lean_dfree : ∃ evs s, runAt {} progDfree mainFn [] Orc.zero =
    .ret evs (.error (.ub "double free"), s) := by
  obtain ⟨out, s, hr⟩ := whyOf_some progDfree_run
  exact ⟨out.toList, s, Exec.runAt_of_done {} progDfree mainFn [] Orc.zero _ 1000 () () out _ hr⟩

theorem progStart_run : retOf (Exec.run {} progStart (Exec.callSetup progStart mainFn []) Orc.zero
    (fun _ _ _ => ()) 1000 ()) = some (.int 32 (.val 0)) := by decide +kernel

/-- **LLVM2Lean**, control free_start.ll: freeing both blocks at their starts returns 0, as in
Vellvm. -/
theorem D0042_llvm2lean_start : ∃ evs s, runAt {} progStart mainFn [] Orc.zero =
    .ret evs (.ok (.ret (.int 32 (.val 0))), s) := by
  obtain ⟨out, s, hr⟩ := retOf_some progStart_run
  exact ⟨out.toList, s, Exec.runAt_of_done {} progStart mainFn [] Orc.zero _ 1000 () () out _ hr⟩

end Equiv.Differences.D0042
