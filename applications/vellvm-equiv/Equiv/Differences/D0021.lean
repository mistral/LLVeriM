import LLVM2Lean
import LLVM2Lean.Kit.Eval.Tactic
import LLVM2Lean.Frontend.LLDef

/-! # D-0021: a `tail` callee that reads its caller's `alloca`, LLVM2Lean's side (DIFFERENCES.md)

Program `differences/D-0021.ll` (comments dropped, target lines added as `ll_def` requires).
Form: whole program, as D-0043.

- LLVM2Lean's side, at the entry point `IR.runAt`, at `Orc.zero`, through the fuelled driver and
  `Exec.runAt_of_done`, evaluated in the kernel (`decide +kernel`):
  - D-0021.ll ends in UB "load from a caller's alloca during a tail call (LLVM reads the call as not accessing it)" (`D0021_llvm2lean`); cause: `Mem.tailAllocaMsg` (LLVM2Lean/IR/Memory/Mem.lean:751, used at :780, :796);
  - control, the same call without `tail`: returns 42 (`D0021_llvm2lean_ctl`), the value Vellvm returns on
    D-0021.ll. So the UB comes from the one marker, and the reproducer is otherwise defined.
  Only `Orc.zero` is proved; the recorded runs give the same result in det and seeds 1-8.
- Vellvm's side: `Equiv.Differences.Vellvm.D0021.obs_D0021` (`ret 42`), Equiv/Differences/Vellvm/D0021.lean.
-/

namespace Equiv.Differences.D0021
open LLVM2Lean FVM LLVM2Lean.IR

ll_def prog "target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"
define i32 @g(ptr %p) noinline {
  %v = load i32, ptr %p
  ret i32 %v
}
define i32 @main() {
  %a = alloca i32
  store i32 42, ptr %a
  %r = tail call i32 @g(ptr %a)
  ret i32 %r
}
"

ll_def progCtl "target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"
define i32 @g(ptr %p) noinline {
  %v = load i32, ptr %p
  ret i32 %v
}
define i32 @main() {
  %a = alloca i32
  store i32 42, ptr %a
  %r = call i32 @g(ptr %a)
  ret i32 %r
}
"

/-- `@main` is function 1 (function 0 is the callee). -/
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
    (fun _ _ _ => ()) 1000 ()) = some "load from a caller's alloca during a tail call (LLVM reads the call as not accessing it)" := by
  decide +kernel

/-- **LLVM2Lean**, D-0021.ll: UB (Vellvm returns 42). -/
theorem D0021_llvm2lean : ∃ evs s, runAt {} prog mainFn [] Orc.zero =
    .ret evs (.error (.ub "load from a caller's alloca during a tail call (LLVM reads the call as not accessing it)"), s) := by
  obtain ⟨out, s, hr⟩ := whyOf_some prog_run
  exact ⟨out.toList, s, Exec.runAt_of_done {} prog mainFn [] Orc.zero _ 1000 () () out _ hr⟩

theorem progCtl_run : retOf (Exec.run {} progCtl (Exec.callSetup progCtl mainFn []) Orc.zero
    (fun _ _ _ => ()) 1000 ()) = some (.int 32 (.val 42)) := by decide +kernel

/-- **LLVM2Lean**, control (the same call without `tail`): returns 42, as Vellvm does on D-0021.ll. -/
theorem D0021_llvm2lean_ctl : ∃ evs s, runAt {} progCtl mainFn [] Orc.zero =
    .ret evs (.ok (.ret (.int 32 (.val 42))), s) := by
  obtain ⟨out, s, hr⟩ := retOf_some progCtl_run
  exact ⟨out.toList, s, Exec.runAt_of_done {} progCtl mainFn [] Orc.zero _ 1000 () () out _ hr⟩

/-- Mutation: the reproducer does not return 42 in LLVM2Lean (it is UB). -/
theorem prog_not_ret : retOf (Exec.run {} prog (Exec.callSetup prog mainFn []) Orc.zero
    (fun _ _ _ => ()) 1000 ()) = none := by decide +kernel

end Equiv.Differences.D0021
