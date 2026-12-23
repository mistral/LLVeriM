import LLVM2Lean
import LLVM2Lean.Kit.Eval.Tactic
import LLVM2Lean.Frontend.LLDef

/-! # D-0023: a `memory(none)` function that reads a global, LLVM2Lean's side (DIFFERENCES.md)

Program `differences/D-0023.ll` (comments dropped, target lines added as `ll_def` requires).
Form: whole program, as D-0043.

- LLVM2Lean's side, at the entry point `IR.runAt`, at `Orc.zero`, through the fuelled driver and
  `Exec.runAt_of_done`, evaluated in the kernel (`decide +kernel`):
  - D-0023.ll ends in UB "memory(...): the function reads memory its memory(...) gives the right none (LLVM reads such a function as reading nothing)" (`D0023_llvm2lean`); cause: the `memory(...)` check (LLVM2Lean/IR/Sem/State.lean:1825);
  - control, the same program without `memory(none)` on `@rd`: returns 2 (`D0023_llvm2lean_ctl`), the value Vellvm returns on
    D-0023.ll. So the UB comes from the one marker, and the reproducer is otherwise defined.
  Only `Orc.zero` is proved; the recorded runs give the same result in det and seeds 1-8.
- Vellvm's side: `Equiv.Differences.Vellvm.D0023.obs_D0023` (`ret 2`), Equiv/Differences/Vellvm/D0023.lean.
-/

namespace Equiv.Differences.D0023
open LLVM2Lean FVM LLVM2Lean.IR

ll_def prog "target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"
@g = global i32 0
define i32 @rd() noinline memory(none) {
  %v = load i32, ptr @g
  ret i32 %v
}
define i32 @main() {
  store i32 5, ptr @g
  %a = call i32 @rd()
  store i32 7, ptr @g
  %b = call i32 @rd()
  %s = sub i32 %b, %a
  ret i32 %s
}
"

ll_def progCtl "target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"
@g = global i32 0
define i32 @rd() noinline {
  %v = load i32, ptr @g
  ret i32 %v
}
define i32 @main() {
  store i32 5, ptr @g
  %a = call i32 @rd()
  store i32 7, ptr @g
  %b = call i32 @rd()
  %s = sub i32 %b, %a
  ret i32 %s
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
    (fun _ _ _ => ()) 1000 ()) = some "memory(...): the function reads memory its memory(...) gives the right none (LLVM reads such a function as reading nothing)" := by
  decide +kernel

/-- **LLVM2Lean**, D-0023.ll: UB (Vellvm returns 2). -/
theorem D0023_llvm2lean : ∃ evs s, runAt {} prog mainFn [] Orc.zero =
    .ret evs (.error (.ub "memory(...): the function reads memory its memory(...) gives the right none (LLVM reads such a function as reading nothing)"), s) := by
  obtain ⟨out, s, hr⟩ := whyOf_some prog_run
  exact ⟨out.toList, s, Exec.runAt_of_done {} prog mainFn [] Orc.zero _ 1000 () () out _ hr⟩

theorem progCtl_run : retOf (Exec.run {} progCtl (Exec.callSetup progCtl mainFn []) Orc.zero
    (fun _ _ _ => ()) 1000 ()) = some (.int 32 (.val 2)) := by decide +kernel

/-- **LLVM2Lean**, control (the same program without `memory(none)` on `@rd`): returns 2, as Vellvm does on D-0023.ll. -/
theorem D0023_llvm2lean_ctl : ∃ evs s, runAt {} progCtl mainFn [] Orc.zero =
    .ret evs (.ok (.ret (.int 32 (.val 2))), s) := by
  obtain ⟨out, s, hr⟩ := retOf_some progCtl_run
  exact ⟨out.toList, s, Exec.runAt_of_done {} progCtl mainFn [] Orc.zero _ 1000 () () out _ hr⟩

/-- Mutation: the reproducer does not return 2 in LLVM2Lean (it is UB). -/
theorem prog_not_ret : retOf (Exec.run {} prog (Exec.callSetup prog mainFn []) Orc.zero
    (fun _ _ _ => ()) 1000 ()) = none := by decide +kernel

end Equiv.Differences.D0023
