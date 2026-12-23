import LLVM2Lean
import LLVM2Lean.Kit.Eval.Tactic
import LLVM2Lean.Frontend.LLDef

/-! # D-0022: a defined function's `noalias` result into a global the caller sees, LLVM2Lean's side (DIFFERENCES.md)

Program `differences/D-0022.ll` (comments dropped, target lines added as `ll_def` requires).
Form: whole program, as D-0043.

- LLVM2Lean's side, at the entry point `IR.runAt`, at
  `Orc.zero`, through the fuelled driver and `Exec.runAt_of_done`, evaluated in the kernel
  (`decide +kernel`):
  - D-0022.ll ends in `unsupported` "noalias on a defined function's result: a non-null result (no
    consequence in LangRef)" (`D0022_llvm2lean`): LLVM2Lean makes no claim, so the entry is `scope`.
    Cause: `CalleeLate.why?` (LLVM2Lean/IR/Sem/Step.lean:640-656, message :654), read by
    `callResult` (:689-699); docs Readings.lean:886-924 ("noalias results into storage the caller
    knows", `unsupported` until a later release models it).
    Up to llvm2lean v0.3.1 the same run ended in UB ("... a pointer into a global, which LLVM
    reads as a new object (isNoAliasCall)"), the named step-2 reading that this file proved then.
  - control, the same program without `noalias` on `@f`'s result: returns 2 (`D0022_llvm2lean_ctl`),
    the value Vellvm returns on D-0022.ll. So the refusal comes from the one marker, and the
    reproducer is otherwise defined.
  Only `Orc.zero` is proved; the recorded runs give the same result in det and seeds 1-8.
- Vellvm's side: `Equiv.Differences.Vellvm.D0022.obs_D0022` (`ret 2`), Equiv/Differences/Vellvm/D0022.lean.
-/

namespace Equiv.Differences.D0022
open LLVM2Lean FVM LLVM2Lean.IR

ll_def prog "target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"
@g = global i32 0
define noalias ptr @f() noinline {
  ret ptr @g
}
define i32 @main() {
  %p = call ptr @f()
  store i32 1, ptr @g
  store i32 2, ptr %p
  %v = load i32, ptr @g
  ret i32 %v
}
"

ll_def progCtl "target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"
@g = global i32 0
define ptr @f() noinline {
  ret ptr @g
}
define i32 @main() {
  %p = call ptr @f()
  store i32 1, ptr @g
  store i32 2, ptr %p
  %v = load i32, ptr @g
  ret i32 %v
}
"

/-- `@main` is function 1 (function 0 is the callee). -/
abbrev mainFn : FnId := 1

/-- The `unsupported` reason of a finished run of the fuelled driver, if it ended in `unsupported`. -/
def whyUnsOf : Exec.Halt Event MCfg MEnd × Unit → Option String
  | (.done _ (.error (.unsupported why), _), _) => some why
  | _ => none

theorem whyUnsOf_some {r : Exec.Halt Event MCfg MEnd × Unit} {w : String} (h : whyUnsOf r = some w) :
    ∃ out s, r = (.done out (.error (.unsupported w), s), ()) := by
  obtain ⟨h1, ⟨⟩⟩ := r
  cases h1 with
  | done out y =>
    obtain ⟨e, s⟩ := y
    cases e with
    | ok _ => simp [whyUnsOf] at h
    | error o =>
      cases o with
      | unsupported why => simp only [whyUnsOf, Option.some.injEq] at h; subst h; exact ⟨out, s, rfl⟩
      | _ => simp [whyUnsOf] at h
  | _ => simp [whyUnsOf] at h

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

/-- LLVM2Lean's message for a non-null `noalias` result of a definition (`CalleeLate.why?`). -/
def msg : String := "noalias on a defined function's result: a non-null result (no consequence in LangRef)"

theorem prog_run : whyUnsOf (Exec.run {} prog (Exec.callSetup prog mainFn []) Orc.zero
    (fun _ _ _ => ()) 1000 ()) = some msg := by
  decide +kernel

/-- **LLVM2Lean**, D-0022.ll: `unsupported`, no claim (Vellvm returns 2). -/
theorem D0022_llvm2lean : ∃ evs s, runAt {} prog mainFn [] Orc.zero =
    .ret evs (.error (.unsupported msg), s) := by
  obtain ⟨out, s, hr⟩ := whyUnsOf_some prog_run
  exact ⟨out.toList, s, Exec.runAt_of_done {} prog mainFn [] Orc.zero _ 1000 () () out _ hr⟩

theorem progCtl_run : retOf (Exec.run {} progCtl (Exec.callSetup progCtl mainFn []) Orc.zero
    (fun _ _ _ => ()) 1000 ()) = some (.int 32 (.val 2)) := by decide +kernel

/-- **LLVM2Lean**, control (the same program without `noalias` on `@f`'s result): returns 2, as Vellvm does on D-0022.ll. -/
theorem D0022_llvm2lean_ctl : ∃ evs s, runAt {} progCtl mainFn [] Orc.zero =
    .ret evs (.ok (.ret (.int 32 (.val 2))), s) := by
  obtain ⟨out, s, hr⟩ := retOf_some progCtl_run
  exact ⟨out.toList, s, Exec.runAt_of_done {} progCtl mainFn [] Orc.zero _ 1000 () () out _ hr⟩

/-- Mutation: the reproducer does not return 2 in LLVM2Lean (it is `unsupported`). -/
theorem prog_not_ret : retOf (Exec.run {} prog (Exec.callSetup prog mainFn []) Orc.zero
    (fun _ _ _ => ()) 1000 ()) = none := by decide +kernel

end Equiv.Differences.D0022
