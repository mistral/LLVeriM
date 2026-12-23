import LLVM2Lean
import LLVM2Lean.Kit.Eval.Tactic
import LLVM2Lean.Frontend.LLDef

/-! # D-0001: a load from a returned callee's `alloca` (DIFFERENCES.md)

Program `differences/D-0001.ll`, with the target lines `ll_def` requires; the rest is
unchanged. Form: whole program (first form).

- LLVM2Lean's side is proved: at the entry point `IR.runAt`, at `Orc.zero`, the program returns
  (`ret void`) with no UB, through the fuelled driver and `Exec.runAt_of_done`, evaluated in the
  kernel (`decide +kernel`). The store mutation is UB (`D0001_llvm2lean_store`): the difference is
  confined to loads.
- Vellvm's side is proved by symbolic execution of `TopLevel.interpreter`: `obs_D0001` (`Equiv/Sim/Examples/D0001.lean`).
-/

namespace Equiv.Differences.D0001
open LLVM2Lean FVM LLVM2Lean.IR

ll_def prog "target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"
define ptr @stack_object() {
  %alloc = alloca i32
  ret ptr %alloc
}
define void @main() {
  %alloc = call ptr @stack_object()
  %res = load i32, ptr %alloc
  ret void
}
"

-- The store mutation (corpus RUN line 1, loadstore_uaf.r0.ll).
ll_def progStore "target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"
define ptr @stack_object() {
  %alloc = alloca i32
  ret ptr %alloc
}
define void @main() {
  %alloc = call ptr @stack_object()
  store i32 0, ptr %alloc
  ret void
}
"

/-- `@main` is function 1 in both modules. -/
abbrev mainFn : FnId := 1

/-- The returned value of a finished run of the fuelled driver, if it returned. -/
def retOf : Exec.Halt Event MCfg MEnd × Unit → Option Val
  | (.done _ (.ok (.ret v), _), _) => some v
  | _ => none

/-- Whether a finished run of the fuelled driver ended in UB. -/
def isUB : Exec.Halt Event MCfg MEnd × Unit → Bool
  | (.done _ (.error (.ub _), _), _) => true
  | _ => false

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

theorem isUB_true {r : Exec.Halt Event MCfg MEnd × Unit} (h : isUB r = true) :
    ∃ out why s, r = (.done out (.error (.ub why), s), ()) := by
  obtain ⟨h1, ⟨⟩⟩ := r
  cases h1 with
  | done out y =>
    obtain ⟨e, s⟩ := y
    cases e with
    | ok _ => simp [isUB] at h
    | error o =>
      cases o with
      | ub why => exact ⟨out, why, s, rfl⟩
      | _ => simp [isUB] at h
  | _ => simp [isUB] at h

set_option maxRecDepth 100000

/-- The run of `prog`, evaluated in the kernel. -/
theorem prog_run : retOf (Exec.run {} prog (Exec.callSetup prog mainFn []) Orc.zero
    (fun _ _ _ => ()) 1000 ()) = some .unit := by decide +kernel

/-- The run of `progStore`, evaluated in the kernel. -/
theorem progStore_run : isUB (Exec.run {} progStore (Exec.callSetup progStore mainFn []) Orc.zero
    (fun _ _ _ => ()) 1000 ()) = true := by decide +kernel

/-- **LLVM2Lean**: the program returns (`ret void`), no UB, at the entry point. -/
theorem D0001_llvm2lean :
    ∃ evs s, runAt {} prog mainFn [] Orc.zero = .ret evs (.ok (.ret .unit), s) := by
  obtain ⟨out, s, hr⟩ := retOf_some prog_run
  exact ⟨out.toList, s, Exec.runAt_of_done {} prog mainFn [] Orc.zero _ 1000 () () out _ hr⟩

/-- **LLVM2Lean**, the boundary: the store mutation is UB, as LangRef requires. -/
theorem D0001_llvm2lean_store :
    ∃ evs why s, runAt {} progStore mainFn [] Orc.zero = .ret evs (.error (.ub why), s) := by
  obtain ⟨out, why, s, hr⟩ := isUB_true progStore_run
  exact ⟨out.toList, why, s, Exec.runAt_of_done {} progStore mainFn [] Orc.zero _ 1000 () () out _ hr⟩

end Equiv.Differences.D0001
