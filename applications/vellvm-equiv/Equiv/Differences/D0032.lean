import LLVM2Lean
import LLVM2Lean.Kit.Eval.Tactic
import LLVM2Lean.Frontend.LLDef

/-! # D-0032: a free during the call of a `nofreeobj` argument's object (DIFFERENCES.md)

Program `differences/D-0032.ll`, with the target lines `ll_def` requires; the rest is
unchanged. Form: whole program, as D-0001.

- LLVM2Lean's side is proved: at the entry point `IR.runAt`, at `Orc.zero`, the run ends in UB
  (the callee frees the object of its `ptr nofreeobj` argument through another pointer; LangRef c46feed:1595-1598), through the fuelled driver and `Exec.runAt_of_done`, evaluated in the kernel
  (`decide +kernel`). The control without the attribute returns `i32 7`
  (`D0032_llvm2lean_control`): the UB comes from the attribute alone.
- Vellvm's side is proved by symbolic execution of `TopLevel.interpreter`: `obs_D0032` (`Equiv/Sim/Examples/D0032.lean`).
-/

namespace Equiv.Differences.D0032
open LLVM2Lean FVM LLVM2Lean.IR

ll_def prog "target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"
declare ptr @malloc(i64)
declare void @free(ptr)

define void @nofreeobj_frees_other(ptr nofreeobj %p, ptr %q) {
  call void @free(ptr %q)
  ret void
}

define i32 @main() {
  %p = call ptr @malloc(i64 4)
  call void @nofreeobj_frees_other(ptr %p, ptr %p)
  ret i32 7
}
"

-- The control: the same program without `nofreeobj`.
ll_def progControl "target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"
declare ptr @malloc(i64)
declare void @free(ptr)

define void @nofreeobj_frees_other(ptr %p, ptr %q) {
  call void @free(ptr %q)
  ret void
}

define i32 @main() {
  %p = call ptr @malloc(i64 4)
  call void @nofreeobj_frees_other(ptr %p, ptr %p)
  ret i32 7
}
"

/-- `@main` is the last defined function, 1, in both modules. -/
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
theorem prog_run : isUB (Exec.run {} prog (Exec.callSetup prog mainFn []) Orc.zero
    (fun _ _ _ => ()) 1000 ()) = true := by decide +kernel

/-- The run of `progControl`, evaluated in the kernel. -/
theorem progControl_run : retOf (Exec.run {} progControl (Exec.callSetup progControl mainFn [])
    Orc.zero (fun _ _ _ => ()) 1000 ()) = some (.int 32 (.val 7)) := by decide +kernel

/-- **LLVM2Lean**: the program is UB at the entry point. -/
theorem D0032_llvm2lean :
    ∃ evs why s, runAt {} prog mainFn [] Orc.zero = .ret evs (.error (.ub why), s) := by
  obtain ⟨out, why, s, hr⟩ := isUB_true prog_run
  exact ⟨out.toList, why, s, Exec.runAt_of_done {} prog mainFn [] Orc.zero _ 1000 () () out _ hr⟩

/-- **LLVM2Lean**, the control: without `nofreeobj` the program returns `i32 7`, Vellvm's value. -/
theorem D0032_llvm2lean_control :
    ∃ evs s, runAt {} progControl mainFn [] Orc.zero = .ret evs (.ok (.ret (.int 32 (.val 7))), s) := by
  obtain ⟨out, s, hr⟩ := retOf_some progControl_run
  exact ⟨out.toList, s,
    Exec.runAt_of_done {} progControl mainFn [] Orc.zero _ 1000 () () out _ hr⟩

end Equiv.Differences.D0032
