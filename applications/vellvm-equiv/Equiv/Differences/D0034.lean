import LLVM2Lean
import LLVM2Lean.Kit.Eval.Tactic
import LLVM2Lean.Frontend.LLDef

/-! # D-0034: fast-math `nnan`/`ninf` with a NaN or infinite operand or result (DIFFERENCES.md)

Program `differences/D-0034.ll`, with the target lines `ll_def` requires; the rest is
unchanged. Form: whole program, as D-0001.

- LLVM2Lean's side is proved: at the entry point `IR.runAt`, at `Orc.zero`, the run ends in UB
  (`fcmp ninf` on an infinite operand is poison, LangRef c46feed:4474-4477, and `br` on poison is
  UB, :5550-5559), through the fuelled driver and `Exec.runAt_of_done`, evaluated in the kernel
  (`decide +kernel`). The control without the flag returns `i32 0` (`D0034_llvm2lean_control`):
  the UB comes from the flag alone.
- Vellvm's side is proved by symbolic execution of `TopLevel.interpreter`: `obs_D0034` (`Equiv/Sim/Examples/D0034.lean`).
-/

namespace Equiv.Differences.D0034
open LLVM2Lean FVM LLVM2Lean.IR

ll_def prog "target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"
define i32 @main() {
entry:
  %c = fcmp ninf ueq float 0x47EFFFFFE0000000, 0xFFF0000000000000
  br i1 %c, label %yes, label %no
yes:
  ret i32 1
no:
  ret i32 0
}
"

-- The control: the same program without `ninf`.
ll_def progControl "target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"
define i32 @main() {
entry:
  %c = fcmp ueq float 0x47EFFFFFE0000000, 0xFFF0000000000000
  br i1 %c, label %yes, label %no
yes:
  ret i32 1
no:
  ret i32 0
}
"

/-- `@main` is the only function, 0. -/
abbrev mainFn : FnId := 0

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
    Orc.zero (fun _ _ _ => ()) 1000 ()) = some (.int 32 (.val 0)) := by decide +kernel

/-- **LLVM2Lean**: the program is UB at the entry point. It is stated at `Orc.zero`, but `fcmp` and
`br` make no oracle choice, so the result is the same for every oracle. -/
theorem D0034_llvm2lean :
    ∃ evs why s, runAt {} prog mainFn [] Orc.zero = .ret evs (.error (.ub why), s) := by
  obtain ⟨out, why, s, hr⟩ := isUB_true prog_run
  exact ⟨out.toList, why, s, Exec.runAt_of_done {} prog mainFn [] Orc.zero _ 1000 () () out _ hr⟩

/-- **LLVM2Lean**, the control: without `ninf` the program returns `i32 0`, Vellvm's value. -/
theorem D0034_llvm2lean_control :
    ∃ evs s, runAt {} progControl mainFn [] Orc.zero = .ret evs (.ok (.ret (.int 32 (.val 0))), s) := by
  obtain ⟨out, s, hr⟩ := retOf_some progControl_run
  exact ⟨out.toList, s,
    Exec.runAt_of_done {} progControl mainFn [] Orc.zero _ 1000 () () out _ hr⟩

end Equiv.Differences.D0034
