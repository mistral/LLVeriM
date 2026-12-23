import LLVM2Lean
import LLVM2Lean.Kit.Eval.Tactic
import LLVM2Lean.Frontend.LLDef

/-! # D-0010: a constant expression with `nsw` that overflows (DIFFERENCES.md)

Program `differences/D-0010.ll`, with the target lines `ll_def` requires; the rest is
unchanged. Form: whole program, as D-0001 and D-0034.
- LLVM2Lean's side is proved: at the entry point `IR.runAt`, at `Orc.zero`, the program returns
  `i32 1`: LLVM2Lean's front end folds `add nsw (i32 2147483647, i32 1)` the way LLVM's parser does,
  so the comparison is true and no `br` on poison happens. `br` makes no oracle choice.
- Vellvm's side (`obs_D0010`, UB "branching on poison"): `Equiv/Sim/Examples/D0010.lean`.
-/

namespace Equiv.Differences.D0010

open LLVM2Lean FVM LLVM2Lean.IR

ll_def prog "target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"
define i32 @main() {
entry:
  %c = icmp eq i32 add nsw (i32 2147483647, i32 1), -2147483648
  br i1 %c, label %yes, label %no
yes:
  ret i32 1
no:
  ret i32 2
}
"

/-- `@main`'s function id. -/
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
theorem prog_run : retOf (Exec.run {} prog (Exec.callSetup prog mainFn []) Orc.zero
    (fun _ _ _ => ()) 1000 ()) = some (.int 32 (.val 1)) := by decide +kernel

/-- **LLVM2Lean**: the program returns `i32 1` at the entry point (Vellvm: UB). -/
theorem D0010_llvm2lean :
    ∃ evs s, runAt {} prog mainFn [] Orc.zero = .ret evs (.ok (.ret (.int 32 (.val 1))), s) := by
  obtain ⟨out, s, hr⟩ := retOf_some prog_run
  exact ⟨out.toList, s, Exec.runAt_of_done {} prog mainFn [] Orc.zero _ 1000 () () out _ hr⟩

end Equiv.Differences.D0010
