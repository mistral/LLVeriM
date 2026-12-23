import LLVM2Lean
import LLVM2Lean.Kit.Eval.Tactic
import LLVM2Lean.Frontend.LLDef

/-! # D-0013: a read before the write of an `initializes` argument (DIFFERENCES.md)

Program `differences/D-0013.ll`, with the target lines `ll_def` requires; the rest is
unchanged. Form: whole program, as D-0001 and D-0034.
- LLVM2Lean's side is proved: at the entry point `IR.runAt`, at `Orc.zero`, the program returns
  `i32 poison`: the callee reads its `initializes((0, 4))` argument before writing it. The control
  without `initializes` returns `i32 9`, Vellvm's value: the poison comes from the attribute alone.
  The program makes no oracle choice (llvm2lean-run: internal_choices 0).
- Vellvm's side (`obs_D0013`, `i32 9`) is in `Equiv/Sim/Examples/D0013.lean`.
-/

namespace Equiv.Differences.D0013

open LLVM2Lean FVM LLVM2Lean.IR

ll_def prog "target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"
define i32 @init_reads_first(ptr initializes((0, 4)) %p) {
  %v = load i32, ptr %p
  store i32 1, ptr %p
  ret i32 %v
}

define i32 @main() {
  %a = alloca i32
  store i32 9, ptr %a
  %v = call i32 @init_reads_first(ptr %a)
  ret i32 %v
}
"

-- The control.
ll_def progControl "target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"
define i32 @init_reads_first(ptr %p) {
  %v = load i32, ptr %p
  store i32 1, ptr %p
  ret i32 %v
}

define i32 @main() {
  %a = alloca i32
  store i32 9, ptr %a
  %v = call i32 @init_reads_first(ptr %a)
  ret i32 %v
}
"

/-- `@main`'s function id. -/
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
    (fun _ _ _ => ()) 1000 ()) = some (.int 32 .poison) := by decide +kernel

/-- **LLVM2Lean**: the program returns `i32 poison` (Vellvm: `i32 9`). -/
theorem D0013_llvm2lean :
    ∃ evs s, runAt {} prog mainFn [] Orc.zero = .ret evs (.ok (.ret (.int 32 .poison)), s) := by
  obtain ⟨out, s, hr⟩ := retOf_some prog_run
  exact ⟨out.toList, s, Exec.runAt_of_done {} prog mainFn [] Orc.zero _ 1000 () () out _ hr⟩

/-- The run of `progControl`, evaluated in the kernel. -/
theorem progControl_run : retOf (Exec.run {} progControl (Exec.callSetup progControl mainFn []) Orc.zero
    (fun _ _ _ => ()) 1000 ()) = some (.int 32 (.val 9)) := by decide +kernel

/-- **LLVM2Lean**, the control: without `initializes`, `i32 9`, Vellvm's value. -/
theorem D0013_llvm2lean_control :
    ∃ evs s, runAt {} progControl mainFn [] Orc.zero = .ret evs (.ok (.ret (.int 32 (.val 9))), s) := by
  obtain ⟨out, s, hr⟩ := retOf_some progControl_run
  exact ⟨out.toList, s, Exec.runAt_of_done {} progControl mainFn [] Orc.zero _ 1000 () () out _ hr⟩

end Equiv.Differences.D0013
