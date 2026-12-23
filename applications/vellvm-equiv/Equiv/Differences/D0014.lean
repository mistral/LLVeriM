import LLVM2Lean
import LLVM2Lean.Kit.Eval.Tactic
import LLVM2Lean.Frontend.LLDef

/-! # D-0014: `byval`: a hidden copy of the pointee (DIFFERENCES.md)

Program `differences/D-0014.ll`, with the target lines `ll_def` requires; the rest is
unchanged (comments dropped). Form: whole program, as D-0001.

- LLVM2Lean's side is proved: at the entry point `IR.runAt`, at `Orc.zero`, the run ends in
  UB: the hidden copy from `null` reads the null pointer (LangRef c46feed:1361-1378). Through the fuelled driver and `Exec.runAt_of_done`, evaluated in the kernel
  (`decide +kernel`).
- Vellvm's side is proved by symbolic execution of `TopLevel.interpreter`: `obs_D0014` (`Equiv/Sim/Examples/D0014.lean`).
-/

namespace Equiv.Differences.D0014
open LLVM2Lean FVM LLVM2Lean.IR

ll_def prog "target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"
define void @callee(ptr byval(i32) %p) {
  ret void
}

define void @main() {
  call void @callee(ptr byval(i32) null)
  ret void
}
"

-- The control (rule 6): `byval` from a valid `alloca` instead of `null`. It also states `align 4`
-- on both sides: without an alignment LLVM2Lean answers `unsupported` ("byval without align (a
-- target-specific alignment)") once the pointer is valid, so the control needs it to run.
ll_def progControl "target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"
define void @callee(ptr byval(i32) align 4 %p) {
  ret void
}

define void @main() {
  %a = alloca i32
  store i32 0, ptr %a
  call void @callee(ptr byval(i32) align 4 %a)
  ret void
}
"

/-- `@main` is function 1. -/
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

/-- **LLVM2Lean**: the program is UB at the entry point. -/
theorem D0014_llvm2lean :
    ∃ evs why s, runAt {} prog mainFn [] Orc.zero = .ret evs (.error (.ub why), s) := by
  obtain ⟨out, why, s, hr⟩ := isUB_true prog_run
  exact ⟨out.toList, why, s, Exec.runAt_of_done {} prog mainFn [] Orc.zero _ 1000 () () out _ hr⟩

/-- The run of `progControl`, evaluated in the kernel: it returns (`ret void`). -/
theorem progControl_run : (retOf (Exec.run {} progControl (Exec.callSetup progControl mainFn [])
    Orc.zero (fun _ _ _ => ()) 1000 ())).isSome = true := by decide +kernel

/-- **LLVM2Lean**, the control: with `byval align 4` from a valid `alloca` the program returns, as
Vellvm does on `prog`: the UB comes from the copy from `null`. -/
theorem D0014_llvm2lean_control :
    ∃ evs v s, runAt {} progControl mainFn [] Orc.zero = .ret evs (.ok (.ret v), s) := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp progControl_run
  obtain ⟨out, s, hr⟩ := retOf_some hv
  exact ⟨out.toList, v, s, Exec.runAt_of_done {} progControl mainFn [] Orc.zero _ 1000 () () out _ hr⟩

end Equiv.Differences.D0014
