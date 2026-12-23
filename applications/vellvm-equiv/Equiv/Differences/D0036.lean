import LLVM2Lean
import LLVM2Lean.Kit.Eval.Tactic
import LLVM2Lean.Frontend.LLDef

/-! # D-0036: an `alloca` of `2^63` bytes or more (DIFFERENCES.md)

Program `differences/D-0036.ll`, comments removed (it already has the target lines `ll_def`
requires). Form: whole program, as D-0001.

- LLVM2Lean's side is proved: at the entry point `IR.runAt`, at `Orc.zero`, the run ends in UB
  (`alloca i32, i64 -1` asks for `(2^64 - 1) * 4` bytes; `allocaStep` checks the size against
  `Mem.maxAlloc = 2^63` before reading any choice, LLVM2Lean/IR/Sem/Step.lean:898-902, citing
  LangRef c46feed:3799-3800), through the fuelled driver and `Exec.runAt_of_done`, evaluated in the
  kernel (`decide +kernel`). The size check reads no oracle answer, so the UB holds at every
  oracle; only `Orc.zero` is proved here.
- Vellvm's side is proved by symbolic execution of `TopLevel.interpreter`: `obs_D0036`
  (`Equiv/Differences/Vellvm/D0036.lean`).
-/

namespace Equiv.Differences.D0036
open LLVM2Lean FVM LLVM2Lean.IR

ll_def prog "target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"
define i32 @main() {
  %p = alloca i32, i64 -1
  ret i32 0
}
"

/-- `@main` is function 0. -/
abbrev mainFn : FnId := 0

/-- Whether a finished run of the fuelled driver ended in UB. -/
def isUB : Exec.Halt Event MCfg MEnd × Unit → Bool
  | (.done _ (.error (.ub _), _), _) => true
  | _ => false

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
theorem D0036_llvm2lean :
    ∃ evs why s, runAt {} prog mainFn [] Orc.zero = .ret evs (.error (.ub why), s) := by
  obtain ⟨out, why, s, hr⟩ := isUB_true prog_run
  exact ⟨out.toList, why, s, Exec.runAt_of_done {} prog mainFn [] Orc.zero _ 1000 () () out _ hr⟩

/-- The UB is the size check: the reason is "alloca of 2^63 bytes or more". -/
def whyOf : Exec.Halt Event MCfg MEnd × Unit → Option String
  | (.done _ (.error (.ub why), _), _) => some why
  | _ => none

theorem prog_why : whyOf (Exec.run {} prog (Exec.callSetup prog mainFn []) Orc.zero
    (fun _ _ _ => ()) 1000 ()) = some "alloca of 2^63 bytes or more" := by decide +kernel

end Equiv.Differences.D0036
