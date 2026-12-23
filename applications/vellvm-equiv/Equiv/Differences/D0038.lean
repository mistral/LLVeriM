import LLVM2Lean
import LLVM2Lean.Kit.Eval.Tactic
import LLVM2Lean.Frontend.LLDef

/-! # D-0038: an access through `inttoptr` that spans two globals (DIFFERENCES.md)

Program `differences/D-0038.ll`, comments removed (it already has the target lines `ll_def`
requires). Form: whole program, as D-0001.

- LLVM2Lean's side is proved: at the entry point `IR.runAt`, at `Orc.zero`, the run ends in UB.
  `inttoptr (ptrtoint @g4 + 4)` resolves to `@g4`'s block, its only contributor (`provRes`,
  LLVM2Lean/IR/Sem/Operand.lean:475); the 8-byte load at offset 4 of the 8-byte block fails the
  bounds clause of `Mem.check` (LLVM2Lean/IR/Memory/Mem.lean:778), "out-of-bounds access"
  (`prog_why`). The run is proved through the fuelled driver and `Exec.runAt_of_done`, evaluated
  in the kernel (`decide +kernel`). Only `Orc.zero` is proved; the recorded runs give the same UB
  in det, seeds 1-8 and layout seeds 1-6.
- Vellvm's side is proved by symbolic execution of `TopLevel.interpreter`: `obs_D0038`
  (`Equiv/Differences/Vellvm/D0038.lean`).
-/

namespace Equiv.Differences.D0038
open LLVM2Lean FVM LLVM2Lean.IR

ll_def prog "target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"

@g4 = global i64 3334377052177515688
@g5 = global i64 7

define i32 @main() {
  %a = ptrtoint ptr @g4 to i64
  %b = add i64 %a, 4
  %p = inttoptr i64 %b to ptr
  %v = load i64, ptr %p, align 1
  %h = lshr i64 %v, 32
  %r = trunc i64 %h to i32
  ret i32 %r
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
theorem D0038_llvm2lean :
    ∃ evs why s, runAt {} prog mainFn [] Orc.zero = .ret evs (.error (.ub why), s) := by
  obtain ⟨out, why, s, hr⟩ := isUB_true prog_run
  exact ⟨out.toList, why, s, Exec.runAt_of_done {} prog mainFn [] Orc.zero _ 1000 () () out _ hr⟩

/-- The UB is the bounds check: the reason is "out-of-bounds access". -/
def whyOf : Exec.Halt Event MCfg MEnd × Unit → Option String
  | (.done _ (.error (.ub why), _), _) => some why
  | _ => none

theorem prog_why : whyOf (Exec.run {} prog (Exec.callSetup prog mainFn []) Orc.zero
    (fun _ _ _ => ()) 1000 ()) = some "out-of-bounds access" := by decide +kernel

end Equiv.Differences.D0038
