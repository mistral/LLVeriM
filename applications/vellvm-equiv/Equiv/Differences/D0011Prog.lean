import LLVM2Lean
import LLVM2Lean.Kit.Eval.Tactic
import LLVM2Lean.Frontend.LLDef

/-! # D-0011: `fadd` on a signalling NaN (the whole program) (DIFFERENCES.md)

Program `differences/D-0011.ll`, with the target lines `ll_def` requires; the rest is
unchanged. Form: whole program, as D-0001 and D-0034. The
operation-level characterisation is `Equiv/Differences/D0011.lean`, and `D0011Conv.lean` for the conversions.
- LLVM2Lean's side is proved: at the entry point `IR.runAt`, at `Orc.zero` (det), the program
  returns `i32 0`: the NaN result is the preferred NaN `0x7FF8000000000000`, not the sNaN input
  `0x7FF0000000000001`, so the comparison is false. Other oracles reach Vellvm's value (E3, D0011.lean).
- Vellvm's side (`obs_D0011`, `i32 1`): `Equiv/Sim/Examples/D0011.lean`.
-/

namespace Equiv.Differences.D0011Prog

open LLVM2Lean FVM LLVM2Lean.IR

ll_def prog "target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"
define i32 @main() {
  %d = fadd double 0x7FF0000000000001, 3.14
  %b = bitcast double %d to i64
  %c = icmp eq i64 %b, 9218868437227405313
  %r = zext i1 %c to i32
  ret i32 %r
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
    (fun _ _ _ => ()) 1000 ()) = some (.int 32 (.val 0)) := by decide +kernel

/-- **LLVM2Lean**, det: the program returns `i32 0` at the entry point (Vellvm: `i32 1`). -/
theorem D0011_llvm2lean :
    ∃ evs s, runAt {} prog mainFn [] Orc.zero = .ret evs (.ok (.ret (.int 32 (.val 0))), s) := by
  obtain ⟨out, s, hr⟩ := retOf_some prog_run
  exact ⟨out.toList, s, Exec.runAt_of_done {} prog mainFn [] Orc.zero _ 1000 () () out _ hr⟩

end Equiv.Differences.D0011Prog
