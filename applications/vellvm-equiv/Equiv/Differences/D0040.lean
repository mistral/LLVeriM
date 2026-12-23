import LLVM2Lean
import LLVM2Lean.Kit.Eval.Tactic
import LLVM2Lean.Frontend.LLDef

/-! # D-0040: `contract` fusion of `fmul`→`fadd` (DIFFERENCES.md)

Program `differences/D-0040.ll`, with the target lines `ll_def` requires; the rest is
unchanged. Form: whole program, as D-0020.

- LLVM2Lean's side is proved at the entry point `IR.runAt`: at the oracle `[0, 0, 1]` the `fadd contract` takes
  the fused branch (`fma(a, b, c)` rounded once, `2^-54`) and `main` returns `i32 0`
  (`D0040_llvm2lean_fused`); at `Orc.zero` (det) it takes the instruction's own branch (the unfused
  `round(round(a*b) + c) = 0`) and `main` returns `i32 1`, Vellvm's value (`D0040_llvm2lean_own`, E3).
  Both by `decide +kernel` on the fuelled driver `Exec.run` and `Exec.runAt_of_done`.
- Vellvm's side is proved by symbolic execution of `TopLevel.interpreter`: `obs_D0040` (`Equiv/Differences/Vellvm/D0040.lean`).
- Per instruction: `Equiv.Ops.FOps.fbinC_reach64/32` (E3, `Equiv/Ops/Float.lean`).
-/

namespace Equiv.Differences.D0040
open LLVM2Lean FVM LLVM2Lean.IR

ll_def prog "target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"
define i32 @main() {
entry:
  %m = fmul contract double 0x3FF0000002000000, 0x3FF0000002000000
  %s = fadd contract double %m, 0xBFF0000004000000
  %z = fcmp oeq double %s, 0.000000e+00
  %r = zext i1 %z to i32
  ret i32 %r
}
"

/-- `@main` is the only function, 0. -/
abbrev mainFn : FnId := 0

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

/-- The oracle taking `either`'s fused branch: the third internal answer (after the two layout
choices) is 1 (`llvm2lean-run --oracle-list 0,0,1`). -/
abbrev oFused : Orc := Orc.ofList [0, 0, 1] []
/-- The oracle taking the instruction's own branch: the zero oracle (mode det). -/
abbrev oOwn : Orc := Orc.zero

theorem fused_run : retOf (Exec.run {} prog (Exec.callSetup prog mainFn []) oFused
    (fun _ _ _ => ()) 1000 ()) = some (.int 32 (.val 0)) := by decide +kernel

theorem own_run : retOf (Exec.run {} prog (Exec.callSetup prog mainFn []) oOwn
    (fun _ _ _ => ()) 1000 ()) = some (.int 32 (.val 1)) := by decide +kernel

/-- **LLVM2Lean, not E1**: at this oracle the fused result `2^-54` is not `0.0`, so `main` returns
`i32 0`, a value Vellvm (`i32 1`) never gives. -/
theorem D0040_llvm2lean_fused :
    ∃ evs s, runAt {} prog mainFn [] oFused = .ret evs (.ok (.ret (.int 32 (.val 0))), s) := by
  obtain ⟨out, s, hr⟩ := retOf_some fused_run
  exact ⟨out.toList, s, Exec.runAt_of_done {} prog mainFn [] oFused _ 1000 () () out _ hr⟩

/-- **LLVM2Lean, E3**: at this oracle the unfused result is `0.0` and `main` returns `i32 1`,
Vellvm's value. -/
theorem D0040_llvm2lean_own :
    ∃ evs s, runAt {} prog mainFn [] oOwn = .ret evs (.ok (.ret (.int 32 (.val 1))), s) := by
  obtain ⟨out, s, hr⟩ := retOf_some own_run
  exact ⟨out.toList, s, Exec.runAt_of_done {} prog mainFn [] oOwn _ 1000 () () out _ hr⟩

end Equiv.Differences.D0040
