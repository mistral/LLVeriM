import LLVM2Lean
import LLVM2Lean.Kit.Eval.Tactic
import LLVM2Lean.Frontend.LLDef

/-! # D-0012: a non-byte-sized load of bytes whose excess bits are not zero (the whole programs) (DIFFERENCES.md)

Programs `differences/D-0012.ll`, `D-0012-b.ll` and `D-0012-c.ll`, with the target lines `ll_def`
changed; the rest is unchanged. Form: whole program (first form), as D-0001
and D-0034. The load-level characterisation is in `Equiv/Ops/MemLoadSub.lean`.
- LLVM2Lean's side is proved at the entry point `IR.runAt`, at `Orc.zero`; the programs make no
  oracle choice (llvm2lean-run: internal_choices 0):
  - D-0012: `i64 poison` (`load i4` of `0xf5`);
  - D-0012-b: `i32 poison` (`load i12` of the low bytes of `i128 -12`);
  - D-0012-c: UB, `br` on the poison `load i1`;
  - the control (D-0012 with `store i8 5`, excess bits zero) returns `i64 5`, Vellvm's value for
    D-0012: the poison comes from the excess bits alone.
- Vellvm's sides (`obs_D0012` `i64 5`, `obs_D0012b` `i32 4084`, `obs_D0012c` `i32 0`) are in
  `Equiv/Sim/Examples/D0012*.lean`.
-/

namespace Equiv.Differences.D0012Prog

open LLVM2Lean FVM LLVM2Lean.IR

ll_def prog "target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"
define i64 @main() {
  %p = alloca i8
  store i8 245, ptr %p
  %v = load i4, ptr %p
  %r = zext i4 %v to i64
  ret i64 %r
}
"

ll_def progB "target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"
define i32 @main() {
entry:
  %p4 = alloca [16 x i8], align 16
  store i128 -12, ptr %p4
  %v5 = load i12, ptr %p4
  %v55 = zext i12 %v5 to i32
  ret i32 %v55
}
"

ll_def progC "target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"
define i32 @main() {
entry:
  %p13 = alloca i64, align 16
  store i64 -4182470795218163037, ptr %p13
  %v14 = load i1, ptr %p13
  br i1 %v14, label %Lt1, label %Lf2
Lt1:
  br label %Lm3
Lf2:
  br label %Lm3
Lm3:
  ret i32 0
}
"

-- The control.
ll_def progControl "target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"
define i64 @main() {
  %p = alloca i8
  store i8 5, ptr %p
  %v = load i4, ptr %p
  %r = zext i4 %v to i64
  ret i64 %r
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
    (fun _ _ _ => ()) 1000 ()) = some (.int 64 .poison) := by decide +kernel

/-- **LLVM2Lean**: D-0012 returns `i64 poison` (Vellvm: `i64 5`). -/
theorem D0012_llvm2lean :
    ∃ evs s, runAt {} prog mainFn [] Orc.zero = .ret evs (.ok (.ret (.int 64 .poison)), s) := by
  obtain ⟨out, s, hr⟩ := retOf_some prog_run
  exact ⟨out.toList, s, Exec.runAt_of_done {} prog mainFn [] Orc.zero _ 1000 () () out _ hr⟩

/-- The run of `progB`, evaluated in the kernel. -/
theorem progB_run : retOf (Exec.run {} progB (Exec.callSetup progB mainFn []) Orc.zero
    (fun _ _ _ => ()) 1000 ()) = some (.int 32 .poison) := by decide +kernel

/-- **LLVM2Lean**: D-0012-b returns `i32 poison` (Vellvm: `i32 4084`). -/
theorem D0012b_llvm2lean :
    ∃ evs s, runAt {} progB mainFn [] Orc.zero = .ret evs (.ok (.ret (.int 32 .poison)), s) := by
  obtain ⟨out, s, hr⟩ := retOf_some progB_run
  exact ⟨out.toList, s, Exec.runAt_of_done {} progB mainFn [] Orc.zero _ 1000 () () out _ hr⟩

/-- The run of `progC`, evaluated in the kernel. -/
theorem progC_run : isUB (Exec.run {} progC (Exec.callSetup progC mainFn []) Orc.zero
    (fun _ _ _ => ()) 1000 ()) = true := by decide +kernel

/-- **LLVM2Lean**: D-0012-c is UB, `br` on poison (Vellvm: `i32 0`). -/
theorem D0012c_llvm2lean :
    ∃ evs why s, runAt {} progC mainFn [] Orc.zero = .ret evs (.error (.ub why), s) := by
  obtain ⟨out, why, s, hr⟩ := isUB_true progC_run
  exact ⟨out.toList, why, s, Exec.runAt_of_done {} progC mainFn [] Orc.zero _ 1000 () () out _ hr⟩

/-- The run of `progControl`, evaluated in the kernel. -/
theorem progControl_run : retOf (Exec.run {} progControl (Exec.callSetup progControl mainFn []) Orc.zero
    (fun _ _ _ => ()) 1000 ()) = some (.int 64 (.val 5)) := by decide +kernel

/-- **LLVM2Lean**, the control: with the excess bits zero, `i64 5`, Vellvm's value. -/
theorem D0012_llvm2lean_control :
    ∃ evs s, runAt {} progControl mainFn [] Orc.zero = .ret evs (.ok (.ret (.int 64 (.val 5))), s) := by
  obtain ⟨out, s, hr⟩ := retOf_some progControl_run
  exact ⟨out.toList, s, Exec.runAt_of_done {} progControl mainFn [] Orc.zero _ 1000 () () out _ hr⟩

end Equiv.Differences.D0012Prog
