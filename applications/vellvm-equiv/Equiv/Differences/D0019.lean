import LLVM2Lean
import LLVM2Lean.Kit.Eval.Tactic
import LLVM2Lean.Frontend.LLDef

/-! # D-0019: the result of `puts` (DIFFERENCES.md)

Program `differences/D-0019.ll`, with the target lines `ll_def` requires; the rest is
unchanged (comments dropped). Form: whole program, as D-0001.

- LLVM2Lean's side is proved: at the entry point `IR.runAt`, `main` returns an `i32` (the declared
  result type of `@puts` and of the call, c46feed:14319-14320): 1 at the zero oracle, and 0 at the
  environment answers `0, 4294967294` (the measured `--env-list` replay). Through the fuelled
  driver and `Exec.runAt_of_done`, evaluated in the kernel (`decide +kernel`).
- Vellvm's side is proved by symbolic execution of `TopLevel.interpreter`: `obs_D0019` (`Equiv/Sim/Examples/D0019.lean`).
-/

namespace Equiv.Differences.D0019
open LLVM2Lean FVM LLVM2Lean.IR

ll_def prog "target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"
declare i32 @puts(i8* %str)

define i32 @main(i32 %argc, i8** %argv) {
    %str = alloca [13 x i8]
    %p0 = getelementptr [13 x i8], [13 x i8]* %str, i64 0, i64 0
    store i8 72, i8* %p0
    %p1 = getelementptr [13 x i8], [13 x i8]* %str, i64 0, i64 1
    store i8 101, i8* %p1
    %p2 = getelementptr [13 x i8], [13 x i8]* %str, i64 0, i64 2
    store i8 108, i8* %p2
    %p3 = getelementptr [13 x i8], [13 x i8]* %str, i64 0, i64 3
    store i8 108, i8* %p3
    %p4 = getelementptr [13 x i8], [13 x i8]* %str, i64 0, i64 4
    store i8 111, i8* %p4
    %p5 = getelementptr [13 x i8], [13 x i8]* %str, i64 0, i64 5
    store i8 32, i8* %p5
    %p6 = getelementptr [13 x i8], [13 x i8]* %str, i64 0, i64 6
    store i8 119, i8* %p6
    %p7 = getelementptr [13 x i8], [13 x i8]* %str, i64 0, i64 7
    store i8 111, i8* %p7
    %p8 = getelementptr [13 x i8], [13 x i8]* %str, i64 0, i64 8
    store i8 114, i8* %p8
    %p9 = getelementptr [13 x i8], [13 x i8]* %str, i64 0, i64 9
    store i8 108, i8* %p9
    %p10 = getelementptr [13 x i8], [13 x i8]* %str, i64 0, i64 10
    store i8 100, i8* %p10
    %p11 = getelementptr [13 x i8], [13 x i8]* %str, i64 0, i64 11
    store i8 33, i8* %p11
    %p12 = getelementptr [13 x i8], [13 x i8]* %str, i64 0, i64 12
    store i8 0, i8* %p12
    %p = bitcast [13 x i8]* %str to i8*
    %ans = call i32 @puts(i8* %p)
    ret i32 %ans
}
"

/-- `@main` is function 0 (`@puts` is a declaration). -/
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

/-- llubi's arguments for `i32 @main(i32, ptr)`, as `llvm2lean-run` passes them (`mainArgs`,
llvm2lean `Interp.lean:517-520`): `argc = 1` and an `argv`. `main` never reads them, so the null
pointer stands for `argv` here. -/
abbrev args : List Val := [.int 32 (.val 1), .ptr (.val Ptr.null)]

/-- The environment answers of the measured replay `--env-list 0,4294967294`. -/
abbrev orc0 : Orc := Orc.ofList [] [0, 4294967294]

theorem prog_run_det : retOf (Exec.run {} prog (Exec.callSetup prog mainFn args) Orc.zero
    (fun _ _ _ => ()) 1000 ()) = some (.int 32 (.val 1)) := by decide +kernel

theorem prog_run_zero : retOf (Exec.run {} prog (Exec.callSetup prog mainFn args) orc0
    (fun _ _ _ => ()) 1000 ()) = some (.int 32 (.val 0)) := by decide +kernel

/-- **LLVM2Lean, at the zero oracle (llubi's `det`)**: `main` returns the `i32` 1. -/
theorem D0019_llvm2lean_det :
    ∃ evs s, runAt {} prog mainFn args Orc.zero = .ret evs (.ok (.ret (.int 32 (.val 1))), s) := by
  obtain ⟨out, s, hr⟩ := retOf_some prog_run_det
  exact ⟨out.toList, s, Exec.runAt_of_done {} prog mainFn args Orc.zero _ 1000 () () out _ hr⟩

/-- **LLVM2Lean, at the environment answers `0, 4294967294`**: `main` returns the `i32` 0, the
value Vellvm gives, but at width 32 where Vellvm's is an `i8`. -/
theorem D0019_llvm2lean_zero :
    ∃ evs s, runAt {} prog mainFn args orc0 = .ret evs (.ok (.ret (.int 32 (.val 0))), s) := by
  obtain ⟨out, s, hr⟩ := retOf_some prog_run_zero
  exact ⟨out.toList, s, Exec.runAt_of_done {} prog mainFn args orc0 _ 1000 () () out _ hr⟩

end Equiv.Differences.D0019
