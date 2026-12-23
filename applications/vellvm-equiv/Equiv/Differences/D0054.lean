import LLVM2Lean
import LLVM2Lean.Kit.Eval.Tactic
import LLVM2Lean.Frontend.LLDef

/-! # D-0054: a zero-byte access in a `memory(none)` function, LLVM2Lean's side (DIFFERENCES.md)

Program `differences/D-0054.ll` and its control `D-0054-ctl.ll` (comments dropped, target lines
added as `ll_def` requires). Form: whole program, as D-0023.

`@nm` is `memory(none)` and does a `load {}` and a `store {}` of `@g`: accesses of no byte, which
read and write nothing. llvm2lean judges a zero-byte access against `memory(...)` like a sized
one, so the right `none` forbids it; its manual names this a known gap that adds UB
(Readings.lean:619-622, Limits.lean:356-359, Pairs/KnownGaps.lean `zeroMemNone`).
The cause is the `memory(...)` check (LLVM2Lean/IR/Sem/State.lean:1949, `noneReadWhy`).
These line cites are at v0.3.1 (`noneReadWhy` is State.lean:2105). A later run gave the same outcomes: `llvm2lean-run --outcomes 8` gave this UB on D-0054.ll and `ret 3` on the control,
9 of 9 each.

- LLVM2Lean's side, at the entry point `IR.runAt`, at `Orc.zero`, through the fuelled driver and
  `Exec.runAt_of_done`, evaluated in the kernel (`decide +kernel`):
  - D-0054.ll ends in UB "memory(...): the function reads memory its memory(...) gives the right none (LLVM reads such a function as reading nothing)" (`D0054_llvm2lean`); mutation: its run does not return (`prog_not_ret`);
  - control, the same program without `memory(none)` on `@nm`: returns 3 (`D0054_llvm2lean_ctl`),
    the value Vellvm returns on D-0054.ll. So the UB comes from the one marker.
  Only `Orc.zero` is proved; runs give the same result in det and seeds 1-8.
- Vellvm's side: `Equiv.Differences.Vellvm.D0054.obs_D0054` (`ret 3`), Equiv/Differences/Vellvm/D0054.lean.
-/

namespace Equiv.Differences.D0054
open LLVM2Lean FVM LLVM2Lean.IR

ll_def prog "target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"
@g = global i32 0
define void @nm() noinline memory(none) {
  %v = load {}, ptr @g
  store {} zeroinitializer, ptr @g
  ret void
}
define i32 @main() {
  call void @nm()
  ret i32 3
}
"

ll_def progCtl "target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"
@g = global i32 0
define void @nm() noinline {
  %v = load {}, ptr @g
  store {} zeroinitializer, ptr @g
  ret void
}
define i32 @main() {
  call void @nm()
  ret i32 3
}
"

/-- `@main` is function 1 (function 0 is the callee `@nm`). -/
abbrev mainFn : FnId := 1

/-- The UB reason of a finished run of the fuelled driver, if it ended in UB. -/
def whyOf : Exec.Halt Event MCfg MEnd × Unit → Option String
  | (.done _ (.error (.ub why), _), _) => some why
  | _ => none

theorem whyOf_some {r : Exec.Halt Event MCfg MEnd × Unit} {w : String} (h : whyOf r = some w) :
    ∃ out s, r = (.done out (.error (.ub w), s), ()) := by
  obtain ⟨h1, ⟨⟩⟩ := r
  cases h1 with
  | done out y =>
    obtain ⟨e, s⟩ := y
    cases e with
    | ok _ => simp [whyOf] at h
    | error o =>
      cases o with
      | ub why => simp only [whyOf, Option.some.injEq] at h; subst h; exact ⟨out, s, rfl⟩
      | _ => simp [whyOf] at h
  | _ => simp [whyOf] at h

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

theorem prog_run : whyOf (Exec.run {} prog (Exec.callSetup prog mainFn []) Orc.zero
    (fun _ _ _ => ()) 1000 ()) = some "memory(...): the function reads memory its memory(...) gives the right none (LLVM reads such a function as reading nothing)" := by
  decide +kernel

/-- **LLVM2Lean** (as at v0.3.1), D-0054.ll: UB from `memory(none)` on
accesses of no byte (Vellvm returns 3). -/
theorem D0054_llvm2lean : ∃ evs s, runAt {} prog mainFn [] Orc.zero =
    .ret evs (.error (.ub "memory(...): the function reads memory its memory(...) gives the right none (LLVM reads such a function as reading nothing)"), s) := by
  obtain ⟨out, s, hr⟩ := whyOf_some prog_run
  exact ⟨out.toList, s, Exec.runAt_of_done {} prog mainFn [] Orc.zero _ 1000 () () out _ hr⟩

/-- Mutation: D-0054.ll does not return in LLVM2Lean (in particular not Vellvm's 3). -/
theorem prog_not_ret : retOf (Exec.run {} prog (Exec.callSetup prog mainFn []) Orc.zero
    (fun _ _ _ => ()) 1000 ()) = none := by decide +kernel

theorem progCtl_run : retOf (Exec.run {} progCtl (Exec.callSetup progCtl mainFn []) Orc.zero
    (fun _ _ _ => ()) 1000 ()) = some (.int 32 (.val 3)) := by decide +kernel

/-- **LLVM2Lean**, control D-0054-ctl.ll (no `memory(...)` on `@nm`): returns 3, as Vellvm does on
D-0054.ll. -/
theorem D0054_llvm2lean_ctl : ∃ evs s, runAt {} progCtl mainFn [] Orc.zero =
    .ret evs (.ok (.ret (.int 32 (.val 3))), s) := by
  obtain ⟨out, s, hr⟩ := retOf_some progCtl_run
  exact ⟨out.toList, s, Exec.runAt_of_done {} progCtl mainFn [] Orc.zero _ 1000 () () out _ hr⟩

end Equiv.Differences.D0054
