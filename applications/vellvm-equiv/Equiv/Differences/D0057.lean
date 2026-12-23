import LLVM2Lean
import LLVM2Lean.Kit.Eval.Tactic
import LLVM2Lean.Frontend.LLDef

/-! # D-0057: a module that defines `@__llvm2lean.errno`, LLVM2Lean's side (DIFFERENCES.md)

Program `differences/D-0057.ll` and its control `D-0057-ctl.ll` (comments dropped). Form:
whole program, as D-0056.

`@main` at `memory(readwrite, errnomem: none)` returns the `load i32` of the module's own internal
global `@__llvm2lean.errno = internal global i32 7`; the control names the global `@g`.

- LLVM2Lean's side, at its public entry `IR.runProgram` (LLVM2Lean/IR/Sem/Run.lean:200-203), which
  links the module with the start file (`Start.link`, IR/Sem/Libc/Start.lean:399-401) first:
  - the link refuses D-0057.ll: the module names a symbol of the start link (`Start.refusal?`,
    Start.lean:202-205), so `runProgram` is `unsupported` with "the start link: the module names a
    symbol of the start link (__llvm2lean.)" (`D0057_llvm2lean`, from `prog_refusal`;
    `link_refused` states the link step alone, at either ctype extent). This is the result the
    entry's class (scope, scope-llvm2lean) follows;
  - the link accepts the control D-0057-ctl.ll (`progCtl_refusal`; `progCtl_linked` at either
    ctype extent), whose run `llvm2lean-run` records as `ret 7` 9/9, as Vellvm. So the refusal
    comes from the one change, the global's name (rule 6).
- The **unlinked** entry `IR.runAt` (Run.lean:209-211), at `Orc.zero`, through the fuelled driver
  and `Exec.runAt_of_done` (`decide +kernel`): it does not call `Start.refusal?`, and
  `initModule` takes the module's own global as the `errno`
  object (`Start.errnoAddr`, Start.lean:324-326), so the read under `errnomem: none` is UB
  (`D0057_runAt_unlinked`, `noneReadWhy`, IR/Sem/State.lean:2105); the control returns `i32 7`
  there (`D0057_runAt_unlinked_ctl`). This is the entry's `runL` note, not its class.
- Vellvm's side: `Equiv.Differences.Vellvm.D0057.obs_D0057` (`i32 7`) and `obs_D0057_ctl`
  (`i32 7`), Equiv/Differences/Vellvm/D0057.lean.
-/

namespace Equiv.Differences.D0057
open LLVM2Lean FVM LLVM2Lean.IR

ll_def prog "target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"
@__llvm2lean.errno = internal global i32 7
define i32 @main() memory(readwrite, errnomem: none) {
  %v = load i32, ptr @__llvm2lean.errno, align 4
  ret i32 %v
}
"

ll_def progCtl "target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"
@g = internal global i32 7
define i32 @main() memory(readwrite, errnomem: none) {
  %v = load i32, ptr @g, align 4
  ret i32 %v
}
"

/-- The start link's refusal of D-0057.ll (`Start.refusal?`, Start.lean:203). -/
def msg : String := "the module names a symbol of the start link (__llvm2lean.)"

/-- The error of an `Except`, if any. -/
def errOf {α : Type} : Except String α → Option String
  | .error e => some e
  | .ok _ => none

set_option maxRecDepth 100000

/-- `Start.refusal?` names D-0057.ll's global `@__llvm2lean.errno`. -/
theorem prog_refusal : Start.refusal? prog = some msg := by decide +kernel

/-- **The start link refuses D-0057.ll**, at either extent of `ctype-signed-char`. -/
theorem link_refused (sc : Bool) : errOf (Start.link prog sc) = some msg := by
  unfold Start.link; rw [prog_refusal]; rfl

/-- **LLVM2Lean**, D-0057.ll at its public entry `runProgram`: the start link
refuses the module, so the run is `unsupported` "the start link: the module names a symbol of the
start link (__llvm2lean.)", at every configuration, heap and oracle (Vellvm returns `i32 7`). -/
theorem D0057_llvm2lean {H : Type} [LHeap H] [Who] (cfg : SemCfg) :
    (runProgram cfg prog : MG H Ret) = unsupported s!"the start link: {msg}" := by
  unfold runProgram Start.link; rw [prog_refusal]

/-- The control D-0057-ctl.ll (`@g`) names no symbol of the start link. -/
theorem progCtl_refusal : Start.refusal? progCtl = none := by decide +kernel

/-- The start link accepts the control D-0057-ctl.ll, at either extent of `ctype-signed-char`. -/
theorem progCtl_linked (sc : Bool) : errOf (Start.link progCtl sc) = none := by
  cases sc <;> decide +kernel

/-- `@main` is function 0 (the module's only function). -/
abbrev mainFn : FnId := 0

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

theorem prog_run : whyOf (Exec.run {} prog (Exec.callSetup prog mainFn []) Orc.zero
    (fun _ _ _ => ()) 1000 ()) = some noneReadWhy := by decide +kernel

/-- **The unlinked entry** `runAt` (no `Start.link`, so no `Start.refusal?`), D-0057.ll at
`Orc.zero`: `initModule` takes the module's own
`@__llvm2lean.errno` as the `errno` object, and the read under `errnomem: none` is UB
(`noneReadWhy`). This is the entry's `runL` note; the class follows `runProgram`
(`D0057_llvm2lean`). -/
theorem D0057_runAt_unlinked : ∃ evs s, runAt {} prog mainFn [] Orc.zero =
    .ret evs (.error (.ub noneReadWhy), s) := by
  obtain ⟨out, s, hr⟩ := whyOf_some prog_run
  exact ⟨out.toList, s, Exec.runAt_of_done {} prog mainFn [] Orc.zero _ 1000 () () out _ hr⟩

theorem progCtl_run : retOf (Exec.run {} progCtl (Exec.callSetup progCtl mainFn []) Orc.zero
    (fun _ _ _ => ()) 1000 ()) = some (.int 32 (.val 7)) := by decide +kernel

/-- The unlinked entry `runAt`, control D-0057-ctl.ll (`@g`) at `Orc.zero`: returns `i32 7`, as
Vellvm does on both programs. -/
theorem D0057_runAt_unlinked_ctl : ∃ evs s, runAt {} progCtl mainFn [] Orc.zero =
    .ret evs (.ok (.ret (.int 32 (.val 7))), s) := by
  obtain ⟨out, s, hr⟩ := retOf_some progCtl_run
  exact ⟨out.toList, s, Exec.runAt_of_done {} progCtl mainFn [] Orc.zero _ 1000 () () out _ hr⟩

end Equiv.Differences.D0057
