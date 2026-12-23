import LLVM2Lean
import LLVM2Lean.Kit.Eval.Tactic
import LLVM2Lean.Frontend.LLDef

/-! # D-0058: a module that defines `@__libc_single_threaded`, LLVM2Lean's side (DIFFERENCES.md)

Program `differences/D-0058.ll` and its control `D-0058-ctl.ll` (comments dropped, target lines
added as `ll_def` requires). Form: whole program, as D-0057.

D-0058.ll is `global_rw.ll` with the global `@g` renamed to `@__libc_single_threaded =
global i32 5`: `@main` loads it, stores 3 times the value back, and returns the second load. The
control gives the global `internal` linkage (the one change).

- LLVM2Lean's side, at its public entry `IR.runProgram` (LLVM2Lean/IR/Sem/Run.lean:200-203), which
  links the module with the start file (`Start.link`, IR/Sem/Libc/Start.lean:399-401) first:
  - the link refuses D-0058.ll: the module defines `__libc_single_threaded`, the C library's object,
    with linkage that is not local to the module (`Start.refusal?`, Start.lean:209-211), so
    `runProgram` is `unsupported` with "the start link: a definition of __libc_single_threaded, the
    C library's object" (`D0058_llvm2lean`, from `prog_refusal`; `link_refused` states the link
    step alone, at either ctype extent). This is the result the entry's class follows;
  - the link accepts the control D-0058-ctl.ll, whose global is `internal`, so in
    `Module.localGlobals` (`progCtl_refusal`; `progCtl_linked` at either ctype extent). So the
    refusal comes from the one change, the global's linkage (rule 6).
- The **unlinked** entry `IR.runAt` (Run.lean:209-211), at `Orc.zero`, through the fuelled driver
  and `Exec.runAt_of_done` (`decide +kernel`): it does not call `Start.refusal?` and reads an
  ordinary global, so D-0058.ll returns `i32 15`
  there (`D0058_runAt_unlinked`), as Vellvm does; so does the control (`D0058_runAt_unlinked_ctl`).
- Vellvm's side: `Equiv.Differences.Vellvm.D0058.obs_D0058` (`i32 15`) and `obs_D0058_ctl`
  (`i32 15`), Equiv/Differences/Vellvm/D0058.lean.
-/

namespace Equiv.Differences.D0058
open LLVM2Lean FVM LLVM2Lean.IR

ll_def prog "target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"
@__libc_single_threaded = global i32 5
define i32 @main() {
  %x = load i32, ptr @__libc_single_threaded, align 4
  %y = mul i32 %x, 3
  store i32 %y, ptr @__libc_single_threaded, align 4
  %z = load i32, ptr @__libc_single_threaded, align 4
  ret i32 %z
}
"

ll_def progCtl "target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"
@__libc_single_threaded = internal global i32 5
define i32 @main() {
  %x = load i32, ptr @__libc_single_threaded, align 4
  %y = mul i32 %x, 3
  store i32 %y, ptr @__libc_single_threaded, align 4
  %z = load i32, ptr @__libc_single_threaded, align 4
  ret i32 %z
}
"

/-- The start link's refusal of D-0058.ll (`Start.refusal?`, Start.lean:211). -/
def msg : String := "a definition of __libc_single_threaded, the C library's object"

/-- The error of an `Except`, if any. -/
def errOf {α : Type} : Except String α → Option String
  | .error e => some e
  | .ok _ => none

set_option maxRecDepth 100000

/-- `Start.refusal?` names D-0058.ll's definition of `@__libc_single_threaded`. -/
theorem prog_refusal : Start.refusal? prog = some msg := by decide +kernel

/-- **The start link refuses D-0058.ll**, at either extent of `ctype-signed-char`. -/
theorem link_refused (sc : Bool) : errOf (Start.link prog sc) = some msg := by
  unfold Start.link; rw [prog_refusal]; rfl

/-- **LLVM2Lean**, D-0058.ll at its public entry `runProgram`: the start link
refuses the module, so the run is `unsupported` "the start link: a definition of
__libc_single_threaded, the C library's object", at every configuration, heap and oracle (Vellvm
returns `i32 15`). -/
theorem D0058_llvm2lean {H : Type} [LHeap H] [Who] (cfg : SemCfg) :
    (runProgram cfg prog : MG H Ret) = unsupported s!"the start link: {msg}" := by
  unfold runProgram Start.link; rw [prog_refusal]

/-- The control D-0058-ctl.ll (`internal`) gives the start link no reason to refuse it. -/
theorem progCtl_refusal : Start.refusal? progCtl = none := by decide +kernel

/-- The start link accepts the control D-0058-ctl.ll, at either extent of `ctype-signed-char`. -/
theorem progCtl_linked (sc : Bool) : errOf (Start.link progCtl sc) = none := by
  cases sc <;> decide +kernel

/-- `@main` is function 0 (the module's only function). -/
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

theorem prog_run : retOf (Exec.run {} prog (Exec.callSetup prog mainFn []) Orc.zero
    (fun _ _ _ => ()) 1000 ()) = some (.int 32 (.val 15)) := by decide +kernel

/-- **The unlinked entry** `runAt` (no `Start.link`, so no `Start.refusal?`), D-0058.ll at
`Orc.zero`: `@__libc_single_threaded` is an
ordinary global, and `@main` returns `i32 15`, as Vellvm does. The class follows `runProgram`
(`D0058_llvm2lean`). -/
theorem D0058_runAt_unlinked : ∃ evs s, runAt {} prog mainFn [] Orc.zero =
    .ret evs (.ok (.ret (.int 32 (.val 15))), s) := by
  obtain ⟨out, s, hr⟩ := retOf_some prog_run
  exact ⟨out.toList, s, Exec.runAt_of_done {} prog mainFn [] Orc.zero _ 1000 () () out _ hr⟩

theorem progCtl_run : retOf (Exec.run {} progCtl (Exec.callSetup progCtl mainFn []) Orc.zero
    (fun _ _ _ => ()) 1000 ()) = some (.int 32 (.val 15)) := by decide +kernel

/-- The unlinked entry `runAt`, control D-0058-ctl.ll (`internal`) at `Orc.zero`: returns
`i32 15`. -/
theorem D0058_runAt_unlinked_ctl : ∃ evs s, runAt {} progCtl mainFn [] Orc.zero =
    .ret evs (.ok (.ret (.int 32 (.val 15))), s) := by
  obtain ⟨out, s, hr⟩ := retOf_some progCtl_run
  exact ⟨out.toList, s, Exec.runAt_of_done {} progCtl mainFn [] Orc.zero _ 1000 () () out _ hr⟩

end Equiv.Differences.D0058
