import LLVM2Lean
import LLVM2Lean.Kit.Eval.Tactic
import LLVM2Lean.Frontend.LLDef

/-! # D-0056: a load from a global declaration, LLVM2Lean's side (DIFFERENCES.md)

Program `differences/D-0056.ll` and its control `D-0056-ctl.ll` (comments dropped). Form:
whole program, as D-0055.

`@g = external global i32` is a declaration: no initialiser. LLVM2Lean
gives such a global the environment's bytes, one oracle answer per byte (`Val.ofEnv`, `envBytes`,
`initModule`, LLVM2Lean/IR/Sem/Run.lean:41, :70, :172-175); at `Orc.zero` they are zero bytes.
Earlier versions read them as poison, as Vellvm does.

- LLVM2Lean's side, at the entry point `IR.runAt`, at `Orc.zero`, through the fuelled driver and
  `Exec.runAt_of_done`, evaluated in the kernel (`decide +kernel`):
  - D-0056.ll returns `i32 0` (`D0056_llvm2lean`), not poison (`prog_not_poison`), which is what
    Vellvm returns;
  - control D-0056-ctl.ll (`@g = global i32 0`, a definition) returns `i32 0` as well
    (`D0056_llvm2lean_ctl`), as Vellvm does on it. So the difference comes from the one change, a
    declaration in place of a definition (rule 6).
  Only `Orc.zero` is proved; the recorded runs give `ret 0` in det and seeds 1-8 (`oseed` keeps the
  environment answers at zero); other environment answers (`--env-seed`) give other values, never
  poison (`Val.ofEnv` makes only defined bytes, Run.lean:38-42).
- Vellvm's side: `Equiv.Differences.Vellvm.D0056.obs_D0056` (poison) and `obs_D0056_ctl` (`ret 0`),
  Equiv/Differences/Vellvm/D0056.lean.
-/

namespace Equiv.Differences.D0056
open LLVM2Lean FVM LLVM2Lean.IR

ll_def prog "target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"
@g = external global i32, align 4
define i32 @main() {
  %v = load i32, ptr @g, align 4
  ret i32 %v
}
"

ll_def progCtl "target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"
@g = global i32 0, align 4
define i32 @main() {
  %v = load i32, ptr @g, align 4
  ret i32 %v
}
"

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

set_option maxRecDepth 100000

theorem prog_run : retOf (Exec.run {} prog (Exec.callSetup prog mainFn []) Orc.zero
    (fun _ _ _ => ()) 1000 ()) = some (.int 32 (.val 0)) := by decide +kernel

/-- **LLVM2Lean**, D-0056.ll at `Orc.zero`: the declaration `@g` holds the
environment's bytes, zero here, and `@main` returns `i32 0` (Vellvm returns poison). -/
theorem D0056_llvm2lean : ∃ evs s, runAt {} prog mainFn [] Orc.zero =
    .ret evs (.ok (.ret (.int 32 (.val 0))), s) := by
  obtain ⟨out, s, hr⟩ := retOf_some prog_run
  exact ⟨out.toList, s, Exec.runAt_of_done {} prog mainFn [] Orc.zero _ 1000 () () out _ hr⟩

/-- Mutation: D-0056.ll does not return poison in LLVM2Lean (Vellvm's value). -/
theorem prog_not_poison : retOf (Exec.run {} prog (Exec.callSetup prog mainFn []) Orc.zero
    (fun _ _ _ => ()) 1000 ()) ≠ some (.int 32 .poison) := by decide +kernel

theorem progCtl_run : retOf (Exec.run {} progCtl (Exec.callSetup progCtl mainFn []) Orc.zero
    (fun _ _ _ => ()) 1000 ()) = some (.int 32 (.val 0)) := by decide +kernel

/-- **LLVM2Lean**, control D-0056-ctl.ll (`@g = global i32 0`): returns `i32 0`, as Vellvm does on
it. -/
theorem D0056_llvm2lean_ctl : ∃ evs s, runAt {} progCtl mainFn [] Orc.zero =
    .ret evs (.ok (.ret (.int 32 (.val 0))), s) := by
  obtain ⟨out, s, hr⟩ := retOf_some progCtl_run
  exact ⟨out.toList, s, Exec.runAt_of_done {} progCtl mainFn [] Orc.zero _ 1000 () () out _ hr⟩

end Equiv.Differences.D0056
