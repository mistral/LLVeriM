import LLVM2Lean
import LLVM2Lean.Kit.Eval.Tactic
import LLVM2Lean.Frontend.LLDef

/-! # D-0055: a store through `inttoptr (ptrtoaddr %a)` with no block exposed, LLVM2Lean's side (DIFFERENCES.md)

Program `differences/D-0055.ll` and its control `D-0055-ctl.ll` (comments dropped). Form:
whole program, as D-0054.

`@main` stores 1 to an `alloca` `%a`, reads its address with `ptrtoaddr`, which exposes nothing,
casts it back with `inttoptr`, stores 2 through the cast and loads `%a`. llvm2lean follows
exposure (docs/LLVM2LeanManual/Semantics/Readings.lean:218-244): the cast recorded
no exposed block, and `%a` holds the address, so the store is UB, llubi's "nullary provenance"
(`StG.unexposedAt`, LLVM2Lean/IR/Sem/Resolve.lean:236; `nullaryMsg`, :278-280; the UB branch, :296).
These line cites are at v0.3.1. A later run gave the same outcome:
`llvm2lean-run --outcomes 8` gives this UB on D-0055.ll, 9 of 9. (On the control,
`llvm2lean-run` answered `unsupported` in that run, since its start link makes no module
all-`optnone`. `runAt`, used below, runs the unlinked module.)
The control has `ptrtoint` in place of `ptrtoaddr`: `ptrtoint` exposes `%a`, and since every
definition is `optnone` the exposure stands (`StG.exposureStands`), so the store reaches `%a` and
the program returns 2.

- LLVM2Lean's side, at the entry point `IR.runAt`, at `Orc.zero`, through the fuelled driver and
  `Exec.runAt_of_done`, evaluated in the kernel (`decide +kernel`):
  - D-0055.ll ends in UB "a pointer without provenance used where no live block whose address was exposed holds its address (nullary provenance)" (`D0055_llvm2lean`);
    mutation: its run does not return (`prog_not_ret`), in particular not Vellvm's 2;
  - control D-0055-ctl.ll returns 2 (`D0055_llvm2lean_ctl`), the value Vellvm returns on both. So
    the UB comes from the one instruction, `ptrtoaddr` in place of `ptrtoint` (rule 6).
  Only `Orc.zero` is proved; the recorded runs give the same result in det and seeds 1-8.
- Vellvm's side: `Equiv.Differences.Vellvm.D0055.obs_D0055` (`ret 2`) and `obs_D0055_ctl` (`ret 2`),
  Equiv/Differences/Vellvm/D0055.lean.
-/

namespace Equiv.Differences.D0055
open LLVM2Lean FVM LLVM2Lean.IR

ll_def prog "target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"
define i32 @main() noinline optnone {
  %a = alloca i32, align 4
  store i32 1, ptr %a, align 4
  %ai = ptrtoaddr ptr %a to i64
  %q = inttoptr i64 %ai to ptr
  store i32 2, ptr %q, align 4
  %v = load i32, ptr %a, align 4
  ret i32 %v
}
"

ll_def progCtl "target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"
define i32 @main() noinline optnone {
  %a = alloca i32, align 4
  store i32 1, ptr %a, align 4
  %ai = ptrtoint ptr %a to i64
  %q = inttoptr i64 %ai to ptr
  store i32 2, ptr %q, align 4
  %v = load i32, ptr %a, align 4
  ret i32 %v
}
"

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

set_option maxRecDepth 100000

theorem prog_run : whyOf (Exec.run {} prog (Exec.callSetup prog mainFn []) Orc.zero
    (fun _ _ _ => ()) 1000 ()) = some "a pointer without provenance used where no live block whose address was exposed holds its address (nullary provenance)" := by
  decide +kernel

/-- **LLVM2Lean** (as at v0.3.1), D-0055.ll: UB, nullary provenance
(R36): the store goes through a cast of an address whose block was never exposed (Vellvm returns
2). -/
theorem D0055_llvm2lean : ∃ evs s, runAt {} prog mainFn [] Orc.zero =
    .ret evs (.error (.ub "a pointer without provenance used where no live block whose address was exposed holds its address (nullary provenance)"), s) := by
  obtain ⟨out, s, hr⟩ := whyOf_some prog_run
  exact ⟨out.toList, s, Exec.runAt_of_done {} prog mainFn [] Orc.zero _ 1000 () () out _ hr⟩

/-- Mutation: D-0055.ll does not return in LLVM2Lean (in particular not Vellvm's 2). -/
theorem prog_not_ret : retOf (Exec.run {} prog (Exec.callSetup prog mainFn []) Orc.zero
    (fun _ _ _ => ()) 1000 ()) = none := by decide +kernel

theorem progCtl_run : retOf (Exec.run {} progCtl (Exec.callSetup progCtl mainFn []) Orc.zero
    (fun _ _ _ => ()) 1000 ()) = some (.int 32 (.val 2)) := by decide +kernel

/-- **LLVM2Lean**, control D-0055-ctl.ll (`ptrtoint`, which exposes `%a`): returns 2, as Vellvm does
on both programs. -/
theorem D0055_llvm2lean_ctl : ∃ evs s, runAt {} progCtl mainFn [] Orc.zero =
    .ret evs (.ok (.ret (.int 32 (.val 2))), s) := by
  obtain ⟨out, s, hr⟩ := retOf_some progCtl_run
  exact ⟨out.toList, s, Exec.runAt_of_done {} progCtl mainFn [] Orc.zero _ 1000 () () out _ hr⟩

end Equiv.Differences.D0055
