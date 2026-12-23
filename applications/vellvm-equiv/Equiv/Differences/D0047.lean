import LLVM2Lean
import LLVM2Lean.Kit.Eval.Tactic
import LLVM2Lean.Frontend.LLDef
import Equiv.Differences.MemKit
import Equiv.Differences.Vellvm.D0047
import Equiv.Whole.Glue

/-! # D-0047: library calls may fail in LLVM2Lean, never in Vellvm; both allowed (DIFFERENCES.md)

Program `differences/D-0047.ll` (target lines as `ll_def` requires). Form: whole program,
both sides proved.

- LLVM2Lean: at `orcFail` (every internal choice `1`, so `Libc.allocSucceeds` is false) `malloc(4)`
  returns null and `main` returns `i32 1` (`obsL_fail`); at `Orc.zero` it returns `i32 0`
  (`obsL_zero`). Both runs are evaluated in the kernel.
- Vellvm: `main` returns `i32 0` (`Vellvm.D0047.obs_runV_D0047`).
- **Witness** `not_E1_D0047`: E1 fails, at the oracle `orcFail`, which is not `LibOk`
  (`not_libOk_fail`). So `equiv_F4`'s restriction to `LibOk` oracles (`E1ok`) is necessary.
  At `Orc.zero` (a `LibOk` oracle, `libOk_zero`) the two agree: `E2_D0047`.
-/

namespace Equiv.Differences.D0047
open LLVM2Lean FVM LLVM2Lean.IR Equiv.Differences.MemKit Equiv.Whole

ll_def prog "target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"
declare ptr @malloc(i64)
define i32 @main() {
  %p = call ptr @malloc(i64 4)
  %n = icmp eq ptr %p, null
  %r = zext i1 %n to i32
  ret i32 %r
}
"

/-- An oracle at which `malloc` fails: every internal choice answers `1`, so `allocSucceeds` is
false; environment answers are `0`. -/
def orcFail : Orc := ⟨fun _ => 1, fun _ => 0⟩

set_option maxRecDepth 100000

theorem run_fail : retOf (Exec.run {} prog (Exec.callSetup prog 0 []) orcFail
    (fun _ _ _ => ()) 1000 ()) = some (.int 32 (.val 1)) := by decide +kernel

theorem run_zero : retOf (Exec.run {} prog (Exec.callSetup prog 0 []) Orc.zero
    (fun _ _ _ => ()) 1000 ()) = some (.int 32 (.val 0)) := by decide +kernel

theorem start_prog : startL prog "D-0047.ll" = some (0, pure []) :=
  Equiv.Whole.Glue.startL_main0 (fn := prog.funcs[0]) (by decide +kernel) (by rfl) (by rfl)

/-- The number of events of a finished run, if it finished. -/
def outLen : Exec.Halt Event MCfg MEnd × Unit → Option Nat
  | (.done out _, _) => some out.size
  | _ => none

theorem len_fail : outLen (Exec.run {} prog (Exec.callSetup prog 0 []) orcFail
    (fun _ _ _ => ()) 1000 ()) = some 0 := by decide +kernel

theorem len_zero : outLen (Exec.run {} prog (Exec.callSetup prog 0 []) Orc.zero
    (fun _ _ _ => ()) 1000 ()) = some 0 := by decide +kernel

/-- A run that returns `v` with no events is observed as `.fin {} (.ret v)`. -/
theorem obsL_of_run {o : Orc} {v : Val}
    (h : retOf (Exec.run {} prog (Exec.callSetup prog 0 []) o (fun _ _ _ => ()) 1000 ()) = some v)
    (hl : outLen (Exec.run {} prog (Exec.callSetup prog 0 []) o (fun _ _ _ => ()) 1000 ()) = some 0) :
    ObsL (runL prog 0 (pure []) o) = .fin {} (.ret v) := by
  obtain ⟨out, s, hr⟩ := retOf_some h
  rw [hr] at hl
  simp only [outLen, Option.some.injEq] at hl
  have e : out.toList = [] := by simp [Array.size_eq_zero_iff.mp hl]
  letI : Who := Who.main
  rw [Glue.runL_nil]
  exact Equiv.Sim.L.ObsL_of_ret (Exec.runAt_of_done {} prog 0 [] o _ 1000 () () out _ hr |>.trans
    (by rw [e]; rfl)) rfl

/-- **LLVM2Lean at `orcFail`**: `malloc(4)` returns null and `main` returns `i32 1`. -/
theorem obsL_fail : ObsL (runL prog 0 (pure []) orcFail) = .fin {} (.ret (.int 32 (.val 1))) :=
  obsL_of_run run_fail len_fail

/-- **LLVM2Lean at `Orc.zero`**: `malloc` succeeds and `main` returns `i32 0`. -/
theorem obsL_zero : ObsL (runL prog 0 (pure []) Orc.zero) = .fin {} (.ret (.int 32 (.val 0))) :=
  obsL_of_run run_zero len_zero

section E
open Vellvm.Semantics.DynamicValues Vellvm.Syntax.DynamicTypes
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Equiv.Bridge (PtrMap ValRel)
open Equiv.Differences.Vellvm.D0047 (D0047 obs_runV_D0047)
attribute [local instance] IPZ IPZTheory

/-- `orcFail` is not a `LibOk` oracle: its internal choices answer `1` (`Libc.allocSucceeds`). -/
theorem not_libOk_fail (file : String) : ¬ LibOk prog file orcFail :=
  fun h => h.1 0 rfl

/-- **D-0047, the witness**: E1 fails on `D-0047.ll`. At `orcFail` (not `LibOk`) LLVM2Lean's
`malloc(4)` returns null and `main` returns `i32 1`; Vellvm's `malloc` never fails and `main`
returns `i32 0`. -/
theorem not_E1_D0047 (ι : PtrMap) : ¬ E1 ι D0047 prog "D-0047.ll" := by
  rintro ⟨f, args, hs, oV, hV, hA⟩
  rw [start_prog] at hs
  cases hs
  cases ObsV.unique hV obs_runV_D0047
  have h := hA orcFail
  rw [obsL_fail] at h
  obtain ⟨-, h'⟩ := h
  generalize hw : (LLVM2Lean.IR.Val.int 32 (.val 1#32)) = w at h'
  cases h' with
  | int => exact absurd hw (by decide)

/-- At the `LibOk` oracle `Orc.zero` the two agree (E2): both return `i32 0`. -/
theorem E2_D0047 (ι : PtrMap) : E2 ι D0047 prog "D-0047.ll" := by
  refine ⟨0, pure [], start_prog, _, obs_runV_D0047, ?_⟩
  rw [obsL_zero]
  exact ⟨rfl, ValRel.int (ι := ι) 32 (Vellvm.Numeric.Integers.repr 32 0)⟩

end E

end Equiv.Differences.D0047
