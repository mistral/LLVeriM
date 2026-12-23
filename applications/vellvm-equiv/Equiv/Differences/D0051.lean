import Equiv.Differences.Vellvm.D0051
import Equiv.Differences.D0050

/-! # D-0051: a `getelementptr` with no index, the scope statement (DIFFERENCES.md)

Program `differences/D-0051.ll`: `%p = alloca i32, align 4`, `store i32 7`, then
`%q = getelementptr i32, ptr %p` with no index, `load i32, ptr %q`, and `ret` the loaded value.

- **Vellvm** (`Vellvm.D0051.obs_D0051`): `gep_steps` raises "gep_steps: no indices", a `FailureE`, so
  the run makes no claim (`noClaim .vFailure`). The control `gep_oneidx.ll` (`, i64 0` added) returns
  `i32 7` (`Vellvm.D0051.obs_D0051_ctl`): the mutation that moves the program across the difference.
- **LLVM2Lean** (`D0051_llvm2lean`, `runL_d51`): `ret 7` at `Orc.zero`, evaluated in the kernel
  (`decide +kernel`): a GEP with no index is its base pointer.
- **Scope** (`not_E2`, `not_E1`): the entry's class is scope. Vellvm's observation is
  `noClaim .vFailure`, outside the scope of `Agree`, so neither E2 nor E1 holds of D-0051.ll; that is
  no disagreement about an LLVM program's meaning, only Vellvm's refusal of a shape it does not
  implement. Only `Orc.zero` is proved for LLVM2Lean.
-/

namespace Equiv.Differences.D0051
open Vellvm.Numeric Vellvm.Semantics.DynamicValues
open Equiv Equiv.Corr Equiv.Whole Equiv.Sim
open Equiv.Differences.Vellvm.D0051 (d51P obs_D0051)
open Equiv.Differences.D0050 (quietRet quietRet_some)

section L
open LLVM2Lean FVM LLVM2Lean.IR
/-- D-0051.ll, LLVM2Lean's front end. -/
def d51M : LLVM2Lean.IR.Module := ll_file% "differences/D-0051.ll"

set_option maxRecDepth 100000 in
/-- LLVM2Lean's run of D-0051.ll as `llvm2lean-run` starts it (`argc = 1`, `argv`), at `Orc.zero`,
evaluated in the kernel: `ret 7`. -/
theorem d51_run0 : quietRet (Exec.run {} d51M (Equiv.Sim.L.mainSetupL d51M 0 "D-0051.ll") Orc.zero
    (fun _ _ _ => ()) 1000 ()) = some (.int 32 (.val 7)) := by decide +kernel

/-- **LLVM2Lean**, D-0051.ll: at `Orc.zero`, `@main` returns `i32 7` with no output. -/
theorem D0051_llvm2lean :
    ∃ s, Equiv.Sim.L.runMainL {} d51M 0 "D-0051.ll" Orc.zero = .ret [] (.ok (.ret (.int 32 (.val 7))), s) := by
  obtain ⟨s, hr⟩ := quietRet_some d51_run0
  unfold Equiv.Sim.L.runMainL
  rw [Exec.run_done {} d51M _ Orc.zero _ 1000 () () #[] _ hr]
  exact ⟨_, rfl⟩

theorem start_d51 : startL d51M "D-0051.ll" =
    some (0, do return [.int 32 (.val 1), ← Equiv.Sim.L.argvSetupL "D-0051.ll"]) :=
  Equiv.Whole.Glue.startL_argv (fn := d51M.funcs[0]) (by decide +kernel) (by rfl) (by rfl)

/-- The same run as an observation. -/
theorem runL_d51 : ObsL (runL d51M 0 (do return [.int 32 (.val 1), ← Equiv.Sim.L.argvSetupL "D-0051.ll"])
    Orc.zero) = .fin {} (.ret (.int 32 (.val 7))) := by
  obtain ⟨s, hr⟩ := D0051_llvm2lean
  rw [Equiv.Whole.Glue.runL_argv, hr]
  rfl

end L

open Equiv.Bridge (PtrMap)

/-- **E2 fails on D-0051.ll**: Vellvm makes no claim (`gep_steps: no indices`), and `Agree` holds of
no `noClaim` observation. -/
theorem not_E2 (ι : PtrMap) : ¬ E2 ι d51P d51M "D-0051.ll" := by
  rintro ⟨f, args, hs, oV, hV, hA⟩
  rw [start_d51] at hs
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hs).symm
  rw [ObsV.unique hV obs_D0051, runL_d51] at hA
  exact hA.2

/-- **E1 fails on D-0051.ll**: the scope statement of the D-0051 entry. -/
theorem not_E1 (ι : PtrMap) : ¬ E1 ι d51P d51M "D-0051.ll" :=
  fun h => not_E2 ι h.E2

end Equiv.Differences.D0051
