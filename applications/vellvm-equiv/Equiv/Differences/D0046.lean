import Equiv.Differences.Vellvm.D0046
import Equiv.Differences.D0050

/-! # D-0046: a definition named `malloc`, the scope statement (DIFFERENCES.md)

Program `differences/D-0046.ll`: `define i32 @malloc(i32 %x) { ret i32 0 }` (never called)
and `define i32 @main() { ret i32 0 }`.

- **Vellvm** (`Vellvm.D0046.obs_D0046`): `@malloc`'s name is one `is_intrinsic` accepts, so
  `allocate_declaration` gives it no address and `address_one_function`'s `gread` fails ("Could not
  look up global id malloc"), a `FailureE`: no claim (`noClaim .vFailure`). The control
  `define_other_ctl.ll` (`@mymalloc`) returns `i32 0` (`Vellvm.D0046.obs_D0046_ctl`): the mutation that
  moves the program across the difference.
- **LLVM2Lean** (`d46_run0`, `runL_d46`): the front end accepts the module (`ll_file%`
  elaborates it; only `llvm.*` definitions and C library prototypes are refused), and `@main` returns
  `i32 0` at `Orc.zero`, evaluated in the kernel (`decide +kernel`).
- **Scope** (`not_E2`, `not_E1`): the entry's class is scope. Vellvm's observation is
  `noClaim .vFailure`, outside the scope of `Agree`, so neither E2 nor E1 holds of D-0046.ll; that is
  no disagreement about an LLVM program's meaning, only Vellvm's refusal of a valid module it does not
  implement. Only `Orc.zero` is proved for LLVM2Lean.
-/

namespace Equiv.Differences.D0046
open Vellvm.Numeric Vellvm.Semantics.DynamicValues
open Equiv Equiv.Corr Equiv.Whole Equiv.Sim
open Equiv.Differences.Vellvm.D0046 (d46P obs_D0046)
open Equiv.Differences.D0050 (quietRet quietRet_some)

section L
open LLVM2Lean FVM LLVM2Lean.IR
/-- D-0046.ll, LLVM2Lean's front end (it accepts the module). -/
def d46M : LLVM2Lean.IR.Module := ll_file% "differences/D-0046.ll"

set_option maxRecDepth 100000 in
/-- LLVM2Lean's run of D-0046.ll's `@main` (no parameters) at `Orc.zero`, evaluated in the kernel:
`ret 0`. -/
theorem d46_run0 : quietRet (Exec.run {} d46M (Exec.callSetup d46M 1 []) Orc.zero
    (fun _ _ _ => ()) 1000 ()) = some (.int 32 (.val 0)) := by decide +kernel

/-- **LLVM2Lean**, D-0046.ll: at `Orc.zero`, `@main` returns `i32 0` with no output. -/
theorem runL_d46 : ObsL (runL d46M 1 (pure []) Orc.zero) = .fin {} (.ret (.int 32 (.val 0))) := by
  obtain ⟨s, hr⟩ := quietRet_some d46_run0
  rw [Equiv.Whole.Glue.runL_nil, Exec.runAt_of_done {} d46M 1 [] Orc.zero _ 1000 () () #[] _ hr]
  rfl

theorem start_d46 : startL d46M "D-0046.ll" = some (1, pure []) :=
  Equiv.Whole.Glue.startL_main0 (fn := d46M.funcs[1]) (by decide +kernel) (by rfl) (by rfl)

end L

open Equiv.Bridge (PtrMap)

/-- **E2 fails on D-0046.ll**: Vellvm makes no claim (no address for `@malloc`), and `Agree` holds
of no `noClaim` observation. -/
theorem not_E2 (ι : PtrMap) : ¬ E2 ι d46P d46M "D-0046.ll" := by
  rintro ⟨f, args, hs, oV, hV, hA⟩
  rw [start_d46] at hs
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hs).symm
  rw [ObsV.unique hV obs_D0046, runL_d46] at hA
  exact hA.2

/-- **E1 fails on D-0046.ll**: the scope statement of the D-0046 entry. -/
theorem not_E1 (ι : PtrMap) : ¬ E1 ι d46P d46M "D-0046.ll" :=
  fun h => not_E2 ι h.E2

end Equiv.Differences.D0046
