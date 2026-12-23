import Equiv.Differences.Vellvm.D0053
import Equiv.Differences.D0050

/-! # D-0053: a global without `align`, the ¬E1 witness (DIFFERENCES.md)

Program `differences/D-0053.ll`: `@a = global i8 1`, `@g = global {i8} { i8 5 }` (no `align`),
then `load i8, ptr @g, align 8` in `@main`, which returns the zero-extended byte.

- **Vellvm** (`Vellvm.D0053.obs_D0053`): UB "Load with overestimated alignment.". `@g` gets its
  type's preferred alignment (1 for `{i8}`) and is packed right after `@a`. The control
  `g_struct.ll` (`@g` alone) returns `i32 5` (`Vellvm.D0053.obs_D0053_ctl`): removing `@a` moves the
  program across the difference.
- **LLVM2Lean** (`D0053_llvm2lean`, `runL_d53`): `ret 5` at `Orc.zero`, evaluated in the kernel
  (`decide +kernel`), global initialisation included. A global without `align` is placed at
  `Ty.globalAlign` (at least 8 for a struct), so the `align 8` load is allowed.
- **¬E1** (`not_E1`): at `Orc.zero` Vellvm ends in UB and LLVM2Lean returns `i32 5`, so E2 fails, and
  E1 fails with it. Only `Orc.zero` is proved for LLVM2Lean. The recorded runs give `ret 5` in det
  and seeds 1-8, and E1's failure needs no more.

D-0053.ll is in F4 (`GlobalAlignF4.inF4_d53`). F4's theorem excludes it with the run hypothesis
RunF3On4 (`GlobalAlignF4.not_runF3On4_d53`), so this witness is off `equiv_F4`'s path.
-/

namespace Equiv.Differences.D0053
open Vellvm.Numeric Vellvm.Semantics.DynamicValues
open Equiv Equiv.Corr Equiv.Whole Equiv.Sim
open Equiv.Differences.Vellvm.D0053 (obs_D0053)
open Equiv.Whole.GlobalAlignF4 (d53P d53M inF4_d53)
open Equiv.Differences.D0050 (quietRet quietRet_some)

section L
open LLVM2Lean FVM LLVM2Lean.IR

set_option maxRecDepth 100000 in
/-- LLVM2Lean's run of D-0053.ll at `Orc.zero`, evaluated in the kernel: `ret 5`. -/
theorem d53_run0 : quietRet (Exec.run {} d53M (Exec.callSetup d53M 0 []) Orc.zero
    (fun _ _ _ => ()) 1000 ()) = some (.int 32 (.val 5)) := by decide +kernel

/-- **LLVM2Lean**, D-0053.ll: at the entry point `IR.runAt` and `Orc.zero`, `@main` returns `i32 5`
with no output. -/
theorem D0053_llvm2lean : ∃ s, runAt {} d53M 0 [] Orc.zero = .ret [] (.ok (.ret (.int 32 (.val 5))), s) := by
  obtain ⟨s, hr⟩ := quietRet_some d53_run0
  exact ⟨s, Exec.runAt_of_done {} d53M 0 [] Orc.zero _ 1000 () () #[] _ hr⟩

/-- The same run as an observation. -/
theorem runL_d53 : ObsL (runL d53M 0 (pure []) Orc.zero) = .fin {} (.ret (.int 32 (.val 5))) := by
  obtain ⟨s, hr⟩ := quietRet_some d53_run0
  rw [Equiv.Whole.Glue.runL_nil, Exec.runAt_of_done {} d53M 0 [] Orc.zero _ 1000 () () #[] _ hr]
  rfl

theorem start_d53 : startL d53M "D-0053.ll" = some (0, pure []) :=
  Equiv.Whole.Glue.startL_main0 (fn := d53M.funcs[0]) (by decide +kernel) (by rfl) (by rfl)

end L

open Equiv.Bridge (PtrMap)

/-- **E2 fails on D-0053.ll**: at `Orc.zero` Vellvm is UB and LLVM2Lean returns `i32 5`. -/
theorem not_E2 (ι : PtrMap) : ¬ E2 ι d53P d53M "D-0053.ll" := by
  rintro ⟨f, args, hs, oV, hV, hA⟩
  rw [start_d53] at hs
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hs).symm
  rw [ObsV.unique hV obs_D0053, runL_d53] at hA
  exact hA.2

/-- **E1 fails on D-0053.ll** (both-allowed), a program in F4 (`inF4_d53`): the D-0053 entry's
witness. Inside F4..F6 the theorems exclude it by the run hypothesis RunF3On4 over `logG`
(`GlobalAlignF4.not_runF3On4_d53`). -/
theorem not_E1 (ι : PtrMap) : ¬ E1 ι d53P d53M "D-0053.ll" :=
  fun h => not_E2 ι h.E2

end Equiv.Differences.D0053
