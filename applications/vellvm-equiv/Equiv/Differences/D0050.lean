import Equiv.Differences.Vellvm.D0050

/-! # D-0050: an `alloca` of a struct without `align`, the ¬E1 witness (DIFFERENCES.md)

Program `differences/D-0050.ll`: `%p = alloca {i8}` without `align`, `store i8 5` at
`align 1`, `load i8, ptr %p, align 8`, then `ret` the zero-extended byte.

- **Vellvm** (`Vellvm.D0050.obs_D0050`): UB "Load with overestimated alignment.". The `alloca` takes
  the struct's preferred alignment (the maximum of its fields', 1 for `{i8}`) and lands at address
  44. The control `explicit_align8_ctl.ll` (`alloca {i8}, align 8`) returns `i32 5`
  (`Vellvm.D0050.obs_D0050_ctl`): the mutation that moves the program across the difference.
- **LLVM2Lean** (`D0050_llvm2lean`, `runL_d50`): `ret 5` at `Orc.zero`, evaluated in the kernel
  (`decide +kernel`). As LLParser does, the front end gives a struct `alloca` at least alignment 8,
  so the `align 8` load is allowed.
- **¬E1** (`not_E1`): at `Orc.zero` Vellvm ends in UB and LLVM2Lean returns `i32 5`, so E2 fails, and
  E1 fails with it. Only `Orc.zero` is proved for LLVM2Lean. The recorded runs give `ret 5` in det
  and seeds 1-8, and E1's failure needs no more.
-/

namespace Equiv.Differences.D0050
open Vellvm.Numeric Vellvm.Semantics.DynamicValues
open Equiv Equiv.Corr Equiv.Whole Equiv.Sim
open Equiv.Differences.Vellvm.D0050 (d50P obs_D0050)

section L
open LLVM2Lean FVM LLVM2Lean.IR
/-- D-0050.ll, LLVM2Lean's front end. -/
def d50M : LLVM2Lean.IR.Module := ll_file% "differences/D-0050.ll"

/-- The returned value of a finished run of the fuelled driver with no output, if any. -/
def quietRet : Exec.Halt Event MCfg MEnd × Unit → Option Val
  | (.done out (.ok (.ret v), _), _) => if out.isEmpty then some v else none
  | _ => none

theorem quietRet_some {r : Exec.Halt Event MCfg MEnd × Unit} {v : Val} (h : quietRet r = some v) :
    ∃ s, r = (.done #[] (.ok (.ret v), s), ()) := by
  obtain ⟨h1, ⟨⟩⟩ := r
  cases h1 with
  | done out y =>
    obtain ⟨e, s⟩ := y
    cases e with
    | ok rr =>
      cases rr with
      | ret w =>
        simp only [quietRet] at h
        split at h
        · rename_i he; simp only [Option.some.injEq] at h; subst h
          simp only [Array.isEmpty_iff] at he; subst he; exact ⟨s, rfl⟩
        · cases h
      | _ => simp [quietRet] at h
    | error _ => simp [quietRet] at h
  | _ => simp [quietRet] at h

set_option maxRecDepth 100000 in
/-- LLVM2Lean's run of D-0050.ll at `Orc.zero`, evaluated in the kernel: `ret 5`. -/
theorem d50_run0 : quietRet (Exec.run {} d50M (Exec.callSetup d50M 0 []) Orc.zero
    (fun _ _ _ => ()) 1000 ()) = some (.int 32 (.val 5)) := by decide +kernel

/-- **LLVM2Lean**, D-0050.ll: at the entry point `IR.runAt` and `Orc.zero`, `@main` returns `i32 5`
with no output. -/
theorem D0050_llvm2lean : ∃ s, runAt {} d50M 0 [] Orc.zero = .ret [] (.ok (.ret (.int 32 (.val 5))), s) := by
  obtain ⟨s, hr⟩ := quietRet_some d50_run0
  exact ⟨s, Exec.runAt_of_done {} d50M 0 [] Orc.zero _ 1000 () () #[] _ hr⟩

/-- The same run as an observation. -/
theorem runL_d50 : ObsL (runL d50M 0 (pure []) Orc.zero) = .fin {} (.ret (.int 32 (.val 5))) := by
  obtain ⟨s, hr⟩ := quietRet_some d50_run0
  rw [Equiv.Whole.Glue.runL_nil, Exec.runAt_of_done {} d50M 0 [] Orc.zero _ 1000 () () #[] _ hr]
  rfl

theorem start_d50 : startL d50M "D-0050.ll" = some (0, pure []) :=
  Equiv.Whole.Glue.startL_main0 (fn := d50M.funcs[0]) (by decide +kernel) (by rfl) (by rfl)

end L

/-- **D-0050.ll is in F3**, by the kernel. -/
theorem inF3_d50 : Equiv.Fragment.InF3 d50P := by decide +kernel

open Equiv.Bridge (PtrMap)

/-- **E2 fails on D-0050.ll**: at `Orc.zero` Vellvm is UB and LLVM2Lean returns `i32 5`. -/
theorem not_E2 (ι : PtrMap) : ¬ E2 ι d50P d50M "D-0050.ll" := by
  rintro ⟨f, args, hs, oV, hV, hA⟩
  rw [start_d50] at hs
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hs).symm
  rw [ObsV.unique hV obs_D0050, runL_d50] at hA
  exact hA.2

/-- **E1 fails on D-0050.ll** (both-allowed), a program (`inF3_d50`): the D-0050 entry's
witness. The theorems exclude it by the run hypothesis AlignedRun (RunHypF3). -/
theorem not_E1 (ι : PtrMap) : ¬ E1 ι d50P d50M "D-0050.ll" :=
  fun h => not_E2 ι h.E2

end Equiv.Differences.D0050
