import Equiv.Differences.Vellvm.D0049
import Equiv.Differences.MemKit

/-! # D-0049: `puts` of a string with a poison byte, the scope statement (DIFFERENCES.md)

Program `differences/D-0049.ll`: `@s = global [2 x i8] c"A\00"`, `store i8 poison, ptr @s`,
`call i32 @puts(ptr @s)`, `ret i32 0`.

- **Vellvm** (`Vellvm.D0049.obs_D0049`): `puts_denotation`'s `i8_str_index` raises "i8_str_index
  failed with non-DVALUE_I8 poison", a `FailureE`, so the run makes no claim (`noClaim .vFailure`).
  The control `puts_global_ok.ll` (`store i8 66`) prints `B\n` and returns `i32 0`
  (`Vellvm.D0049.obs_D0049_ctl`): the mutation that moves the program across the difference.
- **LLVM2Lean** (`d49_run0`, `runL_d49`): UB "C string: a byte is poison" at `Orc.zero`, with no
  output, evaluated in the kernel (`decide +kernel`): `puts` reads its argument with `readCStr`.
- **Scope** (`not_E2`, `not_E1`): the entry's class is scope. Vellvm's observation is
  `noClaim .vFailure`, so `Agree` cannot hold and neither E2 nor E1 holds of D-0049.ll. Only
  `Orc.zero` is proved for LLVM2Lean.
-/

namespace Equiv.Differences.D0049
open Vellvm.Numeric Vellvm.Semantics.DynamicValues
open Equiv Equiv.Corr Equiv.Whole Equiv.Sim
open Equiv.Differences.Vellvm.D0049 (d49P obs_D0049)

section L
open LLVM2Lean FVM LLVM2Lean.IR Equiv.Differences.MemKit
/-- D-0049.ll, LLVM2Lean's front end. -/
def d49M : LLVM2Lean.IR.Module := ll_file% "differences/D-0049.ll"

/-- The UB reason of a finished run of the fuelled driver with no output, if any. -/
def quietUb : Exec.Halt Event MCfg MEnd × Unit → Option String
  | (.done out (.error (.ub why), _), _) => if out.isEmpty then some why else none
  | _ => none

theorem quietUb_some {r : Exec.Halt Event MCfg MEnd × Unit} {why : String} (h : quietUb r = some why) :
    ∃ s, r = (.done #[] (.error (.ub why), s), ()) := by
  obtain ⟨h1, ⟨⟩⟩ := r
  cases h1 with
  | done out y =>
    obtain ⟨e, s⟩ := y
    cases e with
    | error rr =>
      cases rr with
      | ub w =>
        simp only [quietUb] at h
        split at h
        · rename_i he; simp only [Option.some.injEq] at h; subst h
          simp only [Array.isEmpty_iff] at he; subst he; exact ⟨s, rfl⟩
        · cases h
      | _ => simp [quietUb] at h
    | ok _ => simp [quietUb] at h
  | _ => simp [quietUb] at h

set_option maxRecDepth 100000 in
/-- LLVM2Lean's run of D-0049.ll at `Orc.zero`, evaluated in the kernel: UB on the poison byte,
with no output. -/
theorem d49_run0 : quietUb (Exec.run {} d49M (Exec.callSetup d49M 0 []) Orc.zero
    (fun _ _ _ => ()) 1000 ()) = some "C string: a byte is poison" := by decide +kernel

/-- **LLVM2Lean**, D-0049.ll: at the entry point `IR.runAt` and `Orc.zero`, UB "C string: a byte is
poison" with no output. -/
theorem D0049_llvm2lean :
    ∃ s, runAt {} d49M 0 [] Orc.zero = .ret [] (.error (.ub "C string: a byte is poison"), s) := by
  obtain ⟨s, hr⟩ := quietUb_some d49_run0
  exact ⟨_, Exec.runAt_of_done {} d49M 0 [] Orc.zero _ 1000 () () #[] _ hr⟩

/-- The same run as an observation. -/
theorem runL_d49 : ObsL (runL d49M 0 (pure []) Orc.zero) = .fin {} .ub := by
  obtain ⟨s, hr⟩ := D0049_llvm2lean
  rw [Equiv.Whole.Glue.runL_nil, hr]
  rfl

theorem start_d49 : startL d49M "D-0049.ll" = some (0, pure []) :=
  Equiv.Whole.Glue.startL_main0 (fn := d49M.funcs[0]) (by decide +kernel) (by rfl) (by rfl)

end L

/-- **D-0049.ll is in F4**, by the kernel. -/
theorem inF4_d49 : Equiv.Fragment.InF4 d49P := by decide +kernel

open Equiv.Bridge (PtrMap)

/-- **E2 fails on D-0049.ll**: Vellvm makes no claim (`i8_str_index` on a poison byte), and `Agree`
holds of no `noClaim` observation. -/
theorem not_E2 (ι : PtrMap) : ¬ E2 ι d49P d49M "D-0049.ll" := by
  rintro ⟨f, args, hs, oV, hV, hA⟩
  rw [start_d49] at hs
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hs).symm
  rw [ObsV.unique hV obs_D0049, runL_d49] at hA
  exact hA.2

/-- **E1 fails on D-0049.ll**, a program in F4 (`inF4_d49`): the scope statement of the D-0049
entry. Inside F4..F6 the theorems exclude it by the run hypothesis `PutsDefined` (`RunHypF4`). -/
theorem not_E1 (ι : PtrMap) : ¬ E1 ι d49P d49M "D-0049.ll" :=
  fun h => not_E2 ι h.E2

end Equiv.Differences.D0049
