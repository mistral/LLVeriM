import Equiv.Whole.UBFreeF4AlignLUBFree

/-! # D-0050 and D-0053: E3 fails, at every oracle (DIFFERENCES.md)

Both entries' Vellvm side is UB (`Vellvm.D0050.obs_D0050`, `Vellvm.D0053.obs_D0053`), and their
"e3: not reached" was an argument from the code: LLVM2Lean's declared alignment (a struct `alloca`'s,
`Ty.prefAlign`; a global's, `Ty.globalAlign`) is fixed by the front end, and no oracle changes it.
Here it is a theorem: `not_E3 : ¬ E3 ι p m file` on each.

E3 is `∃ o, Agree (obsV p) (obsL m o)`. Vellvm's observation is `.fin {} .ub`, so an agreeing
LLVM2Lean run would end in UB (`End.Agree`, Equiv/Obs.lean:146-150). It never does:
`D0050_llvm2lean_noUB` / `D0053_llvm2lean_noUB` (every oracle `o`: the run ends, and not in `.ub`),
from `UBFreeF4AlignLUBFree.d50_call` / `d53_call`, which hold at every oracle (`LibOk` is not used).
The statement is "no UB", not "ret 5": at some oracles the run may stop with a non-UB outcome
(`alloca`'s `oom`, `loadU`'s `.unsupported` refusals), which `d50_call`/`d53_call` leave open. Both
exclude agreement with Vellvm's UB, which is what E3 needs.

Rule 6: each entry's control, with the alignment that both sides honour (`explicit_align8_ctl.ll`,
`alloca {i8}, align 8`; `g_struct.ll`, `@g` alone), satisfies E3 (`E3_ctl`, both `i32 5` at
`Orc.zero`), so `not_E3` turns on the difference and not on the shape of the statement.
-/

open LLVM2Lean FVM LLVM2Lean.IR Equiv Equiv.Whole

namespace Equiv.Differences.D0050AllOracle
open Equiv.Differences.D0050 (d50M start_d50)
open Equiv.Differences.Vellvm.D0050 (d50P obs_D0050)
open Equiv.Bridge (PtrMap)

/-- A finished LLVM2Lean run whose outcome is not UB is not observed as UB. -/
theorem obsL_ne_ub {l : List Event} {r : Except Outcome Ret} {s : St}
    (hr : ∀ w, r ≠ .error (.ub w)) (out : Out) : ObsL (.ret l (r, s)) ≠ .fin out .ub := by
  intro h
  simp only [ObsL] at h
  rcases hev : L.events l with ⟨o, _ | sc⟩ <;> rw [hev] at h <;> simp only [Obs.fin.injEq] at h
  · obtain ⟨-, h⟩ := h
    rcases r with e | x
    · cases e <;> simp [L.finish] at h; exact hr _ rfl
    · rcases x <;> simp [L.finish] at h
  · exact absurd h.2 (by simp)

/-- **D-0050, LLVM2Lean, every oracle**: the run is never UB. -/
theorem D0050_llvm2lean_noUB (o : Orc) :
    ∃ l r s, runL d50M 0 (pure []) o = .ret l (r, s) ∧ ∀ w, r ≠ .error (.ub w) := by
  obtain ⟨s₁, hi⟩ := Equiv.Ops.InitModuleNoOomF4.initModule_ret_F4
    Equiv.Whole.UBFreeF4AlignLExamples.modF4_d50
    (by rw [Equiv.Differences.Vellvm.D0050.lower_d50]; decide +kernel)
    (by rw [Equiv.Differences.Vellvm.D0050.lower_d50]; decide +kernel) o
  rcases Equiv.Whole.UBFreeF4AlignLUBFree.d50_call o s₁ hi with ⟨l, v, s₂, hc, hh⟩ | ⟨l, e, s₂, hc, he⟩
  · exact ⟨_, _, _, Equiv.Whole.ExamplesRun.runL_of_call hi hc hh, fun w h => by cases h⟩
  · refine ⟨_, _, _, (Equiv.Whole.Glue.runL_nil _ _ _).trans (Equiv.Whole.Glue.runAt_of_call_err hi hc), ?_⟩
    intro w h; cases h; exact he w rfl

/-- **E3 fails on D-0050.ll**: Vellvm is UB, and no oracle makes LLVM2Lean's run UB. -/
theorem not_E3 (ι : PtrMap) : ¬ E3 ι d50P d50M "D-0050.ll" := by
  rintro ⟨f, args, hs, oV, hV, o, hA⟩
  rw [start_d50] at hs
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hs).symm
  rw [ObsV.unique hV obs_D0050] at hA
  obtain ⟨l, r, s, hr, hne⟩ := D0050_llvm2lean_noUB o
  rw [hr] at hA
  revert hA
  generalize hob : ObsL (.ret l (r, s)) = ob
  cases ob with
  | div c => simp [Agree]
  | fin out e =>
    cases e <;> simp [Agree, End.Agree]
    intro h; subst h; exact obsL_ne_ub hne _ hob


/-! ## The control (rule 6): `alloca {i8}, align 8` -/

/-- The control `explicit_align8_ctl.ll`, LLVM2Lean's front end. -/
def d50cM : LLVM2Lean.IR.Module := ll_file% "fixtures/d0050/explicit_align8_ctl.ll"

set_option maxRecDepth 100000 in
theorem d50c_run0 : Equiv.Differences.D0050.quietRet (Exec.run {} d50cM (Exec.callSetup d50cM 0 [])
    Orc.zero (fun _ _ _ => ()) 1000 ()) = some (.int 32 (.val 5)) := by decide +kernel

theorem start_d50c : startL d50cM "explicit_align8_ctl.ll" = some (0, pure []) :=
  Equiv.Whole.Glue.startL_main0 (fn := d50cM.funcs[0]) (by decide +kernel) (by rfl) (by rfl)

/-- **Rule 6**: on the control, E3 holds (both `i32 5` at `Orc.zero`): `not_E3` turns on the
missing `align`. -/
theorem E3_ctl (ι : PtrMap) : E3 ι Equiv.Differences.Vellvm.D0050.d50cP d50cM "explicit_align8_ctl.ll" := by
  refine ⟨0, pure [], start_d50c, _, Equiv.Differences.Vellvm.D0050.obs_D0050_ctl, Orc.zero, ?_⟩
  obtain ⟨s, hr⟩ := Equiv.Differences.D0050.quietRet_some d50c_run0
  rw [Equiv.Whole.Glue.runL_nil, Exec.runAt_of_done {} d50cM 0 [] Orc.zero _ 1000 () () #[] _ hr]
  exact ⟨rfl, Equiv.Bridge.ValRel.int (ι := ι) 32 (Vellvm.Numeric.Integers.repr 32 5)⟩

end Equiv.Differences.D0050AllOracle

namespace Equiv.Differences.D0053AllOracle
open Equiv.Whole.GlobalAlignF4 (d53M d53P)
open Equiv.Differences.D0053 (start_d53)
open Equiv.Differences.Vellvm.D0053 (obs_D0053)
open Equiv.Differences.D0050AllOracle (obsL_ne_ub)
open Equiv.Bridge (PtrMap)

/-- **D-0053, LLVM2Lean, every oracle**: the run is never UB. -/
theorem D0053_llvm2lean_noUB (o : Orc) :
    ∃ l r s, runL d53M 0 (pure []) o = .ret l (r, s) ∧ ∀ w, r ≠ .error (.ub w) := by
  obtain ⟨s₁, hi⟩ := Equiv.Ops.InitModuleNoOomF4.initModule_ret_F4
    Equiv.Whole.GlobalAlignF4.modF4_d53
    (by rw [Equiv.Whole.GlobalAlignF4.lower_d53]; decide +kernel)
    (by rw [Equiv.Whole.GlobalAlignF4.lower_d53]; decide +kernel) o
  obtain ⟨hgl, k, hk, hsz, hal, hlive, hhid⟩ := Equiv.Whole.UBFreeF4AlignLUBFree.d53_blk2 o s₁ hi
  rcases Equiv.Whole.UBFreeF4AlignLUBFree.d53_call o s₁ hi hgl k hk hsz hal hlive hhid with
    ⟨l, v, s₂, hc, hh⟩ | ⟨l, e, s₂, hc, he⟩
  · exact ⟨_, _, _, Equiv.Whole.ExamplesRun.runL_of_call hi hc hh, fun w h => by cases h⟩
  · refine ⟨_, _, _, (Equiv.Whole.Glue.runL_nil _ _ _).trans (Equiv.Whole.Glue.runAt_of_call_err hi hc), ?_⟩
    intro w h; cases h; exact he w rfl

/-- **E3 fails on D-0053.ll**: Vellvm is UB, and no oracle makes LLVM2Lean's run UB. -/
theorem not_E3 (ι : PtrMap) : ¬ E3 ι d53P d53M "D-0053.ll" := by
  rintro ⟨f, args, hs, oV, hV, o, hA⟩
  rw [start_d53] at hs
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hs).symm
  rw [ObsV.unique hV obs_D0053] at hA
  obtain ⟨l, r, s, hr, hne⟩ := D0053_llvm2lean_noUB o
  rw [hr] at hA
  revert hA
  generalize hob : ObsL (.ret l (r, s)) = ob
  cases ob with
  | div c => simp [Agree]
  | fin out e =>
    cases e <;> simp [Agree, End.Agree]
    intro h; subst h; exact obsL_ne_ub hne _ hob

/-! ## The control (rule 6): `g_struct.ll`, `@g` alone -/

/-- The control `g_struct.ll`, LLVM2Lean's front end. -/
def d53cM : LLVM2Lean.IR.Module := ll_file% "fixtures/d0053/g_struct.ll"

set_option maxRecDepth 100000 in
theorem d53c_run0 : Equiv.Differences.D0050.quietRet (Exec.run {} d53cM (Exec.callSetup d53cM 0 [])
    Orc.zero (fun _ _ _ => ()) 1000 ()) = some (.int 32 (.val 5)) := by decide +kernel

theorem start_d53c : startL d53cM "g_struct.ll" = some (0, pure []) :=
  Equiv.Whole.Glue.startL_main0 (fn := d53cM.funcs[0]) (by decide +kernel) (by rfl) (by rfl)

/-- **Rule 6**: on the control, E3 holds (both `i32 5` at `Orc.zero`). -/
theorem E3_ctl (ι : PtrMap) : E3 ι Equiv.Differences.Vellvm.D0053.d53cP d53cM "g_struct.ll" := by
  refine ⟨0, pure [], start_d53c, _, Equiv.Differences.Vellvm.D0053.obs_D0053_ctl, Orc.zero, ?_⟩
  obtain ⟨s, hr⟩ := Equiv.Differences.D0050.quietRet_some d53c_run0
  rw [Equiv.Whole.Glue.runL_nil, Exec.runAt_of_done {} d53cM 0 [] Orc.zero _ 1000 () () #[] _ hr]
  exact ⟨rfl, Equiv.Bridge.ValRel.int (ι := ι) 32 (Vellvm.Numeric.Integers.repr 32 5)⟩

end Equiv.Differences.D0053AllOracle
