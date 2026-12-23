import Equiv.Whole.F3AggParams
import Equiv.Corr.FragmentAggSig
import Equiv.Whole.ExamplesRunF1
import Equiv.Whole.ExamplesRunCommon
import Equiv.Whole.E3Examples
import Equiv.Whole.RunHypF3frNoMem
import Equiv.Whole.FnLower
import Equiv.Corr.ExamplesAggParam

/-!
# Rule 6: `call_agg.ll` (a struct passed and returned by value)

The program is `data/p3d-programs/F2/call_agg.ll`:
`{i32, i32} @swap({i32, i32} %p)` swaps the two fields, and `@main` returns `a * 10 + b` for
`{a, b} = @swap({3, 9})`, so `9 * 10 + 3 = 93`. It is in F3, F3fr, F4 and F4fr (`inF3_agg`, …).

* **Outside the existing theorems**: `@swap`'s parameter is a struct, so `scalarParamsD` fails
  (`not_scalarParams_agg`); `equiv_F3`, `equiv_F3fr`, `equiv_F4` and `equiv_F4fr` do not apply.
* **Premises of the new statements**: `aggParamsD` holds (`aggParams_agg`), and so do `CorrP`
  (`Corr.ExamplesAggParam.corrP_agg`), `FileOk`, `ArgcFileOk` (`@main` takes no argument). The run
  hypotheses are discharged for F3 and F3fr: the program has no memory instruction
  (`RunHypF3NoMem.runHypF3_noMem'`, `RunHypF3frNoMem.runHypF3fr_noMem'`). For F4 and F4fr they stay
  a hypothesis of the `agree_` theorem, as in `ExamplesRunF4`.
* **Both sides, evaluated (not read from the source)**: Vellvm observes `ret i32 93` with no output
  (`obs_agg`, by `vstep` through the call of `@swap`), and LLVM2Lean's run at `Orc.zero` returns
  `i32 93` with no output (`runL_agg_zero`, the fuelled driver evaluated in the kernel). The two agree
  (`agree_agg_zero`).
* **Through the statements**: `agree_agg_F3`, `agree_agg_F3fr`, `agree_agg_F4` and
  `agree_agg_F4fr` give the agreement from each statement, every premise discharged here except the
  F4/F4fr run hypotheses.
* **Mutation (rule 6, every premise kept)**: the object mutated is the **observation in the
  conclusion**, `93` → `94`. The program, its runs and every premise are unchanged. The mutated
  conclusion is false on both sides: Vellvm does not observe `94` (`not_obs_agg_94`, from `obs_agg` by
  `ObsV.unique`), and LLVM2Lean's real run at `Orc.zero` does not agree with it
  (`not_agree_agg_94`). So `E1`'s and `E2`'s agreement at this program pins the returned value
  (`not_conclusion_agg_94`).
* **Control (the premise is not vacuous and not trivial)**: `@swap`'s parameter changed to
  `{i32, ptr}` (a pointer leaf) fails `aggParamsD` (`not_aggParams_swapPtr`); `{i32, i64}` (no
  pointer leaf) passes it (`aggParams_swapParam64`).
-/

namespace Equiv.Whole.F3AggParamsExamples

open Equiv Equiv.Corr Equiv.Whole Vellvm.Numeric Vellvm.Semantics.DynamicValues
open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.TypToDtyp Vellvm.Syntax.CFG
  Vellvm.Syntax.Traversal Vellvm.Semantics.TopLevel Vellvm.Syntax.ModuleRefs
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Equiv.Sim
open Equiv.Bridge (PtrMap ValRel)
open Equiv.Corr.ExamplesAggParam (aggP aggV aggM lower_agg corrP_agg mutProto swapParam64)
open Equiv.Whole.F3AggParams
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

/-! ## Premises -/

theorem inF3_agg : Equiv.Fragment.InF3 aggP := by decide +kernel
theorem inF3fr_agg : Equiv.Fragment.InF3fr aggP := by decide +kernel
theorem inF4_agg : Equiv.Fragment.InF4 aggP := by decide +kernel
theorem inF4fr_agg : Equiv.Fragment.InF4fr aggP := by decide +kernel

/-- Outside the existing theorems: `@swap`'s `{i32, i32}` parameter is not an integer or a pointer. -/
theorem not_scalarParams_agg : scalarParamsD aggP = false := by decide +kernel
/-- The new premise holds: `{i32, i32}` has no pointer leaf. -/
theorem aggParams_agg : aggParamsD aggP = true := by decide +kernel

theorem fileOk_agg : FileOk "call_agg.ll" := by unfold FileOk; decide +kernel

theorem start_agg : startL aggM "call_agg.ll" = some (1, pure []) :=
  Equiv.Whole.Glue.startL_main0 (fn := aggM.funcs[1]) (by decide +kernel) (by rfl) (by rfl)

/-- `ArgcFileOk`: `@main` takes no arguments (`argcFileOk_of_main0`). -/
theorem argcFileOk_agg : GlueF3.ArgcFileOk aggM "call_agg.ll" :=
  GlueF3.argcFileOk_of_main0 (f := 1) (fn := aggM.funcs[1]) _ (by decide +kernel) (by rfl) (by rfl)

/-- `RunHypF3`: `call_agg.ll` has no memory instruction. -/
theorem runHypF3_agg : GlueF3.RunHypF3 aggP :=
  RunHypF3NoMem.runHypF3_noMem' lower_agg (by decide +kernel)

/-- `RunHypF3fr`: `call_agg.ll` has no memory instruction. -/
theorem runHypF3fr_agg : RunHypF3fr.RunHypF3fr aggP :=
  RunHypF3frNoMem.runHypF3fr_noMem' lower_agg (by decide +kernel)

/-! ## Both sides, evaluated -/

/-- Vellvm's observation of `call_agg.ll`: `ret i32 93`, no output. -/
def aggObs : Obs dvalue := .fin {} (.ret (DVALUE_I 32 (Integers.repr 32 93)))

section obsAgg
open Equiv.Whole.ExamplesRunCommon (vagg EOU_map_ret pos_eq_dec_self)
attribute [local simp] ExamplesRunCommon.t2d_I ExamplesRunCommon.t2d_Pointer ExamplesRunCommon.t2d_Function
  ExamplesRunCommon.t2d_Void ExamplesRunCommon.t2d_Array ExamplesRunCommon.t2d_Struct ExamplesRunCommon.t2d_Vector_I
set_option linter.unusedSimpArgs false
set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
/-- Vellvm's run of `call_agg.ll` returns `i32 93` with no output (by `vstep`, through the call of
`@swap({i32, i32} {3, 9})`). -/
theorem obs_agg : ObsV (runV aggP) aggObs := by
  unfold runV aggObs
  vstep [show convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS (link_all [aggP] []))) = aggV from lower_agg,
    aggV, vagg, EOU_map_ret, Vellvm.Semantics.DynamicValues.poison_of_dtyp,
    pos_eq_dec_self, ITree.fmap_eq, ITree.map_eq_bind]
  all_goals simp (config := {decide := true}) only [ObsV_Tau, ObsV_Ret, ObsV_Vis_UB, and_self, and_true]
end obsAgg

section L
open LLVM2Lean FVM LLVM2Lean.IR
open Equiv.Whole.E3Examples (quietRet ObsL_of_quietRet)

/-- LLVM2Lean's run of `call_agg.ll`'s `@main` (index 1) at `Orc.zero`: it returns `i32 93` with no
output (the fuelled driver, evaluated in the kernel). -/
theorem run_agg_zero : quietRet (Exec.run {} aggM (Exec.callSetup aggM 1 [])
    Orc.zero (fun _ _ _ => ()) 1000 ()) = some (.int 32 (.val 93)) := by decide +kernel

theorem runL_agg_zero :
    ObsL (runL aggM 1 (pure []) Orc.zero) = .fin {} (.ret (.int 32 (.val 93))) :=
  ObsL_of_quietRet run_agg_zero
end L

/-- `i32 93` on both sides is related by `RetRel`. -/
theorem retRel_93 (ι : PtrMap) :
    RetRel ι (DVALUE_I 32 (Integers.repr 32 93)) (.int 32 (.val 93)) :=
  ValRel.int (ι := ι) 32 (Integers.repr 32 93)

/-- **The two runs agree** at `Orc.zero`: Vellvm's `ret i32 93` and LLVM2Lean's `ret i32 93`. -/
theorem agree_agg_zero (ι : PtrMap) :
    Agree (RetRel ι) aggObs (ObsL (runL aggM 1 (pure []) FVM.Orc.zero)) := by
  rw [runL_agg_zero]; exact ⟨rfl, retRel_93 ι⟩

/-! ## Through the statements

Every premise of each statement is discharged above, except the run hypotheses of F4 and F4fr. -/

/-- **`call_agg.ll` once `equiv_F3_aggp_stmt` holds**: LLVM2Lean agrees with Vellvm's `ret i32 93`
under every oracle. -/
theorem agree_agg_F3 (h : equiv_F3_aggp_stmt) (ι : PtrMap) (o : FVM.Orc) :
    Agree (RetRel ι) aggObs (ObsL (runL aggM 1 (pure []) o)) :=
  ExamplesRunF1.agree_of_E1 (h ι _ _ _ inF3_agg corrP_agg fileOk_agg argcFileOk_agg aggParams_agg
    runHypF3_agg) start_agg obs_agg o

/-- **`call_agg.ll` once `equiv_F3fr_aggp_stmt` holds**: agreement at `Orc.zero`. -/
theorem agree_agg_F3fr (h : equiv_F3fr_aggp_stmt) (ι : PtrMap) :
    Agree (RetRel ι) aggObs (ObsL (runL aggM 1 (pure []) FVM.Orc.zero)) := by
  obtain ⟨f', a', hs', oV', hV', hA⟩ :=
    h ι _ _ _ inF3fr_agg aggParams_agg corrP_agg fileOk_agg argcFileOk_agg runHypF3fr_agg
  rw [start_agg] at hs'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hs')
  rw [ObsV.unique obs_agg hV']; exact hA

/-- **`call_agg.ll` once `equiv_F4_aggp_stmt` holds**, given its run hypotheses: agreement at every
`LibOk` oracle. -/
theorem agree_agg_F4 (h : equiv_F4_aggp_stmt) (hrun : GlueF4.RunHypF4 aggP) (ι : PtrMap)
    (o : FVM.Orc) (ho : LibOk aggM "call_agg.ll" o) :
    Agree (RetRel ι) aggObs (ObsL (runL aggM 1 (pure []) o)) := by
  obtain ⟨f', a', hs', oV', hV', hA⟩ :=
    h ι _ _ _ inF4_agg aggParams_agg corrP_agg fileOk_agg argcFileOk_agg hrun
  rw [start_agg] at hs'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hs')
  rw [ObsV.unique obs_agg hV']; exact hA o ho

/-- **`call_agg.ll` once `equiv_F4fr_aggp_stmt` holds**, given its run hypotheses: agreement at
`Orc.zero`. -/
theorem agree_agg_F4fr (h : equiv_F4fr_aggp_stmt) (hrun : GlueF4fr.RunHypF4fr aggP) (ι : PtrMap) :
    Agree (RetRel ι) aggObs (ObsL (runL aggM 1 (pure []) FVM.Orc.zero)) := by
  obtain ⟨f', a', hs', oV', hV', hA⟩ :=
    h ι _ _ _ inF4fr_agg aggParams_agg corrP_agg fileOk_agg argcFileOk_agg hrun
  rw [start_agg] at hs'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hs')
  rw [ObsV.unique obs_agg hV']; exact hA

/-! ## Mutation that keeps every premise true (rule 6, conclusion-level)

The object mutated is the **observation in the conclusion**, `ret i32 93` → `ret i32 94`. The
program `aggP`/`aggM`, its runs and every premise discharged above (`inF3_agg`, …, `aggParams_agg`,
`corrP_agg`, `fileOk_agg`, `argcFileOk_agg`, `runHypF3_agg`, `runHypF3fr_agg`) are unchanged. The
mutated conclusion is false on both sides. -/

/-- The mutated observation: `ret i32 94`. -/
def aggObs94 : Obs dvalue := .fin {} (.ret (DVALUE_I 32 (Integers.repr 32 94)))

/-- Vellvm's run does not observe `ret i32 94` (its only observation is `obs_agg`'s `93`). -/
theorem not_obs_agg_94 : ¬ ObsV (runV aggP) aggObs94 := by
  intro h
  have := ObsV.unique obs_agg h
  unfold aggObs aggObs94 at this
  injection this with _ he
  injection he with he
  injection he with he
  injection he with _ he
  exact absurd he (by decide +kernel)

/-- LLVM2Lean's real run at `Orc.zero` (`i32 93`) does not agree with `ret i32 94`. -/
theorem not_agree_agg_94 (ι : PtrMap) :
    ¬ Agree (RetRel ι) aggObs94 (ObsL (runL aggM 1 (pure []) FVM.Orc.zero)) := by
  rw [runL_agg_zero]
  rintro ⟨-, h⟩
  have h' : RetRel ι (DVALUE_I 32 (Integers.repr 32 94)) (.int 32 (.val 93)) := h
  have h'' := Equiv.Bridge.valRel?_complete (RetRel_indep ι Equiv.Bridge.PtrMap.empty _ _ h')
  revert h''; decide +kernel

/-- **The mutated conclusion is false**: `E2`'s (so `E1`'s and `E1ok`'s) agreement at
`call_agg.ll`'s entry, with the observation fixed to `ret i32 94`, fails, every premise unchanged. -/
theorem not_conclusion_agg_94 (ι : PtrMap) :
    ¬ (ObsV (runV aggP) aggObs94 ∧ Agree (RetRel ι) aggObs94 (ObsL (runL aggM 1 (pure []) FVM.Orc.zero))) :=
  fun h => not_agree_agg_94 ι h.2

/-! ## Control: a pointer leaf fails the premise -/

/-- `@swap`'s parameter becomes `{i32, ptr}` (`@main`'s prototype has no parameter). -/
def swapParamPtr : typ → typ
  | TYPE_Function r [TYPE_Struct [a, _]] va => TYPE_Function r [TYPE_Struct [a, TYPE_Pointer Option.none]] va
  | t => t

/-- An aggregate parameter with a pointer leaf fails `aggParamsD`. -/
theorem not_aggParams_swapPtr : aggParamsD (mutProto swapParamPtr aggP) = false := by decide +kernel

/-- An aggregate parameter with no pointer leaf, of another width, passes it. -/
theorem aggParams_swapParam64 : aggParamsD (mutProto swapParam64 aggP) = true := by decide +kernel

/-! ## The new LLVM2Lean-side fragments (`Corr/FragmentAggSig.lean`)

`sigL4?` (pinned in reviewed statements, unchanged) rejects `call_agg.ll`'s module, since `@swap`
takes `{i32, i32}`; `sigL4a?` accepts it. The module is in `InF4aL`/`InF4afrL` (and `InF3aL`) but not
in `InF4L`, both by evaluation and through `inF4aL_of_corrP` from the program side. -/

theorem not_sigL4_agg : sigL4? aggM = false := by decide +kernel
theorem sigL4a_agg : sigL4a? aggM = true := by decide +kernel
theorem not_inF4L_agg : ¬ InF4L aggM := fun h => Bool.false_ne_true (not_sigL4_agg ▸ h.2)
theorem inF4aL_agg : InF4aL aggM := by decide +kernel
theorem inF4afrL_agg : InF4afrL aggM := by decide +kernel
theorem inF3aL_agg : InF3aL aggM := by decide +kernel

/-- The same membership from the program side: `lower_F4` and `inF4aL_of_corrP` with
`aggParamsD` (`scalarParamsD` fails, so `inF4L_of_corrP` does not apply). -/
theorem inF4aL_agg' : InF4aL aggM :=
  inF4aL_of_corrP (lower_F4 aggP inF4_agg) inF4_agg aggParams_agg corrP_agg
theorem inF4afrL_agg' : InF4afrL aggM :=
  inF4afrL_of_corrP (lower_F4fr aggP inF4fr_agg) inF4fr_agg aggParams_agg corrP_agg

/-- `@swap`'s LLVM2Lean parameter list replaced by `ps`. -/
def swapParamsL (ps : List LLVM2Lean.IR.Ty) (m : LLVM2Lean.IR.Module) : LLVM2Lean.IR.Module :=
  { m with funcs := m.funcs.map fun f =>
      if f.name == "swap" then { f with ty := { f.ty with params := ps } } else f }

/-- **Mutations of `sigL4a?`** (the widening is exactly "pointer or no pointer leaf"): `@swap`
taking `{i32, ptr}` (a pointer leaf) or `{i32, float}` (a float leaf, outside
F2's register types) is rejected; `{i32, i64}` and `<2 x i32>` are accepted. -/
theorem not_sigL4a_swapPtr :
    sigL4a? (swapParamsL [.struct false [.int 32, .ptr 0]] aggM) = false := by decide +kernel
theorem not_sigL4a_swapFloat :
    sigL4a? (swapParamsL [.struct false [.int 32, .fp .float]] aggM) = false := by decide +kernel
theorem sigL4a_swap64 :
    sigL4a? (swapParamsL [.struct false [.int 32, .int 64]] aggM) = true := by decide +kernel
theorem sigL4a_swapVec :
    sigL4a? (swapParamsL [.vec 2 (.int 32)] aggM) = true := by decide +kernel
/-- The old `sigL4?` rejects the accepted ones too (they are what the widening adds). -/
theorem not_sigL4_swap64 :
    sigL4? (swapParamsL [.struct false [.int 32, .int 64]] aggM) = false := by decide +kernel

end Equiv.Whole.F3AggParamsExamples
