import Equiv.Whole.NoFrag4Call
import Equiv.Ops.MemInvInitF4Examples2
import Equiv.Sim.LocalsLive4Examples

/-!
# Rule 6 for `NoFrag4Call`

* instance `argc_noFragG_mainSetupL`: `noFragG_of_mainSetupL` on `argc_f4.ll`'s zero-oracle
  `mainSetupL` run (`MemInvInitF4Examples2.modF4_A`, `mainSetup_A_o0`): the glue's entry premise
  `NoFragG` is proved, not assumed;
* instance `P_noFragG_initModule`: `noFragG_of_initModule` on `MemInvInitF4Examples`' module `mP`
  after its zero-oracle `initModule` run;
* instance `argc_noFrag4_main`: `noFrag4_main_argc` at argc's `@main(i32, ptr)` with the entry state
  of the first instance, for any `μ` and any `argv` pointer;
* mutation `argc_not_argBlockOk`: on the same run (`LocalsLive4Examples.argcRun`), under the map
  `μ5` relating Vellvm's `argv` allocation to block 5, `argv`'s allocation is not `ArgBlockOk`:
  passing `argv`'s pointer (rather than a pointer into a fragment-free block) to a callee breaks
  `noFrag4_callSt`'s premise, so it is not vacuous;
* mutation `argc_not_noFrag4_argv_arg`: that callee frame, with `argv`'s pointer in an argument that
  is not excluded, indeed fails `NoFrag4`.

The run-level mutation for `NoFragG` (a fragment byte copied into `@g`) is
`NoFragInvExamples.argc_not_noFragG_copy`; the `ModF4` premise's mutation is
`MemInvInitF4Examples2.not_modF4_ptr` (a pointer-typed global, whose initializer would be fragment
bytes).
-/

namespace Equiv.Whole.NoFrag4CallExamples

open LLVM2Lean FVM LLVM2Lean.IR
open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Semantics.DynamicValues
open Vellvm.Syntax.RawIdMaps Vellvm.Semantics.Handlers.Local
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
open Equiv.Sim.InstrF4Mem (NoFrag4)
open Equiv.Whole.NoFrag4Call

/-- **Instance**: `NoFragG` after argc's `mainSetupL` run, by `noFragG_of_mainSetupL`. -/
theorem argc_noFragG_mainSetupL : ∃ pl sL,
    (letI : Who := Who.main; (Equiv.Sim.L.mainSetupL Equiv.Ops.MemInvInitF4Examples2.mA 0 "todo" :
      M CallTarget)).run Equiv.Ops.MemInvInitF4Examples.o0 St.init =
      .ret [] (.ok ⟨.fn 0, [.int 32 (.val 1), .ptr (.val pl)], [], {}⟩, sL) ∧
    Equiv.Whole.GlueF4.NoFragG sL := by
  obtain ⟨pl, sL, hrun⟩ := Equiv.Ops.MemInvInitF4Examples2.mainSetup_A_o0
  exact ⟨pl, sL, hrun, noFragG_of_mainSetupL Equiv.Ops.MemInvInitF4Examples2.modF4_A hrun⟩

/-- **Instance**: `NoFragG` after `mP`'s `initModule` run, by `noFragG_of_initModule`. -/
theorem P_noFragG_initModule : ∃ sL,
    (letI : Who := Who.main; (IR.initModule Equiv.Ops.MemInvInitF4Examples.mP : M Unit)).run
      Equiv.Ops.MemInvInitF4Examples.o0 St.init = .ret [] (.ok (), sL) ∧
    Equiv.Whole.GlueF4.NoFragG sL := by
  obtain ⟨sL, hrun⟩ := Equiv.Ops.MemInvInitF4Examples.initModule_P_o0
  exact ⟨sL, hrun, noFragG_of_initModule Equiv.Ops.MemInvInitF4Examples.modF4_P hrun⟩

/-- argc's `@main` definition. -/
def dfA : Equiv.Corr.VDef := Equiv.Ops.MemInvInitF4Examples2.qA.m_definitions[0]!

theorem dfA_name : dc_name (df_prototype dfA) = Name (string.ofString "main") :=
  Equiv.Ops.MemInvInitF4Examples2.dA_name

/-- `@main(i32 %argc, ptr %argv)`'s parameters. -/
theorem dfA_params : df_args dfA =
    [Name (string.ofString "argc"), Name (string.ofString "argv")] := by
  unfold dfA Equiv.Ops.MemInvInitF4Examples2.qA; with_unfolding_all rfl

theorem dfA_args : (df_args dfA).length = 2 := by rw [dfA_params]; rfl

/-- **Instance**: argc's `@main` argument frame satisfies `NoFrag4` (excluding `argvOf dfA`) at the
entry state of `argc_noFragG_mainSetupL`, under any map and for any `argv` pointer. -/
theorem argc_noFrag4_main : ∃ pl sL,
    (letI : Who := Who.main; (Equiv.Sim.L.mainSetupL Equiv.Ops.MemInvInitF4Examples2.mA 0 "todo" :
      M CallTarget)).run Equiv.Ops.MemInvInitF4Examples.o0 St.init =
      .ret [] (.ok ⟨.fn 0, [.int 32 (.val 1), .ptr (.val pl)], [], {}⟩, sL) ∧
    ∀ (μ : Equiv.Bridge.MemMap) pv st, NoFrag4 μ sL (Equiv.Corr.argvOf dfA)
      (Equiv.Sim.VInstr.locals (Equiv.Sim.VInstr.callSt st dfA (Equiv.Sim.VInstr.mainArgs pv))) := by
  obtain ⟨pl, sL, hrun, hG⟩ := argc_noFragG_mainSetupL
  exact ⟨pl, sL, hrun, fun μ pv st => noFrag4_main_argc hG dfA dfA_name dfA_args pv st⟩

open Equiv.Sim.LocalsLive4Examples (argcRun μ5)

/-- **Mutation**: `argv`'s allocation (Vellvm's `aid` 1, block 5 under `μ5`) is not `ArgBlockOk`
at argc's entry state: block 5 holds `argv[0]`'s fragment bytes. -/
theorem argc_not_argBlockOk : ∃ sL : St, (∃ pl,
    (letI : Who := Who.main; (Equiv.Sim.L.mainSetupL Equiv.Sim.LocalsLive4Examples.mA 0 "todo" :
      M CallTarget)).run Equiv.Sim.LocalsLive4Examples.o0 St.init =
      .ret [] (.ok ⟨.fn 0, [.int 32 (.val 1), .ptr (.val pl)], [], {}⟩, sL)) ∧
    ¬ ArgBlockOk μ5 sL (N.ofNat 1) := by
  obtain ⟨pl, sL, hrun, -, -, -, hb⟩ := argcRun
  refine ⟨sL, ⟨pl, hrun⟩, fun h => ?_⟩
  revert hb
  cases e : sL.mem.byteAt 5 0 with
  | frag q j as => exact fun _ => h 5 0 (by simp [μ5]) 0 q j as e
  | _ => simp

/-- **Mutation**: passing `argv`'s pointer `(8, some [1])` as `@main`'s second argument, but with
nothing excluded (`ex' = none`, as for a callee that is not `@main`), the callee frame fails
`NoFrag4` under `μ5`: `noFrag4_argFrame`'s `ArgBlockOk` premise is what rules this out. -/
theorem argc_not_noFrag4_argv_arg : ∃ sL : St, (∃ pl,
    (letI : Who := Who.main; (Equiv.Sim.L.mainSetupL Equiv.Sim.LocalsLive4Examples.mA 0 "todo" :
      M CallTarget)).run Equiv.Sim.LocalsLive4Examples.o0 St.init =
      .ret [] (.ok ⟨.fn 0, [.int 32 (.val 1), .ptr (.val pl)], [], {}⟩, sL)) ∧
    ¬ NoFrag4 μ5 sL none
      (Equiv.Sim.VInstr.argFrame dfA (Equiv.Sim.VInstr.mainArgs (Z.ofInt 8, some [N.ofNat 1]))).stack_vars := by
  obtain ⟨pl, sL, hrun, -, -, -, hb⟩ := argcRun
  refine ⟨sL, ⟨pl, hrun⟩, fun h => ?_⟩
  have hv : Maps.lookup (Name (string.ofString "argv"))  (Equiv.Sim.VInstr.argFrame dfA
      (Equiv.Sim.VInstr.mainArgs (Z.ofInt 8, some [N.ofNat 1]))).stack_vars =
      some (DVALUE_Base (DVALUE_Pointer (Z.ofInt 8, some [N.ofNat 1]))) := by
    simp only [Equiv.Sim.VInstr.argFrame, dfA_params, Equiv.Sim.VInstr.mainArgs, List.zip_cons_cons,
      List.zip_nil_left, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil]
    rw [Equiv.Sim.RMLaw.lookup_add]
    split
    · rename_i he; exact absurd he (by decide +kernel)
    · exact Equiv.Sim.RMLaw.lookup_add_eq _ _ _
  revert hb
  cases e : sL.mem.byteAt 5 0 with
  | frag q j as =>
    intro _
    exact (h 5 0 q j as e).2 _ _ hv (by simp) _ .base (Z.ofInt 8) (N.ofNat 1) 0 rfl (by simp [μ5])
  | _ => simp

end Equiv.Whole.NoFrag4CallExamples
