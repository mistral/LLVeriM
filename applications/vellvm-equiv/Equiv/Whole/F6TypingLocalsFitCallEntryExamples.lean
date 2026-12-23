import Equiv.Whole.F6TypingLocalsFitCallEntry
import Equiv.Whole.F6Cover
import Equiv.Whole.F6TypingExamples
import Equiv.Ops.MemInvInitF4Mod

/-!
# Rule 6 for `CallEntryFits`

`CallEntryFits` (`F6TypingLocalsFitStep.lean`) is a `∀` over call positions; this file shows its
hypotheses are met together, so it is not vacuous. The instance is `callchain.ll`
(`docs/hypotheses/f1-examples/callchain.ll`; `CorrP` by `corrP_callchain`, `TyOkD` by
`tyOk_callchain`) at the entry of `@main`, whose first instruction is `%r = call i32 @f(i32 4)`:

* `reach6_main0_entry_frm`: `@main`'s entry position is `Reach6` (the construction of
  `F6Mutations.reach6_main0_entry`), with its frame `entryFrm` and `callStV`'s empty locals;
* `topOk_main_entry`: its top frame belongs to `@main` (`TopOk`: live by `liveD_main`, entry block
  in `reachIds` by `reachIds_init`, no locals to fit);
* the call's argument `i32 4` is an atom and evaluates to its value (`VRun_atom`), and `@f` is a
  definition of the module.

`callEntryFits_hyps_callchain` states all of `CallEntryFits`' hypotheses at that position, and
`callEntryFits_callchain` applies `callEntryFits` to them: `@f`'s entry locals (`%x` bound to `4`)
fit `tyEnv _ @f` (`%x : i32`).
-/

namespace Equiv.Whole.F6TypingLocalsFitCallEntryExamples

open ITree Equiv Equiv.Corr Equiv.Whole Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.Denotation Vellvm.Semantics.InterpretationStack
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.TopLevel Vellvm.Syntax.RawIdMaps
open Equiv.Sim.VInstr Equiv.Whole.RunHypF3 Equiv.Whole.F6 Equiv.Whole.F6Typing
open Equiv.Whole.GlueF4 (GenvPin)
open Equiv.Whole.ExamplesRunF1 (callchainP callchainM callchainV lower_callchain corrP_callchain)
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
set_option autoImplicit false

/-- **`@main`'s entry is `Reach6`, with its frame**: `F6Mutations.reach6_main0_entry`'s
construction, which also gives the entry frame `entryFrm df b0 _`, no callers and the empty locals
of `callStV _ _ []`. -/
theorem reach6_main0_entry_frm (p : Equiv.Fragment.Prog) (m : LLVM2Lean.IR.Module)
    (df : definition dtyp (cfg dtyp)) (b0 : block dtyp)
    (hM : Equiv.Ops.MemInvInitF4.ModF4 (lower p) m) (hba : mcfg_block_addresses (lower p) = [])
    (hni : ∀ d ∈ (lower p).m_definitions,
      Vellvm.Semantics.IntrinsicsDefinitions.is_intrinsic (dc_name (df_prototype d)) = false)
    (hal : ∀ g ∈ (lower p).m_globals, g.g_alias = false)
    (hv : ∀ g ∈ (lower p).m_globals, dtyp_eqb g.g_typ (.DTYPE_Base .DTYPE_Void) = false)
    (hmain : df ∈ (lower p).m_definitions) (hn : dc_name (df_prototype df) = Name (string.ofString "main"))
    (hargs : df_args df = [])
    (hb0 : RM.find (init (df_instrs df)) (ocfg_map (blks (df_instrs df))) = some b0) :
    ∃ F x, Reach6 p F x ∧ x.top = entryFrm df b0 x.top.va ∧ x.callers = [] ∧
      ∀ y, Maps.lookup y (locals x.st) = none := by
  obtain ⟨F, fv, s0, h1, hfv, -, -, -, hV, hnull_, htab_, hlib_, -⟩ :=
    Equiv.Ops.MemInvInitF4.interpreter_main_entry_F4_pre (link_all [p] []) (lower p) df rfl hba
      hM.nodup hni hal hv Equiv.Ops.GInitF4.iniOf
      (Equiv.Ops.GInitF4.ginit_iniOf hM.globals hM.ok) hmain hn
  obtain ⟨σ1, va, hal', σ2, hst, -⟩ := va_ok
    (mkState (pushMS s0.1.state_memory_stack) s0.1.state_provenance) (Z.ofInt 8, some [N.ofNat 1])
    s0.1.state_memory_stack.Memory_stack_frame_stack initial_frame rfl
  have hrv : runV p = interpreter [string.ofString "todo"] (link_all [p] []) :=
    congrArg (fun a => interpreter [a] (link_all [p] [])) (by decide +kernel)
  have hcomb : combine_lists_varargs (df_args df) (mainArgs (Z.ofInt 8, some [N.ofNat 1])) =
      Vellvm.Semantics.EOU.raise_ret ([], mainArgs (Z.ofInt 8, some [N.ofNat 1])) := by
    rw [hargs]; rfl
  let x0 : VPos := ⟨entryFrm df b0 (some va), [], callStV s0 σ2 [], fun _ => none⟩
  have he : VMainEntry (lower p) F fv (mainArgs (Z.ofInt 8, some [N.ofNat 1])) s0 x0 :=
    ⟨df, b0, [], mainArgs (Z.ofInt 8, some [N.ofNat 1]), σ1, σ2, va, hmain, hn, hfv, hb0, hcomb,
      hal', hst, rfl⟩
  have hG : GenvPin (lower p) s0 := Equiv.Whole.GlueF4.genvPin_F4 hM hba hV
  have hR : Reach6 p F x0 :=
    ⟨fv, _, s0, x0, hrv ▸ h1, he, .refl _, .inr ⟨Equiv.Whole.GlueF4.entryPin4_F4 hM hba hV, hV⟩, hG,
      ⟨_, rfl⟩, hV, ⟨hnull_, htab_⟩, hlib_, rfl⟩
  exact ⟨F, x0, hR, rfl, rfl, fun _ => rfl⟩

/-! ## `callchain.ll`'s `@main` and `@f` -/

def fDf : definition dtyp (cfg dtyp) := callchainV.m_definitions[1]!
def mainDf : definition dtyp (cfg dtyp) := callchainV.m_definitions[2]!
def mainB0 : block dtyp := (blks (df_instrs mainDf))[0]!

abbrev i32D : dtyp := DTYPE_Base (DTYPE_I 32)
/-- The argument `4` of `call i32 @f(i32 4)`. -/
abbrev four : exp dtyp := EXP_Integer (Number.IntDecimal (Decimal.Pos (Decimal.uint.D4 Decimal.uint.Nil)))

set_option maxRecDepth 100000 in
theorem cc_facts : fDf ∈ callchainV.m_definitions ∧ mainDf ∈ callchainV.m_definitions ∧
    callchainV.m_globals = [] ∧
    RM.find (init (df_instrs mainDf)) (ocfg_map (blks (df_instrs mainDf))) = some mainB0 ∧
    df_args mainDf = [] ∧ dc_name (df_prototype mainDf) = Name (string% "main") ∧
    Equiv.Fragment.isMain (dc_name (df_prototype mainDf)) = true ∧
    ∃ md c, mainB0.blk_code =
      ((IId (Name (string% "r")), INSTR_Call (i32D, EXP_Ident (ID_Global (dc_name (df_prototype fDf))))
        [((i32D, four), [])] [] []), md) :: c := by
  have hds : callchainV.m_definitions = [callchainV.m_definitions[0]!, fDf, mainDf] := by
    unfold fDf mainDf callchainV; rfl
  refine ⟨by rw [hds]; simp, by rw [hds]; simp, rfl, rfl, by unfold mainDf callchainV; rfl,
    by unfold mainDf callchainV; rfl, by decide +kernel, ?_⟩
  unfold mainB0 mainDf fDf callchainV; exact ⟨_, _, rfl⟩

/-- The argument `i32 4` evaluates (`VRun_atom`) from any state, with no state change. -/
theorem four_evalTo (F : FTab) (s : FusedS) :
    ∃ v, EvalTo F (some i32D) four s v :=
  ⟨_, fun r _ k => VRun_atom r _ _ k _ _ rfl⟩

/-- **`@main`'s entry frame is `TopOk`** at any position with `entryFrm mainDf mainB0 _` and empty
locals. -/
theorem topOk_main_entry (x : VPos) (hx : x.top = entryFrm mainDf mainB0 x.top.va)
    (hl : ∀ y, Maps.lookup y (locals x.st) = none) :
    TopOk (lower callchainP) x mainDf := by
  obtain ⟨-, hm, -, -, -, -, hmain, -⟩ := cc_facts
  refine ⟨lower_callchain ▸ hm, by rw [hx]; rfl, liveD_main _ hmain, ?_, ?_⟩
  · rw [hx]; exact reachIds_init _ _
  · intro y v t hy; rw [hl] at hy; cases hy

/-! ## The instance -/

/-- The call's operands: `@f`'s arguments `[(i32 4)]`. -/
abbrev argsF : List ((dtyp × exp dtyp) × List param_attr) := [((i32D, four), [])]

set_option maxRecDepth 100000 in
/-- **Instance** (rule 6): at `@main`'s entry of `callchain.ll`, every hypothesis of
`CallEntryFits` holds, with `d = @main`, `dfg = @f`, the call `%r = call i32 @f(i32 4)` and the
value of `4`. -/
theorem callEntryFits_hyps_callchain :
    ∃ (F : FTab) (x : VPos) (md : List (metadata dtyp)) (dvs : List dvalue) (c : code dtyp),
      CorrP callchainP callchainM ∧
      (Equiv.Fragment.InF4 callchainP ∨ Equiv.Fragment.InF5 callchainP) ∧
      TyOkD (lower callchainP) = true ∧
      Reach6 callchainP F x ∧ TopOk (lower callchainP) x mainDf ∧
      x.top.code = ((IId (Name (string% "r")), INSTR_Call (i32D, EXP_Ident (ID_Global
        (dc_name (df_prototype fDf)))) argsF [] []), md) :: c ∧
      fDf ∈ (lower callchainP).m_definitions ∧
      Equiv.Corr.Forall2 (fun (a : (dtyp × exp dtyp) × List param_attr) (dv : dvalue) =>
        EvalTo F (some a.1.1) a.1.2 x.st dv) argsF dvs := by
  obtain ⟨hf, hm, hgl, hb0, hargs, hn, -, md, c, hcode⟩ := cc_facts
  have hM := Equiv.Ops.MemInvInitF4.modF4_of_inF4 F6Cover.inF4_callchain corrP_callchain
  obtain ⟨F, x, hR, hx, -, hl⟩ := reach6_main0_entry_frm callchainP callchainM mainDf mainB0 hM
    (by rw [lower_callchain]; decide +kernel) (by rw [lower_callchain]; decide +kernel)
    (by rw [lower_callchain, hgl]; decide) (by rw [lower_callchain, hgl]; decide)
    (lower_callchain ▸ hm) (by rw [hn, Equiv.Sim.VMainF1.main_str]) hargs hb0
  obtain ⟨v, hv⟩ := four_evalTo F x.st
  refine ⟨F, x, md, [v], c, corrP_callchain, .inl F6Cover.inF4_callchain,
    F6TypingExamples.tyOk_callchain, hR, topOk_main_entry x hx hl, ?_, lower_callchain ▸ hf,
    .cons hv .nil⟩
  rw [hx]; exact hcode

/-- **`CallEntryFits` at the instance**: at that `Reach6` position, `@f`'s entry locals for
`call i32 @f(i32 4)` fit `tyEnv _ @f`. -/
theorem callEntryFits_callchain :
    ∃ (F : FTab) (x : VPos) (dvs : List dvalue), Reach6 callchainP F x ∧
      EnvFits (tyEnv (lower callchainP) fDf)
        (Equiv.Sim.VInstr.locals (callSt x.st fDf (Equiv.Sim.Call.callArgs argsF dvs))) := by
  obtain ⟨F, x, md, dvs, c, hC, hp, hty, hR, hT, hcode, hdfg, hargs⟩ := callEntryFits_hyps_callchain
  exact ⟨F, x, dvs, hR,
    callEntryFits _ _ F x mainDf fDf _ _ argsF [] [] md dvs c hC hp hty hR hT hcode hdfg hargs⟩

end Equiv.Whole.F6TypingLocalsFitCallEntryExamples
