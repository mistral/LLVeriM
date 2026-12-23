import Equiv.Whole.PrefixLockResumeMut
import Equiv.Whole.PrefixLockCallLegL4

/-!
# Rule 6 for the call leg (C) at `recurse.ll`

A closed instance of `leg_call` where the lock's successor
has a non-empty caller list.

* `lk_reach4_main0_real` (generic over F4 programs with `i32 @main()`): `PrefixLockLkExamples`'
  `lockAt_main0_real` at the same witnesses, with also `VPre` at the entry state, `Reach4 p F` at
  `mainPos0` (by
  `GlueF4.reach4_entry`) and `Lk` (its `ResumeOK []` is `True`).
* `recurse_leg_call`: at `recurse.ll`, for every oracle `o`, at `@main`'s real entry `x0`
  (`%r = call i32 @f(i32 1000)` at its head):
  - `Reach4 recurseP F x0` and `Lk … x0`, with `SimPos F x0 x0`;
  - a real `CallStep` from `x0` exists (the step `call_step4_defX_alt4` gives, with `NoLibHead` by
    `RelF4.noLibHead_call_def`);
  - for **every** real `CallStep x0 x'`, whatever its continuation `kV`, `leg_call_core` (the proof
    of `leg_call`) gives `z'` with one caller, `Lk … z'` and `SimPos F x' z'`. The head of
    `SimPos`'s `CallersSim` is the `CallerSim` of the real `kV` against the lock's `post`
    (`vstep_call_real`).
  Nothing is assumed. `Kept recurseP` is not needed: `leg_call_core` uses only `InF4`,
  `scalarParamsD`, `CorrP` and `CorrWith` from `LegCtx`.
* `recurse_leg_call_mut` (**mutations**): at that `z'`, the resume stack cannot carry the
  wrong continuation `swallowK` (`not_resumeOK_swallow`), and its `CallSimX` is at a position
  other than `z'` (`resumeOK_caller_ne`).

Standard axioms only; no `sorry`, no `native_decide`.
-/

namespace Equiv.Whole.PrefixLockCallLegExamples

open Equiv.Bridge (PtrMap MemMap)
open Equiv.Corr (CorrWith FnWit VDef InF4D InF4L)
open Equiv.Ops (MemF3)
open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
open Vellvm.Semantics.TopLevel Vellvm.Syntax.TypToDtyp
open Equiv.Sim.VInstr LLVM2Lean.IR FVM
open Equiv.Whole.GlueF1 (entryMainV)
open Equiv.Whole.GlueF3 (mainPos0)
open Equiv.Whole.RunHypF3 (VPos VMainEntry)
open Equiv.Whole.GlueF4 (Reach4)
open Equiv.Whole.UBFreePrefixLockProofF4 (LockAt R_F4X SimPos CallStep)
open Equiv.Whole.PrefixLockL4 (Lk ResumeOK CallSimX)
open Equiv.Whole.PrefixLockLkExamples (mainDef mainFn mainDef_get mainFn_get)
open Equiv.Corr.Examples (recurseV recurseM)
open Equiv.Corr.FragmentExamples (recurseP lower_recurse corrP_recurse)
open Equiv.Whole.RelEntryExamples (recurseW corrWith_recurse)
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option maxHeartbeats 1000000

/-- **`Reach4` and `Lk` at `@main()`'s real entry**, generic over F4 programs: `lockAt_main0_real`
with `Reach4` (`GlueF4.reach4_entry`) at the same witnesses. -/
theorem lk_reach4_main0_real (p : Equiv.Fragment.Prog) (m : Module)
    (hp : Equiv.Fragment.InF4 p) (hsc : Equiv.Corr.scalarParamsD p = true)
    (hc : Equiv.Corr.CorrP p m) (ws : List FnWit) (hcw : CorrWith ws (Equiv.Corr.lower p) m)
    (df : definition dtyp (cfg dtyp)) (f : FnId) (fn : Func)
    (hdf : (Equiv.Corr.lower p).m_definitions[f]? = some df) (hmain : df ∈ (Equiv.Corr.lower p).m_definitions)
    (hnd : (((Equiv.Corr.lower p).m_declarations ++ (Equiv.Corr.lower p).m_definitions.map df_prototype).map dc_name ++
        (Equiv.Corr.lower p).m_globals.map (·.g_ident)).Nodup)
    (hn : dc_name (df_prototype df) = Name (string.ofString "main"))
    (hba : mcfg_block_addresses (Equiv.Corr.lower p) = [])
    (hmi : mainIdx m = some f) (hfn : m.funcs[f]? = some fn) (hk : m.kernels = [])
    (b0 : block dtyp) (hb0 : RM.find (init (df_instrs df)) (ocfg_map (blks (df_instrs df))) = some b0)
    (hargs : df_args df = []) (hty : fn.ty = ⟨[], .int 32, false⟩) (hok : entryOK m fn [] {} = true)
    (o : Orc) :
    ∃ (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (fv : dvalue) (pa : ptr) (s0 : FusedS)
      (σ1 σ2 : state) (va : ptr),
      TauTo (Equiv.Whole.runV p)
        (ITree.bind (interp_mcfg (denote_mcfg F (DTYPE_Base (DTYPE_I 32)) fv (mainArgs pa)) s0) mainK) ∧
      lookup_defn fv F = some (denote_function df) ∧
      Vellvm.Semantics.Handlers.Memory.memM_interp (E := MCFGEbot) (handle_memoryM (Alloca mainVaT 1 none))
        (mkState (pushMS s0.1.state_memory_stack) s0.1.state_provenance) =
          Ret (σ1, DVALUE_Base (DVALUE_Pointer va)) ∧
      Vellvm.Semantics.Handlers.Memory.memM_interp (E := MCFGEbot) (handle_memoryM (Store mainVaT
        (DVALUE_Base (DVALUE_Pointer va)) (canonicalize_agg mainVaT (List.map Prod.snd (mainArgs pa))))) σ1 =
          Ret (σ2, ()) ∧
      Equiv.Ops.MemInvInitF4.VPre (Equiv.Corr.lower p) s0 ∧
      Reach4 p F (mainPos0 df b0 s0 σ2 va) ∧
      Lk (Equiv.Corr.lower p) ws m F s0.2.2 o f (pure []) (mainPos0 df b0 s0 σ2 va) := by
  letI : Who := Who.main
  have hd := Equiv.Corr.lower_F4 p hp
  have hL : InF4L m := Equiv.Corr.inF4L_of_corrP hd hp hsc hc
  have hni := HniFX.hni_of_F4 p hp
  have hM := Equiv.Ops.MemInvInitF4.modF4_of_inF4 hp hc
  obtain ⟨F, fv, pa, s0, h1, hfv, hchk, hVP, hpin4, hgenv, hFT, hLT, hpa8, hfs0, hls0, s1, hi, hh1, ha1,
      hac1, hAF, hNS, hmem⟩ :=
    GlueF4.entry_main0_F4 p m _ df rfl hd hc.1 hp hc hmain hn hba hni hnd f fn hmi hfn hty hk o
  obtain ⟨σ1, va, hal, σ2, hst, f', hf'⟩ := va_ok
    (mkState (pushMS s0.1.state_memory_stack) s0.1.state_provenance) pa
    s0.1.state_memory_stack.Memory_stack_frame_stack initial_frame rfl
  have hlow := Equiv.Ops.MemF3InitF4Live.globalsLow_of_inF4D hM hba hVP hd
  have hnp : Equiv.Ops.MemF3InitF4Live.NoInitPad m := Equiv.Ops.NoPadOfInF4.noPadF4_of_inF4 hp hc
  obtain ⟨μ0, hM3, -, -, hPG, hGR, hGL, hpadF, hLogI, hCG, hEx⟩ :=
    UBFreeF4ConverseEntry.memF3_init_F4_main0_log4_exact hM hba hVP hlow hnp
      (Equiv.Ops.InitModuleNoOomF4.noAlign_of_inF4 hp) (GlueF4.globalsNoTail_of_inF4D hd) o s1 hi
      mainVaT 1 none (by decide +kernel) (Equiv.Ops.MemInvInitMain.runMemE_of_memM_interp hal) _
      (Equiv.Ops.MemInvInitMain.runMemE_of_memM_interp hst)
  have hMLG := EntryConjF4.memInLogG_entry_main0L hM hba hVP hlow o s1 hi mainVaT 1 none
    (by decide +kernel) (Equiv.Ops.MemInvInitMain.runMemE_of_memM_interp hal) _
    (Equiv.Ops.MemInvInitMain.runMemE_of_memM_interp hst) df b0 va
  -- `IntrUnbound` at Vellvm's real entry: `interpreter_main_entry_F4_pre`'s conjunct, at the same `s0`
  have hIU : UBFreeF4Converse4.IntrUnbound (Equiv.Corr.lower p) s0.2.2 := by
    have hal' : ∀ g ∈ (Equiv.Corr.lower p).m_globals, g.g_alias = false := fun g hg => by
      obtain ⟨gl, -, hr⟩ := Equiv.Ops.MemInvInitF4.forall2_exists_right hM.globals hg
      exact hr.2.2.2.1
    have hv : ∀ g ∈ (Equiv.Corr.lower p).m_globals, dtyp_eqb g.g_typ (.DTYPE_Base .DTYPE_Void) = false :=
      fun g hg => Equiv.Ops.MemInvInitF4.dtyp_eqb_void_of_ok (hM.ok g hg)
    obtain ⟨-, -, s0', -, -, -, -, -, hV', -, -, -, hIU, -⟩ :=
      Equiv.Ops.MemInvInitF4.interpreter_main_entry_F4_pre (link_all [p] []) (Equiv.Corr.lower p) df rfl
        hba hnd hni hal' hv (fun g => Equiv.Ops.GInitF4.iniOf g)
        (Equiv.Ops.GInitF4.ginit_iniOf hM.globals hM.ok) hmain hn
    rw [GlueF4.vpre_det hVP hV']
    exact hIU
  have hR := PrefixLockEntryX.R_F4X_main_entry0 _ ws m hcw hd hL df b0 f fn hdf hfn hb0 hargs hty o F s0
    σ2 va f' s1 μ0 hFT ha1 hf' hM3 (RelF4.inF4L_attrs hL hfn) hAF hNS
    (Equiv.Ops.noHeap_initModule_run m hi).2 hPG hLT hGR hGL hLogI hMLG hCG
    (fun b o' q' j as hfr _ _ _ _ => Equiv.Whole.NoFrag4Call.noFrag_of_initModule hM hi b o' q' j as hfr)
    (BlockSane4Entry.blockSane4_entry_main0 hp hc hi μ0) hpadF hac1
    (fun x mem hlog hg hmeta => hEx x mem hlog hg hmeta) hIU (Equiv.Whole.GlueF4.os_initModule_run m hi)
  have hLock := UBFreePrefixLockEntryF4.lockAt_main0 _ ws m F s0.2.2 o df b0 f fn s0 σ2 va s1 μ0 [] hfn hok
    ha1 hi hR
  obtain ⟨μ, cv, cl, hRX, evs, K, hK, hrun⟩ := hLock
  have hcomb : combine_lists_varargs (df_args df) (mainArgs pa) =
      Vellvm.Semantics.EOU.raise_ret ([], mainArgs pa) := by
    rw [hargs]; rfl
  have he : VMainEntry (Equiv.Corr.lower p) F fv (mainArgs pa) s0 (mainPos0 df b0 s0 σ2 va) :=
    ⟨df, b0, [], mainArgs pa, σ1, σ2, va, hmain, hn, hfv, hb0, hcomb, hal, hst, rfl⟩
  have hR4 : Reach4 p F (mainPos0 df b0 s0 σ2 va) :=
    GlueF4.reach4_entry hM hba h1 he hVP hFT hLT (by rw [hpa8])
  exact ⟨F, fv, pa, s0, σ1, σ2, va, h1, hfv, hal, hst, hVP, hR4, μ, cv, cl, evs, K, hRX, hK, hrun, trivial⟩


/-! ## The instance at `recurse.ll` -/

theorem recurse_reach4_lk_main0 (o : Orc) :
    ∃ (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (s0 : FusedS) (σ2 : state) (va : ptr),
      Reach4 recurseP F (mainPos0 mainDef Equiv.Whole.ExamplesRunF1Recurse.mb0 s0 σ2 va) ∧
      Lk recurseV recurseW recurseM F s0.2.2 o 1 (pure [])
        (mainPos0 mainDef Equiv.Whole.ExamplesRunF1Recurse.mb0 s0 σ2 va) := by
  have hp := FnF4Examples.inF4_recurse
  have hb0 : RM.find (init (df_instrs mainDef)) (ocfg_map (blks (df_instrs mainDef))) =
      some Equiv.Whole.ExamplesRunF1Recurse.mb0 := by
    rw [Equiv.Whole.PrefixLockLkPostCall.mainDef_eq, Equiv.Whole.ExamplesRunF1Recurse.mfacts.1]
    exact Equiv.Whole.ExamplesRunF1Recurse.mfacts.2.1
  have h := lk_reach4_main0_real recurseP recurseM hp FnF4Examples.scalarParams_recurse corrP_recurse recurseW
    (lower_recurse ▸ corrWith_recurse) mainDef 1 mainFn (by rw [lower_recurse]; exact mainDef_get)
    (by rw [lower_recurse]; exact List.mem_of_getElem? mainDef_get)
    (by rw [lower_recurse]; decide +kernel) (by decide +kernel) (by rw [lower_recurse]; decide +kernel)
    (by decide +kernel) mainFn_get (by decide +kernel) _ hb0 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) o
  rw [lower_recurse] at h
  obtain ⟨F, -, -, s0, -, σ2, va, -, -, -, -, -, hR4, hLk⟩ := h
  exact ⟨F, s0, σ2, va, hR4, hLk⟩

/-- `CallersSim` relates lists of the same length. -/
theorem callersSim_length {F : Vellvm.Utils.IntMaps.IntMap function_denotation}
    (xs zs : List Equiv.Whole.RunHypF3.VCaller) (h : UBFreePrefixLockProofF4.CallersSim F xs zs) :
    xs.length = zs.length := by
  induction xs generalizing zs with
  | nil => cases zs with
    | nil => rfl
    | cons _ _ => exact h.elim
  | cons x xs ih => cases zs with
    | nil => exact h.elim
    | cons z zs => exact congrArg (· + 1) (ih zs h.2)

/-- **Instance of the call leg** (module docstring). -/
theorem recurse_leg_call (o : Orc) :
    ∃ (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (x0 : VPos),
      Reach4 recurseP F x0 ∧ Lk recurseV recurseW recurseM F genv o 1 (pure []) x0 ∧ SimPos F x0 x0 ∧
      (∃ x', CallStep recurseV F x0 x') ∧
      ∀ x', CallStep recurseV F x0 x' →
        ∃ z', z'.callers.length = 1 ∧ Lk recurseV recurseW recurseM F genv o 1 (pure []) z' ∧
          SimPos F x' z' := by
  obtain ⟨F, s0, σ2, va, hR4, hLk⟩ := recurse_reach4_lk_main0 o
  refine ⟨F, _, _, hR4, hLk, ⟨rfl, rfl, rfl, trivial⟩, ?_, fun x' hCS => ?_⟩
  · obtain ⟨μ, cv, cl, evs, K, hRX, -, -, -⟩ := hLk
    obtain ⟨hS, d, w, hH, hG, hGLog, hLib, hAM⟩ := hRX
    have hM := hAM.elim (fun hA => RelF4.atBlock_mid4 _ _ _ _ _ _ hH hA) id
    obtain ⟨-, -, -, md1, md2, md', -, hc0, -⟩ := Equiv.Whole.ExamplesRunF1Recurse.mfacts
    have hcode : (mainPos0 mainDef Equiv.Whole.ExamplesRunF1Recurse.mb0 s0 σ2 va).top.code =
        ((IId (Name (string% "r")), INSTR_Call ((DTYPE_Base (DTYPE_I 32)), EXP_Ident (ID_Global (Name (string% "f"))))
          [(((DTYPE_Base (DTYPE_I 32)), EXP_Integer (Number.IntDecimal (Decimal.Pos (Decimal.Nil.D0.D0.D0.D1)))), [])] [] []), md1) ::
        [((IId (Name (string% "t")), INSTR_Op (OP_IBinop  ibinop.And (DTYPE_Base (DTYPE_I 32)) (EXP_Ident (ID_Local (Name (string% "r"))))
          (EXP_Integer (Number.IntDecimal (Decimal.Pos Decimal.Nil.D5.D5.D2))))), md2)] := hc0
    have hni : Vellvm.Semantics.IntrinsicsDefinitions.intrinsic_exp
        (.EXP_Ident (.ID_Global (Name (string% "f"))) : exp dtyp) = none := by decide +kernel
    have hf : Name (string% "f") ∈ Equiv.Corr.defNamesD recurseV := by decide +kernel
    have hD := Equiv.Whole.PrefixLockLkPostCall.inF4D_recurse
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, x1,
        ⟨hV1, -⟩, -⟩ :=
      Equiv.Whole.PrefixLockCallStepX.call_step4_defX_alt4 recurseV recurseW recurseM F _ o
        (Ss := GlueF4.VSteps4 recurseV F) (S1 := GlueF4.VStep4 recurseV F)
        (S0 := fun a b => Equiv.Whole.RunHypF3.VStep recurseV F a b ∧ GlueF4.VStep4 recurseV F a b)
        (fun h => GlueF4.VSteps4.single h) (fun h => h) (fun h1 h2 => ⟨h1, h2⟩)
        (fun h => GlueF4.VSteps4.genv_eq h) corrWith_recurse hD
        Equiv.Whole.PrefixLockLkPostCall.inF4L_recurse hH hS hG hGLog hLib hM _ _ _ _ _ _ md1 _ hcode hni hf
    exact ⟨x1, hV1, RelF4.noLibHead_call_def hD hcode hni hf, _, _, hcode, rfl⟩
  · have hp := FnF4Examples.inF4_recurse
    have hcw : CorrWith recurseW (Equiv.Corr.lower recurseP) recurseM := lower_recurse ▸ corrWith_recurse
    rw [← lower_recurse] at hLk hCS
    obtain ⟨z', hLk', hsim'⟩ := Equiv.Whole.PrefixLockCallLegL4.leg_call_core hp
      FnF4Examples.scalarParams_recurse corrP_recurse hcw hR4 hLk ⟨rfl, rfl, rfl, trivial⟩ hCS
    rw [Equiv.Whole.ExamplesRunF1.lower_recurse] at hLk'
    refine ⟨z', ?_, hLk', hsim'⟩
    -- one caller: `x'` is a call step from a position with no callers, and `SimPos` keeps the length
    obtain ⟨hv, -, i, c, hc, hic⟩ := hCS
    have hx1 : x'.callers.length = 1 := by
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hx'⟩ :=
        Equiv.Whole.PrefixLockCallLegL4.vstep_call_shape hv hc hic
      rw [hx']; rfl
    have hcs : UBFreePrefixLockProofF4.CallersSim F x'.callers z'.callers := hsim'.2.2.2
    exact (callersSim_length _ _ hcs).symm.trans hx1

/-- **Mutations at the instance**: at the lock's successor `z'`, the resume stack cannot
carry the wrong continuation `swallowK`, and its `CallSimX` is at a position other than `z'`. -/
theorem recurse_leg_call_mut (o : Orc) :
    ∃ (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (x0 x' z' : VPos),
      Reach4 recurseP F x0 ∧ CallStep recurseV F x0 x' ∧ z'.callers.length = 1 ∧
      Lk recurseV recurseW recurseM F genv o 1 (pure []) z' ∧ SimPos F x' z' ∧
      (∀ μ sv0 dt0 sl0 r0 s0, ¬ ResumeOK recurseV recurseW recurseM F genv o μ z' z'.callers sv0 dt0 sl0
        (Equiv.Whole.PrefixLockResumeMut.swallowK r0 s0)) ∧
      (∀ μ sv0 dt0 sl0 K, ResumeOK recurseV recurseW recurseM F genv o μ z' z'.callers sv0 dt0 sl0 K →
        ∃ (μ1 : MemMap) (xc x1 : VPos) (cvc : Equiv.Whole.GlueF1.SegV) (clc : Equiv.Whole.GlueF1.SegL)
          (dt' : dtyp) (kV : exc ⊕ dvalue → CFGtop (block_id ⊕ dvalue)) (st1 : FusedS) (s1 : St)
          (kL : (CallTarget → M Ret) → Ret → St →
            FVM.T Event (Except Outcome ((Label × Env) ⊕ Ret) × St)),
          xc ≠ z' ∧ CallSimX recurseV recurseW recurseM F genv o μ1 xc x1 cvc clc dt' kV st1 s1 kL) := by
  obtain ⟨F, genv, x0, hR4, -, -, ⟨x', hCS⟩, hall⟩ := recurse_leg_call o
  obtain ⟨z', hlen, hLk, hsim⟩ := hall x' hCS
  obtain ⟨c, hc⟩ : ∃ c, z'.callers = [c] := List.length_eq_one_iff.mp hlen
  refine ⟨F, genv, x0, x', z', hR4, hCS, hlen, hLk, hsim, fun μ sv0 dt0 sl0 r0 s0 => ?_,
    fun μ sv0 dt0 sl0 K h => ?_⟩
  · rw [hc]
    exact Equiv.Whole.PrefixLockResumeMut.not_resumeOK_swallow _ _ _ _ _ _ μ z' c [] sv0 dt0 sl0 r0 s0
  · rw [hc] at h
    exact Equiv.Whole.PrefixLockResumeMut.resumeOK_caller_ne h z' hc

end Equiv.Whole.PrefixLockCallLegExamples
