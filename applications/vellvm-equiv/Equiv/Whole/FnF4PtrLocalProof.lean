import Equiv.Whole.FnF4PtrLocal
import Equiv.Whole.FnF4PtrLocalSite
import Equiv.Whole.FnF4PtrGlue
import Equiv.Whole.PrefixLockCallLegL4
import Equiv.Whole.PrefixLockCallStepX
import Equiv.Whole.PrefixLockR4Weak
import Equiv.Whole.UBFreePrefixLockCallTarget
import Equiv.Whole.PrefixLockRealCallPrem
import Equiv.Whole.CallPremData
import Equiv.Whole.LibIOTargetPin
import Equiv.Whole.HniFX
import Equiv.Whole.PrefixLockLocalsStep
import Equiv.Whole.PrefixLockCallSide

/-!
# Function-level equivalence at F4, pointer arguments into caller blocks: proofs

**Status: proved, no sorry** (3 standard axioms, local `#print axioms`). Proves the two statements
of `FnF4PtrLocal` (`equiv_F4_call_ptr_local_stmt`,
`equiv_F4_call_ptr_local_mem_stmt`).

Route (`key`): at the call site, `PrefixLockCallStepX.call_step4_defX_alt4_pin` re-derives the
call from the lock relation `R_F4X`, pinned to the head instruction's `CallPrem` (so the Vellvm
call state is the site's), and gives the callee's entry relation (`R_F4X` at the entry segments, at
an extension `μ1` of `μ`). The Vellvm target and arguments are the site's by
`VNormRunner.vstep_call_real` (an intrinsic is excluded by `hni_of_callPrem`, a declaration by
`libTable_lib`); the LLVM2Lean target, arguments, types and state are the site's by `target_pin`
(two `thenL` factorizations of the caller's run agree, by an error-oracle probe). Then
`GlueF3.callL_eqR`/`GlueF4.restL_entryL4` rewrite `callL` to the callee's entry run, and
`GlueF1.callee_enter` does the same on the Vellvm side. The callee's run is the lock's block
relation (`RelF4.blockLockF4_of_sim` after `PrefixLockR4Weak.r_F4_of_r_F4X`), cased on `EndsF4`
as in `FnF4PtrGlue.call_key_ptr`: return (`CallRet`, and `MemRel` at `μ' ≥ μ`), UB, or no end
(`GlueF4.noEndF4_div`). No caller continuation is resumed, so the weakening is never undone.

Unused premises: `key` never uses four of `PtrCallSite`'s conjuncts,
`MemF3 μ st1.1 s1.mem`, `ArgsRel`, `PtrArgsPinned` and `ArgsLiveF4` (bound as `hMF`, `hA`, `hpin`,
`hAL` and dropped). The callee relation comes from the lock's `CallAlt4`. So the theorems also hold
without them; they only narrow the statements.
-/

namespace Equiv.Whole.FnF4PtrLocalProof

open Equiv.Bridge (MemMap ValRel MemRel TyRel)
open Equiv.Corr (CorrWith FnWit)
open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
open Vellvm.Semantics.TopLevel Equiv.Sim.VInstr
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
open Equiv.Whole.RunHypF3 (FTab VPos isCall)
open Equiv.Whole.GlueF4 (Reach4)
open Equiv.Whole.GlueF1 (SegV SegL callL thenL)
open Equiv.Whole.UBFreeF4 (UBFreeL)
open Equiv.Whole.UBFreePrefixLockProofF4 (R_F4X)
open Equiv.Whole.PrefixLockL4 (LegCtx)
open Equiv.Whole.VNormRunner (CallPrem)
open Equiv.Whole.FnF4 (fnIdx PtrCall PtrArgsPinned CallRet VEndsAt)
open Equiv.Whole.RelEntry (ArgsRel)
open Equiv.Whole.FnF4PtrLocal (runVCallAt PtrCallSite equiv_F4_call_ptr_local_stmt
  equiv_F4_call_ptr_local_mem_stmt)
open LLVM2Lean.IR (Module St Event Outcome Ret CallTarget M FnId Label Env Func Val Ty)
open FVM (Orc)

set_option autoImplicit false

/-- **A call head whose `CallPrem` holds calls no intrinsic**: an intrinsic call's denotation has no
call node (`CallPremData.callInstr_callData`'s first case), and `CallPrem` reaches one on the walk
(`ghost_on_walk_of_prem`). -/
theorem hni_of_callPrem (F : FTab) (gl : List global_id) {id : instr_id} {dt0 : dtyp} {f : global_id}
    {as : List ((dtyp × exp dtyp) × List param_attr)} {anns : List (annotation dtyp)}
    {md : List (metadata dtyp)} {va : Option Vellvm.Semantics.Interfaces.Pointer.ptr} {s : FusedS}
    (hA : as.all (fun p => Equiv.Corr.tatomD4 gl p.1 && p.2.all Equiv.Corr.immargD) = true)
    (hNW : Equiv.Whole.VNormRunner.NWalkOneCall F
      (denote_instr ((id, INSTR_Call (dt0, EXP_Ident (ID_Global f)) as anns []), md) va) s)
    {dt : dtyp} {cc : cconv} {fv : dvalue} {a : List (dtyp × dvalue)} {K : exc ⊕ dvalue → CFGtop Unit}
    {s1 : FusedS}
    (hP : CallPrem F (denote_instr ((id, INSTR_Call (dt0, EXP_Ident (ID_Global f)) as anns []), md) va)
      s dt cc fv a K s1) :
    Vellvm.Semantics.IntrinsicsDefinitions.intrinsic_exp (EXP_Ident (ID_Global f) : exp dtyp) = none := by
  obtain ⟨q, hr, hcd, -⟩ := Equiv.Whole.VNormRunner.ghost_on_walk_of_prem
    (Equiv.Whole.VNormRunner.wfin_of_walkLe _ hNW) hP
  have hc := Equiv.Whole.VNormRunner.callData_isCall hcd
  revert q
  simp only [denote_instr, Equiv.Sim.Call.operand_bundles_nil, ITree.bind_eq, bind_ret_l]
  intro q hq _ hc
  cases hint : Vellvm.Semantics.IntrinsicsDefinitions.intrinsic_exp (EXP_Ident (ID_Global f) : exp dtyp) with
  | none => rfl
  | some sn =>
    exfalso
    simp only [hint] at hq
    obtain ⟨vs, -, -, h2⟩ := Equiv.Whole.CallPremData.SWQ.reach
      (Equiv.Whole.CallPremData.SWQ.callArgs gl _ as hA) hq hc
    exact Equiv.Whole.CallPremState.no_call_of_nfin0 _ (by
      simp only [Vellvm.Semantics.LLVMEvents.intrinsic, ITree.trigger, bind_vis, bind_ret_l]
      refine (Equiv.Whole.NWalkCall.NFin.vis_inr _ _ fun r => ?_)
      refine .bind0 (Equiv.Whole.NWalkCall.nfin_check_call_return _ _ _ _ _ _ _) (fun res' => ?_)
      rcases res' with e | d
      · refine .bind0 (.raiseLLVM _) fun rv => ?_
        split
        · exact .ret 0 _
        · simp only [Vellvm.Semantics.LLVMEvents.lwrite, ITree.trigger]
          exact .vis_inr _ _ fun _ => .ret 0 _
      · refine .bind0 (.ret 0 _) fun rv => ?_
        split
        · exact .ret 0 _
        · simp only [Vellvm.Semantics.LLVMEvents.lwrite, ITree.trigger]
          exact .vis_inr _ _ fun _ => .ret 0 _) h2 hc

/-- **LLVM2Lean's call target is determined by the segment** (the pin's LLVM2Lean side): two
factorizations of `cl.run` through a call `thenL` have the same target and call-time state. Probe:
the oracle `X` throwing a different error at the first target and elsewhere. -/
theorem target_pin {cl : SegL} {o : Orc} {g g' : FnId} {vs vs' : List Val} {tys tys' : List Ty}
    {s1 s1' : St}
    {kL kL' : (CallTarget → M Ret) → Ret → St → FVM.T Event (Except Outcome ((Label × Env) ⊕ Ret) × St)}
    (h : ∀ X, cl.run X = thenL ((X ⟨.fn g, vs, tys, {}⟩).run o s1) (kL X))
    (h' : ∀ X, cl.run X = thenL ((X ⟨.fn g', vs', tys', {}⟩).run o s1') (kL' X)) :
    g = g' ∧ vs = vs' ∧ tys = tys' ∧ s1 = s1' := by
  classical
  let X : CallTarget → M Ret := fun c =>
    if c = ⟨.fn g, vs, tys, {}⟩ then throw (Outcome.ub "a") else throw (Outcome.ub "b")
  have e := (h X).symm.trans (h' X)
  by_cases hT : (⟨.fn g', vs', tys', {}⟩ : CallTarget) = ⟨.fn g, vs, tys, {}⟩
  · simp only [X, hT, ite_true, FVM.SemM.run_throw, thenL, FVM.T.ret_bind, FVM.T.prepend_nil] at e
    simp only [CallTarget.mk.injEq, LLVM2Lean.IR.Code.fn.injEq] at hT
    obtain ⟨rfl, rfl, rfl, -⟩ := hT
    simp only [FVM.T.ret.injEq, Prod.mk.injEq, true_and] at e
    exact ⟨rfl, rfl, rfl, e⟩
  · exfalso
    simp only [X, hT, ite_true, ite_false, FVM.SemM.run_throw, thenL, FVM.T.ret_bind,
      FVM.T.prepend_nil] at e
    simp at e

/-- **Both conclusions at a pointer call site** (the two statements' common core). -/
theorem key (p : Equiv.Fragment.Prog) (m : Module) (file : String) (ws : List FnWit) (o : Orc)
    (f : FnId) (args : M (List Val)) (hctx : LegCtx p m file ws o f args) (hU : UBFreeL m file)
    (F : FTab) (x : VPos) (μ : MemMap) (dt : dtyp) (fv : dvalue) (a : List (dtyp × dvalue))
    (st1 : FusedS) (g : FnId) (fn : Func) (vs : List Val) (tys : List Ty) (s1 : St)
    (hP : PtrCallSite p m ws o F x μ dt fv a st1 g fn vs tys s1) :
    (∃ oV, ObsV (runVCallAt F dt fv a st1) oV ∧
        Agree (CallRet μ dt) oV (ObsL (callL m o g vs tys s1))) ∧
    (∀ (sV : FusedS) (v : dvalue) (l : List Event) (w : Val) (s2 : St),
      VEndsAt (runVCallAt F dt fv a st1) sV v →
      callL m o g vs tys s1 = .ret l (.ok (.ret w), s2) →
      ∃ μ' : MemMap, MemMap.Le μ μ' ∧ MemRel μ' sV.1 s2.mem ∧ ValRel μ'.ι dt v w) := by
  have hs := hctx.1
  have hp := hs.1
  have hsc := hs.2.1
  have hcP := hs.2.2.1
  have hC := hctx.2.2.1
  have ho := hctx.2.2.2.2
  have hD : Equiv.Corr.InF4D (Equiv.Corr.lower p) := Equiv.Corr.lower_F4 p hp
  have hLm : Equiv.Corr.InF4L m := Equiv.Corr.inF4L_of_corrP hD hp hsc hcP
  obtain ⟨hx, genv, cv, cl, i, c, cc, kV, dfg, fname, kL, hRX, hcode, hic, hCP, hlk, hdm, hn, hidx, hg,
    hpc, hty, hcl, hMF, hA, hpin, hAL⟩ := hP
  have hRX' := hRX
  obtain ⟨hSeg, d, w, hH, hG, hGLog, hLib, hAM⟩ := hRX'
  have hM := hAM.elim (Equiv.Whole.RelF4.atBlock_mid4 _ ws m F genv o hH) id
  have hgx : x.st.2.2 = genv := by
    have hM' := hM
    obtain ⟨lb, b, isp, isr, ρ, s, ⟨vb, sc0, pre, rest, st, hb, hvb, hcur, hsc', hcodeV, hins, hCR, hE,
      hrunV, hFV, hFL, hMF', hGL, hAd, hPd, hinvX, hrunL, hfuel, hpos, hRt, hAc, hLG, hCG⟩, -⟩ := hM'
    rw [(hpos x rfl).2.2.2]; exact hFV.2.1
  have hNW := Equiv.Whole.PrefixLockCallLegL4.callHeadNWalk_of_D hD hRX hcode hic
  have hcc0 : cc = CC_Ccc := Equiv.Whole.PrefixLockCallSide.cc_reach4 hs hx hcode hic hCP
  obtain ⟨hst1, id, t, f0, as, anns, md, dvs, rfl, ha, hlen, hfv⟩ :=
    Equiv.Whole.CallPremData.callPrem_data hs hx hcode hic hCP
  -- the head is `callOkD4`
  obtain ⟨dV, hdV, vb, hvb, hiv⟩ := Equiv.Whole.CallPremState.Reach4.head_mem hx hcode
  have hok := Equiv.Corr.callOkD4_of_f4frD hD hdV hvb hiv ⟨_, _, _, _, rfl⟩
  simp only [Equiv.Corr.callOkD4, Bool.and_eq_true] at hok
  have hnm := hok.1.1.1.1.1.1.1.1
  have hargs := hok.1.1.1.1.1.2
  have hni := hni_of_callPrem F _ hargs hNW hCP
  have hf : f0 ∈ Equiv.Corr.defNamesD (Equiv.Corr.lower p) := by
    rcases List.mem_append.1 (List.contains_iff_mem.1 hnm) with hfd | hfl
    · exact hfd
    exfalso
    obtain ⟨dcl, hdcm, hdn⟩ := List.mem_map.1 hfl
    have hany : ∀ n, f0 = Name n →
        (Equiv.Corr.lower p).m_declarations.any (fun d => decide (dc_name d = Name n)) = true :=
      fun n hn => List.any_eq_true.2 ⟨dcl, hdcm, by simp [hdn, hn]⟩
    have hlib : ∀ n, f0 = Name n →
        (n.eqb (string.ofString "puts") || n.eqb (string.ofString "putchar")) = true → False := by
      intro n hn hpn
      obtain ⟨fv', ld, hfv', hld, hlib⟩ :=
        Equiv.Whole.PrefixLockLocalsStep.libTable_lib hLib hpn (hany n hn)
      have hfv2 : Maps.lookup f0 x.st.2.2 = some fv' := by
        rw [hgx, hn]; exact hfv'
      rw [hfv] at hfv2
      cases hfv2
      rw [hlk] at hld
      cases hld
      have hne := Equiv.Sim.VDenoteLibNe.denote_function_ne_lib dfg
      rcases hlib with h | h
      · exact hne.1 h
      · exact hne.2 h
    rcases Equiv.Whole.RelF4.libName_of_decl hD hfl hni with h | h
    · exact hlib _ h (by simp [Equiv.Whole.RelF4.string_eqb_refl'])
    · exact hlib _ h (by simp [Equiv.Whole.RelF4.string_eqb_refl'])
  -- the lock's call, pinned to the head's `CallPrem` (`call_step4_defX_alt4_pin`)
  obtain ⟨dt', cc', fv', a', kV', st1', dfg', b0', g', fng, vs', tys', s1', μ1, kL', ⟨K', hCP'⟩, hst1',
      hVtau, hlk', hchk, hcc, hpa1, hpa2, hfa, hlenA, hb0, hg', hok', hrn, hArgs, hnr, hcl', hμ1,
      x1, ⟨hV1, h41, -⟩, -, -, ⟨n, hR1⟩, -⟩ :=
    Equiv.Whole.PrefixLockCallStepX.call_step4_defX_alt4_pin (Equiv.Corr.lower p) ws m F genv o
      (Ss := GlueF4.VSteps4 (Equiv.Corr.lower p) F) (S1 := GlueF4.VStep4 (Equiv.Corr.lower p) F)
      (S0 := fun a b => Equiv.Whole.RunHypF3.VStep (Equiv.Corr.lower p) F a b ∧
        GlueF4.VStep4 (Equiv.Corr.lower p) F a b ∧
        ∃ c : Equiv.Whole.RunHypF3.VCaller, b.callers = c :: a.callers ∧ c.st = a.st)
      (fun h => GlueF4.VSteps4.single h) (fun h => h) (fun h1 h2 h3 => ⟨h1, h2, h3⟩)
      (fun h => GlueF4.VSteps4.genv_eq h) hC hD hLm hH hSeg hG hGLog hLib hM id t f0 as anns [] md c
      hcode hni hf
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := Equiv.Whole.VNormRunner.vstep_call_real hCP hCP' hNW
  obtain ⟨rfl, rfl, rfl, rfl⟩ := target_pin hcl hcl'
  subst hcc0
  -- LLVM2Lean: the call is the callee's entry segment's rest
  have hcall : callL m o g vs tys s1 = Equiv.Whole.GlueF1.restL m o (GlueF4.entryL4 m o g fng vs s1 n) :=
    (Equiv.Whole.GlueF3.callL_eqR m o n hg' hok' hrn hArgs hnr).trans
      (GlueF4.restL_entryL4 m o g fng vs s1 n).symm
  -- Vellvm: the call enters the callee's entry segment
  let cvM := Equiv.Whole.GlueF1.entryV dfg' b0' dt a st1
  let clM := GlueF4.entryL4 m o g fng vs s1 n
  let K := retK dfg' dt a Ret
  have he : interp_mcfg (denote_mcfg F dt fv a) st1 =
      VRun (mcfg_ctx F) (ITree.bind (mcfg_ctx F (Call dt CC_Ccc fv a)) Ret) st1 := by
    rw [bind_ret_r]; rfl
  have h0 : TauTo (runVCallAt F dt fv a st1) (ITree.bind (Equiv.Whole.GlueF1.tv F cvM K) mainK) := by
    unfold runVCallAt
    rw [he]
    exact TauTo.bind_left (Equiv.Whole.GlueF1.callee_enter F dt CC_Ccc fv a st1 dfg' b0' hlk' hchk hcc
      hpa2 hlenA hb0 Ret) mainK
  have hR0 := Equiv.Whole.PrefixLockR4Weak.r_F4_of_r_F4X hR1
  have hRs := Equiv.Whole.RelF4.blockLockF4_of_sim _ ws m F genv o hC hD hLm ho.1
  by_cases hE : ∃ res, GlueF4.EndsF4 (Equiv.Corr.lower p) F m o μ1 x1 cvM clM res
  · obtain ⟨res, hE⟩ := hE
    cases res with
    | ret v w st' s' μ' y wo =>
      obtain ⟨hV, ⟨⟨fm, hfm⟩, hls⟩, -, ⟨l, hLr, hEv⟩, hFB, hle, hval, hMF', -⟩ :=
        GlueF4.EndsF4.sem hE
      have hRA : callL m o g vs tys s1 = .ret l (.ok (.ret w), s') := hcall.trans hLr
      have hTr : TauTo (ITree.bind (VRun (mcfg_ctx F) (K (.inr v)) st') mainK)
          (ITree.Ret (retSt st1 st' fm, v) : V.Tree) := by
        refine (TauTo.bind_left (Run_retK (VRunner (mcfg_ctx F) (exc ⊕ dvalue)) dfg'
          dt a st1 st' v fm hpa1 hfa hfm hls Ret) mainK).trans (.of_eq ?_)
        show ITree.bind (VRun (mcfg_ctx F) (Ret (Sum.inr v)) _) mainK = _
        rw [VRun_ret, bind_ret_l]
        simp only [mainK, ITree.pure_eq, interp_mcfg, Vellvm.Semantics.Handlers.Intrinsics.interp_intrinsics,
          interp_ret, interp_state_ret]
      have hOut : GlueF4.OutTo (runVCallAt F dt fv a st1) wo
          (ITree.Ret (retSt st1 st' fm, v) : V.Tree) :=
        GlueF4.OutTo.post (GlueF4.OutTo.pre h0 (GlueF4.OutTo.bind_left (hV K) mainK)) hTr
      refine ⟨⟨.fin wo (.ret v), ?_, ?_⟩, ?_⟩
      · have h := GlueF4.ObsV_OutTo hOut (o := {}) (e := .ret v) (by simp)
        rwa [GlueF4.Out.append_empty'] at h
      · rw [hRA]
        simp only [Equiv.ObsL, hEv, L.finish, Agree, End.Agree]
        exact ⟨trivial, μ', hμ1.trans hle, hval⟩
      · intro sV v' l' w' s2 hVE hLE
        obtain ⟨rfl, rfl⟩ := Equiv.Whole.FnF4Glue.vEndsAt_of_outTo hOut hVE
        rw [hRA] at hLE
        cases hLE
        exact ⟨μ', hμ1.trans hle, (hMF' fm hfm).inv.rel, hval⟩
    | ub msg msg' s' wo =>
      obtain ⟨hV, l, hLr, hEv⟩ := GlueF4.EndsF4.sem hE
      have hRA : callL m o g vs tys s1 = .ret l (.error (.ub msg'), s') := hcall.trans hLr
      refine ⟨⟨.fin wo .ub, ?_, ?_⟩, ?_⟩
      · rw [ObsV_TauTo h0]
        have hu : ObsV (ITree.bind (raiseUB msg : MCFGbot (FusedS × (exc ⊕ dvalue))) mainK) (.fin {} .ub) := by
          have : ITree.bind (raiseUB msg : MCFGbot (FusedS × (exc ⊕ dvalue))) mainK = raiseUB msg :=
            bind_void _ _
          rw [this]; exact Equiv.Sim.VInstr.ObsV_raiseUB msg
        have h := GlueF4.ObsV_OutTo (GlueF4.OutTo.bind_left (hV K) mainK) hu
        rwa [GlueF4.Out.append_empty'] at h
      · rw [hRA]
        simp only [Equiv.ObsL, hEv, L.finish, Agree, End.Agree, and_self]
      · intro sV v' l' w' s2 _ hLE
        rw [hRA] at hLE
        cases hLE
  · have hRun := Equiv.Whole.PrefixLockClose.runHypF4_of_ubfree p m file hs hU hctx.2.1
    have hPs : ∀ {a b}, Reach4 p F a → GlueF4.VSteps4 (Equiv.Corr.lower p) F a b → Reach4 p F b :=
      fun ha hab => ha.steps hab
    have hPx : ∀ {a} (cv : Equiv.Whole.GlueF1.SegV), Reach4 p F a →
        ¬ GlueF4.ExcusedV4 (Equiv.Corr.lower p) F a cv :=
      fun _ ha => GlueF4.runHypF4_not_excused hRun ha
    have hN0 : GlueF4.NoEndF4 (Equiv.Corr.lower p) F m o
        (Equiv.Whole.RelF4.R_F4 (Equiv.Corr.lower p) ws m F genv o) (Reach4 p F) μ1 x1 cvM clM :=
      ⟨hR0, Equiv.Whole.UBFreePrefixLockProofF4.reach4_step hx h41, hE⟩
    obtain ⟨dd, hd, hdok, hdV⟩ :=
      GlueF4.noEndF4_div hRs hPs hPx (GlueF4.libOk_not_excusedL4 ho) hN0
    obtain ⟨c0, hc', hlim⟩ := hdV K mainK
    obtain ⟨c', hc'', hc'ok, hlim'⟩ := ObsV_TauTo_div h0 hc'
    have hRA : callL m o g vs tys s1 = .div dd := hcall.trans hd
    refine ⟨⟨.div c', hc'', ?_⟩, ?_⟩
    · rw [hRA]
      exact ⟨hc'ok, hdok, fun b => (hlim' b).trans (hlim b)⟩
    · intro sV v' l' w' s2 _ hLE
      rw [hRA] at hLE
      cases hLE

/-- **F4, per call, pointer arguments into caller blocks**.
LLVM2Lean 0.4.1 with FVM 0.6.0. -/
theorem equiv_F4_call_ptr_local : equiv_F4_call_ptr_local_stmt :=
  fun p m file ws o f args hctx hU F x μ dt fv a st1 g fn vs tys s1 hP =>
    (key p m file ws o f args hctx hU F x μ dt fv a st1 g fn vs tys s1 hP).1

/-- **F4, per call, pointer arguments into caller blocks, final memory**.
LLVM2Lean 0.4.1 with FVM 0.6.0. -/
theorem equiv_F4_call_ptr_local_mem : equiv_F4_call_ptr_local_mem_stmt :=
  fun p m file ws o f args hctx hU F x μ dt fv a st1 g fn vs tys s1 hP =>
    (key p m file ws o f args hctx hU F x μ dt fv a st1 g fn vs tys s1 hP).2

end Equiv.Whole.FnF4PtrLocalProof
