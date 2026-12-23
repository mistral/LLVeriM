import Equiv.Whole.FnF4Lock
import Equiv.Whole.FnF4Init
import Equiv.Whole.FnF4LEnt
import Equiv.Whole.FnF4VEnt
import Equiv.Whole.GlueF4E1ok
import Equiv.Whole.EntryLogF4
import Equiv.Whole.EntryConjF4
import Equiv.Whole.BlockSane4Entry
import Equiv.Whole.NoFrag4Call
import Equiv.Whole.EntryF4
import Equiv.Whole.F4
import Equiv.Ops.MemInvInitF4Align
import Equiv.Ops.MemInvInitF4Call
import Equiv.Ops.MemF3InitF4Const
import Equiv.Ops.MemF3InitF4Live
import Equiv.Ops.MemInvInitF4Log

/-!
# `equiv_F4_call` (per-call F4 equivalence, scalar parameters)

`FnF4.equiv_F4_call`'s statement, proved (`FnF4Glue.equiv_F4_call`, word for word the same statement).
-/

namespace Equiv.Whole.FnF4Glue

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
open Vellvm.Semantics.TopLevel Vellvm.Syntax.TypToDtyp
open Equiv.Sim.VInstr
open Equiv.Bridge (PtrMap ValRel MemMap MemRel TyRel)
open Equiv.Whole.FnF4
open Equiv.Whole.RelEntry (ArgsRel)

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

/-- **`VPreCall` gives `GlobalsAligned`** (`globalsAligned_of_vpre` at the call's entry state). -/
theorem globalsAligned_of_vpreCall {q : mcfg dtyp} {m : LLVM2Lean.IR.Module}
    (hM : Equiv.Ops.MemInvInitF4.ModF4 q m)
    (hba : mcfg_block_addresses q = []) {s0 : FusedS} (hV : VPreCall q s0) :
    Equiv.Ops.MemInvInitF4.GlobalsAligned q s0.2.2 := by
  open Equiv.Ops.MemInvInitF4 Equiv.Ops.MainEntryF4 in
  have hal : ∀ g ∈ q.m_globals, g.g_alias = false := fun g hg => by
    obtain ⟨gl, -, hr⟩ := forall2_exists_right hM.globals hg
    exact hr.2.2.2.1
  have hv : ∀ g ∈ q.m_globals, dtyp_eqb g.g_typ (.DTYPE_Base .DTYPE_Void) = false :=
    fun g hg => dtyp_eqb_void_of_ok (hM.ok g hg)
  obtain ⟨-, -, -, s', hr, -, -, -, -, -, -, hAI, -⟩ :=
    build_env_split q hba _ hM.nodup hal hv Equiv.Ops.GInitF4.iniOf
      (Equiv.Ops.GInitF4.ginit_iniOf hM.globals hM.ok) ainv_initC
  obtain ⟨rfl, -⟩ := TopRet_det hr hV
  intro g hg pv hpv
  have hmem : (g.g_ident, g.g_typ) ∈
      declTab (q.m_declarations ++ q.m_definitions.map df_prototype) ++ globTab q.m_globals :=
    List.mem_append_right _ (List.mem_map_of_mem hg)
  obtain ⟨addr, aid, hl, hp, hali, -⟩ := hAI.2.2.1 _ hmem
  have e : pv = (addr, some [aid]) := Equiv.Ops.MemInvInitF4.vptr_inj (hpv.symm.trans hl)
  subst e
  exact ⟨by rw [declAlign_nil]; exact Equiv.Corr.preferred_alignment_pos _, dvd_of_aligned hp hali⟩


open LLVM2Lean.IR FVM
open Equiv.Whole.GlueF1 (SegV SegL entryV tv restL callee_enter callL_eq)

/-- A value related at an integer type carries no pointer at the top level. -/
theorem scalar_ptrFree {ι : PtrMap} {dt : dtyp} {w : Nat} {v : dvalue} {u : Val}
    (ht : TyRel dt (.int w)) (hv : ValRel ι dt v u) : Equiv.Sim.L.Val.ptrFreeTop u = true := by
  cases ht with
  | int sz =>
    cases hv with
    | int _ x => rfl
    | poison _ t h =>
      simp only [Equiv.Bridge.toTy?, Option.some.injEq] at h
      subst h
      rfl

/-- `scalar_ptrFree` over a related argument list at integer parameter types. -/
theorem scalar_args_ptrFree {ι : PtrMap} {a : List (dtyp × dvalue)} {tys : List Ty} {vs : List Val}
    (hA : ArgsRel ι a tys vs) (hs : ∀ t ∈ tys, ∃ w, t = .int w) :
    ∀ u ∈ vs, Equiv.Sim.L.Val.ptrFreeTop u = true := by
  obtain ⟨h1, h2, h3⟩ := hA
  intro u hu
  obtain ⟨j, hj, hju⟩ := List.getElem_of_mem hu
  have hja : j < a.length := by omega
  have hjt : j < tys.length := by omega
  obtain ⟨w, hw⟩ := hs _ (List.getElem_mem hjt)
  have := h3 j a[j] tys[j] u (List.getElem?_eq_getElem hja) (List.getElem?_eq_getElem hjt)
    (by rw [List.getElem?_eq_getElem hj, hju])
  rw [hw] at this
  exact scalar_ptrFree this.1 this.2

/-- **`VEndsAt` is determined along `OutTo`**: if `t` reaches `Ret r` through `Tau` and output nodes,
the only end `VEndsAt` gives `t` is `r`. -/
theorem vEndsAt_of_outTo {t : V.Tree} {w : Out} {r : FusedS × dvalue}
    (h : Equiv.Whole.GlueF4.OutTo t w (ITree.Ret r : V.Tree)) {sV : FusedS} {v : dvalue} (hE : VEndsAt t sV v) :
    sV = r.1 ∧ v = r.2 := by
  generalize hu : (ITree.Ret r : V.Tree) = u at h
  induction h with
  | refl =>
    subst hu
    cases hE with
    | ret h' => rw [observe_Ret] at h'; cases h'; exact ⟨rfl, rfl⟩
    | step h' _ => rw [V.node_Ret] at h'; cases h'
  | tau _ ih =>
    cases hE with
    | ret h' => rw [observe_Tau] at h'; cases h'
    | step h' hE' => rw [V.node_Tau] at h'; cases h'; exact ih hE' hu
  | out _ ih =>
    cases hE with
    | ret h' => rw [observe_Vis] at h'; cases h'
    | step h' hE' =>
      simp only [V.node, observe_Vis, Sum.inl.injEq, Prod.mk.injEq] at h'
      obtain ⟨-, rfl⟩ := h'
      exact ih hE' hu

/-- **The per-oracle key of `equiv_F4_call`, integer parameters only** (shared with
`equiv_F4_call_agg`): the return type is constrained only by `InF4L` and `TyRel`. At a `LibOk`
oracle `o`, an entry map `μ0` at `o` and an observation of Vellvm's call that agrees with
LLVM2Lean's at `o` under `CallRet μ0 dt`. -/
theorem call_key_params (p : Equiv.Fragment.Prog) (m : LLVM2Lean.IR.Module)
    (hp : Equiv.Fragment.InF4 p) (hi : Equiv.Corr.scalarParamsD p = true)
    (hc : Equiv.Corr.CorrP p m)
    (f : String) (g : LLVM2Lean.IR.FnId) (fn : LLVM2Lean.IR.Func)
    (hg : fnIdx m f = some g) (hfn : m.funcs[g]? = some fn) (hpar : ∀ t ∈ fn.ty.params, ∃ w, t = .int w)
    (hva : fn.ty.varargs = false)
    (dt : dtyp) (hdt : Equiv.Bridge.TyRel dt fn.ty.ret)
    (a : List (dtyp × dvalue)) (vs : List LLVM2Lean.IR.Val) (hA : ArgsRelEntry p m a fn.ty.params vs)
    (hrun : RunHypF4Call p dt f a) (o : Orc) (ho : LibOk m "" o) :
    ∃ μ0, EntryMap p m o μ0 ∧ (∃ oV, ObsV (runVCall p dt f a) oV ∧
      Agree (CallRet μ0 dt) oV (ObsL (LLVM2Lean.IR.runAt {} m g vs o))) ∧
      ∀ (sV : FusedS) (v : dvalue) (l : List LLVM2Lean.IR.Event) (w : LLVM2Lean.IR.Val)
        (st : LLVM2Lean.IR.St), VEndsAt (runVCall p dt f a) sV v →
        LLVM2Lean.IR.runAt {} m g vs o = .ret l (.ok (.ret w), st) →
        ∃ μ : MemMap, MemMap.Le μ0 μ ∧ MemRel μ sV.1 st.mem ∧ ValRel μ.ι dt v w := by
  letI : Who := Who.main
  have hD := Equiv.Corr.lower_F4 p hp
  have hM := Equiv.Ops.MemInvInitF4.modF4_of_inF4 hp hc
  have hba := Equiv.Whole.BaFX.mcfg_ba_F4 p hp
  obtain ⟨ws, hcw⟩ := hc.1
  have hL : Equiv.Corr.InF4L m := Equiv.Corr.inF4L_of_corrP hD hp hi hc
  obtain ⟨df, w, hdf, -, hfr, hwf⟩ := Equiv.Whole.Scope.of_corrWith hcw hfn
  obtain ⟨b0, hb0⟩ := Equiv.Whole.EntryF1.entry_b0 hfr hwf
  have hdfmem : df ∈ (Equiv.Corr.lower p).m_definitions := List.mem_of_getElem? hdf
  have hname : fn.name = f := by
    have := Array.of_findIdx?_eq_some (p := fun g : Func => g.name == f) hg
    rw [hfn] at this
    simpa using this
  have hn : dc_name (df_prototype df) = Name (string.ofString f) := by rw [hfr.name, hname]
  obtain ⟨hra, hpa, hfa⟩ := Equiv.Whole.RelF4.inF4D_hA hD df hdfmem
  have hcc : cconv_eqb CC_Ccc (anns_cconv (dc_annotations (df_prototype df))) = true := by
    rw [hfr.cconv]; rfl
  -- LLVM2Lean's entry and the entry map at `o`
  obtain ⟨sL, hi0, hh, hact, hacts, hAF, hNS⟩ := Equiv.Whole.FnF4LEnt.lent_F4 p m hp hc o
  obtain ⟨s0V, hVp⟩ := Equiv.Whole.FnF4VEnt.vPreCall_exists p m hp hc
  obtain ⟨μ0, hMI, hSB, hNC, hPFC, hVAB, hNS', hPG, hGR, hGB, hpad⟩ :=
    memInv_init_F4_call_pad hM hba hVp (globalsLow_call hM hba hVp hD) o sL hi0
  have hEM : EntryMap p m o μ0 := ⟨s0V, sL, hVp, hi0, hMI, hGR, hGB, hpad⟩
  have hAr : ArgsRel μ0.ι a fn.ty.params vs := hA o μ0 ho hEM
  have hlen : (df_args df).length = a.length := by rw [hfr.len]; exact hAr.2.1.trans hAr.1.symm
  -- Vellvm's entry
  obtain ⟨F, fv, s0, h1, hfv, hchk, hFT, hLT, -, -, hPins, -, hReach⟩ :=
    Equiv.Whole.FnF4VEnt.vent_F4 p m hp hc dt f a df b0 hdfmem hn hb0 hlen
  have e0 : s0V = s0 := vPreCall_det hVp hPins.1
  subst e0
  -- the lock's memory premises
  have hMF3 := Equiv.Ops.MemF3InitF4.memF3_of_initF4 hMI hSB hNC hPFC hVAB hNS' hPG
  obtain ⟨ps, mG, mC, hG, hF, -, hI⟩ :=
    Equiv.Ops.MemInvInitF4.initModule_run_inv (Equiv.Ops.MemInvInitF4.heval_of hM) hi0
  have hKm := Equiv.Ops.MemF3InitF4Live.globalsMeta_init hG hF hI
  have hGL := Equiv.Ops.MemF3InitF4Live.globalsLive_of_blk hM hGR hGB hKm hpad
    (Equiv.Ops.NoPadOfInF4.noPadF4_of_inF4 hp hc)
  have hLog : Equiv.Whole.GlueF4.GlobalsLogInv μ0 (Equiv.Corr.lower p) s0V.2.2 sL.mem :=
    ⟨Equiv.Ops.MemInvInitF4.globalsLog_of_blk hM (Equiv.Ops.InitModuleNoOomF4.noAlign_of_inF4 hp)
      (Equiv.Whole.GlueF4.globalsNoTail_of_inF4D hD) hGB,
     globalsAligned_of_vpreCall hM hba hVp, Equiv.Ops.MemInvInitF4.globalsAidInj_of_blk hGB⟩
  have hCG := Equiv.Whole.EntryConjF4.constGlobals_of_cbgE
    (Equiv.Ops.MemF3InitF4Const.constBlocksGlobal_of_init hM hMI.rel.inj hGB
      (Equiv.Ops.MemF3InitF4Const.const_init hG hF hI))
  obtain ⟨-, -, hnf⟩ := Equiv.Ops.MemInvInitF4.side_L hM hG hF hI
  have hMLG : Equiv.Whole.GlueF4.MemInLogG (Equiv.Corr.lower p) (Equiv.Whole.FnF4VEnt.callPos df b0 s0V a) :=
    Equiv.Whole.EntryConjF4.memInLogG_of_glob (μ := μ0) (mem := sL.mem) (fun _ => rfl) hMI.rel rfl
      (Equiv.Whole.EntryConjF4.globHyp_of_blk hGB hKm (fun i _ _ o q j as => hnf _ o q j as))
  have hNFG := Equiv.Whole.NoFrag4Call.noFragG_of_initModule hM hi0
  have hBK := Equiv.Whole.BlockSane4Entry.blockSane4_entry_main0 hp hc hi0 μ0
  have hNH := (Equiv.Ops.noHeap_initModule_run m hi0).2
  obtain ⟨R, ⟨n0, hR0⟩, hRs⟩ :=
    Equiv.Whole.FnF4Lock.lock_call_F4 (Equiv.Corr.lower p) ws m hcw hD hL df b0 g fn hdf hfn hb0 hpar
      dt hdt a vs o F s0V sL μ0 hAr hFT hact hacts hMF3 hAF hNS hNH hPG hLT hGR hGL hLog hMLG hCG hNFG
      hBK hpad ho.1
      (Equiv.Whole.RelF4.os_of_run (keepsOs_initModule m) hi0 rfl)
  let cvM := entryV df b0 dt a s0V
  let x0 := Equiv.Whole.FnF4Lock.callPos df b0 s0V a
  let clM := Equiv.Whole.GlueF4.entryL4 m o g fn vs sL n0
  let K := retK df dt a Ret
  have hlenvs : vs.length = fn.ty.params.length := hAr.2.1.symm
  have hok : Equiv.Sim.L.entryOKa m fn vs {} = true :=
    Equiv.Sim.L.entryOKa_F2 (Equiv.Whole.RelF4.inF4L_norec hL) rfl
      (Equiv.Corr.inertAttrsL.meet_speculatable (Equiv.Whole.RelF4.inF4L_attrs hL hfn)) hlenvs
      (scalar_args_ptrFree hAr hpar) (Equiv.Whole.RelF4.hM_of_InF4L hL g fn hfn).1 hva
  have hcall : (Module.call {} m ⟨.fn g, vs, [], {}⟩).run o sL = restL m o clM :=
    (callL_eq m o n0 hfn hok (NorecOK.of_not_mem (by simp [hact]))).trans
      (Equiv.Whole.GlueF4.restL_entryL4 m o g fn vs sL n0).symm
  have he : interp_mcfg (denote_mcfg F dt fv a) s0V =
      VRun (mcfg_ctx F) (ITree.bind (mcfg_ctx F (Call dt CC_Ccc fv a)) Ret) s0V := by
    rw [bind_ret_r]; rfl
  have h1' := h1
  rw [he] at h1'
  have h0 : TauTo (runVCall p dt f a) (ITree.bind (tv F cvM K) mainK) :=
    h1'.trans (TauTo.bind_left (callee_enter F dt CC_Ccc fv a s0V df b0 hfv hchk hcc hpa hlen hb0 Ret)
      mainK)
  refine ⟨μ0, hEM, ?_⟩
  by_cases hE : ∃ res, Equiv.Whole.GlueF4.EndsF4 (Equiv.Corr.lower p) F m o μ0 x0 cvM clM res
  · obtain ⟨res, hE⟩ := hE
    cases res with
    | ret v w st' s' μ' y wo =>
      obtain ⟨hV, ⟨⟨fm, hfm⟩, hls⟩, -, ⟨l, hLr, hEv⟩, hFB, hle, hval, hMF, -⟩ :=
        Equiv.Whole.GlueF4.EndsF4.sem hE
      have hh' : s'.atexit.handlers = [] := by rw [hFB.2.2.1]; exact hh
      have hRA := Equiv.Whole.FnF4LEnt.runAt_call_ret hi0 (hcall.trans hLr) hh'
      -- Vellvm's call reaches `Ret (retSt s0V st' fm, v)`
      have hTr : TauTo (ITree.bind (VRun (mcfg_ctx F) (K (.inr v)) st') mainK)
          (ITree.Ret (retSt s0V st' fm, v) : V.Tree) := by
        refine (TauTo.bind_left (Run_retK (VRunner (mcfg_ctx F) (exc ⊕ dvalue)) df
          dt a s0V st' v fm hra hfa hfm hls Ret) mainK).trans (.of_eq ?_)
        show ITree.bind (VRun (mcfg_ctx F) (Ret (Sum.inr v)) _) mainK = _
        rw [VRun_ret, bind_ret_l]
        simp only [mainK, ITree.pure_eq, interp_mcfg, Vellvm.Semantics.Handlers.Intrinsics.interp_intrinsics,
          interp_ret, interp_state_ret]
      have hOut : Equiv.Whole.GlueF4.OutTo (runVCall p dt f a) wo
          (ITree.Ret (retSt s0V st' fm, v) : V.Tree) :=
        Equiv.Whole.GlueF4.OutTo.post (Equiv.Whole.GlueF4.OutTo.pre h0
          (Equiv.Whole.GlueF4.OutTo.bind_left (hV K) mainK)) hTr
      refine ⟨⟨.fin wo (.ret v), ?_, ?_⟩, ?_⟩
      · have h := Equiv.Whole.GlueF4.ObsV_OutTo hOut (o := {}) (e := .ret v) (by simp)
        rwa [Equiv.Whole.GlueF4.Out.append_empty'] at h
      · rw [hRA]
        simp only [Equiv.ObsL, hEv, L.finish, Agree, End.Agree]
        exact ⟨trivial, μ', hle, hval⟩
      · intro sV v' l' w' st hVE hLE
        obtain ⟨rfl, rfl⟩ := vEndsAt_of_outTo hOut hVE
        rw [hRA] at hLE
        cases hLE
        exact ⟨μ', hle, (hMF fm hfm).inv.rel, hval⟩
    | ub msg msg' s' wo =>
      obtain ⟨hV, l, hLr, hEv⟩ := Equiv.Whole.GlueF4.EndsF4.sem hE
      have hRA := Equiv.Whole.FnF4LEnt.runAt_call_err hi0 (hcall.trans hLr)
      refine ⟨⟨.fin wo .ub, ?_, ?_⟩, ?_⟩
      · rw [ObsV_TauTo h0]
        have hu : ObsV (ITree.bind (raiseUB msg : MCFGbot (FusedS × (exc ⊕ dvalue))) mainK) (.fin {} .ub) := by
          have : ITree.bind (raiseUB msg : MCFGbot (FusedS × (exc ⊕ dvalue))) mainK = raiseUB msg :=
            bind_void _ _
          rw [this]; exact ObsV_raiseUB msg
        have h := Equiv.Whole.GlueF4.ObsV_OutTo (Equiv.Whole.GlueF4.OutTo.bind_left (hV K) mainK) hu
        rwa [Equiv.Whole.GlueF4.Out.append_empty'] at h
      · rw [hRA]
        simp only [Equiv.ObsL, hEv, L.finish, Agree, End.Agree, and_self]
      · intro sV v' l' w' st _ hLE
        rw [hRA] at hLE
        cases hLE
  · let P := Reach4Call p dt f a F
    have hPs : ∀ {x y}, P x → Equiv.Whole.GlueF4.VSteps4 (Equiv.Corr.lower p) F x y → P y :=
      fun ⟨fv', a', s0', x0', ht, hEn, hs, hp'⟩ hab => ⟨fv', a', s0', x0', ht, hEn, hs.trans hab, hp'⟩
    have hPx : ∀ {x} (cv : SegV), P x → ¬ Equiv.Whole.GlueF4.ExcusedV4 (Equiv.Corr.lower p) F x cv := by
      intro x cv hx ⟨y, hxy, _, hb⟩
      have hy := hPs hx hxy
      rcases hb with hb | hb | hb | hb | hb | hb
      · exact hrun.1 F y hy hb
      · exact hrun.2.1 F y hy hb
      · exact hrun.2.2.1 F y hy hb
      · exact hrun.2.2.2.1 F y hy hb
      · exact hrun.2.2.2.2.1 F y hy hb
      · exact hrun.2.2.2.2.2 F y hy hb
    have hN0 : Equiv.Whole.GlueF4.NoEndF4 (Equiv.Corr.lower p) F m o R P μ0 x0 cvM clM :=
      ⟨hR0, hReach, hE⟩
    obtain ⟨d, hd, hdok, hdV⟩ :=
      Equiv.Whole.GlueF4.noEndF4_div hRs hPs hPx (Equiv.Whole.GlueF4.libOk_not_excusedL4 ho) hN0
    obtain ⟨c, hc', hlim⟩ := hdV K mainK
    obtain ⟨c', hc'', hc'ok, hlim'⟩ := ObsV_TauTo_div h0 hc'
    have hRA := Equiv.Whole.FnF4LEnt.runAt_call_div hi0 (hcall.trans hd)
    refine ⟨⟨.div c', hc'', ?_⟩, ?_⟩
    · rw [hRA]
      exact ⟨hc'ok, hdok, fun b => (hlim' b).trans (hlim b)⟩
    · intro sV v' l' w' st _ hLE
      rw [hRA] at hLE
      cases hLE

/-- **The per-oracle key of `equiv_F4_call`**: `call_key_params` at a `ScalarCall`. -/
theorem call_key (p : Equiv.Fragment.Prog) (m : LLVM2Lean.IR.Module)
    (hp : Equiv.Fragment.InF4 p) (hi : Equiv.Corr.scalarParamsD p = true)
    (hc : Equiv.Corr.CorrP p m)
    (f : String) (g : LLVM2Lean.IR.FnId) (fn : LLVM2Lean.IR.Func)
    (hg : fnIdx m f = some g) (hfn : m.funcs[g]? = some fn) (hsc : ScalarCall fn)
    (dt : dtyp) (hdt : Equiv.Bridge.TyRel dt fn.ty.ret)
    (a : List (dtyp × dvalue)) (vs : List LLVM2Lean.IR.Val) (hA : ArgsRelEntry p m a fn.ty.params vs)
    (hrun : RunHypF4Call p dt f a) (o : Orc) (ho : LibOk m "" o) :
    ∃ μ0, EntryMap p m o μ0 ∧ (∃ oV, ObsV (runVCall p dt f a) oV ∧
      Agree (CallRet μ0 dt) oV (ObsL (LLVM2Lean.IR.runAt {} m g vs o))) ∧
      ∀ (sV : FusedS) (v : dvalue) (l : List LLVM2Lean.IR.Event) (w : LLVM2Lean.IR.Val)
        (st : LLVM2Lean.IR.St), VEndsAt (runVCall p dt f a) sV v →
        LLVM2Lean.IR.runAt {} m g vs o = .ret l (.ok (.ret w), st) →
        ∃ μ : MemMap, MemMap.Le μ0 μ ∧ MemRel μ sV.1 st.mem ∧ ValRel μ.ι dt v w :=
  call_key_params p m hp hi hc f g fn hg hfn hsc.1 hsc.2.2 dt hdt a vs hA hrun o ho

/-- **F4, per call, scalar parameters**: `FnF4.equiv_F4_call`'s statement, word for
word, proved from `call_key` at every `LibOk` oracle, with Vellvm's observation taken at `Orc.zero`
(it does not depend on the oracle: `ObsV.unique`).
LLVM2Lean side: llvm2lean 0.4.1 on FVM 0.6.0. -/
theorem equiv_F4_call (p : Equiv.Fragment.Prog) (m : LLVM2Lean.IR.Module)
    (hp : Equiv.Fragment.InF4 p) (hi : Equiv.Corr.scalarParamsD p = true)
    (hc : Equiv.Corr.CorrP p m)
    (f : String) (g : LLVM2Lean.IR.FnId) (fn : LLVM2Lean.IR.Func)
    (hg : fnIdx m f = some g) (hfn : m.funcs[g]? = some fn) (hsc : ScalarCall fn)
    (dt : dtyp) (hdt : Equiv.Bridge.TyRel dt fn.ty.ret)
    (a : List (dtyp × dvalue)) (vs : List LLVM2Lean.IR.Val) (hA : ArgsRelEntry p m a fn.ty.params vs)
    (hrun : RunHypF4Call p dt f a) :
    E1okCall p m dt f a vs := by
  obtain ⟨-, -, ⟨oV, hV, -⟩, -⟩ :=
    call_key p m hp hi hc f g fn hg hfn hsc dt hdt a vs hA hrun Orc.zero (libOk_zero m "")
  refine ⟨g, hg, oV, hV, fun o ho => ?_⟩
  obtain ⟨μ0, hEM, ⟨oV', hV', hag⟩, -⟩ := call_key p m hp hi hc f g fn hg hfn hsc dt hdt a vs hA hrun o ho
  rw [ObsV.unique hV hV']
  exact ⟨μ0, hEM, hag⟩

/-- **F4, per call, final memory**: `FnF4.equiv_F4_call_mem`'s statement, word for word,
proved. When both calls return, `call_key`'s entry map `μ0` extends to the lock's final map `μ'`
(`EndsF4`'s `μ.Le μ'`), which relates the final memories: Vellvm's after the callee's frame is popped
(`memAfter`, `EndsF4`'s `MemF3`; `VEndsAt` is determined by `vEndsAt_of_outTo`) and LLVM2Lean's at the
call's return (`runAt_call_ret`; `setAtexit` keeps the memory).
LLVM2Lean side: llvm2lean 0.4.1 on FVM 0.6.0. -/
theorem equiv_F4_call_mem (p : Equiv.Fragment.Prog) (m : LLVM2Lean.IR.Module)
    (hp : Equiv.Fragment.InF4 p) (hi : Equiv.Corr.scalarParamsD p = true)
    (hc : Equiv.Corr.CorrP p m)
    (f : String) (g : LLVM2Lean.IR.FnId) (fn : LLVM2Lean.IR.Func)
    (hg : fnIdx m f = some g) (hfn : m.funcs[g]? = some fn) (hsc : ScalarCall fn)
    (dt : dtyp) (hdt : Equiv.Bridge.TyRel dt fn.ty.ret)
    (a : List (dtyp × dvalue)) (vs : List LLVM2Lean.IR.Val) (hA : ArgsRelEntry p m a fn.ty.params vs)
    (hrun : RunHypF4Call p dt f a)
    (o : FVM.Orc) (ho : LibOk m "" o)
    {sV : FusedS} {v : dvalue} (hV : VEndsAt (runVCall p dt f a) sV v)
    {l : List LLVM2Lean.IR.Event} {w : LLVM2Lean.IR.Val} {st : LLVM2Lean.IR.St}
    (hL : LLVM2Lean.IR.runAt {} m g vs o = .ret l (.ok (.ret w), st)) :
    ∃ μ0, EntryMap p m o μ0 ∧ ∃ μ : MemMap, MemMap.Le μ0 μ ∧ MemRel μ sV.1 st.mem ∧ ValRel μ.ι dt v w := by
  obtain ⟨μ0, hEM, -, hmem⟩ := call_key p m hp hi hc f g fn hg hfn hsc dt hdt a vs hA hrun o ho
  exact ⟨μ0, hEM, hmem sV v l w st hV hL⟩

end Equiv.Whole.FnF4Glue
