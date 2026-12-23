import Equiv.Whole.CallDefF5Aux
import Equiv.Whole.GlueF5Step
import Equiv.Whole.InF5Facts
import Equiv.Whole.RelF4Lock
import Equiv.Sim.TermF5Edge
import Equiv.Sim.CallF5
import Equiv.Sim.MemF5Helpers
import Equiv.Whole.OsKeep4

/-!
# F5's call and terminator steps (statements)

The twins of `RelF4.call_step4_def_gen`, `call_step4_putchar`, `call_step4_puts`, `call_step4_lib`
and `atTerm_step4`: the same premises at
`f5frD?`/`bodyL5?`/`sigL5?` (`InF5D`/`InF5L`), `MidBlockF5`/`AtTermF5` at
`Tr := OracleFrom (S5 q F) Rq o x` instead of `MidBlockF4`/`AtTermF4`, and conclusions over F5's step
(`GlueF5Step.StepF5G`, `StepF5Lib`, `StepF5`) at `R_F5`. `Rq` is generic; each lemma has the step's
own reads as a premise: a call or a terminator head makes none (`hRq : Rq x = []`), so the counter
the next position reads is the current one.

F4's lemmas read `InF4D`/`InF4L` only through the projections that `InF5Facts` restates at F5, so
the proofs are F4's with those projections, plus `OracleFrom` carried by `oracleFrom_step`.

**Status:** statements. Rule 6 is in section `Examples`.

Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
open Vellvm.Semantics.TopLevel Vellvm.Syntax.TypToDtyp
open Equiv.Sim.VInstr
open LLVM2Lean.IR FVM
open Equiv.Bridge (PtrMap ValRel MemMap PtrRel)
open Equiv.Corr (CorrWith FnWit VDef VBlock)
open Equiv.Whole.GlueF1 (SegV SegL)
open Equiv.Whole.GlueF4 (GlobalsInv LibTable)
open Equiv.Whole.RunHypF3 (FTab VPos SegAt)
open Equiv.Whole.RelF1 (HeadF1)
open Equiv.Whole.RelF4 (InvF4)
open Equiv.Whole.RelF5 (S5 OracleFrom MidBlockF5 MidBlockF5Os AtBlockF5Os)
open Equiv.Whole.GlueF5Step (S5s StepF5G StepF5 StepF5Lib RetK5 R_F5 AtTermF5)
open Equiv.Ops.FOracle (Req)

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

namespace Equiv.Whole.WalkCallF5

/-- **(d) A call of a defined function, F5** (`RelF4.call_step4_def_gen` over F5's machine): `StepF5G`'s
alternatives at `R_F5`, with F5's return hook `RetK5`. The call step reads no answer on either side
(`hRq`): LLVM2Lean's call enters the callee without a draw (F5 has no `byval`), and the callee's own
reads are its blocks'. `hRqT` says the same of every position whose code is empty (a terminator
head): the caller's return position after `ret` reads nothing either, which `RetK5`'s `OracleFrom`
conjunct needs at the return (`RqF5.rqF5_term` discharges it for `RqF5`). -/
theorem call_step5_def_gen (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc)
    (Rq : VPos → List Req)
    (hC : CorrWith ws q m) {fr : Bool} (hD : Equiv.Corr.f5frD? fr q = true) (hL : Equiv.Corr.bodyL5? fr m = true ∧ Equiv.Corr.sigL5? m = true)
    {μ : MemMap} {x : VPos} {w : FnWit} {d : VDef} {cv : SegV} {cl : SegL}
    (hH : HeadF1 q ws m F genv w d cv cl) (hS : SegAt F cv x)
    (hG : GlobalsInv μ q genv cl.s0) (hGLog : GlueF4.GlobalsLogInv μ q genv cl.s0.mem)
    (hLib : LibTable q F genv)
    (hM : MidBlockF5Os q μ F m o genv w d (Equiv.Corr.deadF4 q d) cv cl (OracleFrom (S5 q F) Rq o x)
      (InvF4 μ (Equiv.Corr.argvOf d) x cl) (some x))
    (hRq : Rq x = [])
    (hRqT : ∀ y : VPos, y.top.code = [] → Rq y = [])
    (id : instr_id) (dt : dtyp) (f : function_id)
    (args : List ((dtyp × exp dtyp) × List param_attr)) (anns : List (annotation dtyp))
    (obs : List (operand_bundle dtyp)) (md : Equiv.Corr.VMd) (rest' : code dtyp)
    (hcode : x.top.code =
      ((id, .INSTR_Call (dt, .EXP_Ident (.ID_Global f)) args anns obs), md) :: rest')
    (hni : Vellvm.Semantics.IntrinsicsDefinitions.intrinsic_exp
      (.EXP_Ident (.ID_Global f) : exp dtyp) = none)
    (hf : f ∈ Equiv.Corr.defNamesD q) :
    StepF5G (S5s q F) (S5 q F) F m o (R_F5 q ws m F genv o Rq) μ x cv cl (GlueF4.declFix m)
      GlueF4.CalleeKeep4Os (RetK5 q F Rq o) := by
  open Equiv.Whole.RelF4 Equiv.Sim.Instr Equiv.Whole.Glue Equiv.Whole.GlueF1 in
  open Equiv.Bridge (TyRel) in
  open Equiv.Ops (MemF3) in
  open Equiv.Whole.GlueF3 (PadG) in
  letI : Who := Who.main
  have hH' := hH
  obtain ⟨hfn, hd, hwf, hR, hbm, hty, hT⟩ := hH'
  obtain ⟨lb, b, isp, isr, ρ, s, ⟨vb, sc0, pre, rest, st, hb, hvb, hcur, hsc, hcode0, hins, hCR, hE, hV,
    hFV, hFL, hMF, hGL, hAd, hPd, hInv, hrun, hfuel, hpos, hRt0, hAc0, hLGx, hCG, hTr⟩, hos⟩ := hM
  have hRoots := And.intro hRt0 (And.intro hAc0 hAd)
  obtain ⟨hpc, hpcode, hpt, hpst⟩ := hpos x rfl
  have hrest : rest = ((id, .INSTR_Call (dt, .EXP_Ident (.ID_Global f)) args anns obs), md) :: rest' :=
    hpcode.symm.trans hcode
  subst hrest
  have hW : Func.wf m cl.fn = .ok () := by
    obtain ⟨d', w', hd', hw', -, hW⟩ := Equiv.Whole.Scope.of_corrWith hC hfn
    exact hW
  have hfacts := LLVM2Lean.IR.Block.wf_facts (LLVM2Lean.IR.Func.wf_block hW hb)
  have hw0 := hfacts.insts
  have hCR0 := hCR
  cases hCR0 with
  | @cons _ _ _ _ _ ic isr2 hI _ hCR2 =>
  rw [hins] at hw0
  obtain ⟨-, hw1⟩ := Equiv.Sim.CodeCall.wfList_append hw0
  obtain ⟨hwc, -⟩ := wfList_cons hw1
  have hI0 := hI
  cases hI0 with
  | @call _ _ _ _ _ _ _ c hCRel =>
  have hmem := (Equiv.Whole.Scope.vblockOf_mem hvb).1
  have hdm : d ∈ q.m_definitions := List.mem_of_getElem? hd
  have hci : ((id, INSTR_Call (dt, .EXP_Ident (.ID_Global f)) args anns obs), md) ∈ vb.blk_code := by
    rw [hcode0]; simp
  have hcall := Equiv.Whole.InF5Facts.callOkD5_of_f5frD hD hdm hmem hci ⟨_, _, _, _, rfl⟩
  -- the call at the masked scope: its arguments mention no dead local (`noDead_of_f4frD`)
  have hnmD : ∀ y ∈ Equiv.Corr.deadF4 q d,
      args.any (fun ((_, e), _) => Equiv.Corr.mentionsD y e) = false := by
    intro y hy
    have h := Equiv.Whole.InF5Facts.noDead_of_f5frD hD hdm hy hmem
    simp only [Equiv.Corr.blockMentionsD, Bool.or_eq_false_iff, List.any_eq_false] at h
    have h2 := h.1.2 _ hci
    cases hh : args.any (fun ((_, e), _) => Equiv.Corr.mentionsD y e)
    · rfl
    · exact absurd (by simp only [Equiv.Corr.instrMentionsD]; rw [Bool.or_eq_true]; exact .inr hh) h2
  have hIm : Equiv.Corr.InstRel m (maskSc (Equiv.Corr.deadF4 q d) (sc0 ++ Equiv.Corr.codeSlots pre)) id
      (.INSTR_Call (dt, .EXP_Ident (.ID_Global f)) args anns obs) md (.call c) :=
    .call (callRel_mask hnmD hCRel)
  have hxa : ∀ p ∈ args, Equiv.Sim.InstrF3.NotArgv (Equiv.Corr.argvOf d) p.1.2 := by
    intro p hp y hy
    have h0 := Equiv.Corr.instr_not_mentions_argv (Equiv.Whole.InF5Facts.argvUnusedD_of_f5frD hD hdm) hy hmem hci
    simp only [Equiv.Corr.instrMentionsD, Bool.or_eq_false_iff, List.any_eq_false] at h0
    exact Equiv.Corr.not_ident_of_mentionsD (by simpa using h0.2 p hp)
  have hpo : ∀ p ∈ args, Equiv.Corr.opdPtrOkD p.1 = true := by
    intro p hp
    have h := Equiv.Whole.InF5Facts.ptrConstOkD_of_f5frD hD hdm
    simp only [Equiv.Corr.ptrConstOkD, List.all_eq_true, Bool.and_eq_true] at h
    have h2 := (h vb hmem).1.2 _ hci
    simp only [Equiv.Corr.instrOpdsD, List.all_eq_true, List.mem_map] at h2
    exact h2 _ ⟨p, hp, rfl⟩
  -- `GlobalOpd m` at the arguments: `callOkD4`'s typed F4 atoms
  have hgo : ∀ p ∈ args, Equiv.Sim.InstrF4Mem.GlobalOpd m p.1.2 := fun p hp =>
    Equiv.Whole.InF5Facts.globalOpd_walk5 hC hD hH hvb hcode0 p.1
      (by simp only [Equiv.Corr.instrOpdsD]; exact List.mem_map_of_mem hp)
  have hLL : Equiv.Sim.LocalsLive4.LocalsLive4 μ s.mem (Equiv.Corr.argvOf d) (locals st) ρ := by
    have := localsLive4_of_liveF4 hInv.1
    rwa [hpst] at this
  obtain ⟨sN, g, fng, dvs, vsL, post, hfe, hobs, hcal, hg, hnm, htyr, hnmt, htha, hdvs, hdl, hwl, hfty,
    hpar, hva, hpw, hCF, hVev, hVpost, hLnt, hLt, hpost⟩ :=
    Equiv.Sim.CallF5.call_sim5 (o := o) hE hLL hGL hMF.inv.wf.nonnull hIm hcall hpo hgo hxa hwc
      (Equiv.Whole.InF5Facts.hM_of_InF5L hL) (Equiv.Whole.InF5Facts.hnd_of_defName5 hC hD hf) hni
  injection hfe with hfe; injection hfe with hfe
  subst hfe; subst hobs
  obtain ⟨dfg, wg, fv, hdg, hwg, hFRg, hdgm, hnmg, hfv, hlk, hccv, hpa1, hpa2, hfa, hargl, hb0⟩ :=
    Equiv.Whole.CallGlue.callee_defn hC hT hg (Equiv.Whole.InF5Facts.inF5D_hA hD)
  obtain ⟨-, -, -, -, -, -, hchk⟩ := Equiv.Whole.CallGlue.callee_of_site hC hT hg hnm (hnm ▸ hfv)
  obtain ⟨-, -, -, -, -, hAR, -, hccs, -⟩ := hCRel
  have hcl_len : c.args.length = args.length := Equiv.Whole.RelF1.argsRel_len hAR
  have hca_len : (Equiv.Sim.Call.callArgs args dvs).length = args.length := by
    simp [Equiv.Sim.Call.callArgs, hdl]
  obtain ⟨hFV0, hgst, hgs0⟩ := hFV
  obtain ⟨-, -, -, -, -, hWg⟩ := Equiv.Whole.Scope.of_corrWith hC hg
  obtain ⟨bg, hbg⟩ := Equiv.Whole.RelInit.entry_exists hWg
  obtain ⟨b0, hb0'⟩ := hb0 bg hbg
  -- (tail-hide): a `tail` call is only in a function without `alloca` (`callOkD4`'s `ANN_tail`)
  have htfe : c.tail = .tail → LLVM2Lean.IR.TopFrameEmpty s.mem := by
    intro ht
    have hha : Equiv.Corr.hasAllocaD d = false := htha ht
    have hhl : Equiv.Corr.hasAllocaL cl.fn = false := by
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hblk⟩ := hR
      cases h : Equiv.Corr.hasAllocaL cl.fn
      · rfl
      · rw [Equiv.Corr.hasAllocaL_le hblk h] at hha; cases hha
    exact hFL.2.2.2.2.2.2 cl.fn hfn hhl
  -- LLVM2Lean: the call step, `tail` or not, under the oracle `declFix m X`
  have hLc : ∀ X : CallTarget → M LLVM2Lean.IR.Ret, ∃ kL : LLVM2Lean.IR.Ret → St →
      FVM.T Event (Except Outcome ((Label × Env) ⊕ LLVM2Lean.IR.Ret) × St),
      (blockStep (stepI {} m X cl.f cl.fn lb ρ
        (fun v => instsB {} m X cl.f cl.fn lb b.term (ρ.push v) isr2) (.call c))).run o s =
        Equiv.Sim.Call.thenK ((X ⟨.fn g, vsL, c.args.map (·.ty), {}⟩).run o s) kL ∧
      ∀ (w : Val) (s₂ : St), Equiv.Sim.CallF3.PlainVS (o := o) s₂ w → FrameBack s s₂ →
        kL (.ret w) s₂ = (blockStep (instsB {} m X cl.f cl.fn lb b.term (ρ.push w) isr2)).run o s₂ := by
    intro X
    by_cases ht : c.tail = .tail
    · obtain ⟨kL, h1, h2⟩ := hLt ht {} X cl.f cl.fn lb
        (fun v => instsB {} m X cl.f cl.fn lb b.term (ρ.push v) isr2) (Equiv.Whole.InF5Facts.hcb_of_InF5L hL hfn)
      have hte := htfe ht
      rw [Equiv.Whole.CallGlue.hide_of_topFrameEmpty hte] at h1
      refine ⟨kL, h1, fun w s₂ hw hfb => ?_⟩
      obtain ⟨tf, tfs, htf, hte'⟩ := hte
      have ht2 : LLVM2Lean.IR.TopFrameEmpty s₂.mem := ⟨tf, tfs, hfb.2.2.2.trans htf, hte'⟩
      have h3 := h2 w s₂
      rw [Equiv.Whole.CallGlue.hide_of_topFrameEmpty ht2] at h3
      exact h3 hw
    · obtain ⟨kL, h1, h2⟩ := hLnt ht {} X cl.f cl.fn lb
        (fun v => instsB {} m X cl.f cl.fn lb b.term (ρ.push v) isr2)
      exact ⟨kL, h1, fun w s₂ hw _ => h2 w s₂ hw⟩
  have hfv' : Maps.lookup (Name sN) (globals st) = some fv := by
    show RM.find _ (globals st) = _
    rw [hgst, ← hnm]; exact hfv
  -- the run machine's call step
  have hstep : Equiv.Whole.RunHypF3.VStep q F x
      ⟨Equiv.Whole.RunHypF3.entryFrm dfg b0 (some (callVa st)),
        ⟨{ x.top with code := rest' }, post, st⟩ :: x.callers,
        callSt st dfg (Equiv.Sim.Call.callArgs args dvs), x.log⟩ := by
    refine Equiv.Whole.RunHypF3.VStep.call x.top _ rest' x.callers x.st st x.log dt (anns_cconv anns) fv
      (Equiv.Sim.Call.callArgs args dvs) post dfg b0 hcode rfl ?_ hlk hdgm ?_ hb0'
    · intro T O r hr k
      rw [hpst]
      exact hVev r x.top.va k st fv rfl hgst hfv'
    · rw [hpst, hnmg]
      show RM.find _ (globals st) = _
      rw [hgst]; exact hfv
  -- the call pin: `call_sim5`'s `hdvs`, `hnm`/`hnmg`, `hpst` and `hpost`
  have hpin : Equiv.Whole.RunHypF3.CallPin q F x
      ⟨Equiv.Whole.RunHypF3.entryFrm dfg b0 (some (callVa st)),
        ⟨{ x.top with code := rest' }, post, st⟩ :: x.callers,
        callSt st dfg (Equiv.Sim.Call.callArgs args dvs), x.log⟩ := by
    intro i' c' hc' _
    rw [hcode] at hc'; cases hc'
    refine ⟨id, dt, args, anns, [], md, dvs, dfg, b0, ?_, hdgm, hb0', ?_, ?_⟩
    · rw [hnmg, hnm]
    · rw [hpst]; exact forall2_evalTo_args5 (by rw [hgst]; exact hdvs)
    · rw [hpst, hpost]
  have hS5 : S5 q F x
      ⟨Equiv.Whole.RunHypF3.entryFrm dfg b0 (some (callVa st)),
        ⟨{ x.top with code := rest' }, post, st⟩ :: x.callers,
        callSt st dfg (Equiv.Sim.Call.callArgs args dvs), x.log⟩ :=
    Equiv.Whole.RelF5.S5.of_call hstep (noLibHead_call_def5 hD hcode hni hf) hpin (by rw [hpst]; rfl)
  refine (.inr (.inr (.inr (.inl ⟨dt, anns_cconv anns, fv, Equiv.Sim.Call.callArgs args dvs,
    fun y => ITree.bind (post y) (fun _ => ITree.bind (denote_code rest' cv.va)
      (fun _ => denote_terminator vb.blk_term)),
    st, dfg, b0, g, fng, vsL, c.args.map (·.ty), s, μ,
    fun X => Classical.choose (hLc (GlueF4.declFix m X)), ?_, hlk, hchk, ?_, hpa1, hpa2, hfa, ?_, hb0', hg,
    ?_, ?_, ?_, ?_, ?_, Equiv.Bridge.MemMap.Le.refl μ, _, Equiv.Whole.GlueF5Step.S5s.single hS5, by simp,
    Equiv.Whole.RunHypF3.LogExt.refl _, ?_, ?_⟩))))
  · -- Vellvm up to the call event
    intro T O r hr k
    refine (hV r hr k).trans ?_
    rw [bind_bind, denote_code_cons, bind_bind]
    refine (hVev r cv.va _ st fv rfl hgst hfv').trans ?_
    simp only [bind_bind]
    exact TauTo.refl _
  · rw [hccs]; exact hccv
  · rw [hargl, hfty, hpar, List.length_map, hcl_len, hca_len]
  · -- `entryOKr`: inert attributes, the arity, no varargs
    have hsp := Equiv.Corr.inertAttrsL.meet_speculatable (Equiv.Whole.InF5Facts.inF5L_attrs hL hg)
    have hlen : vsL.length = fng.ty.params.length := by rw [hwl, hfty, hpar, List.length_map]
    simp [entryOKr, FnAttrs.unchecked, hsp, hlen, hfty ▸ hva]
  · exact Equiv.Whole.RelF3.rootsNeeded_F3 fng vsL (Equiv.Whole.InF5Facts.inF5L_attrs hL hg) (Equiv.Whole.InF5Facts.hM_of_InF5L hL g fng hg).1
  · -- `argsOKr`: every argument passes its (attribute-free) entry check in `s.mem`
    refine Equiv.Whole.RelF3.argsOKrP_plainP (Equiv.Whole.InF5Facts.hM_of_InF5L hL g fng hg).1 (fun v hv => ?_)
    obtain ⟨j, hj, hjv⟩ := List.getElem_of_mem hv
    have hjc : j < c.args.length := hwl ▸ hj
    have hja : j < args.length := hcl_len ▸ hjc
    have hjd : j < dvs.length := hdl ▸ hja
    obtain ⟨hT, hV, -, -, -, hP, -⟩ := hpw j args[j] c.args[j] dvs[j] v (List.getElem?_eq_getElem hja)
      (List.getElem?_eq_getElem hjc) (List.getElem?_eq_getElem hjd) (hjv ▸ List.getElem?_eq_getElem hj)
    have hsc : Equiv.Corr.scalarTyL5 c.args[j].ty = true := by
      have h := Equiv.Whole.InF5Facts.inF5L_params hL hg
      rw [hfty, hpar] at h
      exact List.all_eq_true.1 h _ (List.mem_map.2 ⟨_, List.getElem_mem hjc, rfl⟩)
    exact scalar_shape5 hsc hT hV hP
  · exact NorecOK.of_module (Equiv.Whole.InF5Facts.inF5L_norec hL) hFL.2.2.2.2.1
  · intro X
    rw [hrun]
    exact (Classical.choose_spec (hLc (GlueF4.declFix m X))).1
  · -- the callee's entry: `R_F4_callee_entry` at `μ`; each argument's liveness from its source
    -- (`ArgSrc4`: a caller's local, an address, or an F2 constant) and the caller's `LiveF4`
    have hsrc := Equiv.Whole.RelF3.callArgs_index (cas := c.args) (ws := vsL)
      (fun p dv w =>
        ((∀ p ∈ RelF3.dvPtrs dv, (∃ aid, p.2 = some [aid]) ∨ p.2 = some []) ∧ RelF3.valNoprov w = false ∧
        ∀ aid ∈ RelF3.dvAids dv,
          (GlobalConstAid μ s.mem aid → ∃ b r k, μ.ι.blockOf aid = some (b, r) ∧ s.mem.meta? b = some k ∧
            k.live = .alive ∧ k.hidden = false ∧ ∀ o, μ.pad b o = false) ∧
          (GlobalConstAid μ s.mem aid ∨ HeapAid μ x s.mem aid ∨
          ∃ le b k, x.log aid = some le ∧ μ.ι.blockOf aid = some (b, le.base) ∧ s.mem.meta? b = some k ∧
            k.live = .alive ∧ k.hidden = false ∧ k.readOnly = false ∧ k.kind = .stack ∧
            (∃ fr ∈ s.mem.frames, b ∈ fr.blks) ∧ ∀ o, μ.pad b o = false)))
      hdl (by rw [hwl]) hcl_len (fun j p a dv w h1 h2 h3 h4 => by
        obtain ⟨-, hV', -, -, -, -, hS'⟩ := hpw j p a dv w h1 h2 h3 h4
        exact argLive5_of_src hInv.1 (by rw [hpst]) hS' hV' (hxa p (List.mem_of_getElem? h1)))
    refine R_F5_callee_entry5 q ws m F genv o Rq μ hC hT hg hdg hb0' dt (hfty ▸ htyr) _ vsL ?_ st hgst s
      hFL.2.2.2.2.1 hMF (Equiv.Whole.InF5Facts.inF5L_attrs hL hg) hFL.2.2.2.2.2.1 (globalsInv_of_globalsLive4 hC hGL) ?_ hLib
      ⟨Equiv.Whole.RunHypF3.entryFrm dfg b0 (some (callVa st)),
        ⟨{ x.top with code := rest' }, post, st⟩ :: x.callers,
        callSt st dfg (Equiv.Sim.Call.callArgs args dvs), x.log⟩
      rfl rfl hInv.1.1.2.2.2 ?_ hInv.1.2.1 hInv.1.2.2.1 ?_ hInv.1.2.2.2.2.1 hInv.1.2.2.2.2.2 hGL hPd ?_ ?_ hCG ?_ ?_ hInv.2.2.2.2.2 ?_ hos
    · refine ⟨by rw [hca_len, hwl, hcl_len], by rw [hwl, hfty, hpar, List.length_map], ?_⟩
      intro j a t v ha ht hv
      simp only [Equiv.Sim.Call.callArgs] at ha
      obtain ⟨ha1, ha2⟩ := List.getElem?_zip_eq_some.1 ha
      rw [List.getElem?_map] at ha1
      obtain ⟨p, hp, hpe⟩ := Option.map_eq_some_iff.1 ha1
      rw [hfty, hpar, List.getElem?_map] at ht
      obtain ⟨a', ha', hae⟩ := Option.map_eq_some_iff.1 ht
      have := (hpw j p a' a.2 v hp ha' ha2 hv); replace this := And.intro this.1 this.2.1
      rw [← hpe, ← hae]; exact this
    · -- `GlobalsLogInv` at the call's memory: the blocks' size and alignment are fixed (`FixedKept`)
      exact globalsLogInv_of_fixedKept hInv.2.2.1 hGLog
    · refine ⟨fun a ha => ?_, fun w hw => ?_, fun a ha => ?_⟩
      · obtain ⟨p, -, w, h, -⟩ := hsrc.1 a ha; exact h
      · obtain ⟨p, dv, -, h, -⟩ := hsrc.2 w hw; exact h
      · obtain ⟨p, -, w, -, -, h⟩ := hsrc.1 a ha; exact h
    · -- `ArgvOnly4` at the callee's entry: its locals are the arguments
      intro i v hv _ aid hai hgc
      obtain ⟨a, ha, rfl⟩ := Equiv.Whole.RelF3.lookup_argFrame dfg _ i v hv
      obtain ⟨p, -, w, -, -, h⟩ := hsrc.1 a ha
      exact (h aid hai).1 hgc
    · -- `LocalsInLogG` at the callee's entry: its locals are the arguments, each of whose aids is
      -- in `logG` (`argLogG_of_src`: a caller's local by the caller's `LocalsInLogG`, `@g` by
      -- `logG`'s globals overlay); `logG` is the caller's (`callSt` keeps globals and the log)
      obtain ⟨hLG0, -⟩ := hLGx x rfl
      have hL : GlueF4.logG q ⟨Equiv.Whole.RunHypF3.entryFrm dfg b0 (some (callVa st)),
          ⟨{ x.top with code := rest' }, post, st⟩ :: x.callers,
          callSt st dfg (Equiv.Sim.Call.callArgs args dvs), x.log⟩ = GlueF4.logG q x := by
        funext aid; simp only [GlueF4.logG, GlueF4.globalLogE, hpst]; rfl
      have hlg := Equiv.Whole.RelF3.callArgs_index (cas := c.args) (ws := vsL)
        (fun _ dv _ => ∀ aid ∈ RelF3.dvAids dv, (GlueF4.logG q x aid).isSome = true)
        hdl (by rw [hwl]) hcl_len (fun j p a dv w h1 h2 h3 h4 => by
          obtain ⟨-, hV', -, hv', -, -, hS'⟩ := hpw j p a dv w h1 h2 h3 h4
          have hpm := List.mem_of_getElem? h1
          refine argLogG5_of_src (ex := Equiv.Corr.argvOf d) (genv := genv) (mem := s.mem) (ρ := ρ) hLG0
            (by rw [hpst]; exact hgst) (fun g hg => ?_) (fun y hy => ?_)
            (by rw [hpst]; exact hv') (by rw [hpst]; exact hS') hV'
          · have h := hcall
            have h := List.all_eq_true.1 (Equiv.Whole.InF5Facts.callOkD5_parts h).argsOk
            have ht := (Bool.and_eq_true _ _ ▸ h p hpm).1
            obtain ⟨⟨t0, e0⟩, at0⟩ := p
            simp only at hg; subst hg
            simp only [Equiv.Corr.tatomD5, Bool.and_eq_true] at ht
            have hgm : g ∈ Equiv.Corr.globNamesD q := by simpa [Equiv.Corr.atomD5] using ht.2
            obtain ⟨pv, hlk, -⟩ := Equiv.Sim.TermF4Edge.genv_global hC hGL hgm
            exact ⟨hgm, pv, hlk⟩
          · have h0 := Equiv.Corr.instr_not_mentions_argv (Equiv.Whole.InF5Facts.argvUnusedD_of_f5frD hD hdm) hy
              hmem hci
            simp only [Equiv.Corr.instrMentionsD, Bool.or_eq_false_iff, List.any_eq_false] at h0
            simpa using h0.2 p hpm)
      intro i v hv _ aid hai
      rw [hL]
      obtain ⟨a, ha, rfl⟩ := Equiv.Whole.RelF3.lookup_argFrame dfg _ i v hv
      obtain ⟨p, -, w, h⟩ := hlg.1 a ha
      exact h aid hai
    · -- `MemInLogG` at the callee's entry: `callSt` keeps Vellvm's byte map (`pushMS`, `allocaSt`)
      -- and the global environment, and the log is the caller's, so `logG` is the caller's
      obtain ⟨-, hMLG0⟩ := hLGx x rfl
      have hL : GlueF4.logG q ⟨Equiv.Whole.RunHypF3.entryFrm dfg b0 (some (callVa st)),
          ⟨{ x.top with code := rest' }, post, st⟩ :: x.callers,
          callSt st dfg (Equiv.Sim.Call.callArgs args dvs), x.log⟩ = GlueF4.logG q x := by
        funext aid; simp only [GlueF4.logG, GlueF4.globalLogE, hpst]; rfl
      intro a mb aid0 hr h0 aid ha
      rw [hL] at h0 ⊢
      exact hMLG0 a mb aid0 (by rw [hpst]; exact hr) h0 aid ha
    · -- `NoFrag4` at the callee's entry: the caller's (`InvF4`, read at `s` via `hAd`) and each
      -- argument's block (`NoFrag4Boundary.noFrag4_callEntry4`, from `args_sim4`'s premises)
      have hFa := (Equiv.Whole.InF5Facts.callOkD5_parts hcall).argsOk
      have hFt : args.all (fun p => Equiv.Corr.tatomD5 (Equiv.Corr.globNamesD q) p.1 &&
          Equiv.Corr.opdPtrOkD p.1) = true := by
        rw [List.all_eq_true] at hFa ⊢
        intro p hp'
        have := hFa p hp'
        simp only [Bool.and_eq_true] at this ⊢
        exact ⟨this.1, hpo p hp'⟩
      obtain ⟨hops, -⟩ := Equiv.Sim.Instr.Inst.wf_ok hwc
      have hc : ∀ a ∈ c.args, Opd.check m _ a.val a.ty = .ok () := fun a ha =>
        hops (a.val, a.ty) (by simp [LLVM2Lean.IR.Inst.opdTys, LLVM2Lean.IR.Call.opdTys]; exact .inr ⟨a, ha, rfl, rfl⟩)
      have hN1 := hInv.2.2.2.1
      rw [hpst] at hN1
      have hN0 : Equiv.Sim.InstrF4Mem.NoFrag4 μ s (Equiv.Corr.argvOf d) (locals st) := by
        intro b' o' q' j' as' h'
        obtain ⟨h1, h2⟩ := hN1 b' o' q' j' as' h'
        exact ⟨by rw [hAd]; exact h1, h2⟩
      exact noFrag4_callEntry5 hE hLL hGL hN0 (argsRel_mask hnmD hAR) hFt
        hgo hxa hc hdvs st dfg
    · -- `ActsF4` at the call's state: the caller's (`hRoots.2.1`)
      exact hRoots.2.1
    · -- the oracle at the callee's entry: the call step reads nothing (`hRq`)
      have h := Equiv.Whole.RelF5.oracleFrom_step hTr hS5
      rwa [hRq, List.length_nil, Nat.add_zero] at h
  · -- the resume after the callee's `ret`
    intro μ' v wr st2 fm s2 y hle hv hSy hcy hcy0 hterm hfs hls hgl hfb hAF2 hMF2 hSK hFK hKp hlx hLM2 hSL2 hAI2 hKV2
    obtain ⟨ytop, ycs, yst, ylog⟩ := y
    simp only at hcy hcy0 hterm hlx hLM2 hSL2 hAI2
    subst hcy
    have hret : Equiv.Whole.RunHypF3.VStep q F ⟨ytop, ⟨{ x.top with code := rest' }, post, st⟩ :: x.callers, yst, ylog⟩
        ⟨{ x.top with code := rest' }, x.callers,
          Equiv.Sim.Call.callWrite id v (retSt st st2 fm), ylog⟩ := by
      refine Equiv.Whole.RunHypF3.VStep.ret ytop ⟨{ x.top with code := rest' }, post, st⟩ x.callers yst st2
        _ ylog v fm hcy0 hterm hfs ?_
      intro T O r hr k
      exact hVpost r k _ v
    have hfuel' : Equiv.Whole.RelF1.nCalls rest' < cl.fuel := by
      have hfn := Equiv.Whole.RelF1.nCalls_call [] rest' id dt (EXP_Ident (ID_Global (Name sN))) args anns [] md
      simp only [List.nil_append] at hfn
      omega
    -- the callee keeps every global/const block alive and visible, and the address table
    -- (`GlueF4.CalleeKeep4`, the resume's `keepG`)
    have hGK : Equiv.Whole.GlueF4.GlobsKept s.mem s2.mem ∧ s2.addrs.globals = s.addrs.globals :=
      ⟨hKp.1.2.2, hKp.1.2.1⟩
    have hgy : yst.2.2 = st.2.2 := GlueF4.VSteps4.genv_eq hSy.vsteps4
    have hR5 : S5 q F ⟨ytop, ⟨{ x.top with code := rest' }, post, st⟩ :: x.callers, yst, ylog⟩
        ⟨{ x.top with code := rest' }, x.callers,
          Equiv.Sim.Call.callWrite id v (retSt st st2 fm), ylog⟩ :=
      Equiv.Whole.RelF5.S5.of_nil hcy0 ⟨.inl ⟨hret, fun i c hc => by simp only at hc; rw [hcy0] at hc; cases hc⟩,
        by cases id <;> exact hgl.trans hgy.symm⟩
    refine ⟨_, hR5, rfl,
      Equiv.Whole.RunHypF3.LogExt.refl _, Equiv.Whole.RelF1.nCalls rest', hfuel', ?_,
      d, w, hH, globalsInv_mono hle hG, GlueF4.globalsLogInv_mono hle hGLog, hLib, Or.inr ?_⟩
    · -- `SegAt` after the resume
      refine ⟨hS.1, hS.2.1, fun r hr k => ?_⟩
      simp only [bind_bind]
      rw [hpt, ← hS.2.1]
      exact hVpost r _ _ v
    have hx : ∀ x', id = .IId x' → x' ∉ (sc0 ++ Equiv.Corr.codeSlots pre).filterMap _root_.id := by
      intro x' hid
      subst hid
      have hNall := Equiv.Whole.Scope.scope_nodup hR hW hsc
      rw [hcode0] at hNall
      have h := hNall
      simp only [Equiv.Corr.codeSlots, List.map_append, List.map_cons, List.filterMap_append] at h ⊢
      exact Equiv.Whole.RelF1.nodup_mid_notMem (by simpa [Equiv.Corr.slotOf, List.append_assoc] using h)
    refine ⟨lb, b, isp ++ [.call c], isr2, ρ.push wr, s2, ⟨vb, sc0,
      pre ++ [((id, INSTR_Call (dt, EXP_Ident (ID_Global (Name sN))) args anns []), md)], rest',
      Equiv.Sim.Call.callWrite id v (retSt st st2 fm),
      hb, hvb, hcur, hsc, by rw [hcode0]; simp, by rw [hins]; simp, ?_, ?_, ?_, ?_,
      Equiv.Whole.RelF3.framesF3_resume hFL hfb hAF2, ?_,
      globalsLive4_resume hGL hle hFK hGK.1 hGK.2, ?_, hle.pad.trans hPd, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩,
      fun X => ?_, Nat.le_refl _, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?hos2⟩
    case hos2 =>
      -- the callee keeps the OS state unstarted (`CalleeKeep4Os`'s second part, `hKp`)
      exact hKp.2 hos
    · simpa [Equiv.Corr.codeSlots, List.append_assoc] using hCR2
    · have hE' := Equiv.Whole.RelF3.envRel_mono hle.ι hE
      rw [Equiv.Whole.RelF1.locals_callWrite, locals_retSt]
      cases id with
      | IId x' =>
        have := EnvRel.mask (Equiv.Corr.deadF4 q d)
          (EnvRel.push hE' (not_mem_maskSc (hx x' rfl)) htyr hv)
        simpa [Equiv.Corr.codeSlots, List.append_assoc, Array.append_assoc, Equiv.Corr.slotOf,
          Inst.resultTy] using this
      | IVoid n =>
        have := EnvRel.push_none (ι := μ'.ι) (t := c.fty.ret) (w := wr) hE'
        simpa [Equiv.Corr.codeSlots, List.append_assoc, Array.append_assoc, Equiv.Corr.slotOf,
          Inst.resultTy, maskSc] using this
    · intro T O r hr k
      simp only [bind_bind]
      exact hVpost r _ _ v
    · exact (Equiv.Whole.RelF1.framesV_resume (s0 := cv.s0) (st1 := st) ⟨hFV0, hgst, hgs0⟩ hgl id v).1
    · cases id <;> exact hMF2
    · -- the address table: the callee keeps it (`CalleeKeep4Os`'s `keepG`, `hKp.1.2.1`), and the caller's
      -- `s` has the segment entry's address table
      exact hKp.1.2.1.trans hAd
    · -- `LiveF4` after the resume (the caller's locals and the result, at `μ'`)
      obtain ⟨hvp, hva', hwn⟩ := plain_of_ret5 htyr hv (hfty ▸ Equiv.Whole.InF5Facts.inF5L_ret hL hg)
      refine liveF4_resume hInv.1 hle ?_ hvp hva' hwn hlx hSK hFK hGK.1 hfb.2.2.2
        (fun aid le h => hLM2 aid le h) (fun aid b base k h1 h2 h3 => hSL2 aid b base k h1 h2 h3) hAI2
        hMF2.padG
        -- `HeapLogged` at the resume: `StepF3G`'s `logK` resume premise at F4 (`HeapRetLog4`'s
        -- first half)
        (fun aid b base k fam h1 h2 h3 => hKV2.1.1 aid b base k fam h1 h2 h3)
      intro i u hu
      simp only [Equiv.Whole.RelF1.locals_callWrite, locals_retSt] at hu
      rw [hpst]
      cases id with
      | IId x' =>
        simp only [Equiv.Sim.RMLaw.lookup_add] at hu
        split at hu
        · exact .inr (Option.some.inj hu).symm
        · exact .inl hu
      | IVoid _ => exact .inl hu
    · obtain ⟨⟨fr0, hfr0⟩, -⟩ := hFL
      refine Equiv.Whole.GlueF3.StackKept.trans hInv.2.1 hSK fun fr hfr bb hbb => ⟨fr, ?_, hbb⟩
      rw [hfr0]; exact List.mem_cons_of_mem _ hfr
    · exact Equiv.Whole.GlueF3.FixedKept.trans hInv.2.2.1 hFK
    · -- `NoFrag4` after the resume: `noFrag4_resume4_of`,
      -- from the caller's `NoFrag4` (`InvF4`), `LocalsLive4` at the call and `keepG` (`hKp`)
      have hN0 := hInv.2.2.2.1
      rw [hpst] at hN0
      have hK' : GlueF4.CalleeKeep4 (cl.s0.setMem s.mem) (cl.s0.setMem s2.mem) :=
        ⟨hKp.1.1, rfl, hKp.1.2.2⟩
      obtain ⟨hvp, -, -⟩ := plain_of_ret5 htyr hv (hfty ▸ Equiv.Whole.InF5Facts.inF5L_ret hL hg)
      refine noFrag4_resume4_of hN0 hLL hle hK' hvp ?_
      intro i u hu
      simp only [Equiv.Whole.RelF1.locals_callWrite, locals_retSt] at hu
      cases id with
      | IId x' =>
        simp only [Equiv.Sim.RMLaw.lookup_add] at hu
        split at hu
        · exact .inr (Option.some.inj hu).symm
        · exact .inl hu
      | IVoid _ => exact .inl hu
    · -- `CalleeKeep4` from the segment's start: the caller's part, then the callee's (`keepG`)
      obtain ⟨hf1, -, hg1⟩ := hInv.2.2.2.2.1
      exact ⟨fun bk o' q' j as h => hf1 bk o' q' j as (hKp.1.1 bk o' q' j as h), rfl,
        Equiv.Whole.GlueF4.GlobsKept.trans hg1 hKp.1.2.2⟩
    · -- `BlockSane4` after the callee's run: `logK`'s fourth part (`HeapRetLog4`),
      -- at `μ'` on the callee's memory after its pop
      exact hKV2.1.2.2.2
    · have hpl : Equiv.Sim.CallF3.PlainVS (o := o) s2 wr :=
        Equiv.Sim.CallF3.plainVS_of_plainV
          (plainV_of_ret5 htyr hv (hfty ▸ Equiv.Whole.InF5Facts.inF5L_ret hL hg))
      exact (Classical.choose_spec (hLc (GlueF4.declFix m X))).2 wr s2 hpl hfb
    · intro x2 hx2
      cases hx2
      exact ⟨hpc, rfl, hpt, rfl⟩
    · -- `RootsF4` after the resume: the caller's roots across the callee's run (`FixedKept` keeps
      -- each root block's kind, `FrameBack` the activations), the result slot a non-pointer
      -- (`plain_of_ret3`) or past every old slot; `ActsF4` likewise (`actsF4_resume`)
      obtain ⟨hvp, -, -⟩ := plain_of_ret5 htyr hv (hfty ▸ Equiv.Whole.InF5Facts.inF5L_ret hL hg)
      have e : sc0 ++ Equiv.Corr.codeSlots (pre ++ [((id, INSTR_Call (dt, EXP_Ident (ID_Global (Name sN))) args anns []), md)]) =
          (sc0 ++ Equiv.Corr.codeSlots pre) ++ [Equiv.Corr.slotOf id] := by
        simp [Equiv.Corr.codeSlots]
      rw [e]
      exact rootsF4_resume hRoots.1 (fun a ha => by rw [ha] at hvp; simp [RelF3.dvPtrs] at hvp)
        (.inr (by have := hE.1; simpa using this)) hle hFK hfb.2.1
    · exact actsF4_resume hRoots.2.1 hfb.2.1 hFK
    · -- `LocalsInLogG` after the resume: the caller's locals plus a pointer-free result, read over
      -- the callee's grown log (`hlx`) with the caller's globals (`hgl`), so `logG` only grows
      intro x2 hx2; cases hx2
      obtain ⟨hLG0, -⟩ := hLGx x rfl
      obtain ⟨-, hva', -⟩ := plain_of_ret5 htyr hv (hfty ▸ Equiv.Whole.InF5Facts.inF5L_ret hL hg)
      have hgl' : globals (Equiv.Sim.Call.callWrite id v (retSt st st2 fm)) = globals x.st := by
        rw [hpst]; cases id <;> exact hgl
      have hLx : ∀ aid, (GlueF4.logG q x aid).isSome = true →
          (GlueF4.logG q ⟨{ x.top with code := rest' }, x.callers,
            Equiv.Sim.Call.callWrite id v (retSt st st2 fm), ylog⟩ aid).isSome = true := by
        intro aid h
        simp only [GlueF4.logG, GlueF4.globalLogE] at h ⊢
        rw [hgl']
        cases hxl : x.log aid with
        | some le => rw [hlx aid le hxl]; rfl
        | none =>
          rw [hxl] at h
          cases hyl : ylog aid <;> simp_all
      refine ⟨fun i u hu hi aid ha => hLx aid ?_, ?_⟩
      · rw [Equiv.Whole.RelF1.locals_callWrite, locals_retSt] at hu
        cases id with
        | IId y =>
          simp only [Equiv.Sim.RMLaw.lookup_add] at hu
          split at hu
          · cases hu; rw [hva'] at ha; cases ha
          · exact hLG0 i u (by rw [hpst]; exact hu) hi aid ha
        | IVoid _ => exact hLG0 i u (by rw [hpst]; exact hu) hi aid ha
      · -- `MemInLogG` after the resume: Vellvm's memory is the callee's
        -- after its `ret` (`st2`, where `logK`'s `RetMemInLogG` half gives `MemInLogG`) with the frame
        -- freed (`read_free_frame_memory`: a read is `none` or `st2`'s); the log is `y`'s and the
        -- globals are `st2`'s (`globals_retSt`, `callWrite` writes a local)
        have hKV := hKV2.1.2.1 v st2 hterm
        have hgl2 : globals (Equiv.Sim.Call.callWrite id v (retSt st st2 fm)) = globals st2 := by
          cases id <;> rfl
        intro a mb aid0 hr h0 aid ha
        have hr' : read_byte_raw_mem st2.1.state_memory_stack.Memory_stack_memory a =
            some (mb, some aid0) := by
          have hm2 : (Equiv.Sim.Call.callWrite id v (retSt st st2 fm)).1 = (retSt st st2 fm).1 := by
            cases id <;> rfl
          rw [hm2] at hr
          simp only [retSt] at hr
          rw [Equiv.Bridge.read_free_frame_memory] at hr
          split at hr
          · cases hr
          · exact hr
        simp only [GlueF4.logG, GlueF4.globalLogE, hgl2] at h0 ⊢
        exact hKV a mb aid0 hr' h0 aid ha
    · -- `ConstGlobals` after the resume: the callee's `ret` gives it
      -- at `μ'` on `s2.mem` in the globals of the state `st2` its run ends in (`logK`'s
      -- `RetConstGlobals` third part), and those are the caller's (`hgl`, `hgst`)
      have hCG2 := hKV2.1.2.2.1 v st2 hterm
      have hg2 : globals st2 = genv := by
        have e : globals st2 = globals st := hgl
        rw [e, hgst]
      rw [hg2] at hCG2
      exact hCG2
    · -- the oracle after the resume: the callee's return position `y` reads nothing (`hRqT`)
      have h := Equiv.Whole.RelF5.oracleFrom_step hKV2.2 hR5
      rwa [hRqT ⟨ytop, ⟨{ x.top with code := rest' }, post, st⟩ :: x.callers, yst, ylog⟩ hcy0,
        List.length_nil, Nat.add_zero] at h

/-- **The F5 setting makes no system call** (`RelF4.noOsCalls_of_setting` at F5's fragment, condition
C2): a module related to an F5 program (`CorrWith`, `f5frD?`) with F5's bodies (`bodyL5?`) has
`Module.noOsCalls` (llvm2lean `IR/Syntax/Builtin.lean:625-631`). Its declarations are the four pinned
built-ins (`declsBuiltin_of_corr5`), none a POSIX entry (`Libc.Fn.callsOs`, :595-597); `callL5` admits
only `memcpy`/`memmove`/`memset` among the intrinsics (none is `syscall`, `Intrinsic.callsOs`,
:609-611); `termL5` admits no `invoke`. So every call keeps the OS state (`Module.call_keepsOs`,
`IR/Spec/KeepsOs.lean:113`). -/
theorem noOsCalls_of_setting5 {ws : List FnWit} {q : mcfg dtyp} {m : Module} {fr : Bool}
    (hC : CorrWith ws q m) (hD : Equiv.Corr.f5frD? fr q = true) (hL : Equiv.Corr.bodyL5? fr m = true) :
    m.noOsCalls = true := by
  have hds : q.m_declarations.all Equiv.Corr.declOkD = true := by
    simp only [Equiv.Corr.f5frD?, Bool.and_eq_true] at hD; exact hD.1.1.1.1.2
  have hB := Equiv.Corr.declsBuiltin_of_corr5 ⟨ws, hC⟩ hds
  unfold Module.noOsCalls
  rw [Bool.and_eq_true]
  constructor
  · rw [Array.all_eq_true_iff_forall_mem]
    intro dc hdc
    obtain ⟨d, hd⟩ := Array.getElem?_of_mem hdc
    obtain ⟨f, hb, hf⟩ := hB d dc hd
    rw [hb]; rcases hf with rfl | rfl | rfl | rfl <;> rfl
  · simp only [Equiv.Corr.bodyL5?, Bool.and_eq_true] at hL
    rw [Array.all_eq_true_iff_forall_mem]
    intro fn hfn
    have h1 := Array.all_eq_true_iff_forall_mem.mp hL.2 fn hfn
    rw [Array.all_eq_true_iff_forall_mem]
    intro b hb
    obtain ⟨l, hl⟩ := Array.getElem?_of_mem hb
    simp only [Equiv.Corr.funcL5, Bool.and_eq_true, List.all_eq_true] at h1
    have h2 := h1.1.2 (b, l) (by
      rw [List.mem_iff_getElem?]; refine ⟨l, ?_⟩
      simp [List.getElem?_zipIdx, Array.getElem?_toList, hl])
    simp only [Equiv.Corr.blockL5, Bool.and_eq_true, List.all_eq_true] at h2
    rw [Bool.and_eq_true]
    refine ⟨?_, ?_⟩
    · rw [List.all_eq_true]
      intro i hi
      have h3 := h2.1.2 i hi
      cases i with
      | call c =>
        simp only [Equiv.Corr.instL5, Equiv.Corr.callL5, Bool.and_eq_true] at h3
        have h4 := h3.1.1.1.1.1
        simp only [Call.callsOs]
        split
        · next i hc =>
          rw [hc] at h4
          cases i <;> simp_all [Intrinsic.callsOs]
        · rfl
      | _ => rfl
    · have h5 := h2.2
      split <;> simp_all [Equiv.Corr.termL5]

section OsStep
open Equiv.Whole.OsKeep4
variable [Who]

/-- **One code step keeps the OS state unstarted** (`OsKeep4.os_of_codeRun` for a step of the
instruction `iL` of the block, at a callee `call` that keeps the OS state): instantiate the step's run
equation at the terminator `unreachable` and `rest = []`, whose right side returns at `s'`; the left
side keeps `StG.os` (`FixB.instsB`, the module has no system call, `Module.noOsCalls_mem`). The F5
walk lemmas (`WalkOkF5.walk_ok5`, `WalkLibOkF5.walk_lib_ok5`) take their post-step pin from it. -/
theorem os_of_stepRun {cfg : SemCfg} {m : Module} (hm : m.noOsCalls = true) {f : FnId} {fn : Func}
    (hfn : m.funcs[f]? = some fn) {lb : Label} {b : Block} (hb : fn.blocks[lb]? = some b)
    {iL : Inst} (hmem : iL ∈ b.insts) (call : CallTarget → M Ret)
    (hcall : ∀ ct, Fixes StG.os (call ct)) {o : Orc} {ρ ρ' : Env} {s s' : St}
    (hrun : (blockStep (instsB cfg m call f fn lb .unreachable ρ ([iL] ++ []))).run o s =
      (blockStep (instsB cfg m call f fn lb .unreachable ρ' [])).run o s')
    (hos : s.os.started = false) : s'.os.started = false := by
  obtain ⟨l, r, hr⟩ : ∃ l r, (blockStep (instsB cfg m call f fn lb .unreachable ρ' [])).run o s' =
      .ret l (r, s') := ⟨_, _, rfl⟩
  rw [hr] at hrun
  have hx := keepsOs_blockStep (FixB.instsB cfg m call hcall f fn lb .unreachable
    (fun _ _ _ h => by cases h) ([iL] ++ []) ρ
    (fun c hc => Module.noOsCalls_mem hm hfn hb (by simp at hc; rw [hc]; exact hmem)))
  rw [hx.run hrun]; exact hos

end OsStep

section PutcharTick
open Equiv.Whole.LibIOPlainF4 Equiv.Whole.LibIOF4.L
local instance : Who := Who.main

/-- `LibIOPlainF4.putchar_env_full` with the counter: `putchar`'s environment step draws no
internal answer. -/
theorem putchar_env_tick5 (m : Module) (e : EnvFrame) (dc : Decl) (x : BitVec 32) (o : Orc) (s : St)
    (h0 : ∀ n, o.env n = 0) (hd : m.decls[e.decl]? = some dc) (hb : dc.builtin? = some .putchar)
    (hrep : m.replaces? .putchar = none) (hst : e.started = false) (hex : e.exit = none)
    (hpre : (Libc.prelude .putchar e dc : M (List Val)).run o s = .ret [] (.ok [.int 32 (.val x)], s))
    (hnr : e.attrs.noreturn = false) (hpa : ∀ a ∈ dc.paramAttrs, a = {})
    (hpend : Libc.pending .putchar e dc s.acts m = none) (hos : s.os.started = false) :
    ∃ s', (envStep {} m e : M StepRes).run o s =
      .ret [Event.out 1 [(Char.ofNat (x.toNat % 256)).toNat.toUInt8]]
        (.ok (.inr (.inl (.ret (.int 32 (.val (BitVec.ofNat 32 (x.toNat % 256))))))), s') ∧
      HasTicks.tick s' .int = HasTicks.tick s .int := by
  have hos1 : (s.setActs (e.attrs.envAct s.mem.blocks.size :: s.acts)).os.started = false := hos
  simp [envStep, hex, Module.decl?, hd, hb, hst, hrep, SemM.run_bind, hpre, withLimits, exitLimits,
    Libc.Res.endsRun, Libc.exec, run_memRead_size, putchar_run _ _ _ _ _ _ h0 hos1, builtinResult, hnr,
    exitParams_empty _ _ _ _ _ hpa, hpend]
  rfl

/-- **`putchar` keeps the internal counter**: the post-state of `LibIOPlainF4.putchar_call`'s run
has the counter of its pre-state. -/
theorem putchar_call_tick5 (m : Module) (d : DeclId) (dc : Decl) (x : BitVec 32) (tys : List Ty)
    (site : FnAttrs) (o : Orc) (s s' : St) (es : List Event) (r : Ret)
    (h0 : ∀ n, o.env n = 0) (hd : m.decls[d]? = some dc) (hb : dc.builtin? = some .putchar)
    (hrep : m.replaces? .putchar = none) (hat : PlainAttrs (dc.attrs.meet site))
    (hpa : ∀ a ∈ dc.paramAttrs, a = {}) (hK : s.acts.all (·.kindsFree) = true)
    (ht : m.mayRunThreads = false) (hos : s.os.started = false)
    (hs : (Module.call {} m ⟨.decl d, [.int 32 (.val x)], tys, site⟩ : M Ret).run o s =
      .ret es (.ok r, s')) :
    HasTicks.tick s' .int = HasTicks.tick s .int := by
  let e : EnvFrame := { decl := d, args := [.int 32 (.val x)], argTys := tys, attrs := dc.attrs.meet site }
  obtain ⟨s'', hs'', hr⟩ := putchar_env_tick5 m e dc x o s h0 hd hb hrep rfl rfl
    (putchar_prelude _ dc x o s hat rfl hpa hK) hat.noreturn hpa (pending_none .putchar _ dc m s.acts hat hK ht) hos
  have := (call_env_ret m d dc _ tys site o s s'' _ _ hd hs'').symm.trans hs
  injection this with _ h2
  injection h2 with _ h3
  rw [← h3]; exact hr

end PutcharTick

/-- **(c) `putchar(x)`, F5** (`RelF4.call_step4_putchar` at `InF5D`/`InF5L`, over F5's machine and
`R_F5`). `putchar`'s output reads only environment answers (`outAct`), not the internal counter. -/
theorem call_step5_putchar (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc)
    (Rq : VPos → List Req)
    (hC : CorrWith ws q m) {fr : Bool} (hD : Equiv.Corr.f5frD? fr q = true) (hL : Equiv.Corr.bodyL5? fr m = true ∧ Equiv.Corr.sigL5? m = true)
    {μ : MemMap} {x : VPos} {w : FnWit} {d : VDef} {cv : SegV} {cl : SegL}
    (hH : HeadF1 q ws m F genv w d cv cl) (hS : SegAt F cv x)
    (hG : GlobalsInv μ q genv cl.s0) (hGLog : GlueF4.GlobalsLogInv μ q genv cl.s0.mem)
    (hLib : LibTable q F genv)
    (hM : MidBlockF5Os q μ F m o genv w d (Equiv.Corr.deadF4 q d) cv cl (OracleFrom (S5 q F) Rq o x)
      (InvF4 μ (Equiv.Corr.argvOf d) x cl) (some x))
    (hRq : Rq x = [])
    (id : instr_id) (dt : dtyp)
    (args : List ((dtyp × exp dtyp) × List param_attr)) (anns : List (annotation dtyp))
    (obs : List (operand_bundle dtyp)) (md : Equiv.Corr.VMd) (rest' : code dtyp)
    (hcode : x.top.code =
      ((id, .INSTR_Call (dt, .EXP_Ident (.ID_Global (Equiv.FragX.nm "putchar"))) args anns obs), md) :: rest')
    (hf : Equiv.FragX.nm "putchar" ∈ Equiv.Corr.declNamesD q) :
    StepF5Lib F m o q (R_F5 q ws m F genv o Rq) μ x cv cl := by
  open Equiv.Whole.RelF4 Equiv.Sim.Instr in
  letI : Who := Who.main
  have hH' := hH
  obtain ⟨hfn, hd, hwf, hR, hbm, hty, hT⟩ := hH'
  obtain ⟨lb, b, isp, isr, ρ, s, ⟨vb, sc0, pre, rest, st, hb, hvb, hcur, hsc, hcode0, hins, hCR, hE, hV,
    hFV, hFL, hMF, hGL, hAd, hPd, hInv, hrun, hfuel, hpos, hRoots, hActs, hLGx, hCG, hTr⟩, hos⟩ := hM
  obtain ⟨hpc, hpcode, hpt, hpst⟩ := hpos x rfl
  have hrest : rest = ((id, .INSTR_Call (dt, .EXP_Ident (.ID_Global (Equiv.FragX.nm "putchar"))) args anns obs), md) :: rest' :=
    hpcode.symm.trans hcode
  subst hrest
  have hW : Func.wf m cl.fn = .ok () := by
    obtain ⟨d', w', hd', hw', -, hW⟩ := Equiv.Whole.Scope.of_corrWith hC hfn
    exact hW
  have hfacts := LLVM2Lean.IR.Block.wf_facts (LLVM2Lean.IR.Func.wf_block hW hb)
  have hw0 := hfacts.insts
  have hCR0 := hCR
  cases hCR0 with
  | @cons _ _ _ _ _ ic isr2 hI _ hCR2 =>
  rw [hins] at hw0
  obtain ⟨-, hw1⟩ := Equiv.Sim.CodeCall.wfList_append hw0
  obtain ⟨hwc, -⟩ := wfList_cons hw1
  have hI0 := hI
  cases hI0 with
  | @call _ _ _ _ _ _ _ c hCRel =>
  have hmem := (Equiv.Whole.Scope.vblockOf_mem hvb).1
  have hdm : d ∈ q.m_definitions := List.mem_of_getElem? hd
  have hci : ((id, INSTR_Call (dt, .EXP_Ident (.ID_Global (Equiv.FragX.nm "putchar"))) args anns obs), md) ∈ vb.blk_code := by
    rw [hcode0]; simp
  have hcall := Equiv.Whole.InF5Facts.callOkD5_of_f5frD hD hdm hmem hci ⟨_, _, _, _, rfl⟩
  obtain ⟨sN, hfe, hcno, hcal, hcty, hAR, hobs, hcc, hccs, hfaR, hrs, hmdv, hmd, htail⟩ := hCRel
  injection hfe with hfe; injection hfe with hfe; injection hfe with hfe
  subst hobs
  by_cases hx : GlueF4.ExcusedL4 o cl
  · exact .inr (.inr (.inl hx))
  have h0 : ∀ n, o.env n = 0 := by
    intro n; exact Classical.byContradiction fun hn => hx (.inr ⟨n, hn⟩)
  -- the callee is the declaration `putchar`
  obtain ⟨dI, dc, hcE, hdI, hdn⟩ : ∃ dI dc, c.callee = .external dI ∧ m.decls[dI]? = some dc ∧
      string.ofString dc.name = string.ofString "putchar" := by
    clear hAR hrs hcty hcno
    generalize c.callee = ce at hcal ⊢
    cases hcal with
    | @defined g fn hg hnm =>
      exfalso
      obtain ⟨dfg, -, -, -, -, -, hdgm, hnmg, -⟩ :=
        Equiv.Whole.CallGlue.callee_defn hC hT hg (Equiv.Whole.InF5Facts.inF5D_hA hD)
      have hdef : Equiv.FragX.nm "putchar" ∈ Equiv.Corr.defNamesD q :=
        List.mem_map.2 ⟨dfg, hdgm, by rw [hnmg, hnm, ← hfe]; rfl⟩
      have h2 := (List.nodup_append.1 (Equiv.Whole.InF5Facts.f5frD?_nodup hD)).1
      exact (List.nodup_append.1 h2).2.2 _ hf _ hdef rfl
    | external hd hn => exact ⟨_, _, rfl, hd, hn.trans hfe.symm⟩
    | intrinsic hi =>
      exfalso
      have h0 : Equiv.Corr.memIntr? (string.ofString "putchar") = none := by decide +kernel
      rw [← hfe, h0] at hi; cases hi
  -- the declaration's facts
  have hname : dc.name = "putchar" := Equiv.Corr.ofString_inj hdn
  obtain ⟨vd, hvd, hrel⟩ := hC.decl_at hdI
  have hvdm : vd ∈ q.m_declarations := (List.mem_filter.1 hvd).1
  have hpin : Equiv.Corr.pinnedFn? dc.name = some .putchar := by rw [hname]; rfl
  have hbi : dc.builtin? = some .putchar := hrel.builtin hpin
  have hdty : dc.ty = LLVM2Lean.IR.Libc.Fn.putchar.ty := hrel.ty_eq hpin
  have hdok := List.all_eq_true.1 (Equiv.Whole.InF5Facts.f5frD?_declOk hD) vd hvdm
  simp only [Equiv.Corr.declOkD, Bool.and_eq_true] at hdok
  obtain ⟨⟨⟨⟨⟨-, hpa1⟩, hpa2⟩, hinert⟩, -⟩, -⟩ := hdok
  have hplain := LibIOPlainF4.declRel_plain hrel hinert
  have hlsE : vd.dc_param_attrs.2.all List.isEmpty = true := by
    rw [List.all_eq_true] at hpa2 ⊢
    intro l hl
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hl
    have hit : i < dc.ty.params.length := Nat.lt_of_lt_of_le hi hrel.2.2.1.2.1
    have hr := hrel.2.2.1.1 i _ (List.getElem?_eq_getElem hit)
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some] at hr
    rw [Equiv.Sim.CallF4.pattr_immarg_nil hr (hpa2 _ hl)]; rfl
  have hpaE : ∀ a ∈ dc.paramAttrs, a = {} := by
    have := hrel.2.2.1.all_empty hlsE
    simpa [List.all_eq_true] using this
  have hraE : dc.retAttrs = {} := by
    have h := hrel.2.1
    rw [List.isEmpty_iff.1 hpa1] at h
    exact h.nil_eq
  -- the call's facts (as `CallF4.call_sim4`)
  obtain ⟨hops, hsh⟩ := Equiv.Sim.Instr.Inst.wf_ok hwc
  have hparts := Equiv.Whole.InF5Facts.callOkD5_parts hcall
  have hFa := hparts.argsOk
  have hann := hparts.annsOk
  have hann' := Equiv.Sim.CallF3.anns_tail_of_D3 anns hann
  have hnmD : ∀ y ∈ Equiv.Corr.deadF4 q d,
      args.any (fun ((_, e), _) => Equiv.Corr.mentionsD y e) = false := by
    intro y hy
    have h := Equiv.Whole.InF5Facts.noDead_of_f5frD hD hdm hy hmem
    simp only [Equiv.Corr.blockMentionsD, Bool.or_eq_false_iff, List.any_eq_false] at h
    have h2 := h.1.2 _ hci
    cases hh : args.any (fun ((_, e), _) => Equiv.Corr.mentionsD y e)
    · rfl
    · exact absurd (by simp only [Equiv.Corr.instrMentionsD]; rw [Bool.or_eq_true]; exact .inr hh) h2
  have hARm := argsRel_mask hnmD hAR
  have hpa0 : args.all (fun p => p.2.isEmpty) = true := by
    refine Equiv.Sim.CallF4.args_immarg_nil hAR ?_
    rw [List.all_eq_true] at hFa ⊢
    intro p hp'
    have := hFa p hp'
    simp only [Bool.and_eq_true] at this
    exact this.2
  have hxa : ∀ p ∈ args, Equiv.Sim.InstrF3.NotArgv (Equiv.Corr.argvOf d) p.1.2 := by
    intro p hp y hy
    have h0 := Equiv.Corr.instr_not_mentions_argv (Equiv.Whole.InF5Facts.argvUnusedD_of_f5frD hD hdm) hy hmem hci
    simp only [Equiv.Corr.instrMentionsD, Bool.or_eq_false_iff, List.any_eq_false] at h0
    exact Equiv.Corr.not_ident_of_mentionsD (by simpa using h0.2 p hp)
  have hpo : ∀ p ∈ args, Equiv.Corr.opdPtrOkD p.1 = true := by
    intro p hp
    have h := Equiv.Whole.InF5Facts.ptrConstOkD_of_f5frD hD hdm
    simp only [Equiv.Corr.ptrConstOkD, List.all_eq_true, Bool.and_eq_true] at h
    have h2 := (h vb hmem).1.2 _ hci
    simp only [Equiv.Corr.instrOpdsD, List.all_eq_true, List.mem_map] at h2
    exact h2 _ ⟨p, hp, rfl⟩
  have hgo : ∀ p ∈ args, Equiv.Sim.InstrF4Mem.GlobalOpd m p.1.2 := fun p hp =>
    Equiv.Whole.InF5Facts.globalOpd_walk5 hC hD hH hvb hcode0 p.1
      (by simp only [Equiv.Corr.instrOpdsD]; exact List.mem_map_of_mem hp)
  have hLL : Equiv.Sim.LocalsLive4.LocalsLive4 μ s.mem (Equiv.Corr.argvOf d) (locals st) ρ := by
    have := localsLive4_of_liveF4 hInv.1
    rwa [hpst] at this
  have hFt : args.all (fun p => Equiv.Corr.tatomD5 (Equiv.Corr.globNamesD q) p.1 && Equiv.Corr.opdPtrOkD p.1) = true := by
    rw [List.all_eq_true] at hFa ⊢
    intro p hp'
    have := hFa p hp'
    simp only [Bool.and_eq_true] at this ⊢
    exact ⟨this.1, hpo p hp'⟩
  have hc : ∀ a ∈ c.args, Opd.check m _ a.val a.ty = .ok () := fun a ha =>
    hops (a.val, a.ty) (by simp [LLVM2Lean.IR.Inst.opdTys, LLVM2Lean.IR.Call.opdTys]; exact .inr ⟨a, ha, rfl, rfl⟩)
  obtain ⟨dvs, vsL, hvs, hl1, hl2, hp⟩ :=
    Equiv.Sim.CallF5.args_sim5 (o := o) hE hLL hGL hMF.inv.wf.nonnull hARm hFt hgo hxa hc
  obtain ⟨hpa, hat, hlen⟩ := Equiv.Sim.Call.ArgsRel.attrs hAR hpa0
  have hra0 : ann_ret_attributes anns = [] := Equiv.Sim.Call.ann_ret_attributes_tail anns hann'
  have hfa : ann_fun_attributes anns = [] := Equiv.Sim.Call.ann_fun_attributes_tail anns hann'
  have hattrs : c.attrs = {} := by
    rw [hfa] at hfaR; exact Equiv.Corr.FnAttrRel.nil_call_eq hfaR
  have hra : (ann_ret_attributes anns).isEmpty = true := by simp [hra0]
  rw [hra0] at hrs
  have hrattrs : c.retAttrs = {} := hrs.nil_eq.1
  have hmt : c.tail ≠ .musttail := htail ▸ Equiv.Sim.Call.tailTr_ne_musttail anns hann'
  have hfty : dc.ty = c.fty := by
    simp only [LLVM2Lean.IR.Inst.shapeOk, LLVM2Lean.IR.Call.shapeOk, hcE, hdI, FVM.FrontendKit.req] at hsh
    cases hne : (dc.ty == c.fty)
    · simp [hne, Bind.bind, Except.bind] at hsh
    · exact beq_iff_eq.1 hne
  have hva : c.fty.varargs = false := by rw [← hfty, hdty]; rfl
  have hcty' := hcty
  unfold Equiv.Corr.CallTyRel at hcty'
  rw [hva] at hcty'
  simp only [Bool.false_eq_true, ↓reduceIte] at hcty'
  obtain ⟨htyr, hpar⟩ := hcty'
  -- the single `i32` argument
  have hpars : c.args.map (·.ty) = [.int 32] := by rw [← hpar, ← hfty, hdty]; rfl
  obtain ⟨a0, ha0, ha0t⟩ : ∃ a0, c.args = [a0] ∧ a0.ty = .int 32 := by
    cases hca : c.args with
    | nil => rw [hca] at hpars; cases hpars
    | cons a0 t =>
      rw [hca] at hpars
      cases t with
      | nil => exact ⟨a0, rfl, by simpa using hpars⟩
      | cons _ _ => simp at hpars
  have hal : args.length = 1 := by rw [← hlen, ha0]; rfl
  obtain ⟨p0, rfl⟩ : ∃ p0, args = [p0] := by
    match args, hal with
    | [p0], _ => exact ⟨p0, rfl⟩
  obtain ⟨dv0, rfl⟩ : ∃ dv0, dvs = [dv0] := by
    match dvs, hl1 with
    | [dv0], _ => exact ⟨dv0, rfl⟩
  obtain ⟨w0, rfl⟩ : ∃ w0, vsL = [w0] := by
    rw [ha0] at hl2
    match vsL, hl2 with
    | [w0], _ => exact ⟨w0, rfl⟩
  obtain ⟨hev0, hT0, hV0, hpl0, hO0, hat0, hps0, hsrc0⟩ := hp 0 p0 a0 dv0 w0 rfl (by rw [ha0]; rfl) rfl rfl
  rw [ha0t] at hT0
  -- (tail-hide): a `tail` call is only in a function without `alloca`
  have htfe : c.tail = .tail → LLVM2Lean.IR.TopFrameEmpty s.mem := by
    intro ht
    have hha : Equiv.Corr.hasAllocaD d = false := by
      rcases Equiv.Corr.tail_ok3 hann with h | ⟨_, h⟩ | h
      · rw [← htail, h] at ht; cases ht
      · exact h
      · rw [← htail, h] at ht; cases ht
    have hhl : Equiv.Corr.hasAllocaL cl.fn = false := by
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hblk⟩ := hR
      cases h : Equiv.Corr.hasAllocaL cl.fn
      · rfl
      · rw [Equiv.Corr.hasAllocaL_le hblk h] at hha; cases hha
    exact hFL.2.2.2.2.2.2 cl.fn hfn hhl
  obtain ⟨cE, cfty, cargs, cat, crat, ctk, cmd, ccc⟩ := c
  simp only at hcE hattrs hrattrs hmd hccs ha0 hfty hva hmt htfe
  subst hcE hattrs hrattrs hmd hccs ha0
  have hpaB : dc.paramAttrs.all (· == {}) = true := List.all_eq_true.2 fun a ha => by simp [hpaE a ha]
  have hev : ∀ p ∈ [a0].zip [w0],
      (p.1.val.eval ρ : M Val).run o s = .ret [] (.ok p.2, s) ∧ LibCallL4.PlainVAt o s p.2 := by
    intro p hp
    simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_singleton] at hp
    subst hp
    exact ⟨Equiv.Sim.CallF4.evalsTo_run hev0, hpl0⟩
  have hLc : ∀ X : CallTarget → M LLVM2Lean.IR.Ret, ∃ kL : LLVM2Lean.IR.Ret → St →
      FVM.T Event (Except Outcome ((Label × Env) ⊕ LLVM2Lean.IR.Ret) × St),
      (blockStep (stepI {} m (GlueF4.declFix m X) cl.f cl.fn lb ρ
        (fun v => instsB {} m (GlueF4.declFix m X) cl.f cl.fn lb b.term (ρ.push v) isr2)
        (.call ⟨.external dI, cfty, [a0], {}, {}, ctk, {}, none⟩))).run o s =
        Equiv.Sim.Call.thenK ((Module.call {} m ⟨.decl dI, [w0],
          [a0].map (·.ty), {}⟩).run o s) kL ∧
      ∀ (w : Val) (s₂ : St), LibCallL4.PlainVAt o s₂ w → (ctk = .tail → LLVM2Lean.IR.TopFrameEmpty s₂.mem) →
        kL (.ret w) s₂ = (blockStep (instsB {} m (GlueF4.declFix m X) cl.f cl.fn lb b.term (ρ.push w) isr2)).run o s₂ := by
    intro X
    exact LibCallL4.blockStep_declCall_k hdI hfty hva hat hpaB hraE hplain.returnsTwice hmt
      (fun ht => ⟨Equiv.Whole.InF5Facts.hcb_of_InF5L hL hfn, htfe ht⟩) rfl hev
  -- Vellvm: `putchar`'s library entry, bound at `fv`
  obtain ⟨hFV0, hgst, hgs0⟩ := hFV
  have hmemL : (Vellvm.Syntax.LLVMAst.raw_id.Name (string.ofString "putchar"),
      Vellvm.Semantics.Libraries.putchar_denotation) ∈
      Vellvm.Semantics.Libraries.library_functions q.m_declarations := by
    unfold Vellvm.Semantics.Libraries.library_functions
    refine List.mem_filter.2 ⟨List.mem_cons_of_mem _ (List.mem_singleton.2 (Prod.ext (by decide +kernel) rfl)), ?_⟩
    refine List.any_eq_true.2 ⟨_, hf, ?_⟩
    simp only [decide_eq_true_eq]; rfl
  obtain ⟨fv, hfvg, hlk⟩ := hLib _ hmemL
  have hfv : Maps.lookup (Vellvm.Syntax.LLVMAst.raw_id.Name (string.ofString "putchar")) (globals st) = some fv := by
    show RM.find _ (globals st) = _
    rw [hgst]; exact hfvg
  -- LLVM2Lean: `putchar`'s run
  -- every live action of `s` is kinds-free (`hK`): `ActsF4`'s `PlainActs`
  have hK : s.acts.all (·.kindsFree) = true := Equiv.Ops.HeapSite.hK_of_plain hActs.1
  have hint : Vellvm.Semantics.IntrinsicsDefinitions.lookup_intrinsic (string.ofString "putchar") = none := by
    decide +kernel
  -- the argument is an `i32` or `poison` (`i32_inv`; an integer of another width, `putchar_body`'s
  -- `isFalse` UB branch, is excluded by `TyRel`)
  rcases i32_inv hT0 hV0 with ⟨x32, rfl, rfl⟩ | ⟨rfl, rfl⟩
  rotate_left
  · -- putchar-poison: UB on both sides inside the call (`GlueF4.CallUb4`, StepF4's alternative 8):
    -- Vellvm's `putchar_body` raises UB at a non-integer (`putchar_poison_ub`, a `CallUbSpec`, reached
    -- under `CallUbLaw`), LLVM2Lean's `Libc.prelude` at a poison argument (`L.putchar_call_poison`)
    have hdvsP : [p0].mapM (fun p => Equiv.Sim.OpdF5.atomVal5 (locals st) (globals st) (some p.1.1) p.1.2) =
        some [DVALUE_Base DVALUE_Poison] := by rw [hgst]; exact hvs
    refine .inr (.inr (.inr ⟨string% "putc got non-i32 argument " ++ show_dvalue (DVALUE_Base DVALUE_Poison),
      "poison argument to a library function", s, ?_, ?_⟩))
    · intro T O r hr _ _ hcu k
      refine (hV r hr k).trans ?_
      rw [bind_bind, denote_code_cons, bind_bind]
      refine (Equiv.Sim.CallF5.VRun_call_to_event5 r id dt (string.ofString "putchar") [p0] anns md cv.va hint
        hpa hfa _ st _ fv hdvsP hfv).trans ?_
      exact hcu _ _ st _ (by rw [hr]; exact putchar_poison_ub F fv hlk hT.1 dt p0.1.1 (anns_cconv anns) st)
    · intro X
      obtain ⟨kL, hkL, -⟩ := hLc X
      rw [hrun X]
      show (blockStep (stepI {} m (GlueF4.declFix m X) cl.f cl.fn lb ρ _ _)).run o s = _
      rw [hkL, Equiv.Whole.LibIOF4.L.putchar_call_poison m dI dc _ {} o s hdI hbi hpaE]
      rfl
  obtain ⟨s', hs', hm', hac', hav', hat', haf', had'⟩ :=
    Equiv.Whole.LibIOPlainF4.putchar_call m dI dc (Bridge.Int.toBV 32 x32) ([a0].map (·.ty)) {} o s h0 hdI hbi
      (replaces_putchar m) hplain.meet_empty hpaE hK (Equiv.Whole.InF5Facts.mayRunThreads_F5 hC hD) hos
  -- Vellvm: the call instruction up to its call event, `putchar`'s output, and the call's write
  have hdvs : [p0].mapM (fun p => Equiv.Sim.OpdF5.atomVal5 (locals st) (globals st) (some p.1.1) p.1.2) =
      some [DVALUE_Base (DVALUE_I 32 x32)] := by rw [hgst]; exact hvs
  let v8 : dvalue := DVALUE_Base (DVALUE_I 8 (Vellvm.Numeric.Integers.repr 8 (Vellvm.Numeric.Integers.unsigned 32 x32)))
  let kV : exc ⊕ dvalue → CFGtop (block_id ⊕ dvalue) := fun y =>
    ITree.bind (Equiv.Sim.Call.callPost id dt anns md y) (fun _ => ITree.bind (denote_code rest' cv.va)
      (fun _ => denote_terminator vb.blk_term))
  have hVc : ∀ {T O : Type} (r : Runner T O), @Eq (CallE ~> CFGtop) r.ctx (mcfg_ctx F) → LibCallLaw r →
      ∀ k : block_id ⊕ dvalue → CFGtop T,
      TauTo (r.run (ITree.bind cv.seg k) cv.st)
        (r.run (Vis (.inl1 (Call dt (anns_cconv anns) fv [(p0.1.1, DVALUE_Base (DVALUE_I 32 x32))]))
          (fun y => ITree.bind (kV y) k)) st) ∧
      ∃ k' : Unit → MCFGbot O,
        TauTo (r.run (Vis (.inl1 (Call dt (anns_cconv anns) fv [(p0.1.1, DVALUE_Base (DVALUE_I 32 x32))]))
          (fun y => ITree.bind (kV y) k)) st) (Vis (.inl1 (IO_stdout [Vellvm.Numeric.Integers.repr 8 (Vellvm.Numeric.Integers.unsigned 32 x32)])) k') ∧
        TauTo (k' ()) (r.run (ITree.bind (kV (.inr v8)) k) st) := by
    intro T O r hr hlaw k
    refine ⟨(hV r hr k).trans ?_, ?_⟩
    · rw [bind_bind, denote_code_cons, bind_bind]
      refine (Equiv.Sim.CallF5.VRun_call_to_event5 r id dt (string.ofString "putchar") [p0] anns md cv.va hint
        hpa hfa _ st _ fv hdvs hfv).trans (.of_eq ?_)
      simp only [kV, bind_bind]; rfl
    · refine hlaw _ _ st _ (.inr v8) st ?_
      rw [hr]; exact putchar_spec F fv hlk hT.1 dt p0.1.1 (anns_cconv anns) x32 st
  have hpw : Equiv.Sim.InstrF2.PlainV (.int 32 (.val (BitVec.ofNat 32 ((Bridge.Int.toBV 32 x32).toNat % 256)))) :=
    fun what _ => by
      unfold checkAttrsAll
      simp [ValMd.applyPoison, checkDeref, show ({} : ParamAttrs).unchecked = none from rfl, ValMd.applyLeaf]
      intro h; exact absurd rfl h
  have hfuel' : Equiv.Whole.RelF1.nCalls rest' < cl.fuel := by
    have hfn := Equiv.Whole.RelF1.nCalls_call [] rest' id dt
      (EXP_Ident (ID_Global (Equiv.FragX.nm "putchar"))) [p0] anns [] md
    simp only [List.nil_append] at hfn
    omega
  have htick : FVM.HasTicks.tick s' .int = FVM.HasTicks.tick s .int :=
    putchar_call_tick5 m dI dc (Bridge.Int.toBV 32 x32) ([a0].map (·.ty)) {} o s s' _ _ h0 hdI hbi
      (replaces_putchar m) hplain.meet_empty hpaE hK (Equiv.Whole.InF5Facts.mayRunThreads_F5 hC hD) hos hs'
  -- F5's run machine: the `putchar` call as one `LibCallStep.io` at a library head
  have hstep : S5 q F x ⟨{ x.top with code := rest' }, x.callers, Equiv.Sim.Call.callWrite id v8 st, x.log⟩ := by
    have hNL : ¬ GlueF4.NoLibHead q x := fun h => by
      have := (h _ _ hcode).2
      rw [GlueF4.libIO?_putchar hf] at this
      cases this
    obtain ⟨xtop, xcs, xst, xlog⟩ := x
    simp only at hpst hcode
    subst hpst
    refine S5.of_lib (GlueF4.LibCallStep.io xtop _ rest' xcs xst xst
      (Equiv.Sim.Call.callWrite id v8 xst) xlog dt (anns_cconv anns) fv
      [(p0.1.1, DVALUE_Base (DVALUE_I 32 x32))] (Equiv.Sim.Call.callPost id dt anns md) _
      [Vellvm.Numeric.Integers.repr 8 (Vellvm.Numeric.Integers.unsigned 32 x32)] hcode ?_
      (by simp only [GlueF4.libIntr?]; decide +kernel) hlk (.inr rfl)) hNL (by cases id <;> rfl)
    intro T O r hr hlaw k
    refine ⟨(Equiv.Sim.CallF5.VRun_call_to_event5 r id dt (string.ofString "putchar") [p0] anns md xtop.va hint
        hpa hfa _ xst _ fv hdvs hfv), ?_⟩
    obtain ⟨k', h1, h2⟩ := hlaw _ _ xst _ (.inr v8) xst (by
      rw [hr]; exact putchar_spec F fv hlk hT.1 dt p0.1.1 (anns_cconv anns) x32 xst)
    exact ⟨k', h1, h2.trans (Equiv.Sim.Call.VRun_call_post r id dt anns md hfa hra hmdv k xst v8)⟩
  have htr' : OracleFrom (S5 q F) Rq o
      ⟨{ x.top with code := rest' }, x.callers, Equiv.Sim.Call.callWrite id v8 st, x.log⟩
      (FVM.HasTicks.tick s' .int) := by
    have h1 := Equiv.Whole.RelF5.oracleFrom_step hTr hstep
    rw [hRq] at h1
    rw [htick]; simpa using h1
  refine .inr (.inl ⟨dt, anns_cconv anns, fv,
    [(p0.1.1, DVALUE_Base (DVALUE_I 32 x32))], kV, st, st,
    Vellvm.Semantics.Libraries.putchar_denotation,
    [Vellvm.Numeric.Integers.repr 8 (Vellvm.Numeric.Integers.unsigned 32 x32)], v8, dI, dc,
    [Val.int 32 (.val (Bridge.Int.toBV 32 x32))], [a0].map (·.ty), {},
    .int 32 (.val (BitVec.ofNat 32 ((Bridge.Int.toBV 32 x32).toNat % 256))), s, s',
    fun X => Classical.choose (hLc X), hVc, hlk, .inr rfl, hdI, .inr hbi, ?_, ?_, μ,
    ⟨{ x.top with code := rest' }, x.callers, Equiv.Sim.Call.callWrite id v8 st, x.log⟩,
    Equiv.Bridge.MemMap.Le.refl μ, ?_, rfl, Equiv.Whole.RunHypF3.LogExt.refl _,
    Equiv.Whole.RelF1.nCalls rest', hfuel', ?_⟩)
  · intro X
    rw [hrun X, Equiv.Whole.GlueF1.thenL_eq_thenK]
    exact (Classical.choose_spec (hLc X)).1
  · rw [hs', Equiv.Whole.LibIOF4.V.putchar_bytes]; rfl
  · exact S5s.single hstep
  · -- the resumed pair: `R_F5` mid-block after the call, the result slot dead (D-0019)
    have hpost : ∀ {T O : Type} (r : Runner T O), @Eq (CallE ~> CFGtop) r.ctx (mcfg_ctx F) →
        ∀ k : block_id ⊕ dvalue → CFGtop T,
        TauTo (r.run (ITree.bind (kV (.inr v8)) k) st)
          (r.run (ITree.bind (ITree.bind (denote_code rest' cv.va) (fun _ => denote_terminator vb.blk_term)) k)
            (Equiv.Sim.Call.callWrite id v8 st)) := by
      intro T O r _ k
      simp only [kV, bind_bind]
      exact Equiv.Sim.Call.VRun_call_post r id dt anns md hfa hra hmdv _ st v8
    have hdead : ∀ x', id = .IId x' → x' ∈ Equiv.Corr.deadF4 q d := by
      intro x' hid
      subst hid
      refine List.mem_flatMap.2 ⟨vb, hmem, List.mem_filterMap.2 ⟨_, hci, ?_⟩⟩
      have hc : (Equiv.Corr.declNamesD q).contains (Equiv.FragX.nm "putchar") = true :=
        List.contains_iff_mem.2 hf
      simp only [hc, Bool.and_true]
      rw [ite_cond_eq_true _ _ (by decide +kernel)]
    have hx : ∀ x', id = .IId x' → x' ∉ (sc0 ++ Equiv.Corr.codeSlots pre).filterMap _root_.id := by
      intro x' hid
      subst hid
      have hNall := Equiv.Whole.Scope.scope_nodup hR hW hsc
      rw [hcode0] at hNall
      have h := hNall
      simp only [Equiv.Corr.codeSlots, List.map_append, List.map_cons, List.filterMap_append] at h ⊢
      exact Equiv.Whole.RelF1.nodup_mid_notMem (by simpa [Equiv.Corr.slotOf, List.append_assoc] using h)
    have hGK : GlueF4.GlobsKept s.mem s'.mem := by
      rw [hm']; exact GlueF4.GlobsKept.refl _
    have hFK : Equiv.Whole.GlueF3.FixedKept s.mem s'.mem := by
      rw [hm']; exact Equiv.Whole.GlueF3.FixedKept.refl _
    refine ⟨⟨hS.1, hS.2.1, fun r hr k => ?_⟩, d, w, hH, hG, hGLog, hLib, Or.inr ?_⟩
    · rw [hpt, ← hS.2.1]
      exact hpost r hr k
    refine ⟨lb, b, isp ++ [.call ⟨.external dI, cfty, [a0], {}, {}, ctk, {}, none⟩], isr2,
      ρ.push (.int 32 (.val (BitVec.ofNat 32 ((Bridge.Int.toBV 32 x32).toNat % 256)))), s', ⟨vb, sc0,
      pre ++ [((id, INSTR_Call (dt, EXP_Ident (ID_Global (Equiv.FragX.nm "putchar"))) [p0] anns []), md)], rest',
      Equiv.Sim.Call.callWrite id v8 st,
      hb, hvb, hcur, hsc, by rw [hcode0]; simp, by rw [hins]; simp, ?_, ?_, hpost, ?_,
      Equiv.Whole.RelF3.framesF3_resume hFL ⟨hav', hac', hat', by rw [hm']⟩ (haf'.trans hFL.2.2.2.2.2.1), ?_,
      globalsLive4_resume hGL (Equiv.Bridge.MemMap.Le.refl μ) hFK hGK (by rw [had']), by rw [had']; exact hAd,
      hPd, ⟨?_, ?_, ?_, ?_, ?_, by rw [hm']; exact hInv.2.2.2.2.2⟩, fun X => ?_, Nat.le_refl _, ?_⟩, ?hosL⟩
    case hosL =>
      -- `putchar` keeps the OS state: the module makes no system call (`noOsCalls_of_setting5`, C2)
      exact Equiv.Whole.RelF4.os_of_run (Module.call_keepsOs {} m (noOsCalls_of_setting5 hC hD hL.1) _) hs' hos
    · simpa [Equiv.Corr.codeSlots, List.append_assoc] using hCR2
    · rw [Equiv.Whole.RelF1.locals_callWrite]
      have hE' := EnvRel.push_none (t := cfty.ret)
        (w := .int 32 (.val (BitVec.ofNat 32 ((Bridge.Int.toBV 32 x32).toNat % 256)))) hE
      cases id with
      | IId x' =>
        have hmx : (Equiv.Corr.deadF4 q d).contains x' = true := List.contains_iff_mem.2 (hdead x' rfl)
        have := envRel_add_notin v8 hE' (by
          simp only [List.filterMap_append, List.filterMap_cons, List.filterMap_nil, List.append_nil,
            List.mem_append, not_or]
          exact ⟨not_mem_maskSc (hx x' rfl), by simp⟩)
        simpa [Equiv.Corr.codeSlots, List.append_assoc, Array.append_assoc, Equiv.Corr.slotOf,
          Inst.resultTy, maskSc, hdead x' rfl] using this
      | IVoid n =>
        simpa [Equiv.Corr.codeSlots, List.append_assoc, Array.append_assoc, Equiv.Corr.slotOf,
          Inst.resultTy, maskSc] using hE'
    · exact ⟨by cases id <;> exact hFV0, by cases id <;> exact hgst, hgs0⟩
    · rw [hm']; cases id <;> exact hMF
    · rw [hm']
      refine liveF4_resume (v := v8) hInv.1 (Equiv.Bridge.MemMap.Le.refl μ) ?_ rfl rfl rfl
        (Equiv.Whole.RunHypF3.LogExt.refl _) (Equiv.Whole.GlueF3.StackKept.refl _)
        (Equiv.Whole.GlueF3.FixedKept.refl _) (GlueF4.GlobsKept.refl _) rfl
        hInv.1.1.2.2.2 hInv.1.2.1 hInv.1.2.2.2.2.2 hInv.1.2.2.2.2.1 hInv.1.2.2.1
      intro i u hu
      simp only [Equiv.Whole.RelF1.locals_callWrite] at hu
      rw [hpst]
      cases id with
      | IId x' =>
        simp only [Equiv.Sim.RMLaw.lookup_add] at hu
        split at hu
        · exact .inr (Option.some.inj hu).symm
        · exact .inl hu
      | IVoid _ => exact .inl hu
    · rw [hm']; exact hInv.2.1
    · rw [hm']; exact hInv.2.2.1
    · rw [hm', Equiv.Whole.RelF1.locals_callWrite, ← hpst]
      cases id with
      | IId x' =>
        intro b o q' j as hf
        obtain ⟨hG0, hL0⟩ := hInv.2.2.2.1 b o q' j as hf
        refine ⟨hG0, fun y u hy hey p hp => ?_⟩
        rw [Equiv.Sim.RMLaw.lookup_add] at hy
        split at hy
        · cases hy; simp only [v8] at hp; cases hp
        · exact hL0 y u hy hey p hp
      | IVoid _ => exact hInv.2.2.2.1
    · rw [hm']; exact hInv.2.2.2.2.1
    · exact (Classical.choose_spec (hLc X)).2 _ s' (LibCallL4.plainVAt_of hpw o s')
        (fun ht => hm' ▸ htfe ht)
    · refine ⟨fun x2 hx2 => ?_, ?_,
        ⟨hac' ▸ hActs.1, Equiv.Ops.HeapSite.liveMarks_mono hActs.2 hac' (by rw [hm']; exact Nat.le_refl _)⟩,
        ?_, by rw [hm']; exact hCG, htr'⟩
      · cases hx2
        exact ⟨hpc, rfl, hpt, rfl⟩
      · -- putchar-roots: closed by `rootsF4_push_nonptr` (an `i8` result is no root)
        have hsc : ∀ c, sc0 ++ Equiv.Corr.codeSlots (pre ++ [((id, c), md)]) =
            (sc0 ++ Equiv.Corr.codeSlots pre) ++ [Equiv.Corr.slotOf id] := fun c => by
          simp [Equiv.Corr.codeSlots, List.append_assoc]
        rw [hsc]
        refine rootsF4_push_nonptr hRoots (fun _ h => by cases h) (fun i => ?_) hm' hac'
        rw [Equiv.Whole.RelF1.locals_callWrite]
        cases id with
        | IId x' =>
          simp only [Equiv.Corr.slotOf, Option.some.injEq, lvF4, Equiv.Sim.RMLaw.lookup_add]
          by_cases h : x' = i
          · simp only [h, if_true, v8]
          · simp only [h, if_false]
        | IVoid _ => simp [Equiv.Corr.slotOf]
      · -- putchar-loglocals: `LocalsInLogG`/`MemInLogG` after `putchar` (the new local is an
        -- `i8`, the log, globals and Vellvm memory unchanged; closed by `inLogG_of`)
        intro x2 hx2
        cases hx2
        refine inLogG_of (hLGx x rfl) rfl (by rw [← hpst]; cases id <;> rfl)
          (by rw [← hpst]; cases id <;> rfl) fun i u hu _ => ?_
        rw [Equiv.Whole.RelF1.locals_callWrite] at hu
        rw [hpst]
        cases id with
        | IId x' =>
          rw [Equiv.Sim.RMLaw.lookup_add] at hu
          split at hu
          · cases hu; exact .inr rfl
          · exact .inl hu
        | IVoid _ => exact .inl hu

section PutsHelpers
open Equiv.Whole.LibIOPlainF4 Equiv.Whole.LibIOPutsPlainF4 Equiv.Whole.LibIOF4.L LLVM2Lean.IR.Own
open Equiv.Whole.RelF4 (globalsLogInv_of_fixedKept global_str_facts)

section L
local instance : Who := Who.main

/-- `LibIOPutsPlainF4.puts_env_full` with the counter: `puts`'s environment step draws no
internal answer. -/
theorem puts_env_tick5 (m : Module) (e : EnvFrame) (dc : Decl) (p : PPtr) (bs : List UInt8) (o : Orc)
    (s : St)
    (h0 : ∀ n, o.env n = 0) (hd : m.decls[e.decl]? = some dc) (hb : dc.builtin? = some .puts)
    (hrep : m.replaces? .puts = none) (hst : e.started = false) (hex : e.exit = none)
    (hpre : (Libc.prelude .puts e dc : M (List Val)).run o s = .ret [] (.ok [.ptr p], s))
    (hnr : e.attrs.noreturn = false) (hpa : ∀ a ∈ dc.paramAttrs, a = {})
    (hpend : Libc.pending .puts e dc s.acts m = none)
    (hc : (Libc.cStr p : M (List UInt8)).run o
        (s.setActs (e.attrs.envAct s.mem.blocks.size :: s.acts)) =
      .ret [] (.ok bs, s.setActs (e.attrs.envAct s.mem.blocks.size :: s.acts)))
    (hos : s.os.started = false) :
    ∃ s', (envStep {} m e : M StepRes).run o s =
      .ret [Event.out 1 (bs ++ [10])]
        (.ok (.inr (.inl (.ret (.int 32 (.val (BitVec.ofNat 32 1)))))), s') ∧
      HasTicks.tick s' .int = HasTicks.tick s .int := by
  simp [envStep, hex, Module.decl?, hd, hb, hst, hrep, SemM.run_bind, hpre, withLimits, exitLimits,
    Libc.Res.endsRun, Libc.exec, run_memRead_size, puts_run {} e dc p bs o _ _ h0 hc hos,
    builtinResult, hnr, exitParams_empty _ _ _ _ _ hpa, hpend]
  rfl

/-- **`puts` keeps the internal counter**: the post-state of `LibIOPutsPlainF4.puts_call`'s run
has the counter of its pre-state. -/
theorem puts_call_tick5 (m : Module) (d : DeclId) (dc : Decl) (q : Ptr) (a : BitVec 64) (tys : List Ty)
    (site : FnAttrs) (o : Orc) (s s' : St) (bs : List UInt8) (es : List Event) (r : Ret)
    (h0 : ∀ n, o.env n = 0) (hd : m.decls[d]? = some dc) (hb : dc.builtin? = some .puts)
    (hrep : m.replaces? .puts = none) (hat : PlainAttrs (dc.attrs.meet site))
    (hpa : ∀ a ∈ dc.paramAttrs, a = {}) (hK : s.acts.all (·.kindsFree) = true)
    (ht : m.mayRunThreads = false) (hp : (PPtr.val q).addr? s.mem = some a)
    (hr : s.mem.readCStr (.val q) none = .ok bs) (hpass : s.accessFree = true)
    (hos : s.os.started = false)
    (hs : (Module.call {} m ⟨.decl d, [.ptr (.val q)], tys, site⟩ : M Ret).run o s =
      .ret es (.ok r, s')) :
    HasTicks.tick s' .int = HasTicks.tick s .int := by
  let e : EnvFrame := { decl := d, args := [.ptr (.val q)], argTys := tys,
                        attrs := dc.attrs.meet site }
  have hpass' : (pushEnv e s).accessFree = true :=
    Equiv.Whole.LibIOF4.Puts.accessFree_pushEnv_mem hat.mem hpass
  obtain ⟨s'', hs'', hr'⟩ := puts_env_tick5 m e dc (.val q) bs o s h0 hd hb hrep rfl rfl
    (puts_prelude _ dc q a o s hat rfl hpa hK hp) hat.noreturn hpa
    (pending_none _ _ dc m _ hat hK ht) (Equiv.Whole.LibIOF4.Puts.run_cStr_free hr hpass') hos
  have := (call_env_ret m d dc _ tys site o s s'' _ _ hd hs'').symm.trans hs
  injection this with _ h2
  injection h2 with _ h3
  rw [← h3]; exact hr'
end L

/-- `RelF4.puts_global_arg` at F5 (`atomVal5`, `ArgSrc5`, `globalOkD5`): `puts(@g)`'s argument is
the base pointer of `@g`'s block, whose bytes are covered `i8` reads. -/
theorem puts_global_arg5 {q : Vellvm.Syntax.CFG.mcfg dtyp}
    {μ : MemMap} {genv : rmap dvalue} {s0 s : St} {σ : Equiv.Bridge.VState} {ex : Option local_id}
    {l l' : Vellvm.Semantics.Handlers.local_env} {ρ : Env}
    {fr : Bool} (hD : Equiv.Corr.f5frD? fr q = true)
    (hG : Equiv.Whole.GlueF4.GlobalsInv μ q genv s0) (hGLog : Equiv.Whole.GlueF4.GlobalsLogInv μ q genv s0.mem)
    (hFK : Equiv.Whole.GlueF3.FixedKept s0.mem s.mem)
    (hNF : Equiv.Sim.InstrF4Mem.NoFrag4 μ (s0.setMem s.mem) ex l')
    (hinv : Equiv.Ops.MemInv μ σ s.mem) (hBS : Equiv.Sim.BlockSane4.BlockSane4 μ s.mem)
    (hA : s.accessFree = true)
    {g : raw_id} (hgn : g ∈ Equiv.Corr.globNamesD q) {dt : dtyp} {dv0 : dvalue} {w0 : Val}
    (hat : Equiv.Sim.OpdF5.atomVal5 l genv (some dt) (EXP_Ident (ID_Global g)) = some dv0)
    (hsrc : Equiv.Sim.CallF5.ArgSrc5 μ s.mem l ρ dt (EXP_Ident (ID_Global g)) dv0 w0) :
    ∃ (addr : Z) (aid : N) (bk : LLVM2Lean.IR.BlockId) (base : Z) (aa : BitVec 64)
        (kk : LLVM2Lean.IR.BlockMeta) (n : Nat),
        dv0 = DVALUE_Base (DVALUE_Pointer (addr, some [aid])) ∧
        w0 = .ptr (.val (Equiv.Ops.blockPtr bk addr base)) ∧ μ.ι.blockOf aid = some (bk, base) ∧
        0 < n ∧ addr.toInt - base.toInt + n = (μ.size aid : Int) ∧
        (Equiv.Ops.blockPtr bk addr base).off.toNat + n = kk.size ∧
        (∀ i < n,
          (0 ≤ addr.toInt + i - base.toInt ∧ addr.toInt + i - base.toInt < 2 ^ 64) ∧
          Equiv.Ops.AccessOk s.mem ((Equiv.Ops.blockPtr bk addr base).add i) 1 1 (μ.size aid) false ∧
          μ.pad bk ((Equiv.Ops.blockPtr bk addr base).add i).off.toNat = false ∧
          (∀ p j as, LLVM2Lean.IR.Byte.frag p j as ∉
            s.mem.readBytes bk ((Equiv.Ops.blockPtr bk addr base).add i).off.toNat 1) ∧
          s.mem.check ((Equiv.Ops.blockPtr bk addr base).add i) 1 1 .read = .ok kk) ∧
        (LLVM2Lean.IR.PPtr.val (Equiv.Ops.blockPtr bk addr base)).addr? s.mem = some aa ∧
        s.mem.meta? bk = some kk ∧ s.mem.hiddenAt bk = false ∧ kk.live ≠ .dead ∧
        s.accessFree = true := by
  simp only [Equiv.Corr.globNamesD, List.mem_map] at hgn
  obtain ⟨vg, hvg, rfl⟩ := hgn
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hvg
  obtain ⟨pv, pl, hpv, hpl, hr⟩ := hG i vg hi
  have hdv : dv0 = DVALUE_Base (DVALUE_Pointer pv) := by
    have : Maps.lookup vg.g_ident genv = some dv0 := by simpa [Equiv.Sim.OpdF5.atomVal5] using hat
    rw [show Maps.lookup vg.g_ident genv = RM.find vg.g_ident genv from rfl, hpv] at this
    cases this; rfl
  subst hdv
  obtain ⟨aid, b, k, haid, hb, hk, hst, -, hks⟩ := (globalsLogInv_of_fixedKept hFK hGLog).1 vg hvg pv hpv
  obtain ⟨addr, pr⟩ := pv
  have hpr : pr = some [aid] := by
    simp only [Equiv.Bridge.VPtr.aid?] at haid; split at haid <;> simp_all
  subst hpr
  simp only at hb
  rcases hsrc with ⟨_, he, -⟩ | ⟨q', rfl, hac, hgp⟩ | ⟨-, ht, -⟩
  · cases he
  rotate_left
  · simp [Equiv.Whole.RelF3.dvPtrs] at ht
  rcases hac with ⟨h, -⟩ | ⟨a', h, -⟩ | ⟨a', aid', b', base', h, hb', rfl, -⟩
  · cases h
  · cases h
  cases h
  rw [hb] at hb'; cases hb'
  obtain ⟨a2, aid2, b2, base2, k2, he2, hb2, hk2, hkind, hlive, hhid, hpad⟩ := hgp _ _ rfl
  cases he2
  rw [hb] at hb2; cases hb2
  rw [hk] at hk2; cases hk2
  have hpos : 0 < k.size := by
    have hok := List.all_eq_true.1 (Equiv.Whole.InF5Facts.f5frD?_globalOk hD) vg hvg
    simp only [Equiv.Corr.globalOkD5, Bool.and_eq_true] at hok
    have := Equiv.Sim.MemF5Helpers.memTyD5_storeSize_pos hok.1.1.1.2
    omega
  have hnf : ∀ o q j as, s.mem.byteAt b o ≠ .frag q j as := by
    intro o q j as hf
    have h1 := (hNF b o q j as hf).1 i pl hpl
    cases hr with
    | alloc _ _ _ _ hb3 => rw [hb] at hb3; cases hb3; exact h1 rfl
  obtain ⟨aa, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := global_str_facts (μ := μ) (s := s) (addr := addr)
    (hinv.rel.inj.1 _ _ _ hb) hk hlive hhid hkind hpad hks hpos (hBS.align_pos hb hk)
    (hinv.wf.fits hk) hnf hA
  exact ⟨addr, aid, b, addr, aa, k, k.size, rfl, rfl, hb, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
end PutsHelpers

/-- **(c) `puts(@g)`, F5** (`RelF4.call_step4_puts` at `InF5D`/`InF5L`, over F5's machine and
`R_F5`). -/
theorem call_step5_puts (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc)
    (Rq : VPos → List Req)
    (hC : CorrWith ws q m) {fr : Bool} (hD : Equiv.Corr.f5frD? fr q = true) (hL : Equiv.Corr.bodyL5? fr m = true ∧ Equiv.Corr.sigL5? m = true)
    {μ : MemMap} {x : VPos} {w : FnWit} {d : VDef} {cv : SegV} {cl : SegL}
    (hH : HeadF1 q ws m F genv w d cv cl) (hS : SegAt F cv x)
    (hG : GlobalsInv μ q genv cl.s0) (hGLog : GlueF4.GlobalsLogInv μ q genv cl.s0.mem)
    (hLib : LibTable q F genv)
    (hM : MidBlockF5Os q μ F m o genv w d (Equiv.Corr.deadF4 q d) cv cl (OracleFrom (S5 q F) Rq o x)
      (InvF4 μ (Equiv.Corr.argvOf d) x cl) (some x))
    (hRq : Rq x = [])
    (id : instr_id) (dt : dtyp)
    (args : List ((dtyp × exp dtyp) × List param_attr)) (anns : List (annotation dtyp))
    (obs : List (operand_bundle dtyp)) (md : Equiv.Corr.VMd) (rest' : code dtyp)
    (hcode : x.top.code =
      ((id, .INSTR_Call (dt, .EXP_Ident (.ID_Global (Equiv.FragX.nm "puts"))) args anns obs), md) :: rest')
    (hf : Equiv.FragX.nm "puts" ∈ Equiv.Corr.declNamesD q) :
    StepF5Lib F m o q (R_F5 q ws m F genv o Rq) μ x cv cl := by
  open Equiv.Whole.RelF4 Equiv.Sim.Instr in
  letI : Who := Who.main
  have hH' := hH
  obtain ⟨hfn, hd, hwf, hR, hbm, hty, hT⟩ := hH'
  obtain ⟨lb, b, isp, isr, ρ, s, ⟨vb, sc0, pre, rest, st, hb, hvb, hcur, hsc, hcode0, hins, hCR, hE, hV,
    hFV, hFL, hMF, hGL, hAd, hPd, hInv, hrun, hfuel, hpos, hRoots, hActs, hLGx, hCG, hTr⟩, hos⟩ := hM
  obtain ⟨hpc, hpcode, hpt, hpst⟩ := hpos x rfl
  have hrest : rest = ((id, .INSTR_Call (dt, .EXP_Ident (.ID_Global (Equiv.FragX.nm "puts"))) args anns obs), md) :: rest' :=
    hpcode.symm.trans hcode
  subst hrest
  have hW : Func.wf m cl.fn = .ok () := by
    obtain ⟨d', w', hd', hw', -, hW⟩ := Equiv.Whole.Scope.of_corrWith hC hfn
    exact hW
  have hfacts := LLVM2Lean.IR.Block.wf_facts (LLVM2Lean.IR.Func.wf_block hW hb)
  have hw0 := hfacts.insts
  have hCR0 := hCR
  cases hCR0 with
  | @cons _ _ _ _ _ ic isr2 hI _ hCR2 =>
  rw [hins] at hw0
  obtain ⟨-, hw1⟩ := Equiv.Sim.CodeCall.wfList_append hw0
  obtain ⟨hwc, -⟩ := wfList_cons hw1
  have hI0 := hI
  cases hI0 with
  | @call _ _ _ _ _ _ _ c hCRel =>
  have hmem := (Equiv.Whole.Scope.vblockOf_mem hvb).1
  have hdm : d ∈ q.m_definitions := List.mem_of_getElem? hd
  have hci : ((id, INSTR_Call (dt, .EXP_Ident (.ID_Global (Equiv.FragX.nm "puts"))) args anns obs), md) ∈ vb.blk_code := by
    rw [hcode0]; simp
  have hcall := Equiv.Whole.InF5Facts.callOkD5_of_f5frD hD hdm hmem hci ⟨_, _, _, _, rfl⟩
  obtain ⟨sN, hfe, hcno, hcal, hcty, hAR, hobs, hcc, hccs, hfaR, hrs, hmdv, hmd, htail⟩ := hCRel
  injection hfe with hfe; injection hfe with hfe; injection hfe with hfe
  subst hobs
  by_cases hx : GlueF4.ExcusedL4 o cl
  · exact .inr (.inr (.inl hx))
  have h0 : ∀ n, o.env n = 0 := by
    intro n; exact Classical.byContradiction fun hn => hx (.inr ⟨n, hn⟩)
  -- the callee is the declaration `puts`
  obtain ⟨dI, dc, hcE, hdI, hdn⟩ : ∃ dI dc, c.callee = .external dI ∧ m.decls[dI]? = some dc ∧
      string.ofString dc.name = string.ofString "puts" := by
    clear hAR hrs hcty hcno
    generalize c.callee = ce at hcal ⊢
    cases hcal with
    | @defined g fn hg hnm =>
      exfalso
      obtain ⟨dfg, -, -, -, -, -, hdgm, hnmg, -⟩ :=
        Equiv.Whole.CallGlue.callee_defn hC hT hg (Equiv.Whole.InF5Facts.inF5D_hA hD)
      have hdef : Equiv.FragX.nm "puts" ∈ Equiv.Corr.defNamesD q :=
        List.mem_map.2 ⟨dfg, hdgm, by rw [hnmg, hnm, ← hfe]; rfl⟩
      have h2 := (List.nodup_append.1 (Equiv.Whole.InF5Facts.f5frD?_nodup hD)).1
      exact (List.nodup_append.1 h2).2.2 _ hf _ hdef rfl
    | external hd hn => exact ⟨_, _, rfl, hd, hn.trans hfe.symm⟩
    | intrinsic hi =>
      exfalso
      have h0 : Equiv.Corr.memIntr? (string.ofString "puts") = none := by decide +kernel
      rw [← hfe, h0] at hi; cases hi
  -- the declaration's facts
  have hname : dc.name = "puts" := Equiv.Corr.ofString_inj hdn
  obtain ⟨vd, hvd, hrel⟩ := hC.decl_at hdI
  have hvdm : vd ∈ q.m_declarations := (List.mem_filter.1 hvd).1
  have hpin : Equiv.Corr.pinnedFn? dc.name = some .puts := by rw [hname]; rfl
  have hbi : dc.builtin? = some .puts := hrel.builtin hpin
  have hdty : dc.ty = LLVM2Lean.IR.Libc.Fn.puts.ty := hrel.ty_eq hpin
  have hdok := List.all_eq_true.1 (Equiv.Whole.InF5Facts.f5frD?_declOk hD) vd hvdm
  simp only [Equiv.Corr.declOkD, Bool.and_eq_true] at hdok
  obtain ⟨⟨⟨⟨⟨-, hpa1⟩, hpa2⟩, hinert⟩, -⟩, -⟩ := hdok
  have hplain := LibIOPlainF4.declRel_plain hrel hinert
  have hlsE : vd.dc_param_attrs.2.all List.isEmpty = true := by
    rw [List.all_eq_true] at hpa2 ⊢
    intro l hl
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hl
    have hit : i < dc.ty.params.length := Nat.lt_of_lt_of_le hi hrel.2.2.1.2.1
    have hr := hrel.2.2.1.1 i _ (List.getElem?_eq_getElem hit)
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some] at hr
    rw [Equiv.Sim.CallF4.pattr_immarg_nil hr (hpa2 _ hl)]; rfl
  have hpaE : ∀ a ∈ dc.paramAttrs, a = {} := by
    have := hrel.2.2.1.all_empty hlsE
    simpa [List.all_eq_true] using this
  have hraE : dc.retAttrs = {} := by
    have h := hrel.2.1
    rw [List.isEmpty_iff.1 hpa1] at h
    exact h.nil_eq
  -- the call's facts (as `CallF4.call_sim4`)
  obtain ⟨hops, hsh⟩ := Equiv.Sim.Instr.Inst.wf_ok hwc
  have hparts := Equiv.Whole.InF5Facts.callOkD5_parts hcall
  have hlibA := hparts.libArgs
  have hFa := hparts.argsOk
  have hann := hparts.annsOk
  have hann' := Equiv.Sim.CallF3.anns_tail_of_D3 anns hann
  have hnmD : ∀ y ∈ Equiv.Corr.deadF4 q d,
      args.any (fun ((_, e), _) => Equiv.Corr.mentionsD y e) = false := by
    intro y hy
    have h := Equiv.Whole.InF5Facts.noDead_of_f5frD hD hdm hy hmem
    simp only [Equiv.Corr.blockMentionsD, Bool.or_eq_false_iff, List.any_eq_false] at h
    have h2 := h.1.2 _ hci
    cases hh : args.any (fun ((_, e), _) => Equiv.Corr.mentionsD y e)
    · rfl
    · exact absurd (by simp only [Equiv.Corr.instrMentionsD]; rw [Bool.or_eq_true]; exact .inr hh) h2
  have hARm := argsRel_mask hnmD hAR
  have hpa0 : args.all (fun p => p.2.isEmpty) = true := by
    refine Equiv.Sim.CallF4.args_immarg_nil hAR ?_
    rw [List.all_eq_true] at hFa ⊢
    intro p hp'
    have := hFa p hp'
    simp only [Bool.and_eq_true] at this
    exact this.2
  have hxa : ∀ p ∈ args, Equiv.Sim.InstrF3.NotArgv (Equiv.Corr.argvOf d) p.1.2 := by
    intro p hp y hy
    have h0 := Equiv.Corr.instr_not_mentions_argv (Equiv.Whole.InF5Facts.argvUnusedD_of_f5frD hD hdm) hy hmem hci
    simp only [Equiv.Corr.instrMentionsD, Bool.or_eq_false_iff, List.any_eq_false] at h0
    exact Equiv.Corr.not_ident_of_mentionsD (by simpa using h0.2 p hp)
  have hpo : ∀ p ∈ args, Equiv.Corr.opdPtrOkD p.1 = true := by
    intro p hp
    have h := Equiv.Whole.InF5Facts.ptrConstOkD_of_f5frD hD hdm
    simp only [Equiv.Corr.ptrConstOkD, List.all_eq_true, Bool.and_eq_true] at h
    have h2 := (h vb hmem).1.2 _ hci
    simp only [Equiv.Corr.instrOpdsD, List.all_eq_true, List.mem_map] at h2
    exact h2 _ ⟨p, hp, rfl⟩
  -- `GlobalOpd m` at the arguments: `callOkD4`'s typed F4 atoms
  have hgo : ∀ p ∈ args, Equiv.Sim.InstrF4Mem.GlobalOpd m p.1.2 := fun p hp =>
    Equiv.Whole.InF5Facts.globalOpd_walk5 hC hD hH hvb hcode0 p.1
      (by simp only [Equiv.Corr.instrOpdsD]; exact List.mem_map_of_mem hp)
  have hLL : Equiv.Sim.LocalsLive4.LocalsLive4 μ s.mem (Equiv.Corr.argvOf d) (locals st) ρ := by
    have := localsLive4_of_liveF4 hInv.1
    rwa [hpst] at this
  have hFt : args.all (fun p => Equiv.Corr.tatomD5 (Equiv.Corr.globNamesD q) p.1 && Equiv.Corr.opdPtrOkD p.1) = true := by
    rw [List.all_eq_true] at hFa ⊢
    intro p hp'
    have := hFa p hp'
    simp only [Bool.and_eq_true] at this ⊢
    exact ⟨this.1, hpo p hp'⟩
  have hc : ∀ a ∈ c.args, Opd.check m _ a.val a.ty = .ok () := fun a ha =>
    hops (a.val, a.ty) (by simp [LLVM2Lean.IR.Inst.opdTys, LLVM2Lean.IR.Call.opdTys]; exact .inr ⟨a, ha, rfl, rfl⟩)
  obtain ⟨dvs, vsL, hvs, hl1, hl2, hp⟩ :=
    Equiv.Sim.CallF5.args_sim5 (o := o) hE hLL hGL hMF.inv.wf.nonnull hARm hFt hgo hxa hc
  obtain ⟨hpa, hat, hlen⟩ := Equiv.Sim.Call.ArgsRel.attrs hAR hpa0
  have hra0 : ann_ret_attributes anns = [] := Equiv.Sim.Call.ann_ret_attributes_tail anns hann'
  have hfa : ann_fun_attributes anns = [] := Equiv.Sim.Call.ann_fun_attributes_tail anns hann'
  have hattrs : c.attrs = {} := by
    rw [hfa] at hfaR; exact Equiv.Corr.FnAttrRel.nil_call_eq hfaR
  have hra : (ann_ret_attributes anns).isEmpty = true := by simp [hra0]
  rw [hra0] at hrs
  have hrattrs : c.retAttrs = {} := hrs.nil_eq.1
  have hmt : c.tail ≠ .musttail := htail ▸ Equiv.Sim.Call.tailTr_ne_musttail anns hann'
  have hfty : dc.ty = c.fty := by
    simp only [LLVM2Lean.IR.Inst.shapeOk, LLVM2Lean.IR.Call.shapeOk, hcE, hdI, FVM.FrontendKit.req] at hsh
    cases hne : (dc.ty == c.fty)
    · simp [hne, Bind.bind, Except.bind] at hsh
    · exact beq_iff_eq.1 hne
  have hva : c.fty.varargs = false := by rw [← hfty, hdty]; rfl
  have hcty' := hcty
  unfold Equiv.Corr.CallTyRel at hcty'
  rw [hva] at hcty'
  simp only [Bool.false_eq_true, ↓reduceIte] at hcty'
  obtain ⟨htyr, hpar⟩ := hcty'
  -- the single `ptr` argument
  have hpars : c.args.map (·.ty) = [.ptr 0] := by rw [← hpar, ← hfty, hdty]; rfl
  obtain ⟨a0, ha0, ha0t⟩ : ∃ a0, c.args = [a0] ∧ a0.ty = .ptr 0 := by
    cases hca : c.args with
    | nil => rw [hca] at hpars; cases hpars
    | cons a0 t =>
      rw [hca] at hpars
      cases t with
      | nil => exact ⟨a0, rfl, by simpa using hpars⟩
      | cons _ _ => simp at hpars
  have hal : args.length = 1 := by rw [← hlen, ha0]; rfl
  obtain ⟨p0, rfl⟩ : ∃ p0, args = [p0] := by
    match args, hal with
    | [p0], _ => exact ⟨p0, rfl⟩
  obtain ⟨dv0, rfl⟩ : ∃ dv0, dvs = [dv0] := by
    match dvs, hl1 with
    | [dv0], _ => exact ⟨dv0, rfl⟩
  obtain ⟨w0, rfl⟩ : ∃ w0, vsL = [w0] := by
    rw [ha0] at hl2
    match vsL, hl2 with
    | [w0], _ => exact ⟨w0, rfl⟩
  obtain ⟨hev0, hT0, hV0, hpl0, hO0, hat0, hps0, hsrc0⟩ := hp 0 p0 a0 dv0 w0 rfl (by rw [ha0]; rfl) rfl rfl
  -- Vellvm: `puts`'s library entry, bound at `fv`
  obtain ⟨hFV0, hgst, hgs0⟩ := hFV
  have hmemL : (Vellvm.Syntax.LLVMAst.raw_id.Name (string.ofString "puts"),
      Vellvm.Semantics.Libraries.puts_denotation) ∈
      Vellvm.Semantics.Libraries.library_functions q.m_declarations := by
    unfold Vellvm.Semantics.Libraries.library_functions
    refine List.mem_filter.2 ⟨List.mem_cons.2 (.inl (Prod.ext (by decide +kernel) rfl)), ?_⟩
    refine List.any_eq_true.2 ⟨_, hf, ?_⟩
    simp only [decide_eq_true_eq]; rfl
  obtain ⟨fv, hfvg, hlk⟩ := hLib _ hmemL
  have hfv : Maps.lookup (Vellvm.Syntax.LLVMAst.raw_id.Name (string.ofString "puts")) (globals st) = some fv := by
    show RM.find _ (globals st) = _
    rw [hgst]; exact hfvg
  -- GAP(puts-string): the string read by `puts(@g)`. Three cases:
  -- (i) the argument is a pointer into the block of an allocation `aid` (`@g`'s, `libArgsOkD`)
  -- whose bytes from it, up to and including the first zero, are `i8`s readable on LLVM2Lean's side
  -- (`MemInv` at `@g`'s initialised, unpadded, fragment-free block; `RunHypF4.PutsDefined` for the
  -- bytes); (ii) the segment is excused (`ExcusedV4`: `PutsPoisonV`, D-0049, or F3's `Bad`);
  -- (iii) UB on both sides inside the call (`GlueF4.CallUb4`, StepF4's alternative 8): no zero within
  -- `@g`'s object (an unterminated global, or its last zero overwritten), so Vellvm's `i8` load past
  -- the object in `i8_str_index` is UB (`Read_byte`/`access_allowed`) and LLVM2Lean's `readCStr` is
  -- `Mem.ub`. Not `StepF3G`'s alternative 2: its runners need not have
  -- the call-UB law.
  have hstr3 : (∃ (addr : Z) (aid : N) (bk : LLVM2Lean.IR.BlockId) (base : Z) (xs : List (BitVec 8))
      (aa : BitVec 64) (kk : LLVM2Lean.IR.BlockMeta),
      dv0 = DVALUE_Base (DVALUE_Pointer (addr, some [aid])) ∧
      w0 = .ptr (.val (Equiv.Ops.blockPtr bk addr base)) ∧ μ.ι.blockOf aid = some (bk, base) ∧
      (∀ y ∈ xs, y ≠ 0#8) ∧
      (∀ i ≤ xs.length,
        (0 ≤ addr.toInt + i - base.toInt ∧ addr.toInt + i - base.toInt < 2 ^ 64) ∧
        Equiv.Ops.AccessOk s.mem ((Equiv.Ops.blockPtr bk addr base).add i) 1 1 (μ.size aid) false ∧
        μ.pad bk ((Equiv.Ops.blockPtr bk addr base).add i).off.toNat = false ∧
        (∀ p j as, LLVM2Lean.IR.Byte.frag p j as ∉
          s.mem.readBytes bk ((Equiv.Ops.blockPtr bk addr base).add i).off.toNat 1) ∧
        s.mem.loadU (.int 8) (.val ((Equiv.Ops.blockPtr bk addr base).add i)) 1 =
          .ok (.int 8 (.val ((xs ++ [0#8]).getD i 0#8)))) ∧
      (LLVM2Lean.IR.PPtr.val (Equiv.Ops.blockPtr bk addr base)).addr? s.mem = some aa ∧
      s.mem.meta? bk = some kk ∧ s.mem.hiddenAt bk = false ∧
      s.mem.check (Equiv.Ops.blockPtr bk addr base) 1 1 .read = .ok kk ∧ kk.live ≠ .dead ∧
      xs.length ≤ kk.size ∧ s.accessFree = true) ∨
      Equiv.Whole.GlueF5Step.ExcusedV5 q F x cv ∨ PutsStrNoZero μ s st dv0 w0 := by
    -- `hstrF` (proved, `puts_global_arg`): the argument is `@g` (`libArgsOkD`), its value is the base
    -- pointer of `@g`'s block (`GlobalsInv`, `ArgSrc4`'s `AddrCase4`, `GlobalsLog`), its object has
    -- `n > 0` bytes, the same on both sides (`μ.size aid = kk.size`, global-size
    -- agreement), and each of them is a covered `i8` access (`AccessOk` with `kk.align > 0` by
    -- `BlockSane4`, no padding by `GlobalPtr`, no fragment by `NoFrag4` at a global's block, the read
    -- check), and the read passes `s`'s actions (`PlainActs`, `accessFree`).
    have hstrF : ∃ (addr : Z) (aid : N) (bk : LLVM2Lean.IR.BlockId) (base : Z) (aa : BitVec 64)
        (kk : LLVM2Lean.IR.BlockMeta) (n : Nat),
        dv0 = DVALUE_Base (DVALUE_Pointer (addr, some [aid])) ∧
        w0 = .ptr (.val (Equiv.Ops.blockPtr bk addr base)) ∧ μ.ι.blockOf aid = some (bk, base) ∧
        0 < n ∧ addr.toInt - base.toInt + n = (μ.size aid : Int) ∧
        (Equiv.Ops.blockPtr bk addr base).off.toNat + n = kk.size ∧
        (∀ i < n,
          (0 ≤ addr.toInt + i - base.toInt ∧ addr.toInt + i - base.toInt < 2 ^ 64) ∧
          Equiv.Ops.AccessOk s.mem ((Equiv.Ops.blockPtr bk addr base).add i) 1 1 (μ.size aid) false ∧
          μ.pad bk ((Equiv.Ops.blockPtr bk addr base).add i).off.toNat = false ∧
          (∀ p j as, LLVM2Lean.IR.Byte.frag p j as ∉
            s.mem.readBytes bk ((Equiv.Ops.blockPtr bk addr base).add i).off.toNat 1) ∧
          s.mem.check ((Equiv.Ops.blockPtr bk addr base).add i) 1 1 .read = .ok kk) ∧
        (LLVM2Lean.IR.PPtr.val (Equiv.Ops.blockPtr bk addr base)).addr? s.mem = some aa ∧
        s.mem.meta? bk = some kk ∧ s.mem.hiddenAt bk = false ∧ kk.live ≠ .dead ∧
        s.accessFree = true := by
      have hlibA' : Equiv.Corr.libArgsOkD (Equiv.Corr.declNamesD q) (Equiv.Corr.globNamesD q)
          (Equiv.FragX.nm "puts") [p0.1.2] = true := by simpa using hlibA
      obtain ⟨g, hge, hgn⟩ := puts_arg_global hf hlibA'
      have hat0' := hat0
      rw [hge] at hat0'
      rw [hge] at hsrc0
      exact puts_global_arg5 hD hG hGLog hInv.2.2.1 hInv.2.2.2.1 hMF.inv hInv.2.2.2.2.2
        hFL.2.2.2.2.2.1 hgn hat0' hsrc0
    obtain ⟨addr, aid, bk, base, aa, kk, n, rfl, rfl, hι, hn0, hvsz, hksz, hbyte, haa, hkk, hhid,
      hkl, hpass⟩ := hstrF
    have hck0 : s.mem.check (Equiv.Ops.blockPtr bk addr base) 1 1 .read = .ok kk := by
      have := (hbyte 0 hn0).2.2.2.2
      rwa [LLVM2Lean.IR.Ptr.add_zero] at this
    rcases Equiv.Whole.PutsStrF4.puts_string_cases F μ st s.mem hMF.inv.rel addr aid bk base hι kk n
        hbyte with ⟨xs, hl, hnz, hP⟩ | ⟨k, hk, hj, dk, hdk, hbad⟩ | ⟨xs, hl, hnz, hLd, hP⟩
    · exact .inl ⟨addr, aid, bk, base, xs, aa, kk, rfl, rfl, hι, hnz, hP, haa, hkk, hhid, hck0, hkl,
        by omega, hpass⟩
    · -- (ii) a non-`i8` byte before any zero: `PutsPoisonV` at `x` itself (D-0049)
      refine .inr (.inl ⟨x, .refl x, hS, .inr (.inr (.inr (.inl ?_)))⟩)
      have hat0' : Equiv.Sim.OpdF5.atomVal5 (locals x.st) (globals x.st) (some p0.1.1) p0.1.2 =
          some (DVALUE_Base (DVALUE_Pointer (addr, some [aid]))) := by
        rw [hpst, hgst]; exact hat0
      refine ⟨id, dt, _, p0.1.1, p0.1.2, p0.2, anns, _, md, rest', fv, (addr, some [aid]), k, dk,
        hcode, Equiv.Whole.PutsStrF4.evalTo_global (hpst ▸ hfv), hlk,
        fun r _ kk' => Equiv.Sim.OpdF5.VRun_atom5 r _ _ kk' _ _ hat0', ?_, ?_, hbad⟩
      · intro j hjk; rw [hpst]; exact hj j hjk
      · rw [hpst]; exact hdk
    · exact .inr (.inr ⟨addr, aid, bk, base, xs, aa, kk, rfl, rfl, hι, hnz, hLd, by omega,
        fun i hi => hP i (by omega), haa, hkk, hhid, hck0, hkl, by omega, hpass⟩)
  -- (tail-hide): a `tail` call is only in a function without `alloca`
  have htfe : c.tail = .tail → LLVM2Lean.IR.TopFrameEmpty s.mem := by
    intro ht
    have hha : Equiv.Corr.hasAllocaD d = false := by
      rcases Equiv.Corr.tail_ok3 hann with h | ⟨_, h⟩ | h
      · rw [← htail, h] at ht; cases ht
      · exact h
      · rw [← htail, h] at ht; cases ht
    have hhl : Equiv.Corr.hasAllocaL cl.fn = false := by
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hblk⟩ := hR
      cases h : Equiv.Corr.hasAllocaL cl.fn
      · rfl
      · rw [Equiv.Corr.hasAllocaL_le hblk h] at hha; cases hha
    exact hFL.2.2.2.2.2.2 cl.fn hfn hhl
  obtain ⟨cE, cfty, cargs, cat, crat, ctk, cmd, ccc⟩ := c
  simp only at hcE hattrs hrattrs hmd hccs ha0 hfty hva hmt htfe
  subst hcE hattrs hrattrs hmd hccs ha0
  have hpaB : dc.paramAttrs.all (· == {}) = true := List.all_eq_true.2 fun a ha => by simp [hpaE a ha]
  have hev : ∀ p ∈ [a0].zip [w0],
      (p.1.val.eval ρ : M Val).run o s = .ret [] (.ok p.2, s) ∧ LibCallL4.PlainVAt o s p.2 := by
    intro p hp
    simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_singleton] at hp
    subst hp
    exact ⟨Equiv.Sim.CallF4.evalsTo_run hev0, hpl0⟩
  have hLc : ∀ X : CallTarget → M LLVM2Lean.IR.Ret, ∃ kL : LLVM2Lean.IR.Ret → St →
      FVM.T Event (Except Outcome ((Label × Env) ⊕ LLVM2Lean.IR.Ret) × St),
      (blockStep (stepI {} m (GlueF4.declFix m X) cl.f cl.fn lb ρ
        (fun v => instsB {} m (GlueF4.declFix m X) cl.f cl.fn lb b.term (ρ.push v) isr2)
        (.call ⟨.external dI, cfty, [a0], {}, {}, ctk, {}, none⟩))).run o s =
        Equiv.Sim.Call.thenK ((Module.call {} m ⟨.decl dI, [w0],
          [a0].map (·.ty), {}⟩).run o s) kL ∧
      ∀ (w : Val) (s₂ : St), LibCallL4.PlainVAt o s₂ w → (ctk = .tail → LLVM2Lean.IR.TopFrameEmpty s₂.mem) →
        kL (.ret w) s₂ = (blockStep (instsB {} m (GlueF4.declFix m X) cl.f cl.fn lb b.term (ρ.push w) isr2)).run o s₂ := by
    intro X
    exact LibCallL4.blockStep_declCall_k hdI hfty hva hat hpaB hraE hplain.returnsTwice hmt
      (fun ht => ⟨Equiv.Whole.InF5Facts.hcb_of_InF5L hL hfn, htfe ht⟩) rfl hev
  -- LLVM2Lean: `puts`'s run
  -- every live action of `s` is kinds-free (`hK`): `ActsF4`'s `PlainActs`
  have hK : s.acts.all (·.kindsFree) = true := Equiv.Ops.HeapSite.hK_of_plain hActs.1
  have hint : Vellvm.Semantics.IntrinsicsDefinitions.lookup_intrinsic (string.ofString "puts") = none := by
    decide +kernel
  rcases hstr3 with ⟨addr, aid, bk, base, xs, aa, kk, rfl, rfl, hι, hnz, hacc, hpa', hkk, hhid, hck, hkl,
    hsz, hpass⟩ | hxv | hnzc
  rotate_left
  · exact .inl hxv
  · -- (iii) no zero within `@g`'s object: UB on both sides inside the call (`GlueF4.CallUb4`, StepF4's
    -- alternative 8). Vellvm: the `i8` load past the object in `i8_str_index` is UB
    -- (`Puts.puts_callUbSpec_past`), reached under `CallUbLaw`; LLVM2Lean: `readCStr` past the block
    -- is UB (`PutsUbF4L.puts_call_past`: call lift with `readCStr_ub_of_loads`).
    obtain ⟨addr, aid, bk, base, xs, aa, kk, rfl, rfl, hι, hnz, hlv, hend, hlL, haa, hkk, hhid, hck,
      hkl, hszk, hpass⟩ := hnzc
    have hdvsU : [p0].mapM (fun p => Equiv.Sim.OpdF5.atomVal5 (locals st) (globals st) (some p.1.1) p.1.2) =
        some [DVALUE_Base (DVALUE_Pointer (addr, some [aid]))] := by rw [hgst]; exact hvs
    obtain ⟨msg, hcus⟩ := Equiv.Whole.LibIOF4.Puts.puts_callUbSpec_past F fv hlk hT.1 dt p0.1.1
      (anns_cconv anns) μ s.mem st hMF.inv.rel addr aid bk base hι (xs.map (fun y : BitVec 8 => Equiv.Bridge.Int.ofBV 8 y))
      (fun y hy => by
        obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
        exact Equiv.Whole.LibIOF4.Puts.ne_zero_eq z (hnz z hz))
      hlv (by rw [List.length_map]; exact hend)
    obtain ⟨msg', s', hL⟩ := Equiv.Whole.PutsUbF4L.puts_call_past m dI dc (Equiv.Ops.blockPtr bk addr base)
      xs ([a0].map (·.ty)) {} o s hdI hbi (replaces_puts m) hplain.meet_empty hpaE hK aa haa hMF.inv.wf kk
      hkk hck hkl hnz hlL hszk
    refine .inr (.inr (.inr ⟨msg, msg', s', ?_, ?_⟩))
    · intro T O r hr _ _ hcu k
      refine (hV r hr k).trans ?_
      rw [bind_bind, denote_code_cons, bind_bind]
      refine (Equiv.Sim.CallF5.VRun_call_to_event5 r id dt (string.ofString "puts") [p0] anns md cv.va hint
        hpa hfa _ st _ fv hdvsU hfv).trans ?_
      exact hcu _ _ st _ (by rw [hr]; exact hcus)
    · intro X
      obtain ⟨kL, hkL, -⟩ := hLc X
      rw [hrun X]
      show (blockStep (stepI {} m (GlueF4.declFix m X) cl.f cl.fn lb ρ _ _)).run o s = _
      rw [hkL, hL]
      rfl
  -- both sides of `puts` on the string (`LibIOPutsPlainF4.puts_agree`)
  let bsV : List Vellvm.Semantics.VellvmIntegers.int8 :=
    xs.map (fun y : BitVec 8 => Equiv.Bridge.Int.ofBV 8 y) ++ [Vellvm.Numeric.Integers.repr 8 10]
  have hagree := fun {T O : Type} (r : Runner T O) (K : dvalue ⊕ dvalue → CFGtop T) =>
    Equiv.Whole.LibIOPutsPlainF4.puts_agree r (anns_cconv anns) dt p0.1.1 K μ st s.mem hMF.inv addr aid
      bk base hι xs hnz hacc m dI dc aa ([a0].map (·.ty)) {} o s rfl h0 hdI hbi (replaces_puts m)
      hplain.meet_empty hpaE hK (Equiv.Whole.InF5Facts.mayRunThreads_F5 hC hD) hpa' kk hkk hhid hck hkl hsz hpass hos
  obtain ⟨s', hs', hm', hac', hav', hat', haf', had'⟩ :=
    (hagree (VRunner (mcfg_ctx F) Unit) (fun _ => Ret ())).2
  -- Vellvm: the call instruction up to its call event, `puts`'s output, and the call's write
  have hdvs : [p0].mapM (fun p => Equiv.Sim.OpdF5.atomVal5 (locals st) (globals st) (some p.1.1) p.1.2) =
      some [DVALUE_Base (DVALUE_Pointer (addr, some [aid]))] := by rw [hgst]; exact hvs
  let v8 : dvalue := DVALUE_Base (DVALUE_I 8 (Vellvm.Numeric.Integers.zero 8))
  let kV : exc ⊕ dvalue → CFGtop (block_id ⊕ dvalue) := fun y =>
    ITree.bind (Equiv.Sim.Call.callPost id dt anns md y) (fun _ => ITree.bind (denote_code rest' cv.va)
      (fun _ => denote_terminator vb.blk_term))
  have hVc : ∀ {T O : Type} (r : Runner T O), @Eq (CallE ~> CFGtop) r.ctx (mcfg_ctx F) → LibCallLaw r →
      ∀ k : block_id ⊕ dvalue → CFGtop T,
      TauTo (r.run (ITree.bind cv.seg k) cv.st)
        (r.run (Vis (.inl1 (Call dt (anns_cconv anns) fv [(p0.1.1, DVALUE_Base (DVALUE_Pointer (addr, some [aid])))]))
          (fun y => ITree.bind (kV y) k)) st) ∧
      ∃ k' : Unit → MCFGbot O,
        TauTo (r.run (Vis (.inl1 (Call dt (anns_cconv anns) fv [(p0.1.1, DVALUE_Base (DVALUE_Pointer (addr, some [aid])))]))
          (fun y => ITree.bind (kV y) k)) st) (Vis (.inl1 (IO_stdout bsV)) k') ∧
        TauTo (k' ()) (r.run (ITree.bind (kV (.inr v8)) k) st) := by
    intro T O r hr hlaw k
    refine ⟨(hV r hr k).trans ?_, ?_⟩
    · rw [bind_bind, denote_code_cons, bind_bind]
      refine (Equiv.Sim.CallF5.VRun_call_to_event5 r id dt (string.ofString "puts") [p0] anns md cv.va hint
        hpa hfa _ st _ fv hdvs hfv).trans (.of_eq ?_)
      simp only [kV, bind_bind]; rfl
    · refine hlaw _ _ st _ (.inr v8) st ?_
      rw [hr]; exact puts_spec F fv hlk hT.1 dt p0.1.1 (anns_cconv anns) addr aid bsV st fun r K => (hagree r K).1
  have hpw : Equiv.Sim.InstrF2.PlainV (.int 32 (.val (BitVec.ofNat 32 1))) :=
    fun what _ => by
      unfold checkAttrsAll
      simp [ValMd.applyPoison, checkDeref, show ({} : ParamAttrs).unchecked = none from rfl, ValMd.applyLeaf]
      intro h; exact absurd rfl h
  have hfuel' : Equiv.Whole.RelF1.nCalls rest' < cl.fuel := by
    have hfn := Equiv.Whole.RelF1.nCalls_call [] rest' id dt
      (EXP_Ident (ID_Global (Equiv.FragX.nm "puts"))) [p0] anns [] md
    simp only [List.nil_append] at hfn
    omega
  have hrc := Equiv.Whole.LibIOF4.Puts.readCStr_of_loads s.mem (Equiv.Ops.blockPtr bk addr base) xs hnz
    (fun i hi => (hacc i hi).2.2.2.2) kk hkk hhid hck hkl hsz
  have htick : FVM.HasTicks.tick s' .int = FVM.HasTicks.tick s .int :=
    puts_call_tick5 m dI dc (Equiv.Ops.blockPtr bk addr base) aa ([a0].map (·.ty)) {} o s s' _ _ _ h0 hdI hbi
      (replaces_puts m) hplain.meet_empty hpaE hK (Equiv.Whole.InF5Facts.mayRunThreads_F5 hC hD) hpa' hrc
      hpass hos hs'
  -- F5's run machine: the `puts` call as one `LibCallStep.io` at a library head
  have hstep : S5 q F x ⟨{ x.top with code := rest' }, x.callers, Equiv.Sim.Call.callWrite id v8 st, x.log⟩ := by
    have hNL : ¬ GlueF4.NoLibHead q x := fun h => by
      have := (h _ _ hcode).2
      rw [GlueF4.libIO?_puts hf] at this
      cases this
    obtain ⟨xtop, xcs, xst, xlog⟩ := x
    simp only at hpst hcode
    subst hpst
    refine S5.of_lib (GlueF4.LibCallStep.io xtop _ rest' xcs xst xst
      (Equiv.Sim.Call.callWrite id v8 xst) xlog dt (anns_cconv anns) fv
      [(p0.1.1, DVALUE_Base (DVALUE_Pointer (addr, some [aid])))] (Equiv.Sim.Call.callPost id dt anns md) _
      bsV hcode ?_
      (by simp only [GlueF4.libIntr?]; decide +kernel) hlk (.inl rfl)) hNL (by cases id <;> rfl)
    intro T O r hr hlaw k
    refine ⟨(Equiv.Sim.CallF5.VRun_call_to_event5 r id dt (string.ofString "puts") [p0] anns md xtop.va hint
        hpa hfa _ xst _ fv hdvs hfv), ?_⟩
    obtain ⟨k', h1, h2⟩ := hlaw _ _ xst _ (.inr v8) xst (by
      rw [hr]; exact puts_spec F fv hlk hT.1 dt p0.1.1 (anns_cconv anns) addr aid bsV xst fun r K => (hagree r K).1)
    exact ⟨k', h1, h2.trans (Equiv.Sim.Call.VRun_call_post r id dt anns md hfa hra hmdv k xst v8)⟩
  have htr' : OracleFrom (S5 q F) Rq o
      ⟨{ x.top with code := rest' }, x.callers, Equiv.Sim.Call.callWrite id v8 st, x.log⟩
      (FVM.HasTicks.tick s' .int) := by
    have h1 := Equiv.Whole.RelF5.oracleFrom_step hTr hstep
    rw [hRq] at h1
    rw [htick]; simpa using h1
  refine .inr (.inl ⟨dt, anns_cconv anns, fv, [(p0.1.1, DVALUE_Base (DVALUE_Pointer (addr, some [aid])))], kV, st, st,
    Vellvm.Semantics.Libraries.puts_denotation,
    bsV, v8, dI, dc,
    [Val.ptr (.val (Equiv.Ops.blockPtr bk addr base))], [a0].map (·.ty), {},
    .int 32 (.val (BitVec.ofNat 32 1)), s, s',
    fun X => Classical.choose (hLc X), hVc, hlk, .inl rfl, hdI, .inl hbi, ?_, ?_, μ,
    ⟨{ x.top with code := rest' }, x.callers, Equiv.Sim.Call.callWrite id v8 st, x.log⟩,
    Equiv.Bridge.MemMap.Le.refl μ, ?_, rfl, Equiv.Whole.RunHypF3.LogExt.refl _,
    Equiv.Whole.RelF1.nCalls rest', hfuel', ?_⟩)
  · intro X
    rw [hrun X, Equiv.Whole.GlueF1.thenL_eq_thenK]
    exact (Classical.choose_spec (hLc X)).1
  · exact hs'
  · exact S5s.single hstep
  · -- the resumed pair: `R_F5` mid-block after the call, the result slot dead (D-0019)
    have hpost : ∀ {T O : Type} (r : Runner T O), @Eq (CallE ~> CFGtop) r.ctx (mcfg_ctx F) →
        ∀ k : block_id ⊕ dvalue → CFGtop T,
        TauTo (r.run (ITree.bind (kV (.inr v8)) k) st)
          (r.run (ITree.bind (ITree.bind (denote_code rest' cv.va) (fun _ => denote_terminator vb.blk_term)) k)
            (Equiv.Sim.Call.callWrite id v8 st)) := by
      intro T O r _ k
      simp only [kV, bind_bind]
      exact Equiv.Sim.Call.VRun_call_post r id dt anns md hfa hra hmdv _ st v8
    have hdead : ∀ x', id = .IId x' → x' ∈ Equiv.Corr.deadF4 q d := by
      intro x' hid
      subst hid
      refine List.mem_flatMap.2 ⟨vb, hmem, List.mem_filterMap.2 ⟨_, hci, ?_⟩⟩
      have hc : (Equiv.Corr.declNamesD q).contains (Equiv.FragX.nm "puts") = true :=
        List.contains_iff_mem.2 hf
      simp only [hc, Bool.and_true]
      rw [ite_cond_eq_true _ _ (by decide +kernel)]
    have hx : ∀ x', id = .IId x' → x' ∉ (sc0 ++ Equiv.Corr.codeSlots pre).filterMap _root_.id := by
      intro x' hid
      subst hid
      have hNall := Equiv.Whole.Scope.scope_nodup hR hW hsc
      rw [hcode0] at hNall
      have h := hNall
      simp only [Equiv.Corr.codeSlots, List.map_append, List.map_cons, List.filterMap_append] at h ⊢
      exact Equiv.Whole.RelF1.nodup_mid_notMem (by simpa [Equiv.Corr.slotOf, List.append_assoc] using h)
    have hGK : GlueF4.GlobsKept s.mem s'.mem := by
      rw [hm']; exact GlueF4.GlobsKept.refl _
    have hFK : Equiv.Whole.GlueF3.FixedKept s.mem s'.mem := by
      rw [hm']; exact Equiv.Whole.GlueF3.FixedKept.refl _
    refine ⟨⟨hS.1, hS.2.1, fun r hr k => ?_⟩, d, w, hH, hG, hGLog, hLib, Or.inr ?_⟩
    · rw [hpt, ← hS.2.1]
      exact hpost r hr k
    refine ⟨lb, b, isp ++ [.call ⟨.external dI, cfty, [a0], {}, {}, ctk, {}, none⟩], isr2,
      ρ.push (.int 32 (.val (BitVec.ofNat 32 1))), s', ⟨vb, sc0,
      pre ++ [((id, INSTR_Call (dt, EXP_Ident (ID_Global (Equiv.FragX.nm "puts"))) [p0] anns []), md)], rest',
      Equiv.Sim.Call.callWrite id v8 st,
      hb, hvb, hcur, hsc, by rw [hcode0]; simp, by rw [hins]; simp, ?_, ?_, hpost, ?_,
      Equiv.Whole.RelF3.framesF3_resume hFL ⟨hav', hac', hat', by rw [hm']⟩ (haf'.trans hFL.2.2.2.2.2.1), ?_,
      globalsLive4_resume hGL (Equiv.Bridge.MemMap.Le.refl μ) hFK hGK (by rw [had']), by rw [had']; exact hAd,
      hPd, ⟨?_, ?_, ?_, ?_, ?_, by rw [hm']; exact hInv.2.2.2.2.2⟩, fun X => ?_, Nat.le_refl _, ?_⟩, ?hosL⟩
    case hosL =>
      -- `puts` keeps the OS state: the module makes no system call (`noOsCalls_of_setting5`, C2)
      exact Equiv.Whole.RelF4.os_of_run (Module.call_keepsOs {} m (noOsCalls_of_setting5 hC hD hL.1) _) hs' hos
    · simpa [Equiv.Corr.codeSlots, List.append_assoc] using hCR2
    · rw [Equiv.Whole.RelF1.locals_callWrite]
      have hE' := EnvRel.push_none (t := cfty.ret)
        (w := .int 32 (.val (BitVec.ofNat 32 1))) hE
      cases id with
      | IId x' =>
        have hmx : (Equiv.Corr.deadF4 q d).contains x' = true := List.contains_iff_mem.2 (hdead x' rfl)
        have := envRel_add_notin v8 hE' (by
          simp only [List.filterMap_append, List.filterMap_cons, List.filterMap_nil, List.append_nil,
            List.mem_append, not_or]
          exact ⟨not_mem_maskSc (hx x' rfl), by simp⟩)
        simpa [Equiv.Corr.codeSlots, List.append_assoc, Array.append_assoc, Equiv.Corr.slotOf,
          Inst.resultTy, maskSc, hdead x' rfl] using this
      | IVoid n =>
        simpa [Equiv.Corr.codeSlots, List.append_assoc, Array.append_assoc, Equiv.Corr.slotOf,
          Inst.resultTy, maskSc] using hE'
    · exact ⟨by cases id <;> exact hFV0, by cases id <;> exact hgst, hgs0⟩
    · rw [hm']; cases id <;> exact hMF
    · rw [hm']
      refine liveF4_resume (v := v8) hInv.1 (Equiv.Bridge.MemMap.Le.refl μ) ?_ rfl rfl rfl
        (Equiv.Whole.RunHypF3.LogExt.refl _) (Equiv.Whole.GlueF3.StackKept.refl _)
        (Equiv.Whole.GlueF3.FixedKept.refl _) (GlueF4.GlobsKept.refl _) rfl
        hInv.1.1.2.2.2 hInv.1.2.1 hInv.1.2.2.2.2.2 hInv.1.2.2.2.2.1 hInv.1.2.2.1
      intro i u hu
      simp only [Equiv.Whole.RelF1.locals_callWrite] at hu
      rw [hpst]
      cases id with
      | IId x' =>
        simp only [Equiv.Sim.RMLaw.lookup_add] at hu
        split at hu
        · exact .inr (Option.some.inj hu).symm
        · exact .inl hu
      | IVoid _ => exact .inl hu
    · rw [hm']; exact hInv.2.1
    · rw [hm']; exact hInv.2.2.1
    · rw [hm', Equiv.Whole.RelF1.locals_callWrite, ← hpst]
      cases id with
      | IId x' =>
        intro b o q' j as hf
        obtain ⟨hG0, hL0⟩ := hInv.2.2.2.1 b o q' j as hf
        refine ⟨hG0, fun y u hy hey p hp => ?_⟩
        rw [Equiv.Sim.RMLaw.lookup_add] at hy
        split at hy
        · cases hy; simp only [v8] at hp; cases hp
        · exact hL0 y u hy hey p hp
      | IVoid _ => exact hInv.2.2.2.1
    · rw [hm']; exact hInv.2.2.2.2.1
    · exact (Classical.choose_spec (hLc X)).2 _ s' (LibCallL4.plainVAt_of hpw o s')
        (fun ht => hm' ▸ htfe ht)
    · refine ⟨fun x2 hx2 => ?_, ?_,
        ⟨hac' ▸ hActs.1, Equiv.Ops.HeapSite.liveMarks_mono hActs.2 hac' (by rw [hm']; exact Nat.le_refl _)⟩,
        ?_, by rw [hm']; exact hCG, htr'⟩
      · cases hx2
        exact ⟨hpc, rfl, hpt, rfl⟩
      · -- puts-roots: closed by `rootsF4_push_nonptr` (an `i32` result is no root)
        have hsc : ∀ c, sc0 ++ Equiv.Corr.codeSlots (pre ++ [((id, c), md)]) =
            (sc0 ++ Equiv.Corr.codeSlots pre) ++ [Equiv.Corr.slotOf id] := fun c => by
          simp [Equiv.Corr.codeSlots, List.append_assoc]
        rw [hsc]
        refine rootsF4_push_nonptr hRoots (fun _ h => by cases h) (fun i => ?_) hm' hac'
        rw [Equiv.Whole.RelF1.locals_callWrite]
        cases id with
        | IId x' =>
          simp only [Equiv.Corr.slotOf, Option.some.injEq, lvF4, Equiv.Sim.RMLaw.lookup_add]
          by_cases h : x' = i
          · simp only [h, if_true, v8]
          · simp only [h, if_false]
        | IVoid _ => simp [Equiv.Corr.slotOf]
      · -- puts-loglocals: `LocalsInLogG`/`MemInLogG` after `puts` (the new local is an
        -- `i32`, the log, globals and Vellvm memory unchanged; closed by `inLogG_of`)
        intro x2 hx2
        cases hx2
        refine inLogG_of (hLGx x rfl) rfl (by rw [← hpst]; cases id <;> rfl)
          (by rw [← hpst]; cases id <;> rfl) fun i u hu _ => ?_
        rw [Equiv.Whole.RelF1.locals_callWrite] at hu
        rw [hpst]
        cases id with
        | IId x' =>
          rw [Equiv.Sim.RMLaw.lookup_add] at hu
          split at hu
          · cases hu; exact .inr rfl
          · exact .inl hu
        | IVoid _ => exact .inl hu

/-- **(c) A call of a declaration, F5** (`RelF4.call_step4_lib`): `puts` or `putchar`. -/
theorem call_step5_lib (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc)
    (Rq : VPos → List Req)
    (hC : CorrWith ws q m) {fr : Bool} (hD : Equiv.Corr.f5frD? fr q = true) (hL : Equiv.Corr.bodyL5? fr m = true ∧ Equiv.Corr.sigL5? m = true)
    {μ : MemMap} {x : VPos} {w : FnWit} {d : VDef} {cv : SegV} {cl : SegL}
    (hH : HeadF1 q ws m F genv w d cv cl) (hS : SegAt F cv x)
    (hG : GlobalsInv μ q genv cl.s0) (hGLog : GlueF4.GlobalsLogInv μ q genv cl.s0.mem)
    (hLib : LibTable q F genv)
    (hM : MidBlockF5Os q μ F m o genv w d (Equiv.Corr.deadF4 q d) cv cl (OracleFrom (S5 q F) Rq o x)
      (InvF4 μ (Equiv.Corr.argvOf d) x cl) (some x))
    (hRq : Rq x = [])
    (id : instr_id) (dt : dtyp) (f : function_id)
    (args : List ((dtyp × exp dtyp) × List param_attr)) (anns : List (annotation dtyp))
    (obs : List (operand_bundle dtyp)) (md : Equiv.Corr.VMd) (rest' : code dtyp)
    (hcode : x.top.code =
      ((id, .INSTR_Call (dt, .EXP_Ident (.ID_Global f)) args anns obs), md) :: rest')
    (hni : Vellvm.Semantics.IntrinsicsDefinitions.intrinsic_exp
      (.EXP_Ident (.ID_Global f) : exp dtyp) = none)
    (hf : f ∈ Equiv.Corr.declNamesD q) :
    StepF5Lib F m o q (R_F5 q ws m F genv o Rq) μ x cv cl := by
  rcases Equiv.Whole.InF5Facts.libName_of_decl5 hD hf hni with rfl | rfl
  · exact call_step5_puts q ws m F genv o Rq hC hD hL hH hS hG hGLog hLib hM hRq id dt args anns obs md
      rest' hcode hf
  · exact call_step5_putchar q ws m F genv o Rq hC hD hL hH hS hG hGLog hLib hM hRq id dt args anns obs md
      rest' hcode hf

section TermJump5
open Equiv.Corr (mentionsD mentionsDL atomD5 atomD5L)
open Equiv.Sim.TermF5 (atomValT5 phiVals5)
open Equiv.Sim.OpdF5 (atomVal5 atomVal5L)
open Equiv.Whole.RelF3 (dvPtrs dvAids)
open Equiv.Sim.LocalsLive4 (GlobalPtr)

/-- `RelF4.phiVals4_mem` over `phiVals5`. -/
theorem phiVals5_mem (l : Vellvm.Semantics.Handlers.local_env)
    (genv : Vellvm.Semantics.Handlers.Global.global_env) (f : block_id) :
    ∀ (ps : List ((local_id × phi dtyp) × List (metadata dtyp))) (vs : List (local_id × dvalue)),
    phiVals5 l genv f ps = some vs → ∀ iv ∈ vs, ∃ fm dt args md k e,
      ((iv.1, Phi fm dt args), md) ∈ ps ∧ (k, e) ∈ args ∧ atomValT5 l genv (some dt) e = some iv.2
  | [], vs, h, iv, hiv => by cases h; cases hiv
  | ((id, Phi fm dt args), md) :: ps, vs, h, iv, hiv => by
    unfold phiVals5 at h
    split at h
    · rename_i op hop
      split at h
      · rename_i v vs' hv hvs
        cases h
        rcases List.mem_cons.1 hiv with rfl | hiv
        · obtain ⟨k, hk⟩ := Equiv.Whole.RelF3.assoc_mem _ _ _ hop
          exact ⟨fm, dt, args, md, k, op, List.mem_cons_self .., hk, hv⟩
        · obtain ⟨fm', dt', args', md', k, e, hm, hk, he⟩ := phiVals5_mem l genv f ps vs' hvs iv hiv
          exact ⟨fm', dt', args', md', k, e, List.mem_cons_of_mem _ hm, hk, he⟩
      · cases h
    · cases h

/-- `RelF4.phiVals4_fst` over `phiVals5`. -/
theorem phiVals5_fst (l : Vellvm.Semantics.Handlers.local_env)
    (genv : Vellvm.Semantics.Handlers.Global.global_env) (f : block_id) :
    ∀ (ps : Equiv.Corr.VPhis) (vs : List (local_id × dvalue)), phiVals5 l genv f ps = some vs →
      vs.map Prod.fst = Equiv.Corr.phiIds ps
  | [], vs, h => by cases h; rfl
  | ((id, Phi fm dt args), md) :: ps, vs, h => by
    unfold phiVals5 at h
    split at h
    · split at h
      · rename_i v vs' _ hvs
        cases h
        simp [Equiv.Corr.phiIds, phiVals5_fst l genv f ps vs' hvs]
      · cases h
    · cases h

/-- `RelF4.phiVals4_getElem` over `phiVals5`. -/
theorem phiVals5_getElem (l : Vellvm.Semantics.Handlers.local_env)
    (genv : Vellvm.Semantics.Handlers.Global.global_env) (f : block_id) :
    ∀ (ps : Equiv.Corr.VPhis) (vs : List (local_id × dvalue)), phiVals5 l genv f ps = some vs →
      ∀ (i : Nat) x fm dt args md, ps[i]? = some ((x, Phi fm dt args), md) →
      ∃ e v, Vellvm.Utils.Assoc.assoc f args = some e ∧ vs[i]? = some (x, v) ∧
        atomValT5 l genv (some dt) e = some v
  | [], vs, h, i, _, _, _, _, _, hi => by simp at hi
  | ((id, Phi fm dt args), md) :: ps, vs, h, i, x, fm', dt', args', md', hi => by
    unfold phiVals5 at h
    split at h
    · rename_i op hop
      split at h
      · rename_i v vs' hv hvs
        cases h
        cases i with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq, phi.Phi.injEq] at hi
          obtain ⟨⟨rfl, rfl, rfl, rfl⟩, rfl⟩ := hi
          exact ⟨op, v, hop, rfl, hv⟩
        | succ i =>
          simp only [List.getElem?_cons_succ] at hi ⊢
          exact phiVals5_getElem l genv f ps vs' hvs i x fm' dt' args' md' hi
      · cases h
    · cases h

/-- `RelF4.ptr_of_phis4` over `phiVals5`: a pointer leaf of a φ-extended local is `null`'s, a source
local's, or a leaf of the genv value of a global in `gl` named anywhere in the φ operand (`hat`,
`atomD5`); `hgl` gives such a leaf the property `P`. -/
theorem ptr_of_phis5 {P : Equiv.Bridge.VPtr → Prop} {gl : List global_id}
    {l : Vellvm.Semantics.Handlers.local_env}
    {genv : Vellvm.Semantics.Handlers.Global.global_env} {f : block_id}
    {ps : List ((local_id × phi dtyp) × List (metadata dtyp))} {vs : List (local_id × dvalue)}
    (hφ : phiVals5 l genv f ps = some vs)
    (hat : ∀ i fm dt args md, ((i, Phi fm dt args), md) ∈ ps → ∀ a ∈ args, atomD5 gl a.2 = true)
    (hgl : ∀ g gv, g ∈ gl → Maps.lookup g genv = some gv → ∀ p ∈ dvPtrs gv, P p)
    {i : raw_id} {v : dvalue} (hv : Maps.lookup i (addAll l vs) = some v) :
    Maps.lookup i l = some v ∨ ∀ p ∈ dvPtrs v, p.2 = some [] ∨ P p ∨
      ∃ y v' fm dt args md k e, ((i, Phi fm dt args), md) ∈ ps ∧ (k, e) ∈ args ∧
        mentionsD y e = true ∧ Maps.lookup y l = some v' ∧ p ∈ dvPtrs v' := by
  rcases Equiv.Whole.RelF3.lookup_addAll_cases i v vs l hv with hm | hl
  · obtain ⟨fm, dt, args, md, k, e, hps, hk, he⟩ := phiVals5_mem l genv f ps vs hφ (i, v) hm
    refine .inr fun p hp => ?_
    rcases ptrOrigin_atomVal5 l genv (some dt) e v (hat i fm dt args md hps (k, e) hk) he p hp with
      h | ⟨g, gv, hg, hlk, hp'⟩ | ⟨y, v', hy, hl, hp'⟩
    · exact .inl h
    · exact .inr (.inl (hgl g gv hg hlk p hp'))
    · exact .inr (.inr ⟨y, v', fm, dt, args, md, k, e, hps, hk, hy, hl, hp'⟩)
  · exact .inl hl

/-- **`LiveF4` across an F5 jump** (`RelF4.liveF4_jump` with `phiVals5`): a φ value's pointer leaf
is `null`'s, a source local's, or a leaf of a global's genv value (`hgl`, from `GlobalsLive4`),
whose block is `global`/`const`, alive, visible and unpadded (`GlobalPtr`). -/
theorem liveF4_jump5 {μ : MemMap} {ex : Option local_id} {x x' : VPos} {ρ' : Env} {ρ : Env}
    {mem : Mem} {gl : List global_id} {genv : Vellvm.Semantics.Handlers.Global.global_env}
    {f : block_id}
    {ps : List ((local_id × phi dtyp) × List (metadata dtyp))} {vs : List (local_id × dvalue)}
    (hL : Equiv.Whole.RelF4.LiveF4 μ ex x ρ mem) (hφ : phiVals5 (locals x.st) genv f ps = some vs)
    (hat : ∀ i fm dt args md, ((i, Phi fm dt args), md) ∈ ps → ∀ a ∈ args, atomD5 gl a.2 = true)
    (hgl : ∀ g gv, g ∈ gl → Maps.lookup g genv = some gv → ∀ p ∈ dvPtrs gv, GlobalPtr μ mem p)
    (hxa : ∀ y, ex = some y → ∀ i fm dt args md, ((i, Phi fm dt args), md) ∈ ps →
      ∀ a ∈ args, mentionsD y a.2 = false)
    (hN : ∀ u ∈ ρ'.toList, Equiv.Whole.RelF3.valNoprov u = false)
    (hlog : x'.log = x.log) (hst : locals x'.st = addAll (locals x.st) vs) :
    Equiv.Whole.RelF4.LiveF4 μ ex x' ρ' mem := by
  obtain ⟨⟨hL0, -, hL1, hLM⟩, hSL, hHL, hAO, hPG, hAI⟩ := hL
  refine ⟨⟨fun i v hv p hp => ?_, hN, fun i v hv aid ha => ?_, fun aid le h => hLM aid le (hlog ▸ h)⟩,
    fun aid b base k h1 h2 h3 => hlog ▸ hSL aid b base k h1 h2 h3,
    fun aid b base k fam h1 h2 h3 => hlog ▸ hHL aid b base k fam h1 h2 h3, fun i v hv hi aid ha hgc => ?_,
    hPG, ⟨hAI.1, hlog ▸ hAI.2.1, hlog ▸ hAI.2.2⟩⟩
  · rw [hst] at hv
    rcases ptr_of_phis5 hφ hat hgl hv with hv | h
    · exact hL0 i v hv p hp
    · rcases h p hp with h | hP | ⟨y, v', -, -, -, -, -, -, -, -, -, hl, hp'⟩
      · exact .inr h
      · obtain ⟨addr, aid, -, -, -, rfl, -⟩ := hP; exact .inl ⟨aid, rfl⟩
      · exact hL0 y v' hl p hp'
  · rw [hst] at hv
    rw [hlog]
    rcases ptr_of_phis5 hφ hat hgl hv with hv | h
    · exact (hL1 i v hv aid ha).imp_right (Or.imp_left (Equiv.Whole.RelF4.heapAid_of_log hlog))
    · obtain ⟨p, hp, hpa⟩ := Equiv.Whole.LiveBridgeF3.mem_dvPtrs_of_mem_dvAids ha
      rcases h p hp with h | hP | ⟨y, v', -, -, -, -, -, -, -, -, -, hl, hp'⟩
      · rw [hpa] at h; cases h
      · obtain ⟨addr, aid', b, base, k, rfl, hb, hk, hkind, -⟩ := hP
        obtain rfl : aid' = aid := by simpa using hpa
        exact .inl ⟨b, base, k, hb, hk, hkind⟩
      · exact (hL1 y v' hl aid (Equiv.Whole.LiveBridgeF3.mem_dvAids_of_mem_dvPtrs hpa hp')).imp_right
          (Or.imp_left (Equiv.Whole.RelF4.heapAid_of_log hlog))
  · rw [hst] at hv
    rcases ptr_of_phis5 hφ hat hgl hv with hv | h
    · exact hAO i v hv hi aid ha hgc
    · obtain ⟨p, hp, hpa⟩ := Equiv.Whole.LiveBridgeF3.mem_dvPtrs_of_mem_dvAids ha
      rcases h p hp with h | hP | ⟨y, v', fm, dt, args, md, k, e, hps, hk, hy, hl, hp'⟩
      · rw [hpa] at h; cases h
      · obtain ⟨addr, aid', b, base, k, rfl, hb, hk, -, hlv, hh, hpad⟩ := hP
        obtain rfl : aid' = aid := by simpa using hpa
        exact ⟨b, base, k, hb, hk, hlv, hh, hpad⟩
      · refine hAO y v' hl (fun hey => ?_) aid
          (Equiv.Whole.LiveBridgeF3.mem_dvAids_of_mem_dvPtrs hpa hp') hgc
        have := hxa y hey i fm dt args md hps (k, e) hk
        rw [hy] at this; cases this

/-- **`LocalsInLogG`/`MemInLogG` across an F5 jump** (`RelF4.localsInLogG_jump` with `phiVals5`):
the φs write locals only, from a source local's value (not `argv`'s: `hxa`), `null`'s or a leaf of
a global's genv value (`hgl`); memory, globals and the log are unchanged. -/
theorem localsInLogG_jump5 {q : mcfg dtyp} {ex : Option local_id} {x x' : VPos}
    {gl : List global_id} {genv : Vellvm.Semantics.Handlers.Global.global_env} {f : block_id}
    {ps : List ((local_id × phi dtyp) × List (metadata dtyp))} {vs : List (local_id × dvalue)}
    (hLG : Equiv.Whole.RelF4.LocalsInLogG q x ex) (hMLG : GlueF4.MemInLogG q x)
    (hφ : phiVals5 (locals x.st) genv f ps = some vs)
    (hat : ∀ i fm dt args md, ((i, Phi fm dt args), md) ∈ ps → ∀ a ∈ args, atomD5 gl a.2 = true)
    (hgl : ∀ g gv, g ∈ gl → Maps.lookup g genv = some gv → ∀ p ∈ dvPtrs gv,
      ∀ aid ∈ dvAids (DVALUE_Base (DVALUE_Pointer p)), (GlueF4.logG q x aid).isSome = true)
    (hxa : ∀ y, ex = some y → ∀ i fm dt args md, ((i, Phi fm dt args), md) ∈ ps →
      ∀ a ∈ args, mentionsD y a.2 = false)
    (hlog : x'.log = x.log) (hglob : globals x'.st = globals x.st) (hmem : x'.st.1 = x.st.1)
    (hst : locals x'.st = addAll (locals x.st) vs) :
    Equiv.Whole.RelF4.LocalsInLogG q x' ex ∧ GlueF4.MemInLogG q x' := by
  have hL : GlueF4.logG q x' = GlueF4.logG q x := by
    funext aid; simp only [GlueF4.logG, GlueF4.globalLogE, hlog, hglob]
  refine ⟨fun i v hv hi aid ha => ?_, fun a mb aid0 hr h0 aid ha => ?_⟩
  · rw [hL]
    rw [hst] at hv
    obtain ⟨p, hp, hpa⟩ := Equiv.Whole.LiveBridgeF3.mem_dvPtrs_of_mem_dvAids ha
    rcases ptr_of_phis5 hφ hat hgl hv with hl | h
    · exact hLG i v hl hi aid ha
    · rcases h p hp with h | hP | ⟨y, v', fm, dt, args, md, k, e, hps, hk, hy, hl, hp'⟩
      · rw [hpa] at h; cases h
      · exact hP aid (by obtain ⟨a', o'⟩ := p; simp only at hpa; subst hpa
                         simp [dvAids, Equiv.Bridge.VPtr.aid?])
      · refine hLG y v' hl (fun hey => ?_) aid
          (Equiv.Whole.LiveBridgeF3.mem_dvAids_of_mem_dvPtrs hpa hp')
        have := hxa y hey i fm dt args md hps (k, e) hk
        rw [hy] at this; cases this
  · rw [hL] at h0 ⊢
    rw [hmem] at hr
    exact hMLG a mb aid0 hr h0 aid ha

/-- **`NoFrag4` across an F5 jump** (`RelF4.noFrag4_jump` with `phiVals5`): a φ value's pointer
into an allocation is a source local's (not `argv`'s: `hxa`) or a leaf of a global's genv value
(`hgl`), whose block is a global's in LLVM2Lean's address table. -/
theorem noFrag4_jump5 {μ : MemMap} {s : St} {ex : Option local_id}
    {l : Vellvm.Semantics.Handlers.local_env} {gl : List global_id}
    {genv : Vellvm.Semantics.Handlers.Global.global_env} {f : block_id}
    {ps : List ((local_id × phi dtyp) × List (metadata dtyp))} {vs : List (local_id × dvalue)}
    (hN : Equiv.Sim.InstrF4Mem.NoFrag4 μ s ex l) (hφ : phiVals5 l genv f ps = some vs)
    (hat : ∀ i fm dt args md, ((i, Phi fm dt args), md) ∈ ps → ∀ a ∈ args, atomD5 gl a.2 = true)
    (hgl : ∀ g gv, g ∈ gl → Maps.lookup g genv = some gv → ∀ p ∈ dvPtrs gv,
      ∀ addr aid b base, p = (addr, some [aid]) → μ.ι.blockOf aid = some (b, base) →
        ∃ (gi : Nat) (pl : LLVM2Lean.IR.Ptr), s.addrs.globals[gi]? = some pl ∧ pl.blk = b)
    (hxa : ∀ y, ex = some y → ∀ i fm dt args md, ((i, Phi fm dt args), md) ∈ ps →
      ∀ a ∈ args, mentionsD y a.2 = false) :
    Equiv.Sim.InstrF4Mem.NoFrag4 μ s ex (addAll l vs) := by
  intro b o q j as hf
  obtain ⟨h1, h2⟩ := hN b o q j as hf
  refine ⟨h1, fun y v hv hey p hp addr aid base hpe hb => ?_⟩
  rcases ptr_of_phis5 hφ hat hgl hv with hl | h
  · exact h2 y v hl hey p hp addr aid base hpe hb
  · rcases h p (Equiv.Whole.LiveBridgeF3.mem_dvPtrs_of_ptrIn hp) with
      h | hP | ⟨y', v', fm, dt, args, md, k, e, hps, hk, hy, hl', hp'⟩
    · rw [hpe] at h; cases h
    · obtain ⟨gi, pl, hpl, hblk⟩ := hP addr aid b base hpe hb
      exact absurd hblk (h1 gi pl hpl)
    · refine h2 y' v' hl' (fun hey' => ?_) p (Equiv.Whole.LiveBridgeF3.ptrIn_of_mem_dvPtrs hp')
        addr aid base hpe hb
      have := hxa y' hey' y fm dt args md hps (k, e) hk
      rw [hy] at this; cases this

end TermJump5

section TermRoots5
open Equiv.Sim.TermF5 (atomValT5 phiVals5)

/-- **`RootsF4` across an F5 jump** (`RelF4.rootsF4_jump` with `phiVals5`): inherited slots keep
their values, and a φ that defines a root copies a root local (`rootPhi_args`). -/
theorem rootsF4_jump5 {m : Module} {w : FnWit} {d : VDef} {fn : Func} (hR : Equiv.Corr.FuncRel m w d fn)
    {μ : MemMap} {s : St} {sc : Equiv.Corr.Scope} {dead : List local_id}
    {l : Vellvm.Semantics.Handlers.local_env} {genv : Vellvm.Semantics.Handlers.Global.global_env}
    {ρ ρ' : Env} {src : block_id} {k : Nat} {vbt : VBlock} {vs : List (local_id × dvalue)}
    (hvbt : vbt ∈ d.df_instrs.blks) (hlen : sc.length = ρ.size)
    (hn : (sc.filterMap id).Nodup)
    (hnd : ((sc.take k).filterMap id ++ Equiv.Corr.phiIds vbt.blk_phis).Nodup)
    (hφ : phiVals5 l genv src vbt.blk_phis = some vs)
    (hJ : Equiv.Sim.TermF4Edge.JumpSrc (Equiv.Whole.RelF4.maskSc dead sc) ρ src k vbt.blk_phis ρ')
    (hRoots : Equiv.Whole.RelF4.RootsF4 μ d sc l ρ s) :
    Equiv.Whole.RelF4.RootsF4 μ d (sc.take k ++ (Equiv.Corr.phiIds vbt.blk_phis).map some)
      (addAll l vs) ρ' s := by
  obtain ⟨ws, rfl, hwl, hsrc⟩ := hJ
  have hfst := phiVals5_fst l genv src _ vs hφ
  have hpn : (Equiv.Corr.phiIds vbt.blk_phis).Nodup := (List.nodup_append.1 hnd).2.1
  have htl : (sc.take k).length = min k ρ.size := by rw [List.length_take, hlen]
  intro x hx v q hv hq
  simp only [Equiv.Whole.RelF4.llF4] at hq
  cases hi : (sc.take k ++ (Equiv.Corr.phiIds vbt.blk_phis).map some).idxOf? (some x) with
  | none => rw [hi] at hq; cases hq
  | some n =>
    rw [hi] at hq
    have hsl := Equiv.Whole.RelF4.slot_of_idxOf? hi
    dsimp only at hq
    rw [LLVM2Lean.IR.Env.getElem?_jump] at hq
    by_cases hlt : n < (sc.take k).length
    · -- an inherited slot
      rw [List.getElem?_append_left hlt, List.getElem?_take] at hsl
      have hnk : n < k := by rw [List.length_take] at hlt; omega
      rw [if_pos hnk] at hsl
      rw [if_pos (by omega)] at hq
      have hxs : x ∉ Equiv.Corr.phiIds vbt.blk_phis := fun hm =>
        (List.nodup_append.1 hnd).2.2 x (List.mem_filterMap.2 ⟨some x, by
          rw [List.mem_iff_getElem?]; exact ⟨n, by rw [List.getElem?_take, if_pos hnk]; exact hsl⟩,
          rfl⟩) x hm rfl
      have hl : Maps.lookup x (addAll l vs) = Maps.lookup x l :=
        Equiv.Sim.Term.lookup_addAll_not x vs l (by rw [hfst]; exact hxs)
      have hv' : Equiv.Whole.RelF4.lvF4 l x = some v := by
        simpa only [Equiv.Whole.RelF4.lvF4, hl] using hv
      refine hRoots x hx v q hv' ?_
      simp only [Equiv.Whole.RelF4.llF4, Equiv.Whole.RelF4.idxOf?_of_slot hn hsl]; exact hq
    · -- a φ slot
      have hge : (sc.take k).length ≤ n := Nat.le_of_not_lt hlt
      rw [List.getElem?_append_right hge, List.getElem?_map] at hsl
      rw [if_neg (by omega)] at hq
      obtain ⟨j, hj⟩ : ∃ j, n - (sc.take k).length = j := ⟨_, rfl⟩
      have hj' : n - min k ρ.size = j := by rw [← hj, htl]
      rw [hj'] at hq
      rw [hj] at hsl
      cases hpj : (Equiv.Corr.phiIds vbt.blk_phis)[j]? with
      | none => rw [hpj] at hsl; cases hsl
      | some x' =>
        rw [hpj] at hsl
        simp only [Option.map_some, Option.some.injEq] at hsl
        subst hsl
        simp only [Equiv.Corr.phiIds, List.getElem?_map] at hpj
        cases hp : vbt.blk_phis[j]? with
        | none => rw [hp] at hpj; cases hpj
        | some p =>
          rw [hp] at hpj
          obtain ⟨⟨x0, ph⟩, md⟩ := p
          obtain ⟨fm, dt, args⟩ := ph
          simp only [Option.map_some, Option.some.injEq] at hpj
          subst hpj
          obtain ⟨e, v0, hae, hvj, hav⟩ := phiVals5_getElem l genv src _ vs hφ j x0 fm dt args md hp
          obtain ⟨kk, hke⟩ := Equiv.Whole.RelF3.assoc_mem _ _ _ hae
          have hpm : ((x0, Phi fm dt args), md) ∈ vbt.blk_phis := List.mem_of_getElem? hp
          obtain ⟨y, hye, hyr⟩ := Equiv.Whole.RelF4.rootPhi_args hR hvbt hpm hx _ hke
          simp only at hye; subst hye
          obtain ⟨lvl, hsy, hwj⟩ := hsrc j x0 fm dt args md y hp hae
          have hsy' := (Equiv.Whole.RelF4.maskSc_getElem? hsy).1
          have hlx : Maps.lookup x0 (addAll l vs) = Maps.lookup y l := by
            rw [Equiv.Sim.Term.lookup_addAll_mem x0 v0 vs l (by rw [hfst]; exact hpn)
              (List.mem_of_getElem? hvj)]
            simpa [atomValT5, Equiv.Sim.OpdF5.atomVal5, Equiv.Sim.InstrF3.atomVal3,
              Equiv.Sim.InstrF2.atomVal2, atomVal] using hav.symm
          have hv' : Equiv.Whole.RelF4.lvF4 l y = some v := by
            simpa only [Equiv.Whole.RelF4.lvF4, hlx] using hv
          refine hRoots y hyr v q hv' ?_
          simp only [Equiv.Whole.RelF4.llF4, Equiv.Whole.RelF4.idxOf?_of_slot hn hsy', ← hwj]
          exact hq

end TermRoots5

section TermRet5
open Equiv.Bridge (TyRel)
open Equiv.Ops (MemF3)
open Equiv.Whole.GlueF1
open Equiv.Whole.RunHypF3 (RunsTo)

/-- **`ret`, F5** (`RelF4.atTerm_ret4` over F5's machine): a block that returns `w` on LLVM2Lean's
side and `v` on Vellvm's makes `StepF5G`'s alternative 1, at `μ' = μ` and `y = x`; popping the frame
keeps the counter, so `RetK5`'s `OracleFrom` is `hO`. -/
theorem atTerm_ret5 {q : mcfg dtyp} {F : Vellvm.Utils.IntMaps.IntMap function_denotation}
    {m : Module} {o : Orc} {genv : rmap dvalue} {Rq : VPos → List Req}
    {R : MemMap → VPos → SegV → SegL → Prop}
    {μ : MemMap} {x : VPos} {cv : SegV} {cl : SegL} {ex : Option local_id}
    {st : FusedS} {ρ : Env} {s : St} {dt : dtyp} {v : dvalue} {w : Val}
    (hTy : TyRel cv.dt cl.fn.ty.ret) (hty : TyRel dt cl.fn.ty.ret)
    (hv : ValRel μ.ι dt v w)
    (hva : cl.fn.ty.varargs = false) (hnr : cl.fn.attrs.noreturn = false)
    (hpa : cl.fn.paramAttrs.all (· == {}) = true) (hra : cl.fn.retAttrs = {})
    (hV : ∀ {T O : Type} (r : Runner T O), @Eq (CallE ~> CFGtop) r.ctx (mcfg_ctx F) →
      ∀ k : block_id ⊕ dvalue → CFGtop T,
      TauTo (r.run (ITree.bind cv.seg k) cv.st) (r.run (k (.inr v)) st))
    (hruns : RunsTo F (denote_terminator x.top.term) x.st (.inr v) st)
    (hcode : x.top.code = [])
    (hFV : Equiv.Whole.RelF1.FramesV genv cv.s0 st) (hFL : Equiv.Whole.RelF3.FramesF3 m cl.f cl.s0 s)
    (hMF : MemF3 μ st.1 s.mem)
    (hInv : InvF4 μ ex x cl ρ s.mem) (hAd : s.addrs.globals = cl.s0.addrs.globals)
    (hMLG : GlueF4.MemInLogG q { x with st := st }) (hCG : GlueF4.ConstGlobals μ q genv s.mem)
    (hL : ∀ X, cl.run X = (haveI : Who := Who.main; blockStep (leaveB cl.fn ρ (.ret w))).run o s)
    (hO : OracleFrom (S5 q F) Rq o x (FVM.HasTicks.tick s .int))
    (hos : s.os.started = false) :
    StepF5 F m o q Rq R μ x cv cl := by
  letI : Who := Who.main
  obtain ⟨⟨fr, hfr⟩, hac, ⟨a, hxs⟩, hat, -, hAF, -⟩ := hFL
  obtain ⟨s', hlv, hm', h1, h2, h3, h4⟩ :=
    Equiv.Sim.L.leaveU_ret_F1 (fn := cl.fn) (o := o) (ρ := ρ) (v := w) hva hnr hpa hra hfr hac hxs
  have hp : s.mem.popFrame = .ok s'.mem := by
    rw [hm']; simp only [Mem.popFrame, hfr]
  have hs' : ((s.setMem s'.mem).setActive (s.setMem s'.mem).active.tail).setActs
      (s.setMem s'.mem).acts.tail = s' := by
    have hlv' := Equiv.Sim.L.run_leaveU_ret (fn := cl.fn) (ρ := ρ) (v := w) (o := o) hva hnr
      (Equiv.Sim.L.exitParams_plain _ _ hpa)
      (by rw [Func.outerWhy?_isSome, Equiv.Sim.L.retViol_plain _ _ hpa, hra]; rfl)
      (by rw [Equiv.Sim.L.capRestr_plain _ hpa]; rfl) hp
    rw [hlv'] at hlv
    exact (Prod.mk.inj (FVM.T.ret.inj hlv).2).2
  have hCK' : GlueF4.CalleeKeep4Os cl.s0 s' := by
    obtain ⟨hCb, hCa, hCg⟩ := hInv.2.2.2.2.1
    refine ⟨⟨fun b o' q' j as h => ?_, ?_, ?_⟩, fun _ => by rw [← hs']; exact hos⟩
    · apply hCb b o' q' j as
      have hby : s'.mem.byteAt b o' = s.mem.byteAt b o' := by
        have hp' := hp
        unfold LLVM2Lean.IR.Mem.popFrame at hp'; rw [hfr] at hp'
        simp only [Except.ok.injEq] at hp'; rw [← hp']
        simp [LLVM2Lean.IR.Mem.byteAt]
      simpa [StG.setMem, ← hby] using h
    · rw [← hs']; exact hAd
    · intro b k hk hg hl hh
      obtain ⟨k1, hk1, hkk, hl1, hh1⟩ := hCg b k hk hg hl hh
      have hnf : b ∉ fr.blks := by
        intro hb
        obtain ⟨k2, hk2, hst, -⟩ := hMF.inv.wf.owned fr (by rw [hfr]; simp) b hb
        have : k1 = k2 := by
          have := hk1; simp only [StG.setMem] at this; rw [this] at hk2; exact Option.some.inj hk2
        subst this; rw [hkk] at hst; rcases hg with hg | hg <;> rw [hg] at hst <;> cases hst
      refine ⟨k1, ?_, hkk, hl1, hh1⟩
      rw [LLVM2Lean.IR.Mem.meta?_popFrame hfr hp, show s.mem.meta? b = some k1 by simpa using hk1]
      simp [hnf]
  have hAF' : s'.accessFree = true := by
    rw [← hs']
    exact Equiv.Ops.accessFree_of_acts hAF rfl rfl fun a ha =>
      .inl (List.mem_of_mem_tail (show a ∈ s.acts.tail from ha))
  have hdt : dt = cv.dt := Equiv.Sim.Instr.TyRel.inj hty hTy
  subst hdt
  obtain ⟨hRF, hg1, hg0⟩ := hFV
  refine .inl (.inl ⟨v, w, st, s', μ, hV, hRF, ?_, fun X => ?_, ⟨h2, h3, h4.trans hat, h1⟩,
    Equiv.Bridge.MemMap.Le.refl μ, hv, fun fm hfs => ?_, ?_,
    Equiv.Whole.GlueF3.FixedKept.pop hInv.2.2.1 hfr hp, hCK', hAF', x, .refl x, rfl, hcode, hruns,
    Equiv.Whole.RunHypF3.LogExt.refl _, Equiv.Whole.RelF3.logMatch_popFrame hInv.1.1.2.2.2 hp,
    Equiv.Whole.RelF3.stackLogged_popFrame hInv.1.2.1 hp,
    Equiv.Whole.RelF3.alignInv_popFrame hInv.1.2.2.2.2.2 hp,
    ⟨⟨Equiv.Whole.RelF4.heapLogged_popFrame hInv.1.2.2.1 hp,
      fun v' st'' h => by obtain ⟨-, rfl⟩ := Equiv.Whole.RunHypF3Reach.RunsTo.det hruns h; exact hMLG,
      fun v' st'' h => by
        obtain ⟨-, rfl⟩ := Equiv.Whole.RunHypF3Reach.RunsTo.det hruns h
        rw [hg1]; exact GlueF4.constGlobals_popFrame hCG hp,
      GlueF4.blockSane4_popFrame hInv.2.2.2.2.2 hp⟩, by rw [← hs']; exact hO⟩⟩)
  · simp only [globals] at hg1 hg0; rw [hg1, hg0]
  · rw [hL X]
    simp only [leaveB, FVM.blockStep_lift_bind, FVM.blockStep_pure]
    rw [run_bind_ret hlv]; rfl
  · obtain ⟨σ', hpop, hI⟩ := Equiv.Ops.MemInv.pop hMF.inv hp
    have hσ := Equiv.Ops.runMemE_pop_ret _ _ hpop
    rw [Equiv.Whole.RelF3.vpop_memAfter hfs] at hσ
    cases hσ
    exact Equiv.Ops.MemF3.pop hMF hp (Equiv.Whole.RelF3.vpop_memAfter hfs) hI
  · exact Equiv.Whole.GlueF3.StackKept.pop hInv.2.1 hMF.inv.wf hfr hp

end TermRet5

/-- **(e) At the terminator, F5** (`RelF4.atTerm_step4` over F5's machine and `R_F5`): return, jump or UB.
A terminator reads no answer (`hRq`); the jump's successor is entered with the counter unchanged, so
`AtBlockF5` there carries `OracleFrom` from the successor's position (`oracleFrom_step` at `[]`). -/
theorem atTerm_step5 (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc)
    (Rq : VPos → List Req)
    (hC : CorrWith ws q m) (hD : Equiv.Corr.InF5D q) (hL : Equiv.Corr.InF5L m)
    {μ : MemMap} {x : VPos} {w : FnWit} {d : VDef} {cv : SegV} {cl : SegL}
    (hH : HeadF1 q ws m F genv w d cv cl)
    (hG : GlobalsInv μ q genv cl.s0) (hGLog : GlueF4.GlobalsLogInv μ q genv cl.s0.mem)
    (hLib : LibTable q F genv)
    (hA : AtTermF5 q μ F m o genv w d (Equiv.Corr.deadF4 q d) x cv cl (OracleFrom (S5 q F) Rq o x))
    (hRq : Rq x = []) :
    StepF5 F m o q Rq (R_F5 q ws m F genv o Rq) μ x cv cl := by
  letI : Who := Who.main
  obtain ⟨hf, hd, hw, hR, hbmap, hTy, hT⟩ := hH
  obtain ⟨lb, b, vb, sc0, st, ρ, s, hb, hvb, hcur, hsc, hE, hV, hFV, hFL, hMF, hGL4, hAd, hPd, hInv, hrun,
    hS, hpos, hRoots, hActs, hLGx, hMLG, hCG, hos, hO⟩ := hA
  obtain ⟨hpc, hpcode, hpt, hpst⟩ := hpos x rfl
  obtain ⟨d', w', hd', -, -, hW⟩ := Equiv.Whole.Scope.of_corrWith hC hf
  rw [hd] at hd'; cases hd'
  obtain ⟨vb', hvb', sc0', -, -, -, -, hsc', hterm⟩ := Equiv.Whole.Scope.blockRel_at hR hb
  rw [hvb] at hvb'; cases hvb'
  rw [hsc] at hsc'
  have e0 : sc0 = sc0' := List.append_cancel_right (Option.some.inj hsc')
  subst e0
  have hfacts := LLVM2Lean.IR.Block.wf_facts (LLVM2Lean.IR.Func.wf_block hW hb)
  have hmem := (Equiv.Whole.Scope.vblockOf_mem hvb).1
  have hdm : d ∈ q.m_definitions := List.mem_of_getElem? hd
  -- F5's fragment facts of `d`
  have hdef := Equiv.Whole.InF5Facts.defOkD5_of_f5frD hD hdm
  simp only [Equiv.Corr.defOkD5, Bool.and_eq_true] at hdef
  obtain ⟨⟨⟨⟨⟨⟨hpa0, hpa1⟩, hfa⟩, -⟩, hblks⟩, -⟩, -⟩ := hdef
  have hblk := List.all_eq_true.1 hblks
  have hok := hblk vb hmem
  have hokt : Equiv.Corr.termOkD5 (Equiv.Corr.globNamesD q) vb.blk_term.1.2 = true := by
    simp only [Equiv.Corr.blockOkD5, Bool.and_eq_true] at hok; simpa using hok.2.1
  have hφall : ∀ v ∈ d.df_instrs.blks,
      v.blk_phis.all (fun p => Equiv.Corr.phiOkD5 (Equiv.Corr.globNamesD q) p.1.2) = true := by
    intro v hv
    have h := hblk v hv
    simp only [Equiv.Corr.blockOkD5, Bool.and_eq_true, List.all_eq_true] at h ⊢
    intro y hy; exact (h.1.1 y hy).1
  have hpc0 := List.all_eq_true.1 (Equiv.Whole.InF5Facts.ptrConstOkD_of_f5frD hD hdm)
  have hφP : ∀ v ∈ d.df_instrs.blks, ∀ y fm t args md, ((y, Phi fm t args), md) ∈ v.blk_phis →
      ∀ a ∈ args, Equiv.Corr.opdPtrOkD (t, a.2) = true := by
    intro v hv y fm t args md hm a ha
    have h := hpc0 v hv
    simp only [Bool.and_eq_true, List.all_eq_true] at h
    have h1 := h.1.1 _ hm
    simp only [List.all_eq_true] at h1
    exact h1 a ha
  have hFP : (Equiv.Corr.termOpdsD vb.blk_term.1.2).all Equiv.Corr.opdPtrOkD = true := by
    have h := hpc0 vb hmem
    simp only [Bool.and_eq_true] at h
    exact h.2
  have hGl : ∀ g ∈ Equiv.Corr.globNamesD q, Equiv.Sim.InstrF4Mem.GlobalOpd m (EXP_Ident (ID_Global g)) :=
    fun g hg => Equiv.Sim.TermF4Edge.globalOpd_of_mem hC hg
  have hva := hR.va
  have hra := hR.retAttrs_empty (List.isEmpty_iff.1 hpa0)
  have hpa' : cl.fn.paramAttrs.all (· == {}) = true := by
    simpa [List.all_eq_true] using hR.paramAttrs_empty hpa1
  have hnr : cl.fn.attrs.noreturn = false := Equiv.Corr.inertAttrsL.noreturn (hR.attrs_inert hfa)
  have hLX : ∀ X, cl.run X =
      (blockStep (termB {} m (Module.call {} m) cl.f cl.fn ρ b.term)).run o s :=
    fun X => by rw [hrun X, Equiv.Whole.RelF1.termB_indep (Y := Module.call {} m) hterm]
  -- the terminator on the masked scope (D-0019)
  have hnd0 := Equiv.Whole.InF5Facts.noDead_term_phis5 hD hdm hmem
  have hterm' := Equiv.Whole.RelF4.termRel_mask hnd0.1 hnd0.2 hterm
  rcases Equiv.Sim.TermF5Edge.term_sim_edge5 (cfg := {}) (call := Module.call {} m) (f := cl.f)
      (iid := vb.blk_term.1.1) (md := vb.blk_term.2) (genv := genv) hE hterm' hokt hFP hφall hφP hGl
      hra hfacts.term o s hGL4
      (fun _ _ hp => Equiv.Sim.TermF3.ptrAddr_of_memRel hMF.inv.rel hMF.inv.wf.nonnull hp) with
    ⟨dt, v, xv, hty, hv, hV', hL'⟩ | ⟨hvt0, hvoid, hV', ht⟩ | ⟨msg, why, hV', hL'⟩ |
    ⟨tgt, vbt, jj, tb, vs', ρ'', hft, hlab, htb, hV', hL', hφ', hEnv, hN4, hedge, hJS⟩
  · -- ret
    refine atTerm_ret5 hTy hty hv hva hnr hpa' hra
      (fun r hr k => (hV r hr k).trans (hV' r k _ rfl hFV.2.1)) ?_ hpcode hFV hFL hMF
      hInv hAd (by rw [← hpst]; exact hMLG) hCG (fun X => (hLX X).trans hL') hO hos
    intro T O r hr k
    rw [hpt, hpst]
    exact hV' r k _ rfl hFV.2.1
  · -- ret void
    have hvt : vb.blk_term = ((vb.blk_term.1.1, TERM_Ret_void), vb.blk_term.2) := by
      rw [← hvt0]
    refine atTerm_ret5 hTy (hvoid ▸ Equiv.Bridge.TyRel.void) Equiv.Bridge.ValRel.none hva hnr hpa' hra
      (fun r hr k => (hV r hr k).trans ?_) ?_ hpcode hFV hFL hMF hInv hAd (by rw [← hpst]; exact hMLG) hCG
      (fun X => by rw [hrun X, ht]; rfl) hO hos
    · rw [hvt, VRun_term_ret_void]; exact .refl _
    · intro T O r hr k
      rw [hpt, hpst, hvt, VRun_term_ret_void]; exact .refl _
  · -- UB in the terminator
    exact .inl (.inr (.inl ⟨msg, why, s, fun r hr _ _ k => (hV r hr k).trans (hV' r k _ rfl),
      fun X => (hLX X).trans hL'⟩))
  · -- jump: an `S5` step (`VStep.jump`), `R_F5` at the target's entry with the same `μ` and counter
    obtain ⟨tt, htt, hne, -, -, -, p, hp, hdom⟩ := LLVM2Lean.IR.Edge.wf_ok hedge
    have htt' : cl.fn.blocks[jj.target]? = some tt := htt
    rw [htb] at htt'; cases htt'
    have hvbt : Equiv.Whole.Scope.vblockOf w d jj.target = some vbt := by
      simp [Equiv.Whole.Scope.vblockOf, hlab, hft]
    have hid : vbt.blk_id = tgt := by simpa [Equiv.Corr.findBlock] using List.find?_some hft
    obtain ⟨vb2, hvb2, hsc2⟩ := Equiv.Whole.Scope.jump_scope hR hW hsc htb hp hdom
    rw [hvbt] at hvb2; cases hvb2
    obtain ⟨vb3, hvb3, sc3, hhead3, -⟩ := Equiv.Whole.Scope.blockRel_at hR htb
    rw [hvbt] at hvb3; cases hvb3
    simp only [hne, ↓reduceIte] at hhead3
    obtain ⟨-, -, -, -, -, hpp, -⟩ := hhead3
    have hnd := Equiv.Whole.Scope.jump_nodup hR hW hsc htb hvbt hp hdom
    have hnd' : (((Equiv.Whole.RelF4.maskSc (Equiv.Corr.deadF4 q d) (sc0 ++ Equiv.Corr.codeSlots vb.blk_code)).take
        tb.inherit).filterMap id ++ Equiv.Corr.phiIds vbt.blk_phis).Nodup := by
      rw [← Equiv.Whole.RelF4.maskSc_take]
      exact hnd.sublist ((Equiv.Whole.RelF4.maskSc_filterMap_sublist _ _).append_right _)
    have hEj := Equiv.Whole.RelF4.EnvRel.mask (Equiv.Corr.deadF4 q d) (hEnv hpp hnd')
    rw [Equiv.Whole.Scope.jump_ctx hW htb hp hdom] at hEj
    simp only [Equiv.Whole.RelF4.maskSc_append, Equiv.Whole.RelF4.maskSc_take, Equiv.Whole.RelF4.maskSc_idem] at hEj
    have hfind : RM.find tgt cv.bmap = some vbt := by
      rw [hbmap]; exact Equiv.Whole.Rel.find_ocfg_map hft
    have hφc : Equiv.Sim.TermF5.phiVals5 (locals st) (globals st) cv.cur vbt.blk_phis = some vs' := by
      rw [← hcur, hFV.2.1]; exact hφ'
    have hφg : Equiv.Sim.TermF5.phiVals5 (locals x.st) genv x.top.cur vbt.blk_phis = some vs' := by
      rw [hpst, hpc]; exact hφ'
    have hφx : Equiv.Sim.TermF5.phiVals5 (locals x.st) (globals x.st) x.top.cur vbt.blk_phis =
        some vs' := by
      rw [hpst, hFV.2.1, hpc]; exact hφ'
    have hvbt_mem : vbt ∈ d.df_instrs.blks := List.mem_of_find?_eq_some hft
    -- the φ operands of the target are F5 atoms over the module's globals
    have hat : ∀ i fm dt args md, ((i, Phi fm dt args), md) ∈ vbt.blk_phis →
        ∀ a ∈ args, Equiv.Corr.atomD5 (Equiv.Corr.globNamesD q) a.2 = true := by
      intro i fm dt args md hps a ha
      have h := List.all_eq_true.1 (hφall vbt hvbt_mem) _ hps
      simp only [Equiv.Corr.phiOkD5, Bool.and_eq_true, List.all_eq_true] at h
      obtain ⟨k0, e0⟩ := a
      exact h.2 _ ha
    -- and mention no `argv`
    have hxa : ∀ y, Equiv.Corr.argvOf d = some y → ∀ i fm dt args md,
        ((i, Phi fm dt args), md) ∈ vbt.blk_phis → ∀ a ∈ args, Equiv.Corr.mentionsD y a.2 = false := by
      intro y hy i fm dt args md hps a ha
      have hnm := Equiv.Corr.argvUnusedD_of (Equiv.Whole.InF5Facts.argvUnusedD_of_f5frD hD hdm) hy
      rw [List.any_eq_false] at hnm
      have hb : Equiv.Corr.blockMentionsD y vbt = false := by
        cases h : Equiv.Corr.blockMentionsD y vbt
        · rfl
        · exact absurd h (by simpa using hnm vbt hvbt_mem)
      unfold Equiv.Corr.blockMentionsD at hb
      simp only [Bool.or_eq_false_iff, List.any_eq_false] at hb
      have h1 := hb.1.1 _ hps
      simp only [List.any_eq_true, not_exists, not_and] at h1
      cases hc : Equiv.Corr.mentionsD y a.2
      · rfl
      · exact absurd hc (h1 a ha)
    let x' : VPos := ⟨⟨x.top.bmap, x.top.va, tgt, vbt.blk_code, vbt.blk_term⟩, x.callers,
      withLocals st (addAll (locals st) vs'), x.log⟩
    have hstep : Equiv.Whole.RunHypF3.VStep q F x x' := by
      have hfind' : RM.find tgt x.top.bmap = some vbt := by rw [← hS.1]; exact hfind
      have h := Equiv.Whole.RunHypF3.VStep.jump (q := q) (F := F) x.top x.callers x.st x.st
        (withLocals x.st (addAll (locals x.st) vs')) x.log tgt vbt hpcode
        (fun r hr k => by rw [hpt]; exact hV' r k _ (by rw [hpst])) hfind'
        (fun r hr k => Equiv.Sim.TermF5.VRun_phis5 r _ _ k x.st vs' hφx)
      show Equiv.Whole.RunHypF3.VStep q F ⟨x.top, x.callers, x.st, x.log⟩
        ⟨⟨x.top.bmap, x.top.va, tgt, vbt.blk_code, vbt.blk_term⟩, x.callers,
          withLocals st (addAll (locals st) vs'), x.log⟩
      rw [← hpst]; exact h
    have hS5 : S5 q F x x' :=
      Equiv.Whole.RelF5.S5.of_nil hpcode
        ⟨.inl ⟨hstep, fun i c hc => by rw [hpcode] at hc; cases hc⟩, by rw [hpst]; rfl⟩
    have hO' : OracleFrom (S5 q F) Rq o x' (FVM.HasTicks.tick s .int) := by
      have := Equiv.Whole.RelF5.oracleFrom_step hO hS5
      rwa [hRq, List.length_nil, Nat.add_zero] at this
    refine .inl (.inr (.inr (.inl ⟨tgt, vbt, st, (jj.target, ρ''), s, μ, hfind,
      fun r hr k => (hV r hr k).trans (hV' r k _ rfl), fun X => (hLX X).trans hL',
      Equiv.Bridge.MemMap.Le.refl μ, x', Equiv.Whole.RelF1.nCalls vbt.blk_code,
      S5s.single hS5, rfl, Equiv.Whole.RunHypF3.LogExt.refl _, ?_⟩)))
    refine ⟨⟨hS.1, hS.2.1, fun r hr k => ?_⟩, d, w, ⟨hf, hd, hw, hR, hbmap, hTy, hT⟩, hG, hGLog,
      hLib, Or.inl ?_⟩
    · show TauTo (r.run (ITree.bind (denote_block vbt cv.cur cv.va) k) st) _
      rw [denote_block_eq, bind_bind, ← hS.2.1]
      refine (Equiv.Sim.TermF5.VRun_phis5 r cv.cur _ _ st vs' hφc).trans ?_
      simp only [bind_bind]; exact .refl _
    · refine ⟨jj.target, tb, ρ'', s, ⟨vbt, _, vs', htb, hvbt, hid, rfl, hsc2, hφc, ?_,
        hFV, hFL, hMF, hGL4, hAd, hPd, ⟨?_, hInv.2.1, hInv.2.2.1, ?_, hInv.2.2.2.2.1, hInv.2.2.2.2.2⟩,
        fun _ => rfl, Nat.le_refl _, ?_, ?_, hActs, ?_, hCG, hO'⟩, hos⟩
      · simpa only [Equiv.Whole.RelF4.maskSc_append, Equiv.Whole.RelF4.maskSc_take, Equiv.Whole.GlueF1.jumpV] using hEj
      · refine liveF4_jump5 (x := x) hInv.1 hφg hat ?_ hxa (hN4 hInv.1.1.2.1) rfl (by rw [hpst]; rfl)
        intro g gv hg hlk p hp
        obtain ⟨pv, hlk', hP⟩ := Equiv.Sim.TermF4Edge.genv_global hC hGL4 hg
        rw [hlk] at hlk'; cases hlk'
        simp only [Equiv.Whole.RelF3.dvPtrs, List.mem_singleton] at hp; subst hp
        exact hP
      · -- `NoFrag4` over the target's locals: each φ value's pointer is a source local's or a
        -- leaf of a global's genv value (`GlobalsLive4`'s address)
        have hN1 := hInv.2.2.2.1
        rw [hpst] at hN1
        show Equiv.Sim.InstrF4Mem.NoFrag4 μ (cl.s0.setMem s.mem) (Equiv.Corr.argvOf d)
          (addAll (locals st) vs')
        refine noFrag4_jump5 hN1 (by rw [← hpst]; exact hφg) hat ?_ hxa
        intro g gv hg hlk p hp addr aid b' base hpe hb'
        obtain ⟨gi, gl, hgi, rfl⟩ := Equiv.Sim.TermF4Edge.global_of_mem hC hg
        obtain ⟨pv, pl, hlk', hpl, hr, -⟩ := hGL4 gi gl hgi
        rw [hlk] at hlk'; cases hlk'
        simp only [Equiv.Whole.RelF3.dvPtrs, List.mem_singleton] at hp; subst hp
        subst hpe
        cases hr with
        | alloc _ _ b'' base' hb'' =>
          rw [hb'] at hb''; cases hb''
          exact ⟨gi, _, (show cl.s0.addrs.globals[gi]? = _ by rw [← hAd]; exact hpl), rfl⟩
      · intro y hy
        cases hy
        exact ⟨hid.symm, rfl, rfl, rfl⟩
      · have hn0 := Equiv.Whole.Scope.scope_nodup hR hW hsc
        have hlen0 : (sc0 ++ Equiv.Corr.codeSlots vb.blk_code).length = ρ.size := by
          simpa only [Equiv.Whole.RelF4.maskSc_length] using hE.1
        exact rootsF4_jump5 hR hvbt_mem hlen0 hn0 hnd hφc (by rw [← hcur]; exact hJS) hRoots
      · intro y hy
        cases hy
        have hglx : globals x.st = genv := by rw [hpst]; exact hFV.2.1
        refine localsInLogG_jump5 (x := x) (x' := x') hLGx hMLG hφx hat ?_ hxa rfl
          (by show globals (withLocals st _) = _; rw [hpst]; rfl)
          (by show (withLocals st _).1 = _; rw [hpst]; rfl)
          (by show locals (withLocals st _) = _; rw [hpst]; rfl)
        intro g gv hg hlk p hp aid ha
        obtain ⟨pv, hlk', -⟩ := Equiv.Sim.TermF4Edge.genv_global hC hGL4 hg
        rw [← hglx, hlk] at hlk'; cases hlk'
        simp only [Equiv.Whole.RelF3.dvPtrs, List.mem_singleton] at hp; subst hp
        exact Equiv.Whole.RelF4.logG_global hg hlk ha

/-! ## Rule 6 -/

namespace Examples

/-- **Mutation**: the call/terminator twins need `hRq`. At a head that makes a request
(`RelF5Reads.Examples.Rq2 0 = [.free]`), the oracle invariant after the step is not at the unmoved
counter (`RelF5Reads.Examples.not_oracleFrom_stale`), so a twin without `hRq` would claim `R_F5`
at the wrong counter. -/
theorem hRq_needed : Equiv.Whole.RelF5.Examples.Rq2 0 ≠ [] ∧
    ¬ OracleFrom Equiv.Whole.RelF5.Examples.S2 Equiv.Whole.RelF5.Examples.Rq2
      (Equiv.Whole.RelF5.oracleRun Equiv.Whole.RelF5.Examples.S2 Equiv.Whole.RelF5.Examples.Rq2 0) 1 0 :=
  ⟨by decide, Equiv.Whole.RelF5.Examples.not_oracleFrom_stale⟩

/-- **Instance**: on `RelF5DetExamples.csP` (a user call from `@main`), the step from the call head
is an `S5s` run that enters the callee (`GlueF5Step.Examples.s5s_cs`), the run that
`call_step5_def_gen`'s alternative 4 names. -/
theorem call_cs : ∃ F x0 y, S5s (Equiv.Corr.lower Equiv.Whole.VStep4CallExamples.csP) F x0 y ∧
    y.callers.length = 1 :=
  Equiv.Whole.GlueF5Step.Examples.s5s_cs

end Examples

end Equiv.Whole.WalkCallF5
