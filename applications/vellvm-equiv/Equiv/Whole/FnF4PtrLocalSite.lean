import Equiv.Whole.FnF4PtrLocal
import Equiv.Whole.PrefixLockCallStepX

/-!
# The call-time facts of `PtrCallSite` at an `R_F4X` call head

`FnF4PtrLocal.PtrCallSite` asks, at a lock position `x` whose head calls a defined function, for
Vellvm's walk to the call event (`CallPrem`), the callee's definition, LLVM2Lean's call in `cl.run`,
`MemF3 μ`, `ArgsRel μ.ι` and `ArgsLiveF4 μ x` at the call. `ptrCallSite_facts` derives all of them from
`R_F4X … μ x cv cl` and the call head alone. The proof is the first half of
`PrefixLockCallStepX.call_step4_defX_alt4_st` (the lockstep's own call case), stopped at the call:
`call_sim4` for both sides' arguments and the walk, `CallGlue.callee_defn` for the callee, and the
caller's `LiveF4` for the arguments' liveness (`argLive4_of_src`).

`ptrCallSite_of_R` assembles `PtrCallSite` from them, given `Reach4` and the callee's `PtrCall`.
`PtrArgsPinned` is a consequence of `ArgsLiveF4` (`ptrArgsPinned_of_argsLive`): its first two
conjuncts say that every Vellvm pointer leaf has a singleton or empty provenance, never `none`, and that
no LLVM2Lean value has a `noprov` leaf.

These are the tools behind the closed instance (`FnF4PtrLocalSiteExamples`). No statement of
`FnF4PtrLocal` changes. Standard axioms only; no `sorry`.
-/

namespace Equiv.Whole.FnF4PtrLocalSite

open Equiv.Bridge (PtrMap TyRel ValRel MemMap PtrRel)
open Equiv.Corr (CorrWith FuncRel FnWit VDef VBlock InF4D InF4L)
open Equiv.Ops (MemInv PtrFragCanon MemF3)

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
open Vellvm.Semantics.TopLevel Vellvm.Syntax.TypToDtyp
open Equiv.Sim.VInstr Equiv.Sim.Instr LLVM2Lean.IR FVM Equiv.Whole.Glue Equiv.Whole.GlueF1
open Equiv.Whole.GlueF4 (StepF4 GlobalsInv LibTable Reach4)
open Equiv.Whole.RunHypF3 (VPos SegAt FTab)
open Equiv.Whole.RelF1 (HeadF1)
open Equiv.Whole.RelEntry (ArgsRel)
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
open Equiv.Whole.RelF4
open Equiv.Whole.UBFreePrefixLockProofF4 (R_F4X InvX)
open Equiv.Whole.VNormRunner (CallPrem)
open Equiv.Whole.FnF4 (fnIdx PtrCall PtrArgsPinned)

set_option autoImplicit false

/-- `fnIdx` finds a function by its name when the module's function names are distinct
(`CorrWith`'s `Nodup`). -/
theorem fnIdx_of_get {ws : List FnWit} {q : mcfg dtyp} {m : Module} (hC : CorrWith ws q m) {g : FnId}
    {fn : Func} (hg : m.funcs[g]? = some fn) : fnIdx m fn.name = some g := by
  obtain ⟨-, -, -, -, -, -, hnd, -⟩ := hC
  have hnf : (m.funcs.toList.map (·.name)).Nodup := (List.nodup_append.1 hnd).2.1
  obtain ⟨hlt, rfl⟩ : ∃ h : g < m.funcs.size, m.funcs[g] = fn := by
    rw [Array.getElem?_eq_some_iff] at hg; exact hg
  unfold fnIdx
  rw [Array.findIdx?_eq_some_iff_getElem]
  refine ⟨hlt, by simp, fun j hj h => ?_⟩
  have hjn : (m.funcs[j]'(Nat.lt_trans hj hlt)).name = (m.funcs[g]'hlt).name := by simpa using h
  have hl1 : j < (m.funcs.toList.map (·.name)).length := by simpa using Nat.lt_trans hj hlt
  have hl2 : g < (m.funcs.toList.map (·.name)).length := by simpa using hlt
  have := (List.Nodup.getElem_inj hnf (hi := hl1) (hj := hl2)).1 (by simpa using hjn)
  omega

/-- `ArgsLiveF4`'s first two conjuncts give `PtrArgsPinned`: a Vellvm pointer argument has a
singleton or empty provenance (never the wildcard `none`), and no LLVM2Lean argument is `noprov`. -/
theorem ptrArgsPinned_of_argsLive {μ : MemMap} {x : VPos} {mem : Mem} {a : List (dtyp × dvalue)}
    {vs : List Val} (h : ArgsLiveF4 μ x mem a vs) : PtrArgsPinned a vs := by
  refine ⟨fun d hd z he => ?_, fun v hv z res sole st he => ?_⟩
  · have h1 := h.1 d hd (z, none) (by rw [he]; simp [RelF3.dvPtrs])
    rcases h1 with ⟨aid, h1⟩ | h1 <;> cases h1
  · have h2 := h.2.1 v hv
    rw [he] at h2; simp [RelF3.valNoprov] at h2

/-- **The call-time facts at an `R_F4X` call head of a defined function.** At a lock position `x`
whose head is `call @f(args)`, `f` a definition of `q` and not an intrinsic: Vellvm's walk of the head
reaches the call event `Call dt' cc fv a` in `x`'s own state (`CallPrem`), `fv` is the definition
`dfg` of `fn = m.funcs[g]` (named `f`); LLVM2Lean's `cl` calls `g` with `vs` from its state `s1`
under any oracle `X`; and at that call `MemF3 μ`, `ArgsRel μ.ι` and `ArgsLiveF4 μ x` hold, at the
lock's own `μ`. -/
theorem ptrCallSite_facts (q : mcfg dtyp) (ws : List FnWit) (m : Module) (F : FTab)
    (genv : rmap dvalue) (o : Orc) (hC : CorrWith ws q m) (hD : InF4D q) (hL : InF4L m)
    {μ : MemMap} {x : VPos} {cv : SegV} {cl : SegL} (hRX : R_F4X q ws m F genv o μ x cv cl)
    (id : instr_id) (dt : dtyp) (f : function_id)
    (args : List ((dtyp × exp dtyp) × List param_attr)) (anns : List (annotation dtyp))
    (obs : List (operand_bundle dtyp)) (md : Equiv.Corr.VMd) (rest' : code dtyp)
    (hcode : x.top.code =
      ((id, .INSTR_Call (dt, .EXP_Ident (.ID_Global f)) args anns obs), md) :: rest')
    (hni : Vellvm.Semantics.IntrinsicsDefinitions.intrinsic_exp
      (.EXP_Ident (.ID_Global f) : exp dtyp) = none)
    (hf : f ∈ Equiv.Corr.defNamesD q) :
    ∃ (cc : cconv) (fv : dvalue) (a : List (dtyp × dvalue)) (kV : exc ⊕ dvalue → CFGtop Unit)
      (st1 : FusedS) (dfg : definition dtyp (cfg dtyp)) (g : FnId) (fn : Func) (vs : List Val)
      (tys : List Ty) (s1 : St)
      (kL : (CallTarget → M Ret) → Ret → St → FVM.T Event (Except Outcome ((Label × Env) ⊕ Ret) × St)),
      CallPrem F (denote_instr ((id, .INSTR_Call (dt, .EXP_Ident (.ID_Global f)) args anns obs), md)
        x.top.va) x.st dt cc fv a kV st1 ∧ st1 = x.st ∧
      lookup_defn fv F = some (denote_function dfg) ∧ dfg ∈ q.m_definitions ∧
      dc_name (df_prototype dfg) = Name (string.ofString fn.name) ∧
      f = Name (string.ofString fn.name) ∧
      fnIdx m fn.name = some g ∧ m.funcs[g]? = some fn ∧ TyRel dt fn.ty.ret ∧
      (∀ X, cl.run X = thenL ((X ⟨.fn g, vs, tys, {}⟩).run o s1) (kL X)) ∧
      MemF3 μ st1.1 s1.mem ∧ ArgsRel μ.ι a fn.ty.params vs ∧ ArgsLiveF4 μ x s1.mem a vs := by
  letI : Who := Who.main
  obtain ⟨hS, d, w, hH, hG, hGLog, hLib, hAM⟩ := hRX
  have hM := hAM.elim (fun hA => (Equiv.Whole.RelF4.atBlock_mid4 _ ws m F genv o hH hA).toMid)
    Equiv.Whole.RelF4.MidBlockF4Os.toMid
  have hH' := hH
  obtain ⟨hfn, hd, hwf, hR, hbm, hty, hT⟩ := hH'
  obtain ⟨lb, b, vb, sc0, pre, rest, isp, isr, st, ρ, s, hb, hvb, hcur, hsc, hcode0, hins, hCR, hE, hV,
    hFV, hFL, hMF, hGL, hAd, hPd, hInvX, hrun, hfuel, hpos, hRt0, hAc0, hLGx, hCG⟩ := hM
  have hInv := hInvX.1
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
  have hcall := Equiv.Corr.callOkD4_of_f4frD hD hdm hmem hci ⟨_, _, _, _, rfl⟩
  have hnmD : ∀ y ∈ Equiv.Corr.deadF4 q d,
      args.any (fun ((_, e), _) => Equiv.Corr.mentionsD y e) = false := by
    intro y hy
    have h := Equiv.Corr.noDead_of_f4frD hD hdm hy hmem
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
    have h0 := Equiv.Corr.instr_not_mentions_argv (Equiv.Corr.argvUnusedD_of_f4frD hD hdm) hy hmem hci
    simp only [Equiv.Corr.instrMentionsD, Bool.or_eq_false_iff, List.any_eq_false] at h0
    exact Equiv.Corr.not_ident_of_mentionsD (by simpa using h0.2 p hp)
  have hpo : ∀ p ∈ args, Equiv.Corr.opdPtrOkD p.1 = true := by
    intro p hp
    have h := Equiv.Corr.ptrConstOkD_of_f4frD hD hdm
    simp only [Equiv.Corr.ptrConstOkD, List.all_eq_true, Bool.and_eq_true] at h
    have h2 := (h vb hmem).1.2 _ hci
    simp only [Equiv.Corr.instrOpdsD, List.mem_map] at h2
    exact h2 _ ⟨p, hp, rfl⟩
  have hgo : ∀ p ∈ args, Equiv.Sim.InstrF4Mem.GlobalOpd m p.1.2 := globalOpd_of_callOkD4 hC hcall
  have hLL : Equiv.Sim.LocalsLive4.LocalsLive4 μ s.mem (Equiv.Corr.argvOf d) (locals st) ρ := by
    have := localsLive4_of_liveF4 hInv.1
    rwa [hpst] at this
  obtain ⟨sN, g, fng, dvs, vsL, post, hfe, hobs, hcal, hg, hnm, htyr, hnmt, htha, hdvs, hdl, hwl, hfty,
    hpar, hva, hpw, hCF, hVev, hVpost, hLnt, hLt⟩ :=
    Equiv.Sim.CallF4.call_sim4 (o := o) hE hLL hGL hMF.inv.wf.nonnull hIm hcall hpo hgo hxa hwc
      (hM_of_InF4L hL) (hnd_of_defName hC hD hf) hni
  injection hfe with hfe; injection hfe with hfe
  subst hfe; subst hobs
  obtain ⟨dfg, wg, fv, hdg, hwg, hFRg, hdgm, hnmg, hfv, hlk, hccv, hpa1, hpa2, hfa, hargl, hb0⟩ :=
    Equiv.Whole.CallGlue.callee_defn hC hT hg (inF4D_hA hD)
  obtain ⟨-, -, -, -, -, hAR, -, hccs, -⟩ := hCRel
  have hcl_len : c.args.length = args.length := Equiv.Whole.RelF1.argsRel_len hAR
  have hca_len : (Equiv.Sim.Call.callArgs args dvs).length = args.length := by
    simp [Equiv.Sim.Call.callArgs, hdl]
  obtain ⟨hFV0, hgst, hgs0⟩ := hFV
  have htfe : c.tail = .tail → LLVM2Lean.IR.TopFrameEmpty s.mem := by
    intro ht
    have hha : Equiv.Corr.hasAllocaD d = false := htha ht
    have hhl : Equiv.Corr.hasAllocaL cl.fn = false := by
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hblk⟩ := hR
      cases h : Equiv.Corr.hasAllocaL cl.fn
      · rfl
      · rw [Equiv.Corr.hasAllocaL_le hblk h] at hha; cases hha
    exact hFL.2.2.2.2.2.2 cl.fn hfn hhl
  have hLc : ∀ X : CallTarget → M LLVM2Lean.IR.Ret, ∃ kL : LLVM2Lean.IR.Ret → St →
      FVM.T Event (Except Outcome ((Label × Env) ⊕ LLVM2Lean.IR.Ret) × St),
      (blockStep (stepI {} m X cl.f cl.fn lb ρ
        (fun v => instsB {} m X cl.f cl.fn lb b.term (ρ.push v) isr2) (.call c))).run o s =
        Equiv.Sim.Call.thenK ((X ⟨.fn g, vsL, c.args.map (·.ty), {}⟩).run o s) kL := by
    intro X
    by_cases ht : c.tail = .tail
    · obtain ⟨kL, h1, -⟩ := hLt ht {} X cl.f cl.fn lb
        (fun v => instsB {} m X cl.f cl.fn lb b.term (ρ.push v) isr2) (hcb_of_InF4L hL hfn)
      rw [Equiv.Whole.CallGlue.hide_of_topFrameEmpty (htfe ht)] at h1
      exact ⟨kL, h1⟩
    · obtain ⟨kL, h1, -⟩ := hLnt ht {} X cl.f cl.fn lb
        (fun v => instsB {} m X cl.f cl.fn lb b.term (ρ.push v) isr2)
      exact ⟨kL, h1⟩
  have hfv' : Maps.lookup (Name sN) (globals st) = some fv := by
    show RM.find _ (globals st) = _
    rw [hgst, ← hnm]; exact hfv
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
      exact argLive4_of_src hInv.1 (by rw [hpst]) hS' hV' (hxa p (List.mem_of_getElem? h1)))
  refine ⟨anns_cconv anns, fv, Equiv.Sim.Call.callArgs args dvs, post, st, dfg, g, fng, vsL,
    c.args.map (·.ty), s, fun X => Classical.choose (hLc (GlueF4.declFix m X)), ?_, hpst.symm, hlk, hdgm,
    hnmg, by rw [hnm], fnIdx_of_get hC hg, hg, hfty ▸ htyr, ?_, hMF, ?_, ?_⟩
  · intro T O r hr k
    rw [hpst]
    exact hVev r x.top.va k st fv rfl hgst hfv'
  · intro X
    rw [hrun, thenL_eq_thenK]
    exact (Classical.choose_spec (hLc (GlueF4.declFix m X)))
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
  · refine ⟨fun a ha => ?_, fun w hw => ?_, fun a ha => ?_⟩
    · obtain ⟨p, -, w, h, -⟩ := hsrc.1 a ha; exact h
    · obtain ⟨p, dv, -, h, -⟩ := hsrc.2 w hw; exact h
    · obtain ⟨p, -, w, -, -, h⟩ := hsrc.1 a ha; exact h

/-- **`PtrCallSite` at a reachable `R_F4X` call head** of a `PtrCall` function: `ptrCallSite_facts`,
with `Reach4` and the callee's `PtrCall`, and `PtrArgsPinned` from `ArgsLiveF4`. -/
theorem ptrCallSite_of_R (p : Equiv.Fragment.Prog) (ws : List FnWit) (m : Module) (F : FTab)
    (genv : rmap dvalue) (o : Orc) (hC : CorrWith ws (Equiv.Corr.lower p) m)
    (hD : InF4D (Equiv.Corr.lower p)) (hL : InF4L m)
    {μ : MemMap} {x : VPos} {cv : SegV} {cl : SegL} (hx : Reach4 p F x)
    (hRX : R_F4X (Equiv.Corr.lower p) ws m F genv o μ x cv cl)
    (id : instr_id) (dt : dtyp) (f : function_id)
    (args : List ((dtyp × exp dtyp) × List param_attr)) (anns : List (annotation dtyp))
    (obs : List (operand_bundle dtyp)) (md : Equiv.Corr.VMd) (rest' : code dtyp)
    (hcode : x.top.code =
      ((id, .INSTR_Call (dt, .EXP_Ident (.ID_Global f)) args anns obs), md) :: rest')
    (hni : Vellvm.Semantics.IntrinsicsDefinitions.intrinsic_exp
      (.EXP_Ident (.ID_Global f) : exp dtyp) = none)
    (hf : f ∈ Equiv.Corr.defNamesD (Equiv.Corr.lower p))
    (hP : ∀ (g : FnId) (fn : Func), m.funcs[g]? = some fn → f = Name (string.ofString fn.name) → PtrCall fn) :
    ∃ (fv : dvalue) (a : List (dtyp × dvalue)) (st1 : FusedS) (g : FnId) (fn : Func) (vs : List Val)
      (tys : List Ty) (s1 : St),
      FnF4PtrLocal.PtrCallSite p m ws o F x μ dt fv a st1 g fn vs tys s1 := by
  obtain ⟨cc, fv, a, kV, st1, dfg, g, fn, vs, tys, s1, kL, hCP, -, hlk, hdm, hn, hf', hidx, hg, hty, hcl,
    hMF, hA, hAL⟩ := ptrCallSite_facts _ ws m F genv o hC hD hL hRX id dt f args anns obs md rest' hcode hni hf
  exact ⟨fv, a, st1, g, fn, vs, tys, s1, hx, genv, cv, cl, _, rest', cc, kV, dfg, fn.name, kL, hRX, hcode,
    rfl, hCP, hlk, hdm, hn, hidx, hg, hP g fn hg hf', hty, hcl, hMF, hA, ptrArgsPinned_of_argsLive hAL, hAL⟩

end Equiv.Whole.FnF4PtrLocalSite
