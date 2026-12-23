import Equiv.Whole.ArgvStrChainPinDeclPuts

/-!
# The `puts` site, pinned

`putsSite_core6 : SiteCore6 "puts"` is `CallLibF6.callPuts6_scan`'s proof at the caller's pinned
`MidBlockF6At … lb isp ρ s` (the `MidF6R` that `ArgvStrChainPinDecl` fixes), at `Rq6`,
`AddrAgreeNoArgv` and the exemption `ArgvAid` (`PutsArgv6`, so no scan premise is needed). As in
`putcharSite_core6`:

* the `ExcusedL4` case split is gone (the oracle's `env` answers are `0`, a premise);
* the two `ExcusedV6` alternatives at `x` (a non-`i8` byte, `GlueF4.BadPutsByte`; a fragment of an
  `unnamed_addr` pointer, `F6.BadUnnamedPuts`) are refuted by `RunHypF6` (`runHypF6_not_bad6`);
* the UB alternative (no zero within `@g`'s object) is refuted by the `.ok` run: LLVM2Lean's
  `readCStr` runs past the block (`PutsUbF4L.puts_call_past`);
* `LibCallL4.beginCall_decl` identifies `c` with the call that the step runs, and `puts_agree6`'s run
  equation fixes the result `.ret (i32 1)` and the state.

With it, `declResumeArm_puts := declResumeArm_puts_of putsSite_core6` closes the `puts`/`putchar` arm
of `RetF6OfCallDecl`.
-/

open LLVM2Lean FVM LLVM2Lean.IR

set_option autoImplicit false

namespace Equiv.Whole.ArgvStrEq

open Equiv.Bridge (PtrMap MemMap)
open Equiv.Corr (FnWit VDef CorrWith)
open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
open Equiv.Whole.GlueF1 (SegV SegL)
open Equiv.Whole.RunHypF3 (VPos LogExt)
open Equiv.Whole.RelF6 (AddrAgreeNoArgv)
open Equiv.Whole.F6 (VStep6 VSteps6 Rq6 oracleOf6 RunHypF6)

/-! ## The `puts` site, pinned -/

section Puts
open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
open Vellvm.Semantics.TopLevel Vellvm.Syntax.TypToDtyp
open Equiv.Sim.VInstr Equiv.Sim.Instr LLVM2Lean.IR FVM Equiv.Whole.Glue Equiv.Whole.GlueF1
open Equiv.Bridge (MemMap)
open Equiv.Corr (CorrWith FnWit VDef VBlock)
open Equiv.Whole.CallStepF6 (CallPuts6 CallPutchar6)
open Equiv.Whole.GlueF1 (SegV SegL)
open Equiv.Whole.RunHypF3 (FTab VPos SegAt)
open Equiv.Whole.RelF1 (HeadF1)
open Equiv.Whole.RelF6 (MemF6 InvF6 MidBlockF6 LiveF6 LocalsLiveF6)
open Equiv.Whole.F6 (Reach6 VSteps6 VStep6 Rq6 OracleFrom6)
open Equiv.Whole.GlueF6Step (StepF6Lib R_F6R LibStep6)
open Equiv.Whole.GlueF4 (GlobalsInv LibTable)
open Equiv.Whole.RelF6Lock (Mid6)
open Equiv.Bridge (TyRel ValRel)
open Equiv.Sim.CallF3 (PlainVS)
open Equiv.Sim.InstrF4Mem (EvalsTo)
open Equiv.Sim.OpdF5 (atomVal5)
open Equiv.Whole.CallLibF6


/-- **`puts(@g)` at pinned witnesses** (`CallLibF6.callPuts6_scan`'s proof at the caller's
`MidBlockF6At … lb isp ρ s`, at the exemption `ArgvAid`): `SiteCore6 "puts"`. The `ExcusedL4`
alternative is gone (the oracle's `env` answers are `0`), the `ExcusedV6` ones (`BadPutsByte`,
`BadUnnamedPuts` at `x`) are refuted by `RunHypF6`, the UB one (no zero in `@g`'s object) by the
`.ok` run (`PutsUbF4L.puts_call_past`), and `beginCall_decl` identifies `c` with the call that the
step runs. -/
theorem putsSite_core6 : SiteCore6 "puts" := by
  intro p ws m F genv o hC hp hRH hargv h0 μ x cv cl lb isp ρ s id dt args anns obs md rest' c' cT lR rR
    sR hMR hcode hf hhd hbc hrunL
  open Equiv.Whole.RelF4 Equiv.Sim.Instr in
  letI : Who := Who.main
  obtain ⟨hS, d, w, hH, hG, hGLog, hLib, hM, hos, hRx⟩ := hMR
  have hH' := hH
  obtain ⟨hfn, hd, hwf, hR, hbm, hty, hT⟩ := hH'
  obtain ⟨b, vb, sc0, pre, rest, isr, st, hb, hvb, hcur, hsc, hcode0, hins, hCR, hE, hV,
    hFV, hFL, hMF, hGL, hAd, hPd, hInv, hrun, hfuel, hpos, hRoots, hActs, hLGx, hCG, hUO, hTr⟩ := hM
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
  -- the pinned LLVM2Lean head is the related call
  obtain ⟨b', hb', hi'⟩ := hhd
  rw [hb] at hb'
  cases hb'
  rw [hins] at hi'
  simp only [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero,
    Option.some.injEq] at hi'
  rw [hins] at hw0
  obtain ⟨-, hw1⟩ := Equiv.Sim.CodeCall.wfList_append hw0
  obtain ⟨hwc, -⟩ := wfList_cons hw1
  have hI0 := hI
  cases hI0 with
  | @call _ _ _ _ _ _ _ c hCRel =>
  injection hi' with hcc'
  subst hcc'
  have hmem := (Equiv.Whole.Scope.vblockOf_mem hvb).1
  have hdm : d ∈ (Equiv.Corr.lower p).m_definitions := List.mem_of_getElem? hd
  have hcb : cl.fn.paramAttrs.all (·.byval.isNone) = true := hcb_of_inF6 hp hR hdm
  have hRq6 : Rq6 x = [] := rq6_puts hcode
  have hci : ((id, INSTR_Call (dt, .EXP_Ident (.ID_Global (Equiv.FragX.nm "puts"))) args anns obs), md) ∈ vb.blk_code := by
    rw [hcode0]; simp
  have hcall := Equiv.Whole.CallStepF6.callOkD5_of_inF6 hp hdm hmem hci ⟨_, _, _, _, rfl⟩
  obtain ⟨sN, hfe, hcno, hcal, hcty, hAR, hobs, hcc, hccs, hfaR, hrs, hmdv, hmd, htail⟩ := hCRel
  injection hfe with hfe; injection hfe with hfe; injection hfe with hfe
  subst hobs
  -- the callee is the declaration `puts`
  obtain ⟨dI, dc, hcE, hdI, hdn⟩ : ∃ dI dc, c.callee = .external dI ∧ m.decls[dI]? = some dc ∧
      string.ofString dc.name = string.ofString "puts" := by
    clear hAR hrs hcty hcno
    generalize c.callee = ce at hcal ⊢
    cases hcal with
    | @defined g fn hg hnm =>
      exfalso
      obtain ⟨dfg, -, -, -, -, -, hdgm, hnmg, -⟩ :=
        Equiv.Whole.CallGlue.callee_defn hC hT hg (Equiv.Corr.FactsF6.hA_of_inF6 hp)
      have hdef : Equiv.FragX.nm "puts" ∈ Equiv.Corr.defNamesD (Equiv.Corr.lower p) :=
        List.mem_map.2 ⟨dfg, hdgm, by rw [hnmg, hnm, ← hfe]; rfl⟩
      exact decl_not_def6 hp hf hdef
    | external hd hn => exact ⟨_, _, rfl, hd, hn.trans hfe.symm⟩
    | intrinsic hi =>
      exfalso
      have h0 : Equiv.Corr.memIntr? (string.ofString "puts") = none := by decide +kernel
      rw [← hfe, h0] at hi; cases hi
  -- the declaration's facts
  have hname : dc.name = "puts" := Equiv.Corr.ofString_inj hdn
  obtain ⟨vd, hvd, hrel⟩ := hC.decl_at hdI
  have hvdm : vd ∈ (Equiv.Corr.lower p).m_declarations := (List.mem_filter.1 hvd).1
  have hpin : Equiv.Corr.pinnedFn? dc.name = some .puts := by rw [hname]; rfl
  have hbi : dc.builtin? = some .puts := hrel.builtin hpin
  have hdty : dc.ty = LLVM2Lean.IR.Libc.Fn.puts.ty := hrel.ty_eq hpin
  have hdok := declOkD_of_inF6 hp vd hvdm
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
  have hnmD : ∀ y ∈ Equiv.Corr.deadF4 (Equiv.Corr.lower p) d,
      args.any (fun ((_, e), _) => Equiv.Corr.mentionsD y e) = false := by
    intro y hy
    have h := Equiv.Corr.FactsF6.noDead_of_inF6 hp hdm hy hmem
    simp only [Equiv.Corr.blockMentionsD, Bool.or_eq_false_iff, List.any_eq_false] at h
    have h2 := h.1.2 _ hci
    cases hh : args.any (fun ((_, e), _) => Equiv.Corr.mentionsD y e)
    · rfl
    · exact absurd (by simp only [Equiv.Corr.instrMentionsD]; rw [Bool.or_eq_true]; exact .inr hh) h2
  have hARm := argsRel_mask hnmD hAR
  have hpa0 : args.all (fun pr => pr.2.isEmpty) = true := by
    refine Equiv.Sim.CallF4.args_immarg_nil hAR ?_
    rw [List.all_eq_true] at hFa ⊢
    intro pr hpr'
    have := hFa pr hpr'
    simp only [Bool.and_eq_true] at this
    exact this.2
  have hpo : ∀ pr ∈ args, Equiv.Corr.opdPtrOkD pr.1 = true := by
    intro pr hpr
    have h := Equiv.Corr.FactsF6.ptrConstOkD_of_inF6 hp hdm
    simp only [Equiv.Corr.ptrConstOkD, List.all_eq_true, Bool.and_eq_true] at h
    have h2 := (h vb hmem).1.2 _ hci
    simp only [Equiv.Corr.instrOpdsD, List.mem_map] at h2
    exact h2 _ ⟨pr, hpr, rfl⟩
  have hc : ∀ a ∈ c.args, Opd.check m _ a.val a.ty = .ok () := fun a ha =>
    hops (a.val, a.ty) (by simp [LLVM2Lean.IR.Inst.opdTys, LLVM2Lean.IR.Call.opdTys]; exact .inr ⟨a, ha, rfl, rfl⟩)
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
  -- the single `ptr` argument (`args_sim6`, as `CallDefF6.callDef6`)
  have hgo : ∀ pa ∈ args, Equiv.Sim.InstrF4Mem.GlobalOpd m pa.1.2 := by
    intro pa hpa
    have h := List.all_eq_true.1 hFa pa hpa
    obtain ⟨⟨t0, e0⟩, at0⟩ := pa
    simp only [Equiv.Corr.tatomD5, Bool.and_eq_true] at h
    have h := h.1.2
    cases e0 with
    | EXP_Ident i =>
      cases i with
      | ID_Global g =>
        exact Equiv.Sim.TermF4Edge.globalOpd_of_mem hC (by simpa [Equiv.Corr.atomD5] using h)
      | _ => intro h; simp [Equiv.Sim.LocalsLive4.isGlobalD] at h
    | _ => intro h; simp [Equiv.Sim.LocalsLive4.isGlobalD] at h
  have hFt : args.all (fun pr => Equiv.Corr.tatomD5 (Equiv.Corr.globNamesD (Equiv.Corr.lower p)) pr.1 &&
      Equiv.Corr.opdPtrOkD pr.1) = true := by
    rw [List.all_eq_true] at hFa ⊢
    intro pr hpr'
    have := hFa pr hpr'
    simp only [Bool.and_eq_true] at this ⊢
    exact ⟨this.1, hpo pr hpr'⟩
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
  -- `puts`' operand is `@g` (`libArgsOkD`), so `args_sim6L` reads no `NoNoprov ρ` (none at `wild`)
  have hlibA' : Equiv.Corr.libArgsOkD (Equiv.Corr.declNamesD (Equiv.Corr.lower p))
      (Equiv.Corr.globNamesD (Equiv.Corr.lower p)) (Equiv.FragX.nm "puts") [p0.1.2] = true := by
    simpa using hlibA
  obtain ⟨g, hge, hgn⟩ := puts_arg_global hf hlibA'
  obtain ⟨dvs, vsL, hvs, hl1, hl2, hpA⟩ :=
    Equiv.Sim.CallF6.args_sim6L (o := o) hE.toEnvRel
      (Equiv.Sim.CallF6.BlocksMapped.of_memRel hMF.inv.rel) hGL hMF.inv.wf.nonnull hARm hFt hgo
      (fun pr hpr y hy => by
        rw [List.mem_singleton] at hpr; subst hpr; rw [hge] at hy; cases hy) hc
  obtain ⟨dv0, rfl⟩ : ∃ dv0, dvs = [dv0] := by
    match dvs, hl1 with
    | [dv0], _ => exact ⟨dv0, rfl⟩
  obtain ⟨w0, rfl⟩ : ∃ w0, vsL = [w0] := by
    rw [ha0] at hl2
    match vsL, hl2 with
    | [w0], _ => exact ⟨w0, rfl⟩
  obtain ⟨hev0, hT0, hV0, hpl0, hO0, hat0, hsh0, hsrc0⟩ :=
    hpA 0 p0 a0 dv0 w0 rfl (by rw [ha0]; rfl) rfl rfl
  -- the argument is `@g`'s base pointer, its object's bytes covered `i8` reads (`puts_global_arg6`)
  obtain ⟨hFV0, hgst, hgs0⟩ := hFV
  have hat0g := hat0
  rw [hge] at hat0g hsrc0
  have hNA : Equiv.Whole.PutsStrF6.GlobBytesExcept6 Equiv.Whole.RelF6.ArgvAid st := by
    have := hargv x hRx; rwa [hpst] at this
  obtain ⟨addr, aid, bk, base, aa, kk, n, hdv0e, hw0e, hι, hn0, hvsz, hksz, hbyte, hvaB, haa, hkk, hhid,
      hkl, hpass⟩ :=
    Equiv.Whole.PutsStrF6.puts_global_arg6 (Equiv.Corr.FactsF6.globals_storeSize_pos_F6 p hp) hG hGLog
      hInv.2.2.1 hMF.inv hInv.2.2.2.2 hFL.2.2.2.2.2.1 hgst hNA hgn hat0g hsrc0
  have hck0 : s.mem.check (Equiv.Ops.blockPtr bk addr base) 1 1 .read = .ok kk := by
    have := (hbyte 0 hn0).2.2.2
    rwa [LLVM2Lean.IR.Ptr.add_zero] at this
  -- the F6 glue at `x`: the null block, no mapped label block; `UnnamedOk6` is `MidBlockF6`'s
  obtain ⟨hN, hlab⟩ := hMF.glue
  have hun := hUO x rfl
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
  have hev : ∀ pr ∈ [a0].zip [w0],
      (pr.1.val.eval ρ : M Val).run o s = .ret [] (.ok pr.2, s) ∧ LibCallL4.PlainVAt o s pr.2 := by
    intro pr hpr
    simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_singleton] at hpr
    subst hpr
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
      (fun ht => ⟨hcb, htfe ht⟩) rfl hev
  -- `beginCall` turns the head call into `⟨.decl dI, [w0], …⟩` (`LibCallL4.beginCall_decl`)
  have hbd := LibCallL4.beginCall_decl (cfg := {}) (m := m) (o := o) (caller := cl.fn) (ρ := ρ)
    (tk := ctk) (cc := none) hdI hfty hva hat hpaB hraE hplain.returnsTwice rfl hev
  rw [hbd] at hbc
  cases hbc
  -- Vellvm: `puts`'s library entry, bound at `fv`
  have hmemL : (Vellvm.Syntax.LLVMAst.raw_id.Name (string.ofString "puts"),
      Vellvm.Semantics.Libraries.puts_denotation) ∈
      Vellvm.Semantics.Libraries.library_functions (Equiv.Corr.lower p).m_declarations := by
    unfold Vellvm.Semantics.Libraries.library_functions
    refine List.mem_filter.2 ⟨List.mem_cons.2 (.inl (Prod.ext (by decide +kernel) rfl)), ?_⟩
    refine List.any_eq_true.2 ⟨_, hf, ?_⟩
    simp only [decide_eq_true_eq]; rfl
  obtain ⟨fv, hfvg, hlk⟩ := hLib _ hmemL
  have hfv : Maps.lookup (Vellvm.Syntax.LLVMAst.raw_id.Name (string.ofString "puts")) (globals st) = some fv := by
    show RM.find _ (globals st) = _
    rw [hgst]; exact hfvg
  -- LLVM2Lean: `puts`'s run
  -- every live action of `s` is kinds-free (`hK`): `ActsF4`'s `PlainActs`
  have hK : s.acts.all (·.kindsFree) = true := Equiv.Ops.HeapSite.hK_of_plain hActs.1.1
  have hint : Vellvm.Semantics.IntrinsicsDefinitions.lookup_intrinsic (string.ofString "puts") = none := by
    decide +kernel
  subst hdv0e hw0e
  -- `puts_string_cases6`'s `hva` at `ArgvAid` (`AdCarry`'s exemption at `AddrAgreeNoArgv`): the
  -- global's bytes hold no `argv` pointer (`hvaB`, from `PutsArgv6`)
  have hvaE : ∀ i < n, (∀ j < i, ∃ b : Vellvm.Numeric.Integers.bit_int 8,
        Equiv.Whole.RunHypF3.RunsTo F (Equiv.Whole.GlueF4.strByteLoad (addr, some [aid]) (Z.of_nat j))
          st (DVALUE_Base (DVALUE_I 8 b)) st ∧
        Vellvm.Numeric.Integers.eq 8 b (Vellvm.Numeric.Integers.zero 8) = false) →
      (∃ d, Equiv.Whole.RunHypF3.RunsTo F (Equiv.Whole.GlueF4.strByteLoad (addr, some [aid]) (Z.of_nat i))
        st d st) →
      (∀ mb aid', read_byte_raw_mem (Memory_stack_memory (state_memory_stack st.1))
        (Z.ofInt (addr.toInt + i)) = some (mb, aid') → aid'.isSome) →
      ∀ pp idx aid', read_byte_raw_mem (Memory_stack_memory (state_memory_stack st.1))
        (Z.ofInt (addr.toInt + i)) = some (BYTE_Pointer pp idx, aid') →
      ∀ k ∈ Equiv.Whole.GlueF4.mbAids (BYTE_Pointer pp idx), ¬ Equiv.Whole.RelF6.ArgvAid k :=
    fun i hi _ _ _ _ _ _ hrd a ha hEa => hvaB i hi _ _ hrd a ha hEa
  -- the string, byte by byte (`PutsStrF6.puts_string_cases6`)
  rcases Equiv.Whole.PutsStrF6.puts_string_cases6 F μ st s.mem hMF.inv.rel
      (Equiv.Whole.RelF6.AdCarry.read hMF.addr) hN hlab addr aid bk
      base hι kk n hbyte hvaE with
    ⟨xs, hl, hnz, hLd, hP⟩ | ⟨k, hk, hj, dk, hdk, hbad⟩ |
      ⟨k, hk, hj, pp, idx, aid', c0, aidU, bU, baseU, hrb, hpoU, hιU, hunU⟩ | ⟨xs, hl, hnz, hLd, hP⟩
  rotate_left
  · -- (ii) a non-`i8` byte before any zero: `GlueF4.BadPutsByte` at `x` itself (D-0049)
    have hat0' : Equiv.Sim.OpdF5.atomVal5 (locals x.st) (globals x.st) (some p0.1.1) p0.1.2 =
        some (DVALUE_Base (DVALUE_Pointer (addr, some [aid]))) := by
      rw [hpst, hgst]; exact hat0
    -- `ExcusedV6`: refuted by `RunHypF6`
    exfalso
    refine GlueF6Step.runHypF6_not_bad6 hRH hRx (.inl (.inr (.inr (.inr (.inl ?_)))))
    refine ⟨id, dt, _, p0.1.1, p0.1.2, p0.2, anns, _, md, rest', fv, (addr, some [aid]), k, dk,
      hcode, Equiv.Whole.PutsStrF4.evalTo_global (hpst ▸ hfv), hlk,
      fun r _ kk' => Equiv.Sim.OpdF5.VRun_atom5 r _ _ kk' _ _ hat0', ?_, ?_, hbad⟩
    · intro j hjk; rw [hpst]; exact hj j hjk
    · rw [hpst]; exact hdk
  · -- (iii) a fragment of a pointer into an `unnamed` block before any zero: LLVM2Lean refuses its
    -- `i8` load, Vellvm prints it. `F6.BadUnnamedPuts` at `x` itself (`pg_uainit`, `pg_ua`,
    -- `pg_ua4`), the allocation an `UnnamedAid` by `UnnamedOk6` (`hun`)
    have hat0' : Equiv.Sim.OpdF5.atomVal5 (locals x.st) (globals x.st) (some p0.1.1) p0.1.2 =
        some (DVALUE_Base (DVALUE_Pointer (addr, some [aid]))) := by
      rw [hpst, hgst]; exact hat0
    have hUA : Equiv.Whole.F6.UnnamedAid (Equiv.Corr.lower p) x.st aidU := hun aidU bU baseU hιU hunU
    -- `ExcusedV6`: refuted by `RunHypF6`
    exfalso
    refine GlueF6Step.runHypF6_not_bad6 hRH hRx (.inr (.inr (.inr (.inr (.inl (.inr (.inr ?_)))))))
    refine ⟨id, dt, _, p0.1.1, p0.1.2, p0.2, anns, _, md, rest', fv, (addr, some [aid]), k, aid', pp,
      idx, c0, aidU, hcode, Equiv.Whole.PutsStrF4.evalTo_global (hpst ▸ hfv), hlk,
      fun r _ kk' => Equiv.Sim.OpdF5.VRun_atom5 r _ _ kk' _ _ hat0', ?_, ?_, hpoU, hUA⟩
    · intro j hjk; rw [hpst]; exact hj j hjk
    · rw [hpst]; exact hrb
  · -- (iv) no zero within `@g`'s object: LLVM2Lean's `readCStr` runs past the block
    -- (`PutsUbF4L.puts_call_past`), UB, which the `.ok` run excludes
    exfalso
    obtain ⟨msg', s', hL⟩ := Equiv.Whole.PutsUbF4L.puts_call_past m dI dc (Equiv.Ops.blockPtr bk addr base)
      xs ([a0].map (·.ty)) {} o s hdI hbi (replaces_puts m) hplain.meet_empty hpaE hK aa haa hMF.inv.wf kk
      hkk hck0 hkl hnz (fun i hi => hP i (hl ▸ hi)) (by rw [hl]; exact hksz)
    rw [hL] at hrunL
    cases hrunL
  -- (i) the string agrees: both sides of `puts` (`PutsStrF6.puts_agree6`)
  let bsV : List Vellvm.Semantics.VellvmIntegers.int8 :=
    xs.map (fun y : BitVec 8 => Equiv.Bridge.Int.ofBV 8 y) ++ [Vellvm.Numeric.Integers.repr 8 10]
  have hszx : xs.length ≤ kk.size := by omega
  have hagree := fun {T O : Type} (r : Runner T O) (K : dvalue ⊕ dvalue → CFGtop T) =>
    Equiv.Whole.PutsStrF6.puts_agree6 r (anns_cconv anns) dt p0.1.1 K st addr aid bk base xs hnz hLd m dI dc
      aa ([a0].map (·.ty)) {} o s hP h0 hdI hbi (replaces_puts m) hplain.meet_empty hpaE hK
      (mayRunThreads_F6 hC hp) haa kk hkk hhid hck0 hkl hszx hpass hos
  obtain ⟨s', hs', hm', hac', hav', hat', haf', had'⟩ :=
    (hagree (VRunner (mcfg_ctx F) Unit) (fun _ => Ret ())).2
  rw [hs'] at hrunL
  injection hrunL with hlR hpR
  injection hpR with hokR hsR
  subst hsR
  injection hokR with hrR
  subst hrR
  -- Vellvm: the call instruction up to its call event, `puts`'s output, and the call's write
  have hdvs : [p0].mapM (fun pr => Equiv.Sim.OpdF5.atomVal5 (locals st) (globals st) (some pr.1.1) pr.1.2) =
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
    hP kk hkk hhid hck0 hkl hszx
  have htick : FVM.HasTicks.tick s' .int = FVM.HasTicks.tick s .int :=
    puts_call_tick6 m dI dc (Equiv.Ops.blockPtr bk addr base) aa ([a0].map (·.ty)) {} o s s' _ _ _ h0 hdI hbi
      (replaces_puts m) hplain.meet_empty hpaE hK (mayRunThreads_F6 hC hp) haa hrc hpass hos hs'
  -- F6's run machine: the `puts` call as one `LibCallStep.io` at a library head
  have hstep : VStep6 (Equiv.Corr.lower p) F x ⟨{ x.top with code := rest' }, x.callers, Equiv.Sim.Call.callWrite id v8 st, x.log⟩ := by
    have hLH : GlueF4.LibHeadOK (Equiv.Corr.lower p) x := GlueF4.LibHeadOK.of_io hcode (GlueF4.libIO?_puts hf)
    obtain ⟨xtop, xcs, xst, xlog⟩ := x
    simp only at hpst hcode
    subst hpst
    refine ⟨.inr ⟨GlueF4.LibCallStep.io xtop _ rest' xcs xst xst
      (Equiv.Sim.Call.callWrite id v8 xst) xlog dt (anns_cconv anns) fv
      [(p0.1.1, DVALUE_Base (DVALUE_Pointer (addr, some [aid])))] (Equiv.Sim.Call.callPost id dt anns md) _
      bsV hcode ?_
      (by simp only [GlueF4.libIntr?]; decide +kernel) hlk (.inl rfl), hLH⟩, by cases id <;> rfl⟩
    intro T O r hr hlaw k
    refine ⟨(Equiv.Sim.CallF5.VRun_call_to_event5 r id dt (string.ofString "puts") [p0] anns md xtop.va hint
        hpa hfa _ xst _ fv hdvs hfv), ?_⟩
    obtain ⟨k', h1, h2⟩ := hlaw _ _ xst _ (.inr v8) xst (by
      rw [hr]; exact puts_spec F fv hlk hT.1 dt p0.1.1 (anns_cconv anns) addr aid bsV xst fun r K => (hagree r K).1)
    exact ⟨k', h1, h2.trans (Equiv.Sim.Call.VRun_call_post r id dt anns md hfa hra hmdv k xst v8)⟩
  have htr' : OracleFrom6 (VStep6 (Equiv.Corr.lower p) F) Rq6 o
      ⟨{ x.top with code := rest' }, x.callers, Equiv.Sim.Call.callWrite id v8 st, x.log⟩
      (FVM.HasTicks.tick s' .int) := by
    have h1 := Equiv.Whole.F6.oracleFrom6_step hTr hstep
    rw [hRq6] at h1
    rw [htick]; simpa using h1
  let wR : Val := .int 32 (.val (BitVec.ofNat 32 1))
  let cv' : SegV := { cv with seg := kV (.inr v8), st := st }
  let runR : (CallTarget → M LLVM2Lean.IR.Ret) → FVM.T Event (Except Outcome ((Label × Env) ⊕ LLVM2Lean.IR.Ret) × St) :=
    fun X => Classical.choose (hLc X) (.ret wR) s'
  let cl' : SegL := { cl with run := runR, fuel := Equiv.Whole.RelF1.nCalls rest' }
  refine ⟨wR, ⟨{ x.top with code := rest' }, x.callers, Equiv.Sim.Call.callWrite id v8 st, x.log⟩,
    cv', cl', rfl, Equiv.Sim.CallF3.plainVS_of_plainV hpw, hstep, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  · -- the resumed pair: `R_F5` mid-block after the call, the result slot dead (D-0019)
    have hpost : ∀ {T O : Type} (r : Runner T O), @Eq (CallE ~> CFGtop) r.ctx (mcfg_ctx F) →
        ∀ k : block_id ⊕ dvalue → CFGtop T,
        TauTo (r.run (ITree.bind (kV (.inr v8)) k) st)
          (r.run (ITree.bind (ITree.bind (denote_code rest' cv.va) (fun _ => denote_terminator vb.blk_term)) k)
            (Equiv.Sim.Call.callWrite id v8 st)) := by
      intro T O r _ k
      simp only [kV, bind_bind]
      exact Equiv.Sim.Call.VRun_call_post r id dt anns md hfa hra hmdv _ st v8
    have hdead : ∀ x', id = .IId x' → x' ∈ Equiv.Corr.deadF4 (Equiv.Corr.lower p) d := by
      intro x' hid
      subst hid
      refine List.mem_flatMap.2 ⟨vb, hmem, List.mem_filterMap.2 ⟨_, hci, ?_⟩⟩
      have hc : (Equiv.Corr.declNamesD (Equiv.Corr.lower p)).contains (Equiv.FragX.nm "puts") = true :=
        List.contains_iff_mem.2 hf
      simp only [hc, Bool.and_true]
      rw [ite_eq_left_of_eq_true _ _ (by decide +kernel)]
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
    -- the call keeps the OS state: the module makes no system call (`CallLibF6.noOsCalls_F6`, C2)
    have hos' : s'.os.started = false :=
      Equiv.Whole.RelF4.os_of_run (Module.call_keepsOs {} m (noOsCalls_F6 hC hp) _) hs' hos
    refine ⟨⟨hS.1, hS.2.1, fun r hr k => ?_⟩, d, w, hH, hG, hGLog, hLib, ?_,
      hos', Equiv.Whole.F6Mutations.Reach6.steps hRx (.step hstep (.refl _))⟩
    · rw [hpt, ← hS.2.1]
      exact hpost r hr k
    refine ⟨b, vb, sc0, pre ++ [((id, INSTR_Call (dt, EXP_Ident (ID_Global (Equiv.FragX.nm "puts"))) [p0] anns []), md)],
      rest', isr2, Equiv.Sim.Call.callWrite id v8 st,
      hb, hvb, hcur, hsc, by rw [hcode0]; simp, by rw [hins]; simp, ?_, ?_, hpost, ?_,
      Equiv.Whole.RelF3.framesF3_resume hFL ⟨hav', hac', hat', by rw [hm']⟩ (haf'.trans hFL.2.2.2.2.2.1), ?_,
      globalsLive4_resume hGL (Equiv.Bridge.MemMap.Le.refl μ) hFK hGK (by rw [had']), by rw [had']; exact hAd,
      hPd, ⟨?_, ?_, ?_, ?_, by rw [hm']; exact hInv.2.2.2.2⟩, fun X => ?_, Nat.le_refl _, ?_⟩
    · simpa [Equiv.Corr.codeSlots, List.append_assoc] using hCR2
    · rw [Equiv.Whole.RelF1.locals_callWrite]
      have hE' := Equiv.Whole.WildPairsF6.EnvRel6.push_none (t := cfty.ret)
        (w := .int 32 (.val (BitVec.ofNat 32 1))) hE
      cases id with
      | IId x' =>
        have hmx : (Equiv.Corr.deadF4 (Equiv.Corr.lower p) d).contains x' = true := List.contains_iff_mem.2 (hdead x' rfl)
        have := envRel6_add_notin v8 hE' (by
          simp only [List.filterMap_append, List.filterMap_cons, List.filterMap_nil,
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
      refine liveF6_resume_same (v := v8) hInv.1 ?_ rfl rfl rfl rfl (by rw [hpst]; cases id <;> rfl)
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
    · rw [hm']; exact hInv.2.2.2.1
    · exact (Classical.choose_spec (hLc X)).2 _ s' (LibCallL4.plainVAt_of hpw o s')
        (fun ht => hm' ▸ htfe ht)
    · refine ⟨fun x2 hx2 => ?_, ?_,
        ⟨⟨hac' ▸ hActs.1.1, Equiv.Ops.HeapSite.liveMarks_mono hActs.1.2 hac' (by rw [hm']; exact Nat.le_refl _)⟩,
          hActs.2.of_acts_eq hac'⟩,
        ?_, by rw [hm']; exact hCG,
        fun x2 hx2 => by
          cases hx2
          rw [hm']
          exact Equiv.Whole.RelF6Unnamed.UnnamedOk6.of_genv (hUO x rfl) (by rw [hpst]; cases id <;> rfl),
        htr'⟩
      · cases hx2
        exact ⟨hpc, rfl, hpt, rfl⟩
      · -- puts-roots: closed by `rootsF4_push_nonptr` (an `i8` result is no root)
        have hsc : ∀ c, sc0 ++ Equiv.Corr.codeSlots (pre ++ [((id, c), md)]) =
            (sc0 ++ Equiv.Corr.codeSlots pre) ++ [Equiv.Corr.slotOf id] := fun c => by
          simp [Equiv.Corr.codeSlots, List.append_assoc]
        rw [hsc]
        refine rootsF4_push_nonptr hRoots (fun _ h => by simp only [wR] at h; cases h) (fun i => ?_) hm' hac'
        rw [Equiv.Whole.RelF1.locals_callWrite]
        cases id with
        | IId x' =>
          simp only [Equiv.Corr.slotOf, Option.some.injEq, lvF4, Equiv.Sim.RMLaw.lookup_add]
          by_cases h : x' = i
          · simp only [h, ite_true, v8]
          · simp only [h, ite_false]
        | IVoid _ => simp [Equiv.Corr.slotOf]
      · -- puts-loglocals: `LocalsInLogG`/`MemInLogG` after `puts` (the new local is an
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


end Puts

/-- **The `puts`/`putchar` arm of `RetF6OfCallDecl`**, from the two
site cores. -/
theorem declResumeArm_puts : DeclResumeArmPuts := declResumeArm_puts_of putsSite_core6

end Equiv.Whole.ArgvStrEq
