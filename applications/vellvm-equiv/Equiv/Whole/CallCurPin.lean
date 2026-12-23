import Equiv.Whole.LibCallPin4
import Equiv.Whole.RelF4CallCur
import Equiv.Whole.OutOkPin

/-!
# The pinned `puts`/`putchar` leaves

`LibCallPin4.PinPutchar4` / `PinPuts4` are the per-callee leaves of `PinLibCall4`: at a cursor
pinned by `MidBlockF4At … lb b isp isr ρ s` and `CurL … lb b ρ isr s`, with `LibCallOkAt` at that
cursor, a call of the declaration `putchar` / `puts` takes one `StepF4'` step into `RPin` (`R_F4`
with `PinF4` beside it). Here they are proved at every F4 pair:

* `pinPutchar4_of`, `pinPuts4_of`: the leaves, from `CorrWith`, `InF4D` and `InF4L`.
* `leafPinPutchar4`, `leafPinPuts4`: the same at `LeafF4`, the family
  `LibCallPin4.leafPinLibCall4_of` consumes.

The proofs are `RelF4CallCur.call_step4_putchar_bs_cur` / `call_step4_puts_cur` with four changes:

* the cursor is `MidBlockF4At`'s pinned `lb b isp isr ρ s` instead of `MidBlockF4S`'s existential;
* the environment answer is `OutOkPin.outOkAt_putchar_pin` / `outOkAt_puts_pin` from `LibCallOkAt`
  at the cursor, in place of the `OutOkCur` premise;
* the conclusion is `StepF4'` (`putchar(poison)` and `puts` past its object are `CallUb4`, the
  `puts` non-`i8` byte is `ExcusedV4`, the call is `GlueF4.LibStep`);
* the resumed pair is `RPin`: `R_F4` as before, and `PinF4` at the same `MidBlockF4At`, with the
  cursor moved past the call by `LibOkExactReachCurL.curL_call` (`beginCall_decl`, the tail hide
  `OutOkPin.hideIf_run_tailOk`, the call's run, and `resumeI_decl_ret_tk` below).

The bodies otherwise repeat `RelF4CallCur`'s. Free of `sorry`.

Rule 6: the leaves take no premise beyond `PinLibCall4`'s own and the F4 pair facts; their
non-vacuity is that of `PinLibCall4`'s cursor premises (`LibOkExactLockGlueExamples`).
-/
open Equiv.Whole.RelF4
open Equiv.Bridge (PtrMap TyRel ValRel MemMap PtrRel)
open Equiv.Corr (CorrWith FuncRel FnWit VDef VBlock InF4D InF4L)
open Equiv.Ops (MemInv PtrFragCanon MemF3)
open Equiv.Ops.LiveBound (SizeBound)

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
open Vellvm.Semantics.TopLevel Vellvm.Syntax.TypToDtyp
open Equiv.Sim.VInstr Equiv.Sim.Instr LLVM2Lean.IR FVM Equiv.Whole.Glue Equiv.Whole.GlueF1
open Equiv.Whole.GlueF4 (StepF4 StepF4' GlobalsInv LibTable)
open Equiv.Whole.RunHypF3 (VPos SegAt)
open Equiv.Whole.GlueF3 (mainPos0 mainPosArgc PadG)
open Equiv.Whole.RelF3 (AtBlockF3 MidBlockF3 LocalsLive)
open Equiv.Whole.RelF1 (HeadF1)
open Equiv.Whole.RelEntry (ArgsRel)
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false
namespace Equiv.Whole.CallCurPin

open Equiv.Whole.RelF4 Equiv.Whole.RelF4EnvAt
open Equiv.Whole.LibOkExactF4Stmt (CurL MidBlockF4At PinF4 LibCallOkAt TailOk tailB hideIf midBlockF4_iff)
open Equiv.Whole.LibOkExactLockGlue (RPin LeafF4)
open Equiv.Whole.LibCallPin4 (PinLibCallAt4 PinPutchar4 PinPuts4)
open Equiv.Whole.LibOkExactReachCurL (curL_call)

/-- The callee's `ret w` back into the calling block, for a plain call of a declaration of any
tail kind but `musttail` (`LibCallL4.resumeI_decl_ret`, with `tailB` and the declaration's
`CalleeLate`): at a `tail` call, the caller's frame is empty, so unhiding it changes nothing. -/
private theorem resumeI_decl_ret_tk [Who] {m : Module} {o : Orc} {caller : Func} {ρ : Env} {d : DeclId}
    {dc : Decl} {fty : FnTy} {args : List Arg} {tk : TailKind} {cc : Option CallConv}
    {vs : List Val} {w : Val} {s₁ : St}
    (hd : m.decls[d]? = some dc) (hpa : dc.paramAttrs.all (· == {}) = true)
    (hat : args.all (fun a => a.attrs == {}) = true) (hw : LibCallL4.PlainVAt o s₁ w)
    (hmt : tk ≠ .musttail)
    (htl : tk = .tail → caller.paramAttrs.all (·.byval.isNone) = true ∧ TopFrameEmpty s₁.mem) :
    ((resumeI caller ρ ⟨.external d, fty, args, {}, {}, tk, {}, cc⟩ {} vs
      (CalleeLate.of m vs false (.decl d)) (tailB tk)
      (Call.copyCharge ⟨.external d, fty, args, {}, {}, tk, {}, cc⟩ {}) (.ret w) : M (Val ⊕ Ret))).run
      o s₁ = .ret [] (.ok (.inl w), s₁) := by
  rw [LibCallL4.calleeLate_decl hd hpa]
  by_cases ht : tk = .tail
  · subst ht
    obtain ⟨hcb, hte⟩ := htl rfl
    have hs2 : s₁.setMem (s₁.hideMem false) = s₁ := by rw [St.hideMem_of_empty hte]; rfl
    have hch : Call.copyCharge ⟨.external d, fty, args, {}, {}, .tail, {}, cc⟩ ({} : SemCfg) = 0 := by
      simp only [Call.copyCharge, byvalBytes]
      refine Equiv.Sim.L.byvalBytes_plain _ _ 0 ?_
      simpa [List.all_map] using hat
    have h0 := LibCallL4.resumeI_decl_ret (cfg := {}) (caller := caller) (ρ := ρ) (d := d) (fty := fty)
      (tk := .tail) (cc := cc) (vs := vs) hat hw
    have htb : tailB TailKind.tail = true := rfl
    simp only [resumeI, hch, htb, releaseCopies_zero, ↓reduceIte, Bool.false_eq_true, pure_bind] at h0 ⊢
    rw [FVM.SemM.run_bind, Equiv.Sim.L.run_hideFrame hcb s₁, hs2]
    simp only [FVM.T.ret_bind, FVM.T.prepend_nil]
    exact h0
  · have htb : tailB tk = false := by cases tk <;> simp_all [tailB]
    rw [htb]
    exact LibCallL4.resumeI_decl_ret hat hw

/-- **(ii.a) `putchar` at a pinned cursor**, at every F4 pair. -/
theorem pinPutchar4_of {q : mcfg dtyp} {ws : List FnWit} {m : Module}
    {F : Vellvm.Utils.IntMaps.IntMap function_denotation} {genv : rmap dvalue} {o : Orc}
    {fL : FnId} {argsL : M (List Val)} {w : FnWit} {d : VDef} {cv : SegV} {cl : SegL}
    (hC : CorrWith ws q m) (hD0 : InF4D q) (hL0 : InF4L m) :
    PinPutchar4 q ws m F genv o fL argsL w d cv cl := by
  letI : Who := Who.main
  intro μ x hH hS hG hGLog hLib lb b isp isr ρ s hM hCurL hos hLC id dt args anns obs md rest' hcode hf
  have hD : Equiv.Corr.f4frD? false q = true := hD0
  have hL : Equiv.Corr.bodyL4? false m = true ∧ Equiv.Corr.sigL4a? m = true :=
    ⟨hL0.1, Equiv.Corr.sigL4a?_of_sigL4? hL0.2⟩
  have hH' := hH
  obtain ⟨hfn, hd, hwf, hR, hbm, hty, hT⟩ := hH'
  obtain ⟨vb, sc0, pre, rest, st, hb, hvb, hcur, hsc, hcode0, hins, hCR, hE, hV,
    hFV, hFL, hMF, hGL, hAd, hPd, hInv, hrun, hfuel, hpos, hRoots, hActs, hLGx, hCG⟩ := hM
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
  have hcall := Equiv.Corr.callOkD4_of_f4frD hD hdm hmem hci ⟨_, _, _, _, rfl⟩
  obtain ⟨sN, hfe, hcno, hcal, hcty, hAR, hobs, hcc, hccs, hfaR, hrs, hmdv, hmd, htail⟩ := hCRel
  injection hfe with hfe; injection hfe with hfe; injection hfe with hfe
  subst hobs
  -- the callee is the declaration `putchar`
  obtain ⟨dI, dc, hcE, hdI, hdn⟩ : ∃ dI dc, c.callee = .external dI ∧ m.decls[dI]? = some dc ∧
      string.ofString dc.name = string.ofString "putchar" := by
    clear hAR hrs hcty hcno
    generalize c.callee = ce at hcal ⊢
    cases hcal with
    | @defined g fn hg hnm =>
      exfalso
      obtain ⟨dfg, -, -, -, -, -, hdgm, hnmg, -⟩ :=
        Equiv.Whole.CallGlue.callee_defn hC hT hg (inF4D_hA hD)
      have hdef : Equiv.FragX.nm "putchar" ∈ Equiv.Corr.defNamesD q :=
        List.mem_map.2 ⟨dfg, hdgm, by rw [hnmg, hnm, ← hfe]; rfl⟩
      have h2 := (List.nodup_append.1 (Equiv.Corr.f4frD?_nodup hD)).1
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
  have hdok := List.all_eq_true.1 (Equiv.Corr.f4frD?_declOk hD) vd hvdm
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
  have hcall' := hcall
  simp only [Equiv.Corr.callOkD4, Bool.and_eq_true] at hcall'
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, hFa⟩, hann⟩, -⟩, -⟩, -⟩, -⟩ := hcall'
  have hann' := Equiv.Sim.CallF3.anns_tail_of_D3 anns hann
  have hnmD : ∀ y ∈ Equiv.Corr.deadF4 q d,
      args.any (fun ((_, e), _) => Equiv.Corr.mentionsD y e) = false := by
    intro y hy
    have h := Equiv.Corr.noDead_of_f4frD hD hdm hy hmem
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
    have h0 := Equiv.Corr.instr_not_mentions_argv (Equiv.Corr.argvUnusedD_of_f4frD hD hdm) hy hmem hci
    simp only [Equiv.Corr.instrMentionsD, Bool.or_eq_false_iff, List.any_eq_false] at h0
    exact Equiv.Corr.not_ident_of_mentionsD (by simpa using h0.2 p hp)
  have hpo : ∀ p ∈ args, Equiv.Corr.opdPtrOkD p.1 = true := by
    intro p hp
    have h := Equiv.Corr.ptrConstOkD_of_f4frD hD hdm
    simp only [Equiv.Corr.ptrConstOkD, List.all_eq_true, Bool.and_eq_true] at h
    have h2 := (h vb hmem).1.2 _ hci
    simp only [Equiv.Corr.instrOpdsD, List.all_eq_true, List.mem_map] at h2
    exact h2 _ ⟨p, hp, rfl⟩
  -- `GlobalOpd m` at the arguments: `callOkD4`'s typed F4 atoms
  have hgo : ∀ p ∈ args, Equiv.Sim.InstrF4Mem.GlobalOpd m p.1.2 := globalOpd_of_callOkD4 hC hcall
  have hLL : Equiv.Sim.LocalsLive4.LocalsLive4 μ s.mem (Equiv.Corr.argvOf d) (locals st) ρ := by
    have := localsLive4_of_liveF4 hInv.1
    rwa [hpst] at this
  have hFt : args.all (fun p => Equiv.Corr.tatomD4 (Equiv.Corr.globNamesD q) p.1 && Equiv.Corr.opdPtrOkD p.1) = true := by
    rw [List.all_eq_true] at hFa ⊢
    intro p hp'
    have := hFa p hp'
    simp only [Bool.and_eq_true] at this ⊢
    exact ⟨this.1, hpo p hp'⟩
  have hc : ∀ a ∈ c.args, Opd.check m _ a.val a.ty = .ok () := fun a ha =>
    hops (a.val, a.ty) (by simp [LLVM2Lean.IR.Inst.opdTys, LLVM2Lean.IR.Call.opdTys]; exact .inr ⟨a, ha, rfl, rfl⟩)
  obtain ⟨dvs, vsL, hvs, hl1, hl2, hp⟩ :=
    Equiv.Sim.CallF4.args_sim4 (o := o) hE hLL hGL hMF.inv.wf.nonnull hARm hFt hgo hxa hc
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
  have hat0E : a0.attrs = {} := by simpa using hat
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
      (fun ht => ⟨hcb_of_InF4L_a hL hfn, htfe ht⟩) rfl hev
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
    have hdvsP : [p0].mapM (fun p => Equiv.Sim.LocalsLive4.atomVal4 (locals st) (globals st) (some p.1.1) p.1.2) =
        some [DVALUE_Base DVALUE_Poison] := by rw [hgst]; exact hvs
    refine .inr (.inr (.inr ⟨
      string% "putc got non-i32 argument " ++ show_dvalue (DVALUE_Base DVALUE_Poison),
      "poison argument to a library function", s, ?_, ?_⟩))
    · intro T O r hr _ _ hcu k
      refine (hV r hr k).trans ?_
      rw [bind_bind, denote_code_cons, bind_bind]
      refine (Equiv.Sim.CallF4.VRun_call_to_event4 r id dt (string.ofString "putchar") [p0] anns md cv.va hint
        hpa hfa _ st _ fv hdvsP hfv).trans ?_
      exact hcu _ _ st _ (by rw [hr]; exact putchar_poison_ub F fv hlk hT.1 dt p0.1.1 (anns_cconv anns) st)
    · intro X
      obtain ⟨kL, hkL, -⟩ := hLc X
      rw [hrun X]
      show (blockStep (stepI {} m (GlueF4.declFix m X) cl.f cl.fn lb ρ _ _)).run o s = _
      rw [hkL, Equiv.Whole.LibIOF4.L.putchar_call_poison m dI dc _ {} o s hdI hbi hpaE]
      rfl
  obtain ⟨s', hs', hm', hac', hav', hat', haf', had'⟩ :=
    LibIOEnvAt.L.putchar_call' m dI dc (Bridge.Int.toBV 32 x32) ([a0].map (·.ty)) {} o s
      (OutOkPin.outOkAt_putchar_pin hLC hmt (fun ht => ⟨hcb_of_InF4L_a hL hfn, htfe ht⟩) hdI hbi
        hfty hva hat0E hpaE hraE hplain hK (mayRunThreads_F4 hC hD)
        (Equiv.Sim.CallF4.evalsTo_run hev0) hpl0) hdI hbi
      (replaces_putchar m) hplain.meet_empty hpaE hK (mayRunThreads_F4 hC hD) hos
  -- Vellvm: the call instruction up to its call event, `putchar`'s output, and the call's write
  have hdvs : [p0].mapM (fun p => Equiv.Sim.LocalsLive4.atomVal4 (locals st) (globals st) (some p.1.1) p.1.2) =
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
      refine (Equiv.Sim.CallF4.VRun_call_to_event4 r id dt (string.ofString "putchar") [p0] anns md cv.va hint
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
  refine .inr (.inr (.inl ⟨dt, anns_cconv anns, fv,
    [(p0.1.1, DVALUE_Base (DVALUE_I 32 x32))], kV, st, st,
    Vellvm.Semantics.Libraries.putchar_denotation,
    [Vellvm.Numeric.Integers.repr 8 (Vellvm.Numeric.Integers.unsigned 32 x32)], v8, dI, dc,
    [Val.int 32 (.val (Bridge.Int.toBV 32 x32))], [a0].map (·.ty), {},
    .int 32 (.val (BitVec.ofNat 32 ((Bridge.Int.toBV 32 x32).toNat % 256))), s, s',
    fun X => Classical.choose (hLc X), hVc, hlk, .inr rfl, hdI, .inr hbi, ?_, ?_, μ,
    ⟨{ x.top with code := rest' }, x.callers, Equiv.Sim.Call.callWrite id v8 st, x.log⟩,
    Equiv.Bridge.MemMap.Le.refl μ, ?_, rfl, Equiv.Whole.RunHypF3.LogExt.refl _,
    Equiv.Whole.RelF1.nCalls rest', hfuel', ?_⟩))
  · intro X
    rw [hrun X, Equiv.Whole.GlueF1.thenL_eq_thenK]
    exact (Classical.choose_spec (hLc X)).1
  · rw [hs', Equiv.Whole.LibIOF4.V.putchar_bytes]; rfl
  · -- F4's run machine: the `putchar` call as one `LibCallStep.io`
    obtain ⟨xtop, xcs, xst, xlog⟩ := x
    simp only at hpst hcode
    subst hpst
    refine GlueF4.VSteps4.single ⟨.inr ⟨GlueF4.LibCallStep.io xtop _ rest' xcs xst xst
      (Equiv.Sim.Call.callWrite id v8 xst) xlog dt (anns_cconv anns) fv
      [(p0.1.1, DVALUE_Base (DVALUE_I 32 x32))] (Equiv.Sim.Call.callPost id dt anns md) _
      [Vellvm.Numeric.Integers.repr 8 (Vellvm.Numeric.Integers.unsigned 32 x32)] hcode ?_
      (by simp only [GlueF4.libIntr?]; decide +kernel) hlk (.inr rfl),
      GlueF4.LibHeadOK.of_io hcode (GlueF4.libIO?_putchar hf)⟩, by cases id <;> rfl⟩
    intro T O r hr hlaw k
    refine ⟨(Equiv.Sim.CallF4.VRun_call_to_event4 r id dt (string.ofString "putchar") [p0] anns md xtop.va hint
        hpa hfa _ xst _ fv hdvs hfv), ?_⟩
    obtain ⟨k', h1, h2⟩ := hlaw _ _ xst _ (.inr v8) xst (by
      rw [hr]; exact putchar_spec F fv hlk hT.1 dt p0.1.1 (anns_cconv anns) x32 xst)
    exact ⟨k', h1, h2.trans (Equiv.Sim.Call.VRun_call_post r id dt anns md hfa hra hmdv k xst v8)⟩
  · -- the resumed pair: `R_F4` mid-block after the call, the result slot dead (D-0019)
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
    -- the call keeps the OS state: the module makes no system call (`RelF4.noOsCalls_of_setting`, C2)
    have hos' : s'.os.started = false :=
      os_of_run (Module.call_keepsOs {} m (noOsCalls_of_setting hC hD hL.1) _) hs' hos
    have hGK : GlueF4.GlobsKept s.mem s'.mem := by
      rw [hm']; exact GlueF4.GlobsKept.refl _
    have hFK : Equiv.Whole.GlueF3.FixedKept s.mem s'.mem := by
      rw [hm']; exact Equiv.Whole.GlueF3.FixedKept.refl _
    refine ⟨⟨⟨hS.1, hS.2.1, fun r hr k => ?hTau⟩, d, w, hH, hG, hGLog, hLib, Or.inr
      ⟨lb, b, isp ++ [.call ⟨.external dI, cfty, [a0], {}, {}, ctk, {}, none⟩], isr2,
        ρ.push (.int 32 (.val (BitVec.ofNat 32 ((Bridge.Int.toBV 32 x32).toNat % 256)))), s', ?hMid, hos'⟩⟩,
      d, w, hH, .inr ⟨lb, b, isp ++ [.call ⟨.external dI, cfty, [a0], {}, {}, ctk, {}, none⟩], isr2,
        ρ.push (.int 32 (.val (BitVec.ofNat 32 ((Bridge.Int.toBV 32 x32).toNat % 256)))), s', ?hMid, ?hCur, hos'⟩⟩
    case hTau =>
      rw [hpt, ← hS.2.1]
      exact hpost r hr k
    case hCur =>
      -- the cursor after the call (`curL_call`): `beginCall`, the tail hide, `retAttrs`, the
      -- call's run `hs'` and `resumeI` back into the block with the result
      exact curL_call hfn hCurL
        (LibCallL4.beginCall_decl hdI hfty hva hat hpaB hraE hplain.returnsTwice rfl hev)
        (OutOkPin.hideIf_run_tailOk hmt (fun ht => ⟨hcb_of_InF4L_a hL hfn, htfe ht⟩))
        (by simp only [CallTarget.retAttrs, Code.retAttrs, LibCallL4.decl?_of hdI, pure_bind, hraE]; rfl)
        hs' (resumeI_decl_ret_tk hdI hpaB hat (LibCallL4.plainVAt_of hpw o s') hmt
          (fun ht => ⟨hcb_of_InF4L_a hL hfn, hm' ▸ htfe ht⟩))
    refine ⟨vb, sc0, pre ++ [((id, INSTR_Call (dt, EXP_Ident (ID_Global (Equiv.FragX.nm "putchar"))) [p0] anns []), md)],
      rest', Equiv.Sim.Call.callWrite id v8 st,
      hb, hvb, hcur, hsc, by rw [hcode0]; simp, by rw [hins]; simp, ?_, ?_, hpost, ?_,
      Equiv.Whole.RelF3.framesF3_resume hFL ⟨hav', hac', hat', by rw [hm']⟩ (haf'.trans hFL.2.2.2.2.2.1), ?_,
      globalsLive4_resume hGL (Equiv.Bridge.MemMap.Le.refl μ) hFK hGK (by rw [had']), by rw [had']; exact hAd,
      hPd, ⟨?_, ?_, ?_, ?_, ?_, by rw [hm']; exact hInv.2.2.2.2.2⟩, fun X => ?_, Nat.le_refl _, ?_⟩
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
        ?_, by rw [hm']; exact hCG⟩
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

/-- **(ii.b) `puts` at a pinned cursor**, at every F4 pair. -/
theorem pinPuts4_of {q : mcfg dtyp} {ws : List FnWit} {m : Module}
    {F : Vellvm.Utils.IntMaps.IntMap function_denotation} {genv : rmap dvalue} {o : Orc}
    {fL : FnId} {argsL : M (List Val)} {w : FnWit} {d : VDef} {cv : SegV} {cl : SegL}
    (hC : CorrWith ws q m) (hD0 : InF4D q) (hL0 : InF4L m) :
    PinPuts4 q ws m F genv o fL argsL w d cv cl := by
  letI : Who := Who.main
  intro μ x hH hS hG hGLog hLib lb b isp isr ρ s hM hCurL hos hLC id dt args anns obs md rest' hcode hf
  have hD : Equiv.Corr.f4frD? false q = true := hD0
  have hL : Equiv.Corr.bodyL4? false m = true ∧ Equiv.Corr.sigL4a? m = true :=
    ⟨hL0.1, Equiv.Corr.sigL4a?_of_sigL4? hL0.2⟩
  have hH' := hH
  obtain ⟨hfn, hd, hwf, hR, hbm, hty, hT⟩ := hH'
  obtain ⟨vb, sc0, pre, rest, st, hb, hvb, hcur, hsc, hcode0, hins, hCR, hE, hV,
    hFV, hFL, hMF, hGL, hAd, hPd, hInv, hrun, hfuel, hpos, hRoots, hActs, hLGx, hCG⟩ := hM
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
  have hcall := Equiv.Corr.callOkD4_of_f4frD hD hdm hmem hci ⟨_, _, _, _, rfl⟩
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
        Equiv.Whole.CallGlue.callee_defn hC hT hg (inF4D_hA hD)
      have hdef : Equiv.FragX.nm "puts" ∈ Equiv.Corr.defNamesD q :=
        List.mem_map.2 ⟨dfg, hdgm, by rw [hnmg, hnm, ← hfe]; rfl⟩
      have h2 := (List.nodup_append.1 (Equiv.Corr.f4frD?_nodup hD)).1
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
  have hdok := List.all_eq_true.1 (Equiv.Corr.f4frD?_declOk hD) vd hvdm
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
  have hcall' := hcall
  simp only [Equiv.Corr.callOkD4, Bool.and_eq_true] at hcall'
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨-, hlibA⟩, -⟩, hFa⟩, hann⟩, -⟩, -⟩, -⟩, -⟩ := hcall'
  have hann' := Equiv.Sim.CallF3.anns_tail_of_D3 anns hann
  have hnmD : ∀ y ∈ Equiv.Corr.deadF4 q d,
      args.any (fun ((_, e), _) => Equiv.Corr.mentionsD y e) = false := by
    intro y hy
    have h := Equiv.Corr.noDead_of_f4frD hD hdm hy hmem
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
    have h0 := Equiv.Corr.instr_not_mentions_argv (Equiv.Corr.argvUnusedD_of_f4frD hD hdm) hy hmem hci
    simp only [Equiv.Corr.instrMentionsD, Bool.or_eq_false_iff, List.any_eq_false] at h0
    exact Equiv.Corr.not_ident_of_mentionsD (by simpa using h0.2 p hp)
  have hpo : ∀ p ∈ args, Equiv.Corr.opdPtrOkD p.1 = true := by
    intro p hp
    have h := Equiv.Corr.ptrConstOkD_of_f4frD hD hdm
    simp only [Equiv.Corr.ptrConstOkD, List.all_eq_true, Bool.and_eq_true] at h
    have h2 := (h vb hmem).1.2 _ hci
    simp only [Equiv.Corr.instrOpdsD, List.all_eq_true, List.mem_map] at h2
    exact h2 _ ⟨p, hp, rfl⟩
  -- `GlobalOpd m` at the arguments: `callOkD4`'s typed F4 atoms
  have hgo : ∀ p ∈ args, Equiv.Sim.InstrF4Mem.GlobalOpd m p.1.2 := globalOpd_of_callOkD4 hC hcall
  have hLL : Equiv.Sim.LocalsLive4.LocalsLive4 μ s.mem (Equiv.Corr.argvOf d) (locals st) ρ := by
    have := localsLive4_of_liveF4 hInv.1
    rwa [hpst] at this
  have hFt : args.all (fun p => Equiv.Corr.tatomD4 (Equiv.Corr.globNamesD q) p.1 && Equiv.Corr.opdPtrOkD p.1) = true := by
    rw [List.all_eq_true] at hFa ⊢
    intro p hp'
    have := hFa p hp'
    simp only [Bool.and_eq_true] at this ⊢
    exact ⟨this.1, hpo p hp'⟩
  have hc : ∀ a ∈ c.args, Opd.check m _ a.val a.ty = .ok () := fun a ha =>
    hops (a.val, a.ty) (by simp [LLVM2Lean.IR.Inst.opdTys, LLVM2Lean.IR.Call.opdTys]; exact .inr ⟨a, ha, rfl, rfl⟩)
  obtain ⟨dvs, vsL, hvs, hl1, hl2, hp⟩ :=
    Equiv.Sim.CallF4.args_sim4 (o := o) hE hLL hGL hMF.inv.wf.nonnull hARm hFt hgo hxa hc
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
      GlueF4.ExcusedV4 q F x cv ∨ PutsStrNoZero μ s st dv0 w0 := by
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
      exact puts_global_arg hD hG hGLog hInv.2.2.1 hInv.2.2.2.1 hMF.inv hInv.2.2.2.2.2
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
      refine .inr (.inl (GlueF4.putsPoisonV_excused ⟨x, .refl x, hS, ?_⟩))
      have hat0' : Equiv.Sim.LocalsLive4.atomVal4 (locals x.st) (globals x.st) (some p0.1.1) p0.1.2 =
          some (DVALUE_Base (DVALUE_Pointer (addr, some [aid]))) := by
        rw [hpst, hgst]; exact hat0
      refine ⟨id, dt, _, p0.1.1, p0.1.2, p0.2, anns, _, md, rest', fv, (addr, some [aid]), k, dk,
        hcode, Equiv.Whole.PutsStrF4.evalTo_global (hpst ▸ hfv), hlk,
        fun r _ kk' => Equiv.Sim.InstrF4Mem.VRun_atom4 r _ _ kk' _ _ hat0', ?_, ?_, hbad⟩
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
  have hat0E : a0.attrs = {} := by simpa using hat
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
      (fun ht => ⟨hcb_of_InF4L_a hL hfn, htfe ht⟩) rfl hev
  -- LLVM2Lean: `puts`'s run
  -- every live action of `s` is kinds-free (`hK`): `ActsF4`'s `PlainActs`
  have hK : s.acts.all (·.kindsFree) = true := Equiv.Ops.HeapSite.hK_of_plain hActs.1
  have hint : Vellvm.Semantics.IntrinsicsDefinitions.lookup_intrinsic (string.ofString "puts") = none := by
    decide +kernel
  rcases hstr3 with ⟨addr, aid, bk, base, xs, aa, kk, rfl, rfl, hι, hnz, hacc, hpa', hkk, hhid, hck, hkl,
    hsz, hpass⟩ | hxv | hnzc
  rotate_left
  · exact .inr (.inl hxv)
  · -- (iii) no zero within `@g`'s object: UB on both sides inside the call (`GlueF4.CallUb4`, StepF4's
    -- alternative 8). Vellvm: the `i8` load past the object in `i8_str_index` is UB
    -- (`Puts.puts_callUbSpec_past`), reached under `CallUbLaw`; LLVM2Lean: `readCStr` past the block
    -- is UB (`PutsUbF4L.puts_call_past`: call lift with `readCStr_ub_of_loads`).
    obtain ⟨addr, aid, bk, base, xs, aa, kk, rfl, rfl, hι, hnz, hlv, hend, hlL, haa, hkk, hhid, hck,
      hkl, hszk, hpass⟩ := hnzc
    have hdvsU : [p0].mapM (fun p => Equiv.Sim.LocalsLive4.atomVal4 (locals st) (globals st) (some p.1.1) p.1.2) =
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
      refine (Equiv.Sim.CallF4.VRun_call_to_event4 r id dt (string.ofString "puts") [p0] anns md cv.va hint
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
    LibIOEnvAt.puts_agree' r (anns_cconv anns) dt p0.1.1 K μ st s.mem hMF.inv addr aid
      bk base hι xs hnz hacc m dI dc aa ([a0].map (·.ty)) {} o s rfl
      (OutOkPin.outOkAt_puts_pin hLC hmt (fun ht => ⟨hcb_of_InF4L_a hL hfn, htfe ht⟩) hdI hbi
        hfty hva hat0E hpaE hraE hplain hK (mayRunThreads_F4 hC hD)
        (Equiv.Sim.CallF4.evalsTo_run hev0) hpl0 hpa'
        (Equiv.Whole.LibIOF4.Puts.readCStr_of_loads s.mem _ xs hnz (fun i hi => (hacc i hi).2.2.2.2)
            kk hkk hhid hck hkl hsz) hpass) hdI hbi (replaces_puts m)
      hplain.meet_empty hpaE hK (mayRunThreads_F4 hC hD) hpa' kk hkk hhid hck hkl hsz hpass hos
  obtain ⟨s', hs', hm', hac', hav', hat', haf', had'⟩ :=
    (hagree (VRunner (mcfg_ctx F) Unit) (fun _ => Ret ())).2
  -- Vellvm: the call instruction up to its call event, `puts`'s output, and the call's write
  have hdvs : [p0].mapM (fun p => Equiv.Sim.LocalsLive4.atomVal4 (locals st) (globals st) (some p.1.1) p.1.2) =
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
      refine (Equiv.Sim.CallF4.VRun_call_to_event4 r id dt (string.ofString "puts") [p0] anns md cv.va hint
        hpa hfa _ st _ fv hdvs hfv).trans (.of_eq ?_)
      simp only [kV, bind_bind]; rfl
    · refine hlaw _ _ st _ (.inr v8) st ?_
      rw [hr]; exact puts_spec F fv hlk hT.1 dt p0.1.1 (anns_cconv anns) addr aid bsV st fun r K => (hagree r K).1
  have hpw : Equiv.Sim.InstrF2.PlainV (LibIOEnvAt.putsRet o (HasTicks.tick s .env)) :=
    fun what _ => by
      unfold checkAttrsAll LibIOEnvAt.putsRet
      simp [ValMd.applyPoison, checkDeref, show ({} : ParamAttrs).unchecked = none from rfl, ValMd.applyLeaf]
      intro h; exact absurd rfl h
  have hfuel' : Equiv.Whole.RelF1.nCalls rest' < cl.fuel := by
    have hfn := Equiv.Whole.RelF1.nCalls_call [] rest' id dt
      (EXP_Ident (ID_Global (Equiv.FragX.nm "puts"))) [p0] anns [] md
    simp only [List.nil_append] at hfn
    omega
  refine .inr (.inr (.inl ⟨dt, anns_cconv anns, fv, [(p0.1.1, DVALUE_Base (DVALUE_Pointer (addr, some [aid])))], kV, st, st,
    Vellvm.Semantics.Libraries.puts_denotation,
    bsV, v8, dI, dc,
    [Val.ptr (.val (Equiv.Ops.blockPtr bk addr base))], [a0].map (·.ty), {},
    LibIOEnvAt.putsRet o (HasTicks.tick s .env), s, s',
    fun X => Classical.choose (hLc X), hVc, hlk, .inl rfl, hdI, .inl hbi, ?_, ?_, μ,
    ⟨{ x.top with code := rest' }, x.callers, Equiv.Sim.Call.callWrite id v8 st, x.log⟩,
    Equiv.Bridge.MemMap.Le.refl μ, ?_, rfl, Equiv.Whole.RunHypF3.LogExt.refl _,
    Equiv.Whole.RelF1.nCalls rest', hfuel', ?_⟩))
  · intro X
    rw [hrun X, Equiv.Whole.GlueF1.thenL_eq_thenK]
    exact (Classical.choose_spec (hLc X)).1
  · exact hs'
  · -- F4's run machine: the `puts` call as one `LibCallStep.io`
    obtain ⟨xtop, xcs, xst, xlog⟩ := x
    simp only at hpst hcode
    subst hpst
    refine GlueF4.VSteps4.single ⟨.inr ⟨GlueF4.LibCallStep.io xtop _ rest' xcs xst xst
      (Equiv.Sim.Call.callWrite id v8 xst) xlog dt (anns_cconv anns) fv
      [(p0.1.1, DVALUE_Base (DVALUE_Pointer (addr, some [aid])))] (Equiv.Sim.Call.callPost id dt anns md) _
      bsV hcode ?_
      (by simp only [GlueF4.libIntr?]; decide +kernel) hlk (.inl rfl),
      GlueF4.LibHeadOK.of_io hcode (GlueF4.libIO?_puts hf)⟩, by cases id <;> rfl⟩
    intro T O r hr hlaw k
    refine ⟨(Equiv.Sim.CallF4.VRun_call_to_event4 r id dt (string.ofString "puts") [p0] anns md xtop.va hint
        hpa hfa _ xst _ fv hdvs hfv), ?_⟩
    obtain ⟨k', h1, h2⟩ := hlaw _ _ xst _ (.inr v8) xst (by
      rw [hr]; exact puts_spec F fv hlk hT.1 dt p0.1.1 (anns_cconv anns) addr aid bsV xst fun r K => (hagree r K).1)
    exact ⟨k', h1, h2.trans (Equiv.Sim.Call.VRun_call_post r id dt anns md hfa hra hmdv k xst v8)⟩
  · -- the resumed pair: `R_F4` mid-block after the call, the result slot dead (D-0019)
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
    -- the call keeps the OS state: the module makes no system call (`RelF4.noOsCalls_of_setting`, C2)
    have hos' : s'.os.started = false :=
      os_of_run (Module.call_keepsOs {} m (noOsCalls_of_setting hC hD hL.1) _) hs' hos
    have hGK : GlueF4.GlobsKept s.mem s'.mem := by
      rw [hm']; exact GlueF4.GlobsKept.refl _
    have hFK : Equiv.Whole.GlueF3.FixedKept s.mem s'.mem := by
      rw [hm']; exact Equiv.Whole.GlueF3.FixedKept.refl _
    refine ⟨⟨⟨hS.1, hS.2.1, fun r hr k => ?hTau⟩, d, w, hH, hG, hGLog, hLib, Or.inr
      ⟨lb, b, isp ++ [.call ⟨.external dI, cfty, [a0], {}, {}, ctk, {}, none⟩], isr2,
        ρ.push (LibIOEnvAt.putsRet o (HasTicks.tick s .env)), s', ?hMid, hos'⟩⟩,
      d, w, hH, .inr ⟨lb, b, isp ++ [.call ⟨.external dI, cfty, [a0], {}, {}, ctk, {}, none⟩], isr2,
        ρ.push (LibIOEnvAt.putsRet o (HasTicks.tick s .env)), s', ?hMid, ?hCur, hos'⟩⟩
    case hTau =>
      rw [hpt, ← hS.2.1]
      exact hpost r hr k
    case hCur =>
      -- the cursor after the call (`curL_call`): `beginCall`, the tail hide, `retAttrs`, the
      -- call's run `hs'` and `resumeI` back into the block with the result
      exact curL_call hfn hCurL
        (LibCallL4.beginCall_decl hdI hfty hva hat hpaB hraE hplain.returnsTwice rfl hev)
        (OutOkPin.hideIf_run_tailOk hmt (fun ht => ⟨hcb_of_InF4L_a hL hfn, htfe ht⟩))
        (by simp only [CallTarget.retAttrs, Code.retAttrs, LibCallL4.decl?_of hdI, pure_bind, hraE]; rfl)
        hs' (resumeI_decl_ret_tk hdI hpaB hat (LibCallL4.plainVAt_of hpw o s') hmt
          (fun ht => ⟨hcb_of_InF4L_a hL hfn, hm' ▸ htfe ht⟩))
    refine ⟨vb, sc0, pre ++ [((id, INSTR_Call (dt, EXP_Ident (ID_Global (Equiv.FragX.nm "puts"))) [p0] anns []), md)],
      rest', Equiv.Sim.Call.callWrite id v8 st,
      hb, hvb, hcur, hsc, by rw [hcode0]; simp, by rw [hins]; simp, ?_, ?_, hpost, ?_,
      Equiv.Whole.RelF3.framesF3_resume hFL ⟨hav', hac', hat', by rw [hm']⟩ (haf'.trans hFL.2.2.2.2.2.1), ?_,
      globalsLive4_resume hGL (Equiv.Bridge.MemMap.Le.refl μ) hFK hGK (by rw [had']), by rw [had']; exact hAd,
      hPd, ⟨?_, ?_, ?_, ?_, ?_, by rw [hm']; exact hInv.2.2.2.2.2⟩, fun X => ?_, Nat.le_refl _, ?_⟩
    · simpa [Equiv.Corr.codeSlots, List.append_assoc] using hCR2
    · rw [Equiv.Whole.RelF1.locals_callWrite]
      have hE' := EnvRel.push_none (t := cfty.ret)
        (w := LibIOEnvAt.putsRet o (HasTicks.tick s .env)) hE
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
        ?_, by rw [hm']; exact hCG⟩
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

/-- **The `putchar` leaf at `LeafF4`**. -/
theorem leafPinPutchar4 : LeafF4 PinPutchar4 :=
  fun _ _ _ hC hD hL _ _ _ _ _ _ _ _ _ _ _ => pinPutchar4_of hC hD hL

/-- **The `puts` leaf at `LeafF4`**. -/
theorem leafPinPuts4 : LeafF4 PinPuts4 :=
  fun _ _ _ hC hD hL _ _ _ _ _ _ _ _ _ _ _ => pinPuts4_of hC hD hL

end Equiv.Whole.CallCurPin
