import Equiv.Whole.CallStep4LibX
import Equiv.Whole.PrefixLockL4
import Equiv.Whole.PrefixLockLkExamples
import Equiv.Whole.ExamplesRunF4

/-!
# Rule 6 for leg L of the prefix lock

Rule-6 instances for the prefix lock's library leg (leg L) on `putchar.ll`'s real entry. This file
proves no leg: it shows that the disjuncts the leg uses are inhabited at real positions, and that the
`LibOk` premise is what selects them.

* **`LibStep1` is inhabited at `R_F4X`**.
  `putchar_libStep1_main0`: at every `LibOk` oracle, `putchar.ll`'s `@main` entry (`lockAt_main0_real`,
  Vellvm's `entry_main0_F4` and LLVM2Lean's `initModule`) is in `R_F4X` at `mainPos0`. Its first
  instruction, `putchar(i32 79)`, takes `StepLib1`'s `LibStep1` alternative, with one `VStep4` to a
  position again in `R_F4X`.
  - The step comes from `call_step4_putcharX_lib`, a copy of `RelF4.call_step4_putcharX` that
    concludes `LibStep1` directly. It takes two extra premises: every environment answer is `0`
    (`LibOk`'s second conjunct) and no argument evaluates to poison (`arg79_not_poison`, the literal
    `79`). Under them the `ExcusedL4` and poison branches of the original are closed rather than
    returned.
* **`Lk` across one library call from `main0`.** `putchar_lk_after_lib`: after that `VStep4`, layer 4's
  `PrefixLockL4.Lk` holds at the successor `x'`, at the entry's arguments `0 (pure [])`, with
  `x'.callers = []`. LLVM2Lean's whole run is the bytes before the call, the call's `out 1` event, then
  the resumed segment's rest (`libStep1_restL`, from `LibStep1`'s run and call equations).
* **Mutation.** `putchar_stepLib1_excused_main0`: at `orcEnv1` (every environment answer `1`, so not
  `LibOk`), the same real position is in `R_F4X`. There `StepLib1` is already satisfied by the excuse
  `ExcusedL4`, with no step. So off `LibOk` a `StepLib1` conclusion is trivially met. This file does
  not prove `¬ LibStep1` at `orcEnv1` (that `LibOk` is necessary for the `LibStep1` disjunct itself).
* **Scope.** `call_step4_putcharX_lib` is a separate copy, not an application of `call_step4_libX`:
  it shows `LibStep1` is inhabited at `R_F4X`, not that the leg lemma's own proof returns it. Its
  `hnp` quantifies over every `l, g`, so it applies to environment-independent arguments such as
  literals; a leg using it at a variable argument needs a per-state version.
* **(b2) guard.** The step carries `LibHeadOK` (`LibHeadOK.of_io` with `libIO?_putchar`), so the
  instance is also the non-vacuity check for VStep4's guarded lib alternative.

Axioms: `propext`, `Classical.choice`, `Quot.sound` only.
-/

namespace Equiv.Whole.PrefixLockLibLegExamples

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
open Equiv.Whole.GlueF4 (StepF4 GlobalsInv LibTable)
open Equiv.Whole.RunHypF3 (VPos SegAt FTab)
open Equiv.Whole.RelF1 (HeadF1)
open Equiv.Whole.UBFreeF4Converse4 (LogExact ConstExact HeapAlivePos IntrUnbound)
open Equiv.Whole.UBFreePrefixLockProofF4 (InvX R_F4X)
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
set_option autoImplicit false
open Equiv.Whole.RelF4

theorem call_step4_putcharX_lib (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc)
    (hC : CorrWith ws q m) (hD : InF4D q) (hL : InF4L m)
    {μ : MemMap} {x : VPos} {w : FnWit} {d : VDef} {cv : SegV} {cl : SegL}
    (hH : HeadF1 q ws m F genv w d cv cl) (hS : SegAt F cv x)
    (hG : GlobalsInv μ q genv cl.s0) (hGLog : GlueF4.GlobalsLogInv μ q genv cl.s0.mem)
    (hLib : LibTable q F genv)
    (hM : MidBlockF4Os q μ F m o genv w d (Equiv.Corr.deadF4 q d) cv cl (InvX q genv μ d x cl) (some x))
    (id : instr_id) (dt : dtyp)
    (args : List ((dtyp × exp dtyp) × List param_attr)) (anns : List (annotation dtyp))
    (obs : List (operand_bundle dtyp)) (md : Equiv.Corr.VMd) (rest' : code dtyp)
    (hcode : x.top.code =
      ((id, .INSTR_Call (dt, .EXP_Ident (.ID_Global (Equiv.FragX.nm "putchar"))) args anns obs), md) :: rest')
    (hf : Equiv.FragX.nm "putchar" ∈ Equiv.Corr.declNamesD q)
    (h0 : ∀ n, o.env n = 0)
    (hnp : ∀ p ∈ args, ∀ (l : Vellvm.Semantics.Handlers.Local.local_env)
      (g : Vellvm.Semantics.Handlers.Global.global_env),
      Equiv.Sim.LocalsLive4.atomVal4 l g (some p.1.1) p.1.2 ≠ some (DVALUE_Base DVALUE_Poison)) :
    LibStep1 q F m o (R_F4X q ws m F genv o) μ x cv cl := by
  letI : Who := Who.main
  have hH' := hH
  obtain ⟨hfn, hd, hwf, hR, hbm, hty, hT⟩ := hH'
  obtain ⟨lb, b, isp, isr, ρ, s, ⟨vb, sc0, pre, rest, st, hb, hvb, hcur, hsc, hcode0, hins, hCR, hE, hV,
    hFV, hFL, hMF, hGL, hAd, hPd, ⟨hInv, hLX, hCX, hHA, hIU⟩, hrun, hfuel, hpos, hRoots, hActs, hLGx, hCG⟩, hos⟩ := hM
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
      have h2 := (List.nodup_append.1 hD.namesNodup).1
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
  have hdok := List.all_eq_true.1 hD.declOk vd hvdm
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
      (fun ht => ⟨hcb_of_InF4L hL hfn, htfe ht⟩) rfl hev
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
  · -- putchar-poison: excluded by `hnp` (the argument's value is not `poison`)
    exfalso
    have hdvsP : [p0].mapM (fun p => Equiv.Sim.LocalsLive4.atomVal4 (locals st) (globals st) (some p.1.1) p.1.2) =
        some [DVALUE_Base DVALUE_Poison] := by rw [hgst]; exact hvs
    simp only [List.mapM_cons, List.mapM_nil] at hdvsP
    cases ha : Equiv.Sim.LocalsLive4.atomVal4 (locals st) (globals st) (some p0.1.1) p0.1.2 with
    | none => rw [ha] at hdvsP; cases hdvsP
    | some v =>
      rw [ha] at hdvsP
      simp at hdvsP
      subst hdvsP
      exact hnp p0 (List.mem_singleton_self _) _ _ ha
  obtain ⟨s', hs', hm', hac', hav', hat', haf', had'⟩ :=
    Equiv.Whole.LibIOPlainF4.putchar_call m dI dc (Bridge.Int.toBV 32 x32) ([a0].map (·.ty)) {} o s h0 hdI hbi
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
  refine ⟨dt, anns_cconv anns, fv, [(p0.1.1, DVALUE_Base (DVALUE_I 32 x32))], kV, st, st,
    Vellvm.Semantics.Libraries.putchar_denotation,
    [Vellvm.Numeric.Integers.repr 8 (Vellvm.Numeric.Integers.unsigned 32 x32)], v8, dI, dc,
    [Val.int 32 (.val (Bridge.Int.toBV 32 x32))], [a0].map (·.ty), {},
    .int 32 (.val (BitVec.ofNat 32 ((Bridge.Int.toBV 32 x32).toNat % 256))), s, s',
    fun X => Classical.choose (hLc X), hVc, hlk, .inr rfl, hdI, .inr hbi, ?_, ?_, μ,
    ⟨{ x.top with code := rest' }, x.callers, Equiv.Sim.Call.callWrite id v8 st, x.log⟩,
    Equiv.Bridge.MemMap.Le.refl μ, ?_, rfl, Equiv.Whole.RunHypF3.LogExt.refl _,
    Equiv.Whole.RelF1.nCalls rest', hfuel', ?_⟩
  · intro X
    rw [hrun X, Equiv.Whole.GlueF1.thenL_eq_thenK]
    exact (Classical.choose_spec (hLc X)).1
  · rw [hs', Equiv.Whole.LibIOF4.V.putchar_bytes]; rfl
  · -- F4's run machine: the `putchar` call as one `LibCallStep.io`
    obtain ⟨xtop, xcs, xst, xlog⟩ := x
    simp only at hpst hcode
    subst hpst
    refine ⟨.inr ⟨GlueF4.LibCallStep.io xtop _ rest' xcs xst xst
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
      hPd, ⟨⟨?_, ?_, ?_, ?_, ?_, by rw [hm']; exact hInv.2.2.2.2.2⟩,
        by rw [hm']; exact logExact_keep (x := x) rfl (by rw [Equiv.Whole.RelF4.callWrite_globals, hpst]) hLX,
        by rw [hm']; exact constExact_keep (x := x) (by rw [Equiv.Whole.RelF4.callWrite_globals, hpst]) hCX,
        by rw [hm']; exact hHA, hIU⟩, fun X => ?_, Nat.le_refl _, ?_⟩, ?hosL⟩
    case hosL =>
      exact os_of_run (Module.call_keepsOs {} m (noOsCalls_of_setting hC hD hL.1) _) hs' hos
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

/-! ## The instance at `putchar.ll`'s first call -/

open Equiv.Whole.ExamplesRunF4 (F4_putcharP F4_putcharV F4_putcharM inF4_F4_putchar lower_F4_putchar
  corrP_F4_putchar scalarParams_F4_putchar)
open Equiv.Whole.UBFreePrefixLockProofF4 (LockAt)
open Equiv.Whole.GlueF3 (mainPos0)

/-- The correspondence witnesses of `putchar.ll` (`inferWits`, as `RelEntryExamples.recurseW`). -/
def putcharW : List FnWit :=
  match Equiv.Corr.inferWits F4_putcharV F4_putcharM with
  | .ok ws => ws
  | .error _ => []

theorem corrWith_putchar : CorrWith putcharW F4_putcharV F4_putcharM :=
  Equiv.Corr.corrWith?_sound (by
    have h : (Equiv.Corr.corrWith? putcharW F4_putcharV F4_putcharM).toBool = true := by decide +kernel
    revert h; cases Equiv.Corr.corrWith? putcharW F4_putcharV F4_putcharM <;> simp [Except.toBool])

/-- Vellvm's `@main` (definition `0`). -/
def mainDef : VDef := F4_putcharV.m_definitions[0]!
/-- Its entry block. -/
def b0 : block dtyp := (blks (df_instrs mainDef))[0]!
/-- LLVM2Lean's `@main` (function `0`). -/
def mainFn : Func := F4_putcharM.funcs[0]!

/-- The argument of the first call, `i32 79`. -/
def arg79 : (dtyp × exp dtyp) × List param_attr :=
  ((DTYPE_Base (DTYPE_I 32), EXP_Integer (.IntDecimal (.Pos (.D7 (.D9 .Nil))))), [])

set_option maxRecDepth 10000 in
theorem mainDef_get : F4_putcharV.m_definitions[0]? = some mainDef := rfl

set_option maxRecDepth 10000 in
theorem hb0 : RM.find (init (df_instrs mainDef)) (ocfg_map (blks (df_instrs mainDef))) = some b0 := rfl

set_option maxRecDepth 10000 in
/-- `@main`'s entry block starts with `%a = call i32 @putchar(i32 79)`. -/
theorem b0_code : ∃ md rest, b0.blk_code = (((IId (Name (string% "a"))), INSTR_Call (DTYPE_Base (DTYPE_I 32),
    EXP_Ident (ID_Global (Name (string% "putchar")))) [arg79] [] []), md) :: rest := ⟨_, _, rfl⟩

/-- `i32 79` evaluates to `79`, in every environment. -/
theorem atom79 (l : Vellvm.Semantics.Handlers.Local.local_env)
    (g : Vellvm.Semantics.Handlers.Global.global_env) :
    Equiv.Sim.LocalsLive4.atomVal4 l g (some arg79.1.1) arg79.1.2 =
      some (DVALUE_Base (DVALUE_I 32 (Vellvm.Numeric.Integers.repr 32 79))) := rfl

theorem arg79_not_poison : ∀ p ∈ [arg79], ∀ (l : Vellvm.Semantics.Handlers.Local.local_env)
    (g : Vellvm.Semantics.Handlers.Global.global_env),
    Equiv.Sim.LocalsLive4.atomVal4 l g (some p.1.1) p.1.2 ≠ some (DVALUE_Base DVALUE_Poison) := by
  intro p hp l g h
  simp only [List.mem_singleton] at hp
  subst hp
  rw [atom79] at h
  cases h

/-- The step at `mainPos0`: from `R_F4X` at `putchar.ll`'s `@main` entry, at a `LibOk` oracle, the
first instruction `putchar(i32 79)` takes `LibStep1`. -/
theorem libStep1_main0_of_R {o : Orc} (hok : Equiv.Whole.LibOk F4_putcharM "putchar.ll" o)
    {F : Vellvm.Utils.IntMaps.IntMap function_denotation} {s0 : FusedS} {σ2 : state} {va : ptr}
    {μ : MemMap} {cv : SegV} {cl : SegL}
    (hR : R_F4X F4_putcharV putcharW F4_putcharM F s0.2.2 o μ (mainPos0 mainDef b0 s0 σ2 va) cv cl) :
    LibStep1 F4_putcharV F F4_putcharM o (R_F4X F4_putcharV putcharW F4_putcharM F s0.2.2 o) μ
      (mainPos0 mainDef b0 s0 σ2 va) cv cl := by
  have hp := inF4_F4_putchar
  obtain ⟨hS, d, w, hH, hG, hGLog, hLib, hA⟩ := hR
  have hM : MidBlockF4Os F4_putcharV μ F F4_putcharM o s0.2.2 w d (Equiv.Corr.deadF4 F4_putcharV d) cv cl
      (InvX F4_putcharV s0.2.2 μ d (mainPos0 mainDef b0 s0 σ2 va) cl) (some (mainPos0 mainDef b0 s0 σ2 va)) := by
    rcases hA with hA | hM
    · exact atBlock_mid4 _ putcharW F4_putcharM F s0.2.2 o hH hA
    · exact hM
  have hD : InF4D F4_putcharV := lower_F4_putchar ▸ Equiv.Corr.lower_F4 F4_putcharP hp
  have hL : InF4L F4_putcharM :=
    Equiv.Corr.inF4L_of_corrP (Equiv.Corr.lower_F4 F4_putcharP hp) hp scalarParams_F4_putchar corrP_F4_putchar
  obtain ⟨md, rest, hc⟩ := b0_code
  have hnm : Name (string% "putchar") = Equiv.FragX.nm "putchar" := by decide +kernel
  rw [hnm] at hc
  exact call_step4_putcharX_lib F4_putcharV putcharW F4_putcharM F s0.2.2 o corrWith_putchar hD hL hH hS hG
    hGLog hLib hM _ _ [arg79] [] [] md rest (by exact hc) (by rw [← hnm]; decide +kernel) hok.2 arg79_not_poison

/-- **Instance (rule 6).** At `putchar.ll`'s real entry (Vellvm's
`entry_main0_F4` and LLVM2Lean's `initModule`, through `lockAt_main0_real`), at every `LibOk`
oracle, the pair is in `R_F4X` at `mainPos0` and its first instruction, the library call
`putchar(i32 79)`, takes `StepLib1`'s **`LibStep1`** alternative: one `VStep4` (the
`LibCallStep.io` step) to a position again in `R_F4X`. -/
theorem putchar_libStep1_main0 (o : Orc) (hok : Equiv.Whole.LibOk F4_putcharM "putchar.ll" o) :
    ∃ (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (fv : dvalue) (pa : ptr) (s0 : FusedS)
      (σ2 : state) (va : ptr),
      TauTo (Equiv.Whole.runV F4_putcharP)
        (ITree.bind (interp_mcfg (denote_mcfg F (DTYPE_Base (DTYPE_I 32)) fv (mainArgs pa)) s0) mainK) ∧
      lookup_defn fv F = some (denote_function mainDef) ∧
      ∃ μ cv cl, R_F4X F4_putcharV putcharW F4_putcharM F s0.2.2 o μ (mainPos0 mainDef b0 s0 σ2 va) cv cl ∧
        StepLib1 F F4_putcharM o F4_putcharV (R_F4X F4_putcharV putcharW F4_putcharM F s0.2.2 o) μ
          (mainPos0 mainDef b0 s0 σ2 va) cv cl ∧
        LibStep1 F4_putcharV F F4_putcharM o (R_F4X F4_putcharV putcharW F4_putcharM F s0.2.2 o) μ
          (mainPos0 mainDef b0 s0 σ2 va) cv cl := by
  have hp := inF4_F4_putchar
  have h := Equiv.Whole.PrefixLockLkExamples.lockAt_main0_real F4_putcharP F4_putcharM hp
    scalarParams_F4_putchar corrP_F4_putchar putcharW (lower_F4_putchar ▸ corrWith_putchar) mainDef 0 mainFn
    (by rw [lower_F4_putchar]; exact mainDef_get) (by rw [lower_F4_putchar]; exact List.mem_of_getElem? mainDef_get)
    (by rw [lower_F4_putchar]; decide +kernel) (by decide +kernel) (by rw [lower_F4_putchar]; decide +kernel)
    (by decide +kernel) (by rfl) (by decide +kernel) b0 hb0 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) o
  rw [lower_F4_putchar] at h
  obtain ⟨F, fv, pa, s0, σ1, σ2, va, h1, h2, -, -, μ, cv, cl, hR, -⟩ := h
  have hL1 := libStep1_main0_of_R hok hR
  exact ⟨F, fv, pa, s0, σ2, va, h1, h2, μ, cv, cl, hR, .inr (.inl hL1), hL1⟩

/-! ## `Lk` across the library call -/

/-- **LLVM2Lean's run across a `LibStep1`**: the rest of the run before the call is the call's
output followed by the rest of the run at the resumed segment. -/
theorem libStep1_restL {q : mcfg dtyp} {F : FTab} {m : Module} {o : Orc}
    {R : MemMap → VPos → SegV → SegL → Prop} {μ : MemMap} {x : VPos} {cv : SegV} {cl : SegL}
    (h : LibStep1 q F m o R μ x cv cl) :
    ∃ (bs : List Vellvm.Semantics.VellvmIntegers.int8) (μ' : MemMap) (x' : VPos) (cv' : SegV) (cl' : SegL),
      μ.Le μ' ∧ GlueF4.VStep4 q F x x' ∧ x'.callers = x.callers ∧
      Equiv.Whole.RunHypF3.LogExt x.log x'.log ∧ R μ' x' cv' cl' ∧
      restL m o cl = FVM.T.prepend [Event.out 1 (Equiv.V.bytes bs)] (restL m o cl') := by
  obtain ⟨dt', cc, fv, args, kV, st1, st2, ld, bs, v, d, dc, vs, tys, site, w, s1, s2, kL,
    -, -, -, -, -, hrun, hcall, μ', x', hle, hstep, hcs, hlog, n, -, hR⟩ := h
  refine ⟨bs, μ', x', _, _, hle, hstep, hcs, hlog, hR, ?_⟩
  unfold restL
  rw [hrun, hcall]
  simp only [thenL, FVM.T.ret_bind, FVM.T.prepend_bind]

/-- **Instance (`Lk` across one library call from `main0`).** At `putchar.ll`'s real entry, at every
`LibOk` oracle, after `putchar(i32 79)`'s one `VStep4` from `mainPos0`, the lock state `Lk` (layer 4,
`PrefixLockL4.Lk`) holds at the successor `x'`: `R_F4X` (from `LibStep1`), LLVM2Lean's whole run is
the bytes so far, the call's output, then the rest of the resumed segment (`libStep1_restL`), and
`ResumeOK` at `x'.callers = []`. -/
theorem putchar_lk_after_lib (o : Orc) (hok : Equiv.Whole.LibOk F4_putcharM "putchar.ll" o) :
    ∃ (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (fv : dvalue) (pa : ptr) (s0 : FusedS)
      (σ2 : state) (va : ptr) (x' : VPos),
      TauTo (Equiv.Whole.runV F4_putcharP)
        (ITree.bind (interp_mcfg (denote_mcfg F (DTYPE_Base (DTYPE_I 32)) fv (mainArgs pa)) s0) mainK) ∧
      lookup_defn fv F = some (denote_function mainDef) ∧
      GlueF4.VStep4 F4_putcharV F (mainPos0 mainDef b0 s0 σ2 va) x' ∧ x'.callers = [] ∧
      PrefixLockL4.Lk F4_putcharV putcharW F4_putcharM F s0.2.2 o 0 (pure []) x' := by
  have hp := inF4_F4_putchar
  have h := Equiv.Whole.PrefixLockLkExamples.lockAt_main0_real F4_putcharP F4_putcharM hp
    scalarParams_F4_putchar corrP_F4_putchar putcharW (lower_F4_putchar ▸ corrWith_putchar) mainDef 0 mainFn
    (by rw [lower_F4_putchar]; exact mainDef_get) (by rw [lower_F4_putchar]; exact List.mem_of_getElem? mainDef_get)
    (by rw [lower_F4_putchar]; decide +kernel) (by decide +kernel) (by rw [lower_F4_putchar]; decide +kernel)
    (by decide +kernel) (by rfl) (by decide +kernel) b0 hb0 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) o
  rw [lower_F4_putchar] at h
  obtain ⟨F, fv, pa, s0, σ1, σ2, va, h1, h2, -, -, μ, cv, cl, hR, evs, K, hK, hrunL⟩ := h
  have hL1 := libStep1_main0_of_R hok hR
  obtain ⟨bs, μ', x', cv', cl', -, hstep, hcs, -, hR', hrest⟩ := libStep1_restL hL1
  have hcs' : x'.callers = [] := hcs
  refine ⟨F, fv, pa, s0, σ2, va, x', h1, h2, hstep, hcs', μ', cv', cl',
    evs ++ [Event.out 1 (Equiv.V.bytes bs)], K, hR', hK, ?_, ?_⟩
  · rw [hrunL, hrest, FVM.T.prepend_bind, FVM.T.prepend_prepend]
  · rw [hcs']; trivial

/-! ## Mutation: the `LibOk` premise -/

/-- An oracle whose environment answers are all `1`: `putchar`'s `outEnd?` reads a non-`ret` answer. -/
def orcEnv1 : Orc := ⟨fun _ => 0, fun _ => 1⟩

/-- **Mutation (rule 6).** Drop `LibOk`: at `orcEnv1` (not `LibOk`), the same real `mainPos0` is in
`R_F4X`, and `StepLib1` is satisfied there by its **`ExcusedL4`** alternative, with no step taken.
So off `LibOk` a `StepLib1` conclusion is trivially met. (`¬ LibStep1` at `orcEnv1` is not proved
here.) -/
theorem putchar_stepLib1_excused_main0 :
    ¬ Equiv.Whole.LibOk F4_putcharM "putchar.ll" orcEnv1 ∧
    ∃ (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (fv : dvalue) (pa : ptr) (s0 : FusedS)
      (σ2 : state) (va : ptr),
      TauTo (Equiv.Whole.runV F4_putcharP)
        (ITree.bind (interp_mcfg (denote_mcfg F (DTYPE_Base (DTYPE_I 32)) fv (mainArgs pa)) s0) mainK) ∧
      lookup_defn fv F = some (denote_function mainDef) ∧
      ∃ μ cv cl, R_F4X F4_putcharV putcharW F4_putcharM F s0.2.2 orcEnv1 μ (mainPos0 mainDef b0 s0 σ2 va) cv cl ∧
        GlueF4.ExcusedL4 orcEnv1 cl ∧
        StepLib1 F F4_putcharM orcEnv1 F4_putcharV (R_F4X F4_putcharV putcharW F4_putcharM F s0.2.2 orcEnv1) μ
          (mainPos0 mainDef b0 s0 σ2 va) cv cl := by
  have hp := inF4_F4_putchar
  have h := Equiv.Whole.PrefixLockLkExamples.lockAt_main0_real F4_putcharP F4_putcharM hp
    scalarParams_F4_putchar corrP_F4_putchar putcharW (lower_F4_putchar ▸ corrWith_putchar) mainDef 0 mainFn
    (by rw [lower_F4_putchar]; exact mainDef_get) (by rw [lower_F4_putchar]; exact List.mem_of_getElem? mainDef_get)
    (by rw [lower_F4_putchar]; decide +kernel) (by decide +kernel) (by rw [lower_F4_putchar]; decide +kernel)
    (by decide +kernel) (by rfl) (by decide +kernel) b0 hb0 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) orcEnv1
  rw [lower_F4_putchar] at h
  obtain ⟨F, fv, pa, s0, σ1, σ2, va, h1, h2, -, -, μ, cv, cl, hR, -⟩ := h
  have hx : GlueF4.ExcusedL4 orcEnv1 cl := .inr ⟨0, by simp [orcEnv1]⟩
  refine ⟨fun h => absurd (h.2 0) (by simp [orcEnv1]), F, fv, pa, s0, σ2, va, h1, h2, μ, cv, cl, hR, hx,
    .inr (.inr (.inl hx))⟩

end Equiv.Whole.PrefixLockLibLegExamples
