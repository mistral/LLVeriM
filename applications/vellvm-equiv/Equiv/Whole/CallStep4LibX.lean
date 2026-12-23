import Equiv.Whole.UBFreePrefixLockProofF4

/-!
# `call_step4_lib` lifted to `R_F4X` (`call_step4_libX`)

`RelF4.call_step4_lib` with `R_F4`
replaced by `R_F4X` throughout (the hypothesis `hM` at `InvX`, the relation argument of the
conclusion `R_F4X`), in the **single-step** form: the library alternative gives
**one** `VStep4` (the `LibCallStep.io` step), `LibStep1`, not `LibStep`'s `VSteps4`, so the lib
leg (L) can pin the successor. `stepLib1_stepF4` gives `StepF4`'s form back (`VSteps4.single`).

The proofs are `call_step4_putchar`'s and `call_step4_puts`'s, line for line, with two changes:
the disjunct indices of `StepLib1` (which has no `StepF3G` alternative: neither proof uses it), and
`InvX`'s four extras at the resumed position, across the `puts`/`putchar` step:

* `LogExact`, `ConstExact`: the call keeps the log (`x'.log = x.log`), Vellvm's globals
  (`callWrite_globals`) and LLVM2Lean's memory (`hm'`), so they carry (`logExact_keep`,
  `constExact_keep`);
* `HeapAlivePos`: LLVM2Lean's memory is unchanged (`hm'`);
* `IntrUnbound`: reads only `genv`.
-/

namespace Equiv.Whole.RelF4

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

/-! ## The single-step library alternative -/

/-- **`GlueF4.LibStep` with one `VStep4`**: the library call's position `x'`
is reached from `x` by exactly one step of F4's machine (the `LibCallStep.io` step). -/
def LibStep1 (q : mcfg dtyp) (F : FTab) (m : Module) (o : Orc)
    (R : MemMap → VPos → SegV → SegL → Prop) (μ : MemMap) (x : VPos) (cv : SegV) (cl : SegL) :
    Prop :=
  ∃ (dt' : dtyp) (cc : cconv) (fv : dvalue) (args : List (dtyp × dvalue))
      (kV : exc ⊕ dvalue → CFGtop (block_id ⊕ dvalue)) (st1 st2 : FusedS)
      (ld : function_denotation) (bs : List Vellvm.Semantics.VellvmIntegers.int8) (v : dvalue)
      (d : DeclId) (dc : Decl) (vs : List Val) (tys : List Ty) (site : FnAttrs) (w : Val)
      (s1 s2 : St)
      (kL : (CallTarget → M Ret) → Ret → St → FVM.T Event (Except Outcome ((Label × Env) ⊕ Ret) × St)),
    -- Vellvm: the segment reaches the call, and the call emits `bs` and returns `v`
    (∀ {T O : Type} (r : Runner T O), @Eq (CallE ~> CFGtop) r.ctx (mcfg_ctx F) → LibCallLaw r →
      ∀ k : block_id ⊕ dvalue → CFGtop T,
      TauTo (r.run (ITree.bind cv.seg k) cv.st)
        (r.run (Vis (.inl1 (Call dt' cc fv args)) (fun y => ITree.bind (kV y) k)) st1) ∧
      ∃ k' : Unit → MCFGbot O,
        TauTo (r.run (Vis (.inl1 (Call dt' cc fv args)) (fun y => ITree.bind (kV y) k)) st1)
          (Vis (.inl1 (IO_stdout bs)) k') ∧
        TauTo (k' ()) (r.run (ITree.bind (kV (.inr v)) k) st2)) ∧
    lookup_defn fv F = some ld ∧
    (ld = Vellvm.Semantics.Libraries.puts_denotation ∨
      ld = Vellvm.Semantics.Libraries.putchar_denotation) ∧
    -- LLVM2Lean: the call of the built-in `d` emits the same bytes and returns `w`
    m.decls[d]? = some dc ∧
    (dc.builtin? = some .puts ∨ dc.builtin? = some .putchar) ∧
    (∀ X, cl.run X = thenL ((haveI : Who := Who.main; Module.call {} m ⟨.decl d, vs, tys, site⟩).run o s1) (kL X)) ∧
    (haveI : Who := Who.main;
      (Module.call {} m ⟨.decl d, vs, tys, site⟩).run o s1 =
        .ret [Event.out 1 (Equiv.V.bytes bs)] (.ok (.ret w), s2)) ∧
    -- the resumed pair is related, with fewer calls left, at a position after the call, in the
    -- same frame (`x'.callers = x.callers`, log extended), at some `μ' ≥ μ`: the call itself writes
    -- no memory, but the call-free stretch before it may `alloca`/`malloc` (`RelF4.stepF4_pre`)
    ∃ (μ' : MemMap) (x' : VPos), μ.Le μ' ∧ GlueF4.VStep4 q F x x' ∧ x'.callers = x.callers ∧
      Equiv.Whole.RunHypF3.LogExt x.log x'.log ∧
      ∃ n < cl.fuel, R μ' x' { cv with seg := kV (.inr v), st := st2 }
        { cl with run := fun X => kL X (.ret w) s2, fuel := n }


/-- **`StepF4` at a `puts`/`putchar` head, single-step**: `StepF4`'s alternatives 5'-8, with
`LibStep1` for `LibStep`, and the excused alternative read at the head (`SegAt F cv x ∧ Bad4 q F x`,
as `walkStep4X_stmt`'s: every `ExcusedV4` that `call_step4_puts` builds is at `VSteps4.refl`), so
the lib leg can apply layer 1 and `converse4_stmt` at the lock position itself. -/
def StepLib1 (F : FTab) (m : Module) (o : Orc) (q : mcfg dtyp)
    (R : MemMap → VPos → SegV → SegL → Prop) (μ : MemMap) (x : VPos) (cv : SegV) (cl : SegL) :
    Prop :=
  (SegAt F cv x ∧ GlueF4.Bad4 q F x) ∨ LibStep1 q F m o R μ x cv cl ∨ GlueF4.ExcusedL4 o cl ∨
    GlueF4.CallUb4 F cv cl

/-- `LibStep1` is a `LibStep` (`VSteps4.single`). -/
theorem libStep1_libStep {q : mcfg dtyp} {F : FTab} {m : Module} {o : Orc}
    {R : MemMap → VPos → SegV → SegL → Prop} {μ : MemMap} {x : VPos} {cv : SegV} {cl : SegL}
    (h : LibStep1 q F m o R μ x cv cl) : GlueF4.LibStep q F m o R μ x cv cl := by
  obtain ⟨dt', cc, fv, args, kV, st1, st2, ld, bs, v, d, dc, vs, tys, site, w, s1, s2, kL,
    hV, hlk, hld, hd, hb, hrun, hcall, μ', x', hle, hstep, hcs, hlog, n, hn, hR⟩ := h
  exact ⟨dt', cc, fv, args, kV, st1, st2, ld, bs, v, d, dc, vs, tys, site, w, s1, s2, kL,
    hV, hlk, hld, hd, hb, hrun, hcall, μ', x', hle, GlueF4.VSteps4.single hstep, hcs, hlog, n, hn, hR⟩

/-- `StepLib1` is a `StepF4`. -/
theorem stepLib1_stepF4 {F : FTab} {m : Module} {o : Orc} {q : mcfg dtyp}
    {R : MemMap → VPos → SegV → SegL → Prop} {μ : MemMap} {x : VPos} {cv : SegV} {cl : SegL}
    (h : StepLib1 F m o q R μ x cv cl) : StepF4 F m o q R μ x cv cl := by
  rcases h with ⟨hS, hb⟩ | h | h | h
  · exact .inr (.inl ⟨x, .refl x, hS, hb⟩)
  · exact .inr (.inr (.inl (libStep1_libStep h)))
  · exact .inr (.inr (.inr (.inl h)))
  · exact .inr (.inr (.inr (.inr h)))

/-! ## `InvX`'s extras across a library call -/

/-- `LogExact` reads only the log and Vellvm's globals. -/
theorem logExact_keep {q : mcfg dtyp} {μ : MemMap} {x y : VPos} {mem : Mem}
    (hl : y.log = x.log) (hg : globals y.st = globals x.st) (h : LogExact q μ x mem) :
    LogExact q μ y mem := by
  have hG : GlueF4.logG q y = GlueF4.logG q x := by
    funext aid
    simp only [GlueF4.logG, GlueF4.globalLogE, hl, hg]
  intro aid le hle
  rw [hG] at hle
  obtain ⟨b, k, hb, hk, hs, ha⟩ := h aid le hle
  refine ⟨b, k, hb, hk, hs, ?_⟩
  rcases ha with ha | ha
  · exact .inl ha
  · right
    simpa only [Equiv.Whole.UBFreeF4.AlignLCand, hl, hg] using ha

/-- `ConstExact` reads only Vellvm's globals. -/
theorem constExact_keep {q : mcfg dtyp} {μ : MemMap} {x y : VPos} {mem : Mem}
    (hg : globals y.st = globals x.st) (h : ConstExact q μ x mem) : ConstExact q μ y mem := by
  intro g gv gaddr aid hg' hc hl hp
  exact h g gv gaddr aid hg' hc (hg ▸ hl) hp

/-! ## The lifts -/

/-- **`call_step4_putchar` at `R_F4X`, single-step.** -/
theorem call_step4_putcharX (q : mcfg dtyp) (ws : List FnWit) (m : Module)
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
    (hf : Equiv.FragX.nm "putchar" ∈ Equiv.Corr.declNamesD q) :
    StepLib1 F m o q (R_F4X q ws m F genv o) μ x cv cl := by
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
  · -- putchar-poison: UB on both sides inside the call (`GlueF4.CallUb4`, StepF4's alternative 8):
    -- Vellvm's `putchar_body` raises UB at a non-integer (`putchar_poison_ub`, a `CallUbSpec`, reached
    -- under `CallUbLaw`), LLVM2Lean's `Libc.prelude` at a poison argument (`L.putchar_call_poison`)
    have hdvsP : [p0].mapM (fun p => Equiv.Sim.LocalsLive4.atomVal4 (locals st) (globals st) (some p.1.1) p.1.2) =
        some [DVALUE_Base DVALUE_Poison] := by rw [hgst]; exact hvs
    refine .inr (.inr (.inr ⟨string% "putc got non-i32 argument " ++ show_dvalue (DVALUE_Base DVALUE_Poison),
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
  refine .inr (.inl ⟨dt, anns_cconv anns, fv, [(p0.1.1, DVALUE_Base (DVALUE_I 32 x32))], kV, st, st,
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

/-- **`call_step4_puts` at `R_F4X`, single-step.** -/
theorem call_step4_putsX (q : mcfg dtyp) (ws : List FnWit) (m : Module)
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
      ((id, .INSTR_Call (dt, .EXP_Ident (.ID_Global (Equiv.FragX.nm "puts"))) args anns obs), md) :: rest')
    (hf : Equiv.FragX.nm "puts" ∈ Equiv.Corr.declNamesD q) :
    StepLib1 F m o q (R_F4X q ws m F genv o) μ x cv cl := by
  letI : Who := Who.main
  have hH' := hH
  obtain ⟨hfn, hd, hwf, hR, hbm, hty, hT⟩ := hH'
  obtain ⟨lb, b, isp, isr, ρ, s, ⟨vb, sc0, pre, rest, st, hb, hvb, hcur, hsc, hcode0, hins, hCR, hE, hV,
    hFV, hFL, hMF, hGL, hAd, hPd, ⟨hInv, hLX, hCX, hHA, hIU⟩, hrun, hfuel, hpos, hRoots, hActs, hLGx, hCG⟩, hos⟩ := hM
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
        Equiv.Whole.CallGlue.callee_defn hC hT hg (inF4D_hA hD)
      have hdef : Equiv.FragX.nm "puts" ∈ Equiv.Corr.defNamesD q :=
        List.mem_map.2 ⟨dfg, hdgm, by rw [hnmg, hnm, ← hfe]; rfl⟩
      have h2 := (List.nodup_append.1 hD.namesNodup).1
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
      (SegAt F cv x ∧ GlueF4.Bad4 q F x) ∨ PutsStrNoZero μ s st dv0 w0 := by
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
      refine .inr (.inl ⟨hS, .inr (.inr (.inr (.inl ?_)))⟩)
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
    Equiv.Whole.LibIOPutsPlainF4.puts_agree r (anns_cconv anns) dt p0.1.1 K μ st s.mem hMF.inv addr aid
      bk base hι xs hnz hacc m dI dc aa ([a0].map (·.ty)) {} o s rfl h0 hdI hbi (replaces_puts m)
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
  · -- F4's run machine: the `puts` call as one `LibCallStep.io`
    obtain ⟨xtop, xcs, xst, xlog⟩ := x
    simp only at hpst hcode
    subst hpst
    refine ⟨.inr ⟨GlueF4.LibCallStep.io xtop _ rest' xcs xst xst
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
      hPd, ⟨⟨?_, ?_, ?_, ?_, ?_, by rw [hm']; exact hInv.2.2.2.2.2⟩,
        by rw [hm']; exact logExact_keep (x := x) rfl (by rw [Equiv.Whole.RelF4.callWrite_globals, hpst]) hLX,
        by rw [hm']; exact constExact_keep (x := x) (by rw [Equiv.Whole.RelF4.callWrite_globals, hpst]) hCX,
        by rw [hm']; exact hHA, hIU⟩, fun X => ?_, Nat.le_refl _, ?_⟩, ?hosL⟩
    case hosL =>
      exact os_of_run (Module.call_keepsOs {} m (noOsCalls_of_setting hC hD hL.1) _) hs' hos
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

/-- **`call_step4_libX`**: `RelF4.call_step4_lib` at `R_F4X` (hypothesis `hM` at `InvX`, relation
`R_F4X`), single-step (`StepLib1`). It is stated at `fr := false` only (`InF4D q` / `InF4L m`, i.e.
`f4frD? false q` and `bodyL4? false m ∧ sigL4? m`), which is what the prefix lock has; a later F4fr
reuse (`RelF4frCall`'s lib alternative) must generalise it to `fr`, as `RelF4.call_step4_lib` is. -/
theorem call_step4_libX (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc)
    (hC : CorrWith ws q m) (hD : InF4D q) (hL : InF4L m)
    {μ : MemMap} {x : VPos} {w : FnWit} {d : VDef} {cv : SegV} {cl : SegL}
    (hH : HeadF1 q ws m F genv w d cv cl) (hS : SegAt F cv x)
    (hG : GlobalsInv μ q genv cl.s0) (hGLog : GlueF4.GlobalsLogInv μ q genv cl.s0.mem)
    (hLib : LibTable q F genv)
    (hM : MidBlockF4Os q μ F m o genv w d (Equiv.Corr.deadF4 q d) cv cl (InvX q genv μ d x cl) (some x))
    (id : instr_id) (dt : dtyp) (f : function_id)
    (args : List ((dtyp × exp dtyp) × List param_attr)) (anns : List (annotation dtyp))
    (obs : List (operand_bundle dtyp)) (md : Equiv.Corr.VMd) (rest' : code dtyp)
    (hcode : x.top.code =
      ((id, .INSTR_Call (dt, .EXP_Ident (.ID_Global f)) args anns obs), md) :: rest')
    (hni : Vellvm.Semantics.IntrinsicsDefinitions.intrinsic_exp
      (.EXP_Ident (.ID_Global f) : exp dtyp) = none)
    (hf : f ∈ Equiv.Corr.declNamesD q) :
    StepLib1 F m o q (R_F4X q ws m F genv o) μ x cv cl := by
  rcases libName_of_decl hD hf hni with rfl | rfl
  · exact call_step4_putsX q ws m F genv o hC hD hL hH hS hG hGLog hLib hM id dt args anns obs md rest' hcode hf
  · exact call_step4_putcharX q ws m F genv o hC hD hL hH hS hG hGLog hLib hM id dt args anns obs md rest' hcode hf

/-- `call_step4_libX` in `call_step4_lib`'s form (`StepF4`, `VSteps4`). -/
theorem call_step4_libX' (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc)
    (hC : CorrWith ws q m) (hD : InF4D q) (hL : InF4L m)
    {μ : MemMap} {x : VPos} {w : FnWit} {d : VDef} {cv : SegV} {cl : SegL}
    (hH : HeadF1 q ws m F genv w d cv cl) (hS : SegAt F cv x)
    (hG : GlobalsInv μ q genv cl.s0) (hGLog : GlueF4.GlobalsLogInv μ q genv cl.s0.mem)
    (hLib : LibTable q F genv)
    (hM : MidBlockF4Os q μ F m o genv w d (Equiv.Corr.deadF4 q d) cv cl (InvX q genv μ d x cl) (some x))
    (id : instr_id) (dt : dtyp) (f : function_id)
    (args : List ((dtyp × exp dtyp) × List param_attr)) (anns : List (annotation dtyp))
    (obs : List (operand_bundle dtyp)) (md : Equiv.Corr.VMd) (rest' : code dtyp)
    (hcode : x.top.code =
      ((id, .INSTR_Call (dt, .EXP_Ident (.ID_Global f)) args anns obs), md) :: rest')
    (hni : Vellvm.Semantics.IntrinsicsDefinitions.intrinsic_exp
      (.EXP_Ident (.ID_Global f) : exp dtyp) = none)
    (hf : f ∈ Equiv.Corr.declNamesD q) :
    StepF4 F m o q (R_F4X q ws m F genv o) μ x cv cl :=
  stepLib1_stepF4 (call_step4_libX q ws m F genv o hC hD hL hH hS hG hGLog hLib hM id dt f args anns
    obs md rest' hcode hni hf)

end Equiv.Whole.RelF4
