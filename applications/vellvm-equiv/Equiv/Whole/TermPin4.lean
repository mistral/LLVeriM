import Equiv.Whole.LibOkExactLockGlue

/-!
# `PinTerm4`: the pinned terminator leaf

`pinTerm4 : PinTerm4 …` proves `LibOkExactLockGlue.PinTerm4` as stated, for every module pair in F4
(`CorrWith`, `InF4D`, `InF4aL`) and every segment, which is `PinLeavesF4Stmt`'s fourth conjunct.

At the end of a block's code (`x.top.code = []`), at pinned `lb b ρ s` with the cursor
`CurL … lb b ρ [] s`, the terminator steps into the pinned relation `RPin` (`R_F4 ∧ PinF4`):

* **the block facts at the terminator**: `MidBlockF4At` at `rest = []` gives `RelF4.AtTermF4`'s
  conjuncts at the same `lb b ρ s` (`RelF4.mid_term4`'s proof, inline so that the witnesses stay
  pinned);
* **the step**: `RelF4.atTerm_step4_a`'s proof at these facts, over `StepF4'`:
  - `ret` and `ret void`: `atTerm_ret4G`, `RelF4.atTerm_ret4` with its conclusion `StepF3G` itself
    (alternative 1), into `StepF3G'` by `CallSimRunF4.stepF3G'_of_stepF3G`;
  - UB: alternative 2;
  - jump: alternative 3, `R_F4` at the target's entry as in `atTerm_step4_a`, and `PinF4` with the
    same `AtBlockF4At` at the target `(jj.target, tb, ρ'', s)` and the cursor from
    `LibOkExactReachCurL.curL_jump` (the terminator is F4's, `termL4_of`; the walk run is
    `term_sim_edge4`'s at `call := Module.call {} m`).

`TermPin4Examples` (the reached `br` of `LibOkExactReachExamples.CallBr` and a mutation).
-/

namespace Equiv.Whole.TermPin4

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
open Equiv.Whole.GlueF4 (StepF4 StepF4' GlobalsInv LibTable)
open Equiv.Whole.RunHypF3 (VPos SegAt)
open Equiv.Whole.RelF1 (HeadF1)
open Equiv.Whole.RelF4
open Equiv.Whole.LibOkExactF4Stmt (CurL AtBlockF4At MidBlockF4At PinF4 LibCallOkAt)
open Equiv.Whole.LibOkExactLockGlue (RPin PinTerm4)
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

/-- A block of a function of an F4 module has an F4 terminator (`bodyL4?`'s `funcL4`, then
`blockL4`). -/
theorem termL4_of {m : Module} (hL : Equiv.Corr.InF4aL m) {f : FnId} {fn : Func}
    (hfn : m.funcs[f]? = some fn) {lb : Label} {b : Block} (hb : fn.blocks[lb]? = some b) :
    Equiv.Corr.termL4 b.term = true := by
  have h := hL.1
  simp only [Equiv.Corr.bodyL4?, Bool.and_eq_true, Array.all_eq_true_iff_forall_mem] at h
  have h1 := h.2 fn (Array.mem_of_getElem? hfn)
  simp only [Equiv.Corr.funcL4, Bool.and_eq_true, List.all_eq_true] at h1
  obtain ⟨k, hk⟩ := Equiv.Corr.mem_zipIdx_of_mem (Array.mem_toList_iff.mpr (Array.mem_of_getElem? hb))
  have h2 := h1.1.2 _ hk
  simp only [Equiv.Corr.blockL4, Bool.and_eq_true] at h2
  exact h2.2

/-- **`ret`, F4, at `StepF3G`** (`RelF4.atTerm_ret4` verbatim, with the conclusion `StepF3G` itself
rather than its injection into `StepF4`'s first alternative, so that it also lands in `StepF4'`
through `stepF3G'_of_stepF3G`). Since `keepG` is
`GlueF4.CalleeKeep4Os`: the OS state unstarted at the returning state (`hos`, `PinTerm4`'s premise)
stays so after the pop, which touches only the memory, the activations and the actions. -/
theorem atTerm_ret4G {q : mcfg dtyp} {F : Vellvm.Utils.IntMaps.IntMap function_denotation}
    {m : Module} {o : Orc} {genv : rmap dvalue} {R : MemMap → VPos → SegV → SegL → Prop}
    {μ : MemMap} {x : VPos} {cv : SegV} {cl : SegL} {ex : Option local_id}
    {st : FusedS} {ρ : Env} {s : St} {dt : dtyp} {v : dvalue} {w : Val}
    (hTy : TyRel cv.dt cl.fn.ty.ret) (hty : TyRel dt cl.fn.ty.ret) (hv : ValRel μ.ι dt v w)
    (hva : cl.fn.ty.varargs = false) (hnr : cl.fn.attrs.noreturn = false)
    (hpa : cl.fn.paramAttrs.all (· == {}) = true) (hra : cl.fn.retAttrs = {})
    (hV : ∀ {T O : Type} (r : Runner T O), @Eq (CallE ~> CFGtop) r.ctx (mcfg_ctx F) →
      ∀ k : block_id ⊕ dvalue → CFGtop T,
      TauTo (r.run (ITree.bind cv.seg k) cv.st) (r.run (k (.inr v)) st))
    (hruns : Equiv.Whole.RunHypF3.RunsTo F (denote_terminator x.top.term) x.st (.inr v) st)
    (hcode : x.top.code = [])
    (hFV : Equiv.Whole.RelF1.FramesV genv cv.s0 st) (hFL : RelF3.FramesF3 m cl.f cl.s0 s)
    (hMF : MemF3 μ st.1 s.mem)
    (hInv : InvF4 μ ex x cl ρ s.mem) (hAd : s.addrs.globals = cl.s0.addrs.globals)
    (hMLG : GlueF4.MemInLogG q { x with st := st }) (hCG : GlueF4.ConstGlobals μ q genv s.mem)
    (hL : ∀ X, cl.run X = (haveI : Who := Who.main; blockStep (leaveB cl.fn ρ (.ret w))).run o s)
    (hos : s.os.started = false) :
    Equiv.Whole.GlueF3.StepF3G (GlueF4.VSteps4 q F) (GlueF4.VStep4 q F) F m o R μ x cv cl
      (GlueF4.declFix m) GlueF4.CalleeKeep4Os (GlueF4.HeapRetLog4 q F) := by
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
  have hCK' : GlueF4.CalleeKeep4 cl.s0 s' := by
    obtain ⟨hCb, hCa, hCg⟩ := hInv.2.2.2.2.1
    refine ⟨fun b o' q' j as h => ?_, ?_, ?_⟩
    · apply hCb b o' q' j as
      have hby : s'.mem.byteAt b o' = s.mem.byteAt b o' := by
        have hp' := hp
        unfold LLVM2Lean.IR.Mem.popFrame at hp'; rw [hfr] at hp'
        simp only [Except.ok.injEq] at hp'; rw [← hp']
        simp [LLVM2Lean.IR.Mem.byteAt]
      simpa [StG.setMem, ← hby] using h
    · -- the address table at `s` is the segment entry's (`AtTermF4`'s last conjunct);
      -- popping the frame keeps it
      rw [← hs']; exact hAd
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
    -- `accessFree` asks the `errno` object's right too (`StG.accessFree`,
    -- `LLVM2Lean/IR/Sem/State.lean:1361-1367`); popping keeps `addrs` and drops an activation
    simp only [StG.accessFree, Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true,
      List.all_eq_true] at hAF ⊢
    exact ⟨hAF.1, ⟨hAF.2.1.1, fun a ha =>
      hAF.2.1.2 a (List.mem_of_mem_tail (show a ∈ s.acts.tail from ha))⟩,
      hAF.2.2.imp_right fun h a ha => h a (List.mem_of_mem_tail (show a ∈ s.acts.tail from ha))⟩
  have hdt : dt = cv.dt := TyRel.inj hty hTy
  subst hdt
  obtain ⟨hRF, hg1, hg0⟩ := hFV
  refine .inl ⟨v, w, st, s', μ, hV, hRF, ?_, fun X => ?_, ⟨h2, h3, h4.trans hat, h1⟩,
    Equiv.Bridge.MemMap.Le.refl μ, hv, fun fm hfs => ?_, ?_,
    Equiv.Whole.GlueF3.FixedKept.pop hInv.2.2.1 hfr hp,
    ⟨hCK', fun _ => by rw [← hs']; exact hos⟩, hAF', x, .refl x, rfl, hcode, hruns,
    Equiv.Whole.RunHypF3.LogExt.refl _, RelF3.logMatch_popFrame hInv.1.1.2.2.2 hp,
    RelF3.stackLogged_popFrame hInv.1.2.1 hp, RelF3.alignInv_popFrame hInv.1.2.2.2.2.2 hp,
    ⟨heapLogged_popFrame hInv.1.2.2.1 hp,
      fun v' st'' h => by obtain ⟨-, rfl⟩ := Equiv.Whole.RunHypF3Reach.RunsTo.det hruns h; exact hMLG,
      fun v' st'' h => by
        obtain ⟨-, rfl⟩ := Equiv.Whole.RunHypF3Reach.RunsTo.det hruns h
        rw [hg1]; exact GlueF4.constGlobals_popFrame hCG hp,
      GlueF4.blockSane4_popFrame hInv.2.2.2.2.2 hp⟩⟩
  · simp only [globals] at hg1 hg0; rw [hg1, hg0]
  · rw [hL X]
    simp only [leaveB, FVM.blockStep_lift_bind, FVM.blockStep_pure]
    rw [run_bind_ret hlv]; rfl
  · obtain ⟨σ', hpop, hI⟩ := Equiv.Ops.MemInv.pop hMF.inv hp
    have hσ := Equiv.Ops.runMemE_pop_ret _ _ hpop
    rw [RelF3.vpop_memAfter hfs] at hσ
    cases hσ
    exact Equiv.Ops.MemF3.pop hMF hp (RelF3.vpop_memAfter hfs) hI
  · exact Equiv.Whole.GlueF3.StackKept.pop hInv.2.1 hMF.inv.wf hfr hp


/-- **The pinned terminator leaf** (`LibOkExactLockGlue.PinTerm4`, as stated): `RelF4.atTerm_step4_a`
at the pinned witnesses of `MidBlockF4At` at the end of the code, over `StepF4'` into `RPin`. -/
theorem pinTerm4 (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (hC : CorrWith ws q m) (hD : InF4D q) (hL : Equiv.Corr.InF4aL m)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc)
    (fL : FnId) (argsL : M (List Val)) (w : FnWit) (d : VDef) (cv : SegV) (cl : SegL) :
    PinTerm4 q ws m F genv o fL argsL w d cv cl := by
  intro μ x hH hS hG hGLog hLib lb b isp isr ρ s hM hCur hos hx
  letI : Who := Who.main
  obtain ⟨hf, hd, hw, hR, hbmap, hTy, hT⟩ := hH
  obtain ⟨vb, sc0, pre, rest, st, hb, hvb, hcur, hsc, hcode, hins, hCR, hE0, hV0, hFV, hFL, hMF, hGL4,
    hAd, hPd, hInv, hrun0, -, hpos, hRt, hActs, hLG⟩ := hM
  obtain ⟨hpc, hpcode, hpt, hpst⟩ := hpos x rfl
  have hr : rest = [] := hpcode ▸ hx
  subst hr
  cases hCR
  obtain ⟨d', w', hd', -, -, hW⟩ := Equiv.Whole.Scope.of_corrWith hC hf
  rw [hd] at hd'; cases hd'
  -- `AtTermF4`'s conjuncts at the pinned `lb b ρ s` (`RelF4.mid_term4`)
  have hE : EnvRel μ.ι (maskSc (Equiv.Corr.deadF4 q d) (sc0 ++ Equiv.Corr.codeSlots vb.blk_code))
      (cl.fn.endCtx lb) (locals st) ρ := by
    have hctx : cl.fn.endCtx lb =
        cl.fn.inCtx lb ++ b.params.toArray ++ (isp.map Inst.resultTy).toArray := by
      rw [LLVM2Lean.IR.Func.endCtx_eq_ctx hb]
      simp only [LLVM2Lean.IR.Block.ctx]
      rw [hins]
      simp [Array.append_assoc, List.take_of_length_le]
    rw [hctx, hcode]
    simpa [Equiv.Corr.codeSlots] using hE0
  have hV : ∀ {T O : Type} (r : Runner T O), @Eq (CallE ~> CFGtop) r.ctx (mcfg_ctx F) →
      ∀ k : block_id ⊕ dvalue → CFGtop T,
      TauTo (r.run (ITree.bind cv.seg k) cv.st)
        (r.run (ITree.bind (denote_terminator vb.blk_term) k) st) := by
    intro T O r hr k
    refine (hV0 r hr k).trans ?_
    rw [denote_code_nil, bind_ret_l]
    exact .refl _
  have hrun : ∀ X, cl.run X =
      (blockStep (termB {} m (GlueF4.declFix m X) cl.f cl.fn ρ b.term)).run o s := by
    intro X; rw [hrun0 X]; rfl
  have hRoots : RootsF4 μ d (sc0 ++ Equiv.Corr.codeSlots vb.blk_code) (locals st) ρ s := by
    rw [hcode]; simpa using hRt
  obtain ⟨hLGx, hMLG⟩ := hLG.1 x rfl
  have hCG := hLG.2
  obtain ⟨vb', hvb', sc0', -, -, -, -, hsc', hterm⟩ := Equiv.Whole.Scope.blockRel_at hR hb
  rw [hvb] at hvb'; cases hvb'
  rw [hsc] at hsc'
  have e0 : sc0 = sc0' := List.append_cancel_right (Option.some.inj hsc')
  subst e0
  have hfacts := LLVM2Lean.IR.Block.wf_facts (LLVM2Lean.IR.Func.wf_block hW hb)
  have hmem := (Equiv.Whole.Scope.vblockOf_mem hvb).1
  have hdm : d ∈ q.m_definitions := List.mem_of_getElem? hd
  -- F4's fragment facts of `d`
  have hdef := Equiv.Corr.defOkD4_of_f4frD hD hdm
  simp only [Equiv.Corr.defOkD4, Bool.and_eq_true] at hdef
  obtain ⟨⟨⟨⟨⟨⟨hpa0, hpa1⟩, hfa⟩, -⟩, hblks⟩, -⟩, -⟩ := hdef
  have hblk := List.all_eq_true.1 hblks
  have hok := hblk vb hmem
  have hokt : Equiv.Corr.termOkD4 (Equiv.Corr.globNamesD q) vb.blk_term.1.2 = true := by
    simp only [Equiv.Corr.blockOkD4, Bool.and_eq_true] at hok; simpa using hok.2.1
  have hφall : ∀ v ∈ d.df_instrs.blks,
      v.blk_phis.all (fun p => Equiv.Corr.phiOkD4 (Equiv.Corr.globNamesD q) p.1.2) = true := by
    intro v hv
    have h := hblk v hv
    simp only [Equiv.Corr.blockOkD4, Bool.and_eq_true, List.all_eq_true] at h ⊢
    intro y hy; exact (h.1.1 y hy).1
  have hpc0 := List.all_eq_true.1 (Equiv.Corr.ptrConstOkD_of_f4frD hD hdm)
  have hφP : ∀ v ∈ d.df_instrs.blks, ∀ y fm t args md, ((y, Phi fm t args), md) ∈ v.blk_phis →
      ∀ a ∈ args, Equiv.Corr.opdPtrOkD (t, a.2) = true := by
    intro v hv y fm t args md hm a ha
    have h := hpc0 v hv
    simp only [Bool.and_eq_true, List.all_eq_true] at h
    have h1 := h.1.1 _ hm
    simp only at h1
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
  have hnd0 := noDead_term_phis hD hdm hmem
  have hterm' := termRel_mask hnd0.1 hnd0.2 hterm
  rcases Equiv.Sim.TermF4Edge.term_sim_edge4 (cfg := {}) (call := Module.call {} m) (f := cl.f)
      (iid := vb.blk_term.1.1) (md := vb.blk_term.2) (genv := genv) hE hterm' hokt hFP hφall hφP hGl
      hra hfacts.term o s hGL4
      (fun _ _ hp => Equiv.Sim.TermF3.ptrAddr_of_memRel hMF.inv.rel hMF.inv.wf.nonnull hp) with
    ⟨dt, v, xv, hty, hv, hV', hL'⟩ | ⟨hvt0, hvoid, hV', ht⟩ | ⟨msg, why, hV', hL'⟩ |
    ⟨tgt, vbt, jj, tb, vs', ρ'', hft, hlab, htb, hV', hL', hφ', hEnv, hN4, hedge, hJS⟩
  · -- ret
    refine .inl (Equiv.Whole.CallSimRunF4.stepF3G'_of_stepF3G (atTerm_ret4G hTy hty hv hva hnr hpa' hra
      (fun r hr k => (hV r hr k).trans (hV' r k _ rfl hFV.2.1)) ?_ hpcode hFV hFL hMF
      hInv hAd (by rw [← hpst]; exact hMLG) hCG (fun X => (hLX X).trans hL') hos))
    intro T O r hr k
    rw [hpt, hpst]
    exact hV' r k _ rfl hFV.2.1
  · -- ret void
    have hvt : vb.blk_term = ((vb.blk_term.1.1, TERM_Ret_void), vb.blk_term.2) := by
      rw [← hvt0]
    refine .inl (Equiv.Whole.CallSimRunF4.stepF3G'_of_stepF3G (atTerm_ret4G hTy (hvoid ▸ TyRel.void)
      Equiv.Bridge.ValRel.none hva hnr hpa' hra
      (fun r hr k => (hV r hr k).trans ?_) ?_ hpcode hFV hFL hMF hInv hAd (by rw [← hpst]; exact hMLG) hCG
      (fun X => by rw [hrun X, ht]; rfl) hos))
    · rw [hvt, VRun_term_ret_void]; exact .refl _
    · intro T O r hr k
      rw [hpt, hpst, hvt, VRun_term_ret_void]; exact .refl _
  · -- UB in the terminator
    exact .inl (.inr (.inl ⟨msg, why, s, fun r hr _ _ k => (hV r hr k).trans (hV' r k _ rfl),
      fun X => (hLX X).trans hL'⟩))
  · -- jump: `VStep.jump`, `R_F4` at the target's entry with the same `μ`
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
    have hnd' : (((maskSc (Equiv.Corr.deadF4 q d) (sc0 ++ Equiv.Corr.codeSlots vb.blk_code)).take
        tb.inherit).filterMap id ++ Equiv.Corr.phiIds vbt.blk_phis).Nodup := by
      rw [← maskSc_take]
      exact hnd.sublist ((maskSc_filterMap_sublist _ _).append_right _)
    have hEj := EnvRel.mask (Equiv.Corr.deadF4 q d) (hEnv hpp hnd')
    rw [Equiv.Whole.Scope.jump_ctx hW htb hp hdom] at hEj
    simp only [maskSc_append, maskSc_take, maskSc_idem] at hEj
    have hfind : RM.find tgt cv.bmap = some vbt := by
      rw [hbmap]; exact Equiv.Whole.Rel.find_ocfg_map hft
    have hφc : Equiv.Sim.TermF4.phiVals4 (locals st) (globals st) cv.cur vbt.blk_phis = some vs' := by
      rw [← hcur, hFV.2.1]; exact hφ'
    have hφg : Equiv.Sim.TermF4.phiVals4 (locals x.st) genv x.top.cur vbt.blk_phis = some vs' := by
      rw [hpst, hpc]; exact hφ'
    have hφx : Equiv.Sim.TermF4.phiVals4 (locals x.st) (globals x.st) x.top.cur vbt.blk_phis =
        some vs' := by
      rw [hpst, hFV.2.1, hpc]; exact hφ'
    have hvbt_mem : vbt ∈ d.df_instrs.blks := List.mem_of_find?_eq_some hft
    let x' : VPos := ⟨⟨x.top.bmap, x.top.va, tgt, vbt.blk_code, vbt.blk_term⟩, x.callers,
      withLocals st (addAll (locals st) vs'), x.log⟩
    have hstep : Equiv.Whole.RunHypF3.VStep q F x x' := by
      have hfind' : RM.find tgt x.top.bmap = some vbt := by rw [← hS.1]; exact hfind
      have h := Equiv.Whole.RunHypF3.VStep.jump (q := q) (F := F) x.top x.callers x.st x.st
        (withLocals x.st (addAll (locals x.st) vs')) x.log tgt vbt hpcode
        (fun r hr k => by rw [hpt]; exact hV' r k _ (by rw [hpst])) hfind'
        (fun r hr k => Equiv.Sim.TermF4.VRun_phis4 r _ _ k x.st vs' hφx)
      show Equiv.Whole.RunHypF3.VStep q F ⟨x.top, x.callers, x.st, x.log⟩
        ⟨⟨x.top.bmap, x.top.va, tgt, vbt.blk_code, vbt.blk_term⟩, x.callers,
          withLocals st (addAll (locals st) vs'), x.log⟩
      rw [← hpst]; exact h
    refine .inl (.inr (.inr (.inl ⟨tgt, vbt, st, (jj.target, ρ''), s, μ, hfind,
      fun r hr k => (hV r hr k).trans (hV' r k _ rfl), fun X => (hLX X).trans hL',
      Equiv.Bridge.MemMap.Le.refl μ, x', Equiv.Whole.RelF1.nCalls vbt.blk_code,
      .step ⟨.inl ⟨hstep, fun i c hc => by rw [hpcode] at hc; cases hc⟩, by rw [hpst]; rfl⟩ (.refl _), rfl, Equiv.Whole.RunHypF3.LogExt.refl _, ?_⟩)))
    have htl : Equiv.Corr.termL4 b.term = true := termL4_of hL hf hb
    refine ⟨⟨⟨hS.1, hS.2.1, fun r hr k => ?_⟩, d, w, ⟨hf, hd, hw, hR, hbmap, hTy, hT⟩, hG, hGLog,
      hLib, Or.inl ⟨_, _, _, _, ?A, hos⟩⟩,
      d, w, ⟨hf, hd, hw, hR, hbmap, hTy, hT⟩, Or.inl ⟨jj.target, tb, ρ'', s, ?A,
        LibOkExactReachCurL.curL_jump hf hCur htl hL' htb, hos⟩⟩
    · show TauTo (r.run (ITree.bind (denote_block vbt cv.cur cv.va) k) st) _
      rw [denote_block_eq, bind_bind, ← hS.2.1]
      refine (Equiv.Sim.TermF4.VRun_phis4 r cv.cur _ _ st vs' hφc).trans ?_
      simp only [bind_bind]; exact .refl _
    · refine ⟨vbt, _, vs', htb, hvbt, hid, rfl, hsc2, hφc, ?_,
        hFV, hFL, hMF, hGL4, hAd, hPd, ⟨?_, hInv.2.1, hInv.2.2.1, ?_, hInv.2.2.2.2.1, hInv.2.2.2.2.2⟩, fun _ => rfl,
        Nat.le_refl _, ?_, ?_, hActs, ?_, hCG⟩
      · simpa only [maskSc_append, maskSc_take, Equiv.Whole.GlueF1.jumpV] using hEj
      · refine liveF4_jump (x := x) hInv.1 hφg ?_ ?_ (hN4 hInv.1.1.2.1) rfl (by rw [hpst]; rfl)
        · intro i fm dt args md hps a ha g hg
          have h := List.all_eq_true.1 (hφall vbt hvbt_mem) _ hps
          simp only [Equiv.Corr.phiOkD4, Bool.and_eq_true, List.all_eq_true] at h
          have hat := h.2 a ha
          obtain ⟨k0, e0⟩ := a
          simp only at hg hat; subst hg
          exact Equiv.Sim.TermF4Edge.genv_global hC hGL4
            (Equiv.Sim.TermF4Edge.mem_of_atomD4_glob hat)
        · intro y hy i fm dt args md hps a ha
          have hnm := Equiv.Corr.argvUnusedD_of (Equiv.Corr.argvUnusedD_of_f4frD hD hdm) hy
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
      · -- `NoFrag4` over the target's locals `addAll (locals st) vs'` (`noFrag4_jump`): each φ value
        -- is a source local's (covered at `x`) or `@g`'s, a global's block (`GlobalsLive4`'s address)
        have hN1 := hInv.2.2.2.1
        rw [hpst] at hN1
        show Equiv.Sim.InstrF4Mem.NoFrag4 μ (cl.s0.setMem s.mem) (Equiv.Corr.argvOf d)
          (addAll (locals st) vs')
        refine noFrag4_jump hN1 (by rw [← hpst]; exact hφg) ?_ ?_
        · intro i fm dt args md hps a ha g hg
          have h := List.all_eq_true.1 (hφall vbt hvbt_mem) _ hps
          simp only [Equiv.Corr.phiOkD4, Bool.and_eq_true, List.all_eq_true] at h
          have hat := h.2 a ha
          obtain ⟨k0, e0⟩ := a
          simp only at hg hat; subst hg
          obtain ⟨gi, gl, hgi, rfl⟩ := Equiv.Sim.TermF4Edge.global_of_mem hC
            (Equiv.Sim.TermF4Edge.mem_of_atomD4_glob hat)
          obtain ⟨pv, pl, hlk, hpl, hr, -⟩ := hGL4 gi gl hgi
          refine ⟨pv, hlk, fun addr aid b base hpe hb => ?_⟩
          subst hpe
          cases hr with
          | alloc _ _ b' base' hb' =>
            rw [hb] at hb'; cases hb'
            exact ⟨gi, _, (show cl.s0.addrs.globals[gi]? = _ by rw [← hAd]; exact hpl), rfl⟩
        · intro y hy i fm dt args md hps a ha
          have hnm := Equiv.Corr.argvUnusedD_of (Equiv.Corr.argvUnusedD_of_f4frD hD hdm) hy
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
      · intro y hy
        cases hy
        exact ⟨hid.symm, rfl, rfl, rfl⟩
      · have hn0 := Equiv.Whole.Scope.scope_nodup hR hW hsc
        have hlen0 : (sc0 ++ Equiv.Corr.codeSlots vb.blk_code).length = ρ.size := by
          simpa only [maskSc_length] using hE.1
        exact rootsF4_jump hR hvbt_mem hlen0 hn0 hnd hφc (by rw [← hcur]; exact hJS) hRoots
      · intro y hy
        cases hy
        have hglx : globals x.st = genv := by rw [hpst]; exact hFV.2.1
        refine localsInLogG_jump (x := x) (x' := x') hLGx hMLG hφx ?_ ?_ rfl
          (by show globals (withLocals st _) = _; rw [hpst]; rfl)
          (by show (withLocals st _).1 = _; rw [hpst]; rfl)
          (by show locals (withLocals st _) = _; rw [hpst]; rfl)
        · intro i fm dt args md hps a ha g hg
          have h := List.all_eq_true.1 (hφall vbt hvbt_mem) _ hps
          simp only [Equiv.Corr.phiOkD4, Bool.and_eq_true, List.all_eq_true] at h
          have hat := h.2 a ha
          obtain ⟨k0, e0⟩ := a
          simp only at hg hat; subst hg
          have hgm := Equiv.Sim.TermF4Edge.mem_of_atomD4_glob hat
          obtain ⟨pv, hlk, -⟩ := Equiv.Sim.TermF4Edge.genv_global hC hGL4 hgm
          rw [← hglx] at hlk
          exact ⟨pv, hlk, fun aid ha => logG_global hgm hlk ha⟩
        · intro y hy i fm dt args md hps a ha
          have hnm := Equiv.Corr.argvUnusedD_of (Equiv.Corr.argvUnusedD_of_f4frD hD hdm) hy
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

end Equiv.Whole.TermPin4
