import Equiv.Whole.RelF4
import Equiv.Whole.GlueF4fr
import Equiv.Whole.RelF3frLock
import Equiv.Whole.RunHypF3Reach

/-!
# F4fr: F4's terminator step over `Good` runners

The F4fr mirror of `RelF4.AtTermF4`/`MidBlockF4` and `RelF4.atTerm_step4`, following
`RelF3frLock`'s pattern for F3fr.

**The walk's states.** `R_F4` is unchanged: it holds at block entries and at resumes after calls,
where the segment starts afresh, so its runners keep the call handler `mcfg_ctx F` only. Inside a
block the walk crosses `freeze`s, after which Vellvm's segment reaches the current state only for
runners with `freeze`'s draw law, so the walk's intermediate states are `MidBlockF4Fr`/`AtTermF4Fr`:
`RelF4.MidBlockF4`/`AtTermF4` (with `phiVals4`, `GlobalsLive4`, `InvF4`, the `declFix` run
clauses, `RootsF4`, `LocalsInLogG`/`MemInLogG`) with `F1fr.Good F` runners and, at the terminator,
`SegAtFr`. `midBlock4_fr`/`atTerm4_fr` enter them from F4's.

**The terminator step** `atTerm_step4_fr` is `RelF4.atTerm_step4` at `Orc.zero` concluding
`GlueF4fr.StepF4Fr`: the terminator is F4's (no `freeze`), so the proof is `atTerm_step4`'s with
`Good` runners, `InF4frD`/`InF4frL` and `atTerm_ret4_fr`. The jump's successor `R_F4` pair runs
under `GlueF4.declFix m X` (`AtBlockF4`'s run clause); `StepF4Fr`'s jump alternative builds it
under `κ X` with `κ := GlueF4.declFix m` (route C on `GlueF3fr.StepF3FrG`, as `StepF4`).
-/

namespace Equiv.Whole.RelF4frLock

open Equiv.Bridge (PtrMap TyRel ValRel MemMap PtrRel)
open Equiv.Corr (CorrWith FuncRel FnWit VDef VBlock InF4frD InF4frL)
open Equiv.Ops (MemInv PtrFragCanon MemF3)

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
open Vellvm.Semantics.TopLevel Vellvm.Syntax.TypToDtyp
open Equiv.Sim.VInstr Equiv.Sim.Instr LLVM2Lean.IR FVM Equiv.Whole.Glue Equiv.Whole.GlueF1
open Equiv.Whole.GlueF4 (GlobalsInv LibTable)
open Equiv.Whole.GlueF4fr (StepF4Fr)
open Equiv.Whole.RunHypF3 (VPos SegAt)
open Equiv.Whole.RunHypF3fr (SegAtFr segAt_fr)
open Equiv.Whole.RelF1 (HeadF1)
open Equiv.Whole.RelF4 (R_F4 InvF4 RootsF4 LocalsInLogG ActsF4 AtBlockF4 MidBlockF4 MidBlockF4Os AtTermF4 maskSc
  termRel_mask maskSc_take maskSc_append maskSc_idem maskSc_length maskSc_filterMap_sublist
  liveF4_jump localsInLogG_jump logG_global rootsF4_jump phisMentionsD noFrag4_jump)
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

/-! ## The walk's states, over `Good` runners -/

/-- **In a block, F4fr**: `RelF4.MidBlockF4` with Vellvm's segment fact for `F1fr.Good` runners (the
walk's state after a `freeze`; `RelF3frLock.MidBlockF3Fr` with F4's clauses). -/
def MidBlockF4Fr (q : mcfg dtyp) (μ : MemMap) (F : Vellvm.Utils.IntMaps.IntMap function_denotation)
    (m : Module) (o : Orc) (genv : rmap dvalue) (w : FnWit) (d : VDef) (dead : List local_id)
    (cv : SegV) (cl : SegL) (inv : Env → Mem → Prop := fun _ _ => True) (x? : Option VPos := none) :
    Prop :=
  ∃ (lb : Label) (b : Block) (vb : VBlock) (sc0 : Equiv.Corr.Scope) (pre rest : code dtyp)
      (isp isr : List Inst) (st : FusedS) (ρ : Env) (s : St),
    cl.fn.blocks[lb]? = some b ∧ Equiv.Whole.Scope.vblockOf w d lb = some vb ∧ vb.blk_id = cv.cur ∧
    w.scopes[lb]? = some (sc0 ++ Equiv.Corr.codeSlots vb.blk_code) ∧
    vb.blk_code = pre ++ rest ∧ b.insts = isp ++ isr ∧
    Equiv.Corr.CodeRel m (sc0 ++ Equiv.Corr.codeSlots pre) rest isr ∧
    EnvRel μ.ι (maskSc dead (sc0 ++ Equiv.Corr.codeSlots pre))
      (cl.fn.inCtx lb ++ b.params.toArray ++ (isp.map Inst.resultTy).toArray) (locals st) ρ ∧
    (∀ {T O : Type} (r : Runner T O), F1fr.Good F r →
      ∀ k : block_id ⊕ dvalue → CFGtop T,
      TauTo (r.run (ITree.bind cv.seg k) cv.st)
        (r.run (ITree.bind (ITree.bind (denote_code rest cv.va) (fun _ => denote_terminator vb.blk_term)) k)
          st)) ∧
    Equiv.Whole.RelF1.FramesV genv cv.s0 st ∧ RelF3.FramesF3 m cl.f cl.s0 s ∧
    MemF3 μ st.1 s.mem ∧ Equiv.Sim.LocalsLive4.GlobalsLive4 μ m genv s ∧
    s.addrs.globals = cl.s0.addrs.globals ∧ μ.pad = Equiv.Ops.MemInvInitF4.padF4 m ∧ inv ρ s.mem ∧
    (∀ X, cl.run X = (haveI : Who := Who.main; blockStep (instsB {} m (GlueF4.declFix m X) cl.f cl.fn lb b.term ρ isr)).run o s) ∧
    Equiv.Whole.RelF1.nCalls rest ≤ cl.fuel ∧ RelF3.PosAt x? vb.blk_id rest vb.blk_term st ∧
    RootsF4 μ d (sc0 ++ Equiv.Corr.codeSlots pre) (locals st) ρ s ∧ ActsF4 s ∧
    (∀ x, x? = some x → LocalsInLogG q x (Equiv.Corr.argvOf d) ∧ GlueF4.MemInLogG q x) ∧
    GlueF4.ConstGlobals μ q genv s.mem ∧ s.os.started = false

/-- `MidBlockF4Os` is `MidBlockF4Fr` (a `Good` runner has call handler `mcfg_ctx F`). -/
theorem midBlock4_fr {q : mcfg dtyp} {μ : MemMap} {F : Vellvm.Utils.IntMaps.IntMap function_denotation}
    {m : Module} {o : Orc} {genv : rmap dvalue} {w : FnWit} {d : VDef} {dead : List local_id}
    {cv : SegV} {cl : SegL} {inv : Env → Mem → Prop} {x? : Option VPos}
    (h : MidBlockF4Os q μ F m o genv w d dead cv cl inv x?) :
    MidBlockF4Fr q μ F m o genv w d dead cv cl inv x? := by
  obtain ⟨lb, b, isp, isr, ρ, s, ⟨vb, sc0, pre, rest, st, h1, h2, h3, h4, h5, h6, h7, h8, hV, a1, a2, a3,
    a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14⟩, hos⟩ := h
  exact ⟨lb, b, vb, sc0, pre, rest, isp, isr, st, ρ, s, h1, h2, h3, h4, h5, h6, h7, h8,
    fun r hr k => hV r hr.1 k, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, hos⟩

/-- **At the terminator, F4fr**: `RelF4.AtTermF4` with `F1fr.Good` runners and `SegAtFr`
(`RelF3frLock.AtTermF3Fr` with F4's clauses). -/
def AtTermF4Fr (q : mcfg dtyp) (μ : MemMap) (F : Vellvm.Utils.IntMaps.IntMap function_denotation)
    (m : Module) (o : Orc) (genv : rmap dvalue) (w : FnWit) (d : VDef) (dead : List local_id)
    (x : VPos) (cv : SegV) (cl : SegL) : Prop :=
  ∃ (lb : Label) (b : Block) (vb : VBlock) (sc0 : Equiv.Corr.Scope) (st : FusedS) (ρ : Env) (s : St),
    cl.fn.blocks[lb]? = some b ∧ Equiv.Whole.Scope.vblockOf w d lb = some vb ∧ vb.blk_id = cv.cur ∧
    w.scopes[lb]? = some (sc0 ++ Equiv.Corr.codeSlots vb.blk_code) ∧
    EnvRel μ.ι (maskSc dead (sc0 ++ Equiv.Corr.codeSlots vb.blk_code)) (cl.fn.endCtx lb)
      (locals st) ρ ∧
    (∀ {T O : Type} (r : Runner T O), F1fr.Good F r →
      ∀ k : block_id ⊕ dvalue → CFGtop T,
      TauTo (r.run (ITree.bind cv.seg k) cv.st)
        (r.run (ITree.bind (denote_terminator vb.blk_term) k) st)) ∧
    Equiv.Whole.RelF1.FramesV genv cv.s0 st ∧ RelF3.FramesF3 m cl.f cl.s0 s ∧
    MemF3 μ st.1 s.mem ∧ Equiv.Sim.LocalsLive4.GlobalsLive4 μ m genv s ∧
    s.addrs.globals = cl.s0.addrs.globals ∧ μ.pad = Equiv.Ops.MemInvInitF4.padF4 m ∧
    InvF4 μ (Equiv.Corr.argvOf d) x cl ρ s.mem ∧
    (∀ X, cl.run X = (haveI : Who := Who.main; blockStep (termB {} m (GlueF4.declFix m X) cl.f cl.fn ρ b.term)).run o s) ∧
    SegAtFr F cv x ∧ RelF3.PosAt (some x) vb.blk_id [] vb.blk_term st ∧
    RootsF4 μ d (sc0 ++ Equiv.Corr.codeSlots vb.blk_code) (locals st) ρ s ∧ ActsF4 s ∧
    LocalsInLogG q x (Equiv.Corr.argvOf d) ∧ GlueF4.MemInLogG q x ∧ GlueF4.ConstGlobals μ q genv s.mem ∧
    s.os.started = false

/-- `AtTermF4` is `AtTermF4Fr`. -/
theorem atTerm4_fr {q : mcfg dtyp} {μ : MemMap} {F : Vellvm.Utils.IntMaps.IntMap function_denotation}
    {m : Module} {o : Orc} {genv : rmap dvalue} {w : FnWit} {d : VDef} {dead : List local_id}
    {x : VPos} {cv : SegV} {cl : SegL}
    (h : AtTermF4 q μ F m o genv w d dead x cv cl) : AtTermF4Fr q μ F m o genv w d dead x cv cl := by
  obtain ⟨lb, b, vb, sc0, st, ρ, s, h1, h2, h3, h4, h5, hV, h6, h7, h8, h9, hg, hp, h10, h11, hS, h12⟩ := h
  exact ⟨lb, b, vb, sc0, st, ρ, s, h1, h2, h3, h4, h5, fun r hr k => hV r hr.1 k, h6, h7, h8, h9,
    hg, hp, h10, h11, segAt_fr hS, h12⟩

/-! ## The terminator step -/

/-- **D-0019 for the terminator, F4fr** (`RelF4.noDead_term_phis` for `InF4frD`; `Corr.noDead_of_f4frD`
holds at both `fr`). -/
theorem noDead_term_phis_fr {q : mcfg dtyp} (hD : InF4frD q) {d : VDef} (hd : d ∈ q.m_definitions)
    {vb : VBlock} (hvb : vb ∈ d.df_instrs.blks) :
    (∀ x ∈ Equiv.Corr.deadF4 q d, Equiv.Corr.termMentionsD x vb.blk_term.1.2 = false) ∧
    (∀ x ∈ Equiv.Corr.deadF4 q d, ∀ b ∈ d.df_instrs.blks, phisMentionsD x b.blk_phis = false) := by
  refine ⟨fun x hx => ?_, fun x hx b hb => ?_⟩
  · have h := Equiv.Corr.noDead_of_f4frD hD hd hx hvb
    simp only [Equiv.Corr.blockMentionsD, Bool.or_eq_false_iff] at h
    exact h.2
  · have h := Equiv.Corr.noDead_of_f4frD hD hd hx hb
    simp only [Equiv.Corr.blockMentionsD, Bool.or_eq_false_iff] at h
    exact h.1.1

/-- **A return, F4fr** (`RelF4.atTerm_ret4` with `Good` runners): `StepF4Fr`'s alternative 1.
`logK := GlueF4.HeapRetLog4 q F`: `HeapLogged` after the pop from
`InvF4`'s `HeapLogged` (`RelF4.heapLogged_popFrame`), and `RetMemInLogG` from `hMLG` (`AtTermF4Fr`'s
`MemInLogG` at the terminator's state) by `RunsTo.det`: every run of the `ret` ends at `st`.
`keepG := GlueF4.CalleeKeep4Os`: its `CalleeKeep4` from `InvF4`'s 5th conjunct by
`GlueF4.CalleeKeep4.pop`, with the address table `hAd`, and its OS part from `hos` (`AtTermF4Fr`'s last
conjunct; popping keeps `os`), as in `RelF4.atTerm_ret4`. -/
theorem atTerm_ret4_fr {q : mcfg dtyp} {F : Vellvm.Utils.IntMaps.IntMap function_denotation}
    {m : Module} {o : Orc} {genv : rmap dvalue} {R : MemMap → VPos → SegV → SegL → Prop}
    {μ : MemMap} {x : VPos} {cv : SegV} {cl : SegL} {ex : Option local_id}
    {st : FusedS} {ρ : Env} {s : St} {dt : dtyp} {v : dvalue} {w : Val}
    (hTy : TyRel cv.dt cl.fn.ty.ret) (hty : TyRel dt cl.fn.ty.ret) (hv : ValRel μ.ι dt v w)
    (hva : cl.fn.ty.varargs = false) (hnr : cl.fn.attrs.noreturn = false)
    (hpa : cl.fn.paramAttrs.all (· == {}) = true) (hra : cl.fn.retAttrs = {})
    (hV : ∀ {T O : Type} (r : Runner T O), F1fr.Good F r →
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
    StepF4Fr F m q R μ x cv cl := by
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
  have hAF' : s'.accessFree = true := by
    rw [← hs']
    exact Equiv.Ops.accessFree_of_acts hAF rfl rfl fun a ha =>
      .inl (List.mem_of_mem_tail (show a ∈ s.acts.tail from ha))
  have hdt : dt = cv.dt := TyRel.inj hty hTy
  subst hdt
  obtain ⟨hRF, hg1, hg0⟩ := hFV
  refine .inl (.inl ⟨v, w, st, s', μ, hV, hRF, ?_, fun X => ?_, ⟨h2, h3, h4.trans hat, h1⟩,
    Equiv.Bridge.MemMap.Le.refl μ, hv, fun fm hfs => ?_, ?_,
    Equiv.Whole.GlueF3.FixedKept.pop hInv.2.2.1 hfr hp,
    ⟨GlueF4.CalleeKeep4.pop hInv.2.2.2.2.1 hMF.inv.wf hp rfl (by rw [← hs']; exact hAd),
      fun _ => by rw [← hs']; exact hos⟩, hAF', x, .refl x,
    rfl, hcode, hruns,
    Equiv.Whole.RunHypF3.LogExt.refl _, RelF3.logMatch_popFrame hInv.1.1.2.2.2 hp,
    RelF3.stackLogged_popFrame hInv.1.2.1 hp, RelF3.alignInv_popFrame hInv.1.2.2.2.2.2 hp,
    ⟨RelF4.heapLogged_popFrame hInv.1.2.2.1 hp,
      fun v' st'' h => by obtain ⟨-, rfl⟩ := Equiv.Whole.RunHypF3Reach.RunsTo.det hruns h; exact hMLG,
      fun v' st'' h => by
        obtain ⟨-, rfl⟩ := Equiv.Whole.RunHypF3Reach.RunsTo.det hruns h
        rw [hg1]; exact GlueF4.constGlobals_popFrame hCG hp,
      GlueF4.blockSane4_popFrame hInv.2.2.2.2.2 hp⟩⟩)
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

/-- `atTerm_step4_fr` over `Corr.sigL4a?` (aggregate parameters): the same
proof, with `hL` over `sigL4a?`. `atTerm_step4_fr` is the case `sigL4a?_of_sigL4?`. -/
theorem atTerm_step4_fr_a (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue)
    (hC : CorrWith ws q m) (hD : InF4frD q) (hL : Equiv.Corr.InF4afrL m)
    {μ : MemMap} {x : VPos} {w : FnWit} {d : VDef} {cv : SegV} {cl : SegL}
    (hH : HeadF1 q ws m F genv w d cv cl)
    (hG : GlobalsInv μ q genv cl.s0) (hGLog : GlueF4.GlobalsLogInv μ q genv cl.s0.mem)
    (hLib : LibTable q F genv)
    (hA : AtTermF4Fr q μ F m Orc.zero genv w d (Equiv.Corr.deadF4 q d) x cv cl) :
    StepF4Fr F m q (R_F4 q ws m F genv Orc.zero) μ x cv cl := by
  letI : Who := Who.main
  obtain ⟨hf, hd, hw, hR, hbmap, hTy, hT⟩ := hH
  obtain ⟨lb, b, vb, sc0, st, ρ, s, hb, hvb, hcur, hsc, hE, hV, hFV, hFL, hMF, hGL4, hAd, hPd, hInv, hrun,
    hS, hpos, hRoots, hActs, hLGx, hMLG, hCG, hos⟩ := hA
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
      (blockStep (termB {} m (Module.call {} m) cl.f cl.fn ρ b.term)).run Orc.zero s :=
    fun X => by rw [hrun X, Equiv.Whole.RelF1.termB_indep (Y := Module.call {} m) hterm]
  -- the terminator on the masked scope (D-0019)
  have hnd0 := noDead_term_phis_fr hD hdm hmem
  have hterm' := termRel_mask hnd0.1 hnd0.2 hterm
  rcases Equiv.Sim.TermF4Edge.term_sim_edge4 (cfg := {}) (call := Module.call {} m) (f := cl.f)
      (iid := vb.blk_term.1.1) (md := vb.blk_term.2) (genv := genv) hE hterm' hokt hFP hφall hφP hGl
      hra hfacts.term Orc.zero s hGL4
      (fun _ _ hp => Equiv.Sim.TermF3.ptrAddr_of_memRel hMF.inv.rel hMF.inv.wf.nonnull hp) with
    ⟨dt, v, xv, hty, hv, hV', hL'⟩ | ⟨hvt0, hvoid, hV', ht⟩ | ⟨msg, why, hV', hL'⟩ |
    ⟨tgt, vbt, jj, tb, vs', ρ'', hft, hlab, htb, hV', hL', hφ', hEnv, hN4, hedge, hJS⟩
  · -- ret
    refine atTerm_ret4_fr hTy hty hv hva hnr hpa' hra
      (fun r hr k => (hV r hr k).trans (hV' r k _ rfl hFV.2.1)) ?_ hpcode hFV hFL hMF
      hInv hAd (by rw [← hpst]; exact hMLG) hCG (fun X => (hLX X).trans hL') hos
    intro T O r hr k
    rw [hpt, hpst]
    exact hV' r k _ rfl hFV.2.1
  · -- ret void
    have hvt : vb.blk_term = ((vb.blk_term.1.1, TERM_Ret_void), vb.blk_term.2) := by
      rw [← hvt0]
    refine atTerm_ret4_fr hTy (hvoid ▸ TyRel.void) Equiv.Bridge.ValRel.none hva hnr hpa' hra
      (fun r hr k => (hV r hr k).trans ?_) ?_ hpcode hFV hFL hMF hInv hAd (by rw [← hpst]; exact hMLG) hCG
      (fun X => by rw [hrun X, ht]; rfl) hos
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
    have hEj := RelF4.EnvRel.mask (Equiv.Corr.deadF4 q d) (hEnv hpp hnd')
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
      .step ⟨.inl ⟨Equiv.Whole.RunHypF3fr.vstep_fr hstep, fun i c hc => by rw [hpcode] at hc; cases hc⟩, by rw [hpst]; rfl⟩ (.refl _), rfl, Equiv.Whole.RunHypF3.LogExt.refl _, ?_⟩)))
    refine ⟨⟨hS.1, hS.2.1, fun r hr k => ?_⟩, d, w, ⟨hf, hd, hw, hR, hbmap, hTy, hT⟩, hG, hGLog,
      hLib, Or.inl ?_⟩
    · show TauTo (r.run (ITree.bind (denote_block vbt cv.cur cv.va) k) st) _
      rw [denote_block_eq, bind_bind, ← hS.2.1]
      refine (Equiv.Sim.TermF4.VRun_phis4 r cv.cur _ _ st vs' hφc).trans ?_
      simp only [bind_bind]; exact .refl _
    · refine ⟨jj.target, tb, ρ'', s, ⟨vbt, _, vs', htb, hvbt, hid, rfl, hsc2, hφc, ?_,
        hFV, hFL, hMF, hGL4, hAd, hPd, ⟨?_, hInv.2.1, hInv.2.2.1, ?_, hInv.2.2.2.2.1, hInv.2.2.2.2.2⟩, fun _ => rfl,
        Nat.le_refl _, ?_, ?_, hActs, ?_, hCG⟩, hos⟩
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

/-- **(e) At the terminator, F4fr** (`RelF4.atTerm_step4` at `Orc.zero` with `Good` runners): return,
jump or UB, concluding `StepF4Fr`. The jump is a `VStep4Fr` (`VStep.jump` through
`RunHypF3fr.vstep_fr`, no library head, the global environment kept); its successor is `R_F4` at the target's entry with the same `μ`, whose run
clause is under `GlueF4.declFix m X`, `StepF4Fr`'s `κ`. -/
theorem atTerm_step4_fr (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue)
    (hC : CorrWith ws q m) (hD : InF4frD q) (hL : InF4frL m)
    {μ : MemMap} {x : VPos} {w : FnWit} {d : VDef} {cv : SegV} {cl : SegL}
    (hH : HeadF1 q ws m F genv w d cv cl)
    (hG : GlobalsInv μ q genv cl.s0) (hGLog : GlueF4.GlobalsLogInv μ q genv cl.s0.mem)
    (hLib : LibTable q F genv)
    (hA : AtTermF4Fr q μ F m Orc.zero genv w d (Equiv.Corr.deadF4 q d) x cv cl) :
    StepF4Fr F m q (R_F4 q ws m F genv Orc.zero) μ x cv cl :=
  atTerm_step4_fr_a (q := q) (ws := ws) (m := m) (F := F) (genv := genv) (hC := hC) (hD := hD)
    (hL := Equiv.Corr.inF4afrL_of_inF4frL hL) (μ := μ) (x := x) (w := w) (d := d) (cv := cv)
    (cl := cl) (hH := hH) (hG := hG) (hGLog := hGLog) (hLib := hLib) (hA := hA)

end Equiv.Whole.RelF4frLock

/-! ## `StepF4Fr` along the walk (in `RelF4fr`'s namespace; here so that `RelF4frCall` can use them
without importing `RelF4fr`) -/

namespace Equiv.Whole.RelF4fr
open Equiv.Bridge (PtrMap TyRel ValRel MemMap PtrRel)
open Equiv.Corr (CorrP CorrWith FnWit VDef VBlock InF4frD InF4frL lower)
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
open Equiv.Whole.GlueF4 (GlobalsInv LibTable)
open Equiv.Whole.GlueF4fr (StepF4Fr)
open Equiv.Whole.GlueF3 (mainPos0 mainPosArgc PadG)
open Equiv.Whole.RunHypF3 (VPos)
open Equiv.Whole.RelEntry (ArgsRel)
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
set_option autoImplicit false
open Equiv.Whole.RelF4 (R_F4)

/-- **A step from a later position of the same frame is a step from `x`**, F4fr (`RelF4.stepF4_pre`
over `GlueF4fr.VSteps4Fr`; every disjunct of `StepF4Fr`, with `CallUb4Fr` unchanged). -/
theorem stepF4Fr_pre {q : mcfg dtyp} {F : Vellvm.Utils.IntMaps.IntMap function_denotation} {m : Module}
    {R : MemMap → VPos → SegV → SegL → Prop} {μ μ' : MemMap} {x x' : VPos} {cv : SegV}
    {cl : SegL} (hxx : GlueF4fr.VSteps4Fr q F x x') (hc : x'.callers = x.callers)
    (hlx : Equiv.Whole.RunHypF3.LogExt x.log x'.log)
    (hμ : μ.Le μ') (h : StepF4Fr F m q R μ' x' cv cl) : StepF4Fr F m q R μ x cv cl := by
  rcases h with h | ⟨y, hy, hs, hb⟩ | h | h
  · refine .inl ?_
    rcases h with ⟨v, w, st', s', μ'', hV, hRF, hg, hrun, hFB, hle, hval, hmem, hSK, hFK, hKG, hAF', y, hy,
        hyc, hcode, hruns, hly, hLM, hSL, hAI, hLK⟩ |
      hub |
      ⟨tgt, b, st', j', s', μ'', hf, hV, hrun, hle, x'', n, hs, hcc, hlj, hR⟩ |
      ⟨dt', cc, fv, args, kV, st1, dfg, b0, g, fng, vs, tys, s1, μ1, kL, h1, h2, h3, h4, h5, h6, h7, h8,
        h9, h10, h11, h12, h13, h14, h15, hle, x1, hs, hlen, hl1, hent, hres⟩ |
      ⟨y, hy, hs, hb⟩
    · exact .inl ⟨v, w, st', s', μ'', hV, hRF, hg, hrun, hFB, hμ.trans hle, hval, hmem, hSK, hFK, hKG, hAF',
        y, hxx.trans hy, hyc.trans hc, hcode, hruns, hlx.trans hly, hLM, hSL, hAI, hLK⟩
    · exact .inr (.inl hub)
    · exact .inr (.inr (.inl ⟨tgt, b, st', j', s', μ'', hf, hV, hrun, hμ.trans hle, x'', n,
        hxx.trans hs, hcc.trans hc, hlx.trans hlj, hR⟩))
    · exact .inr (.inr (.inr (.inl ⟨dt', cc, fv, args, kV, st1, dfg, b0, g, fng, vs, tys, s1, μ1, kL,
        h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, hμ.trans hle, x1,
        hxx.trans hs, by rw [hlen, hc], hlx.trans hl1, hent,
        fun μ' v w st2 fm s2 y h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 => by
            obtain ⟨x2, hx2, hcx2, hr⟩ :=
              hres μ' v w st2 fm s2 y h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20
            exact ⟨x2, hx2, hcx2.trans hc, hr⟩⟩)))
    · exact .inr (.inr (.inr (.inr ⟨y, hxx.trans hy, hs, hb⟩)))
  · exact .inr (.inl ⟨y, hxx.trans hy, hs, hb⟩)
  · obtain ⟨dt', cc, fv, args, kV, st1, st2, ld, bs, v, d, dc, vs, tys, site, w, s1, s2, kL, h1, h2,
      h3, h4, h5, h6, h7, μ'', x'', hle, hs, hcc, hl, hR⟩ := h
    exact .inr (.inr (.inl ⟨dt', cc, fv, args, kV, st1, st2, ld, bs, v, d, dc, vs, tys, site, w, s1,
      s2, kL, h1, h2, h3, h4, h5, h6, h7, μ'', x'', hμ.trans hle, hxx.trans hs, hcc.trans hc,
      hlx.trans hl, hR⟩))
  · exact .inr (.inr (.inr h))

/-- **UB inside a library call is a `StepF4Fr`** (its alternative 8, `CallUb4Fr`): F4's
`GlueF4.CallUb4`, as produced at the call-UB sites of `RelF4.call_step4_putchar`/`_puts` (`putchar`
of `poison`, `puts` past its string's object), read for `Good` runners by
`GlueF4fr.callUb4Fr_of_callUb4`. -/
theorem stepF4Fr_callUb {q : mcfg dtyp} {F : Vellvm.Utils.IntMaps.IntMap function_denotation}
    {m : Module} {R : MemMap → VPos → SegV → SegL → Prop} {μ : MemMap} {x : VPos} {cv : SegV}
    {cl : SegL} (h : GlueF4.CallUb4 F cv cl) : StepF4Fr F m q R μ x cv cl :=
  .inr (.inr (.inr (GlueF4fr.callUb4Fr_of_callUb4 h)))

end Equiv.Whole.RelF4fr
