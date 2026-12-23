import Equiv.Whole.TermStepF6

/-!
# `RetProd6`: the returned value's producer, F6

`TermStepF6.RetProd6` is the named premise of `termStep6` that CallDef6 (c)'s resume reads: at a
`Reach6` terminator position whose LLVM2Lean block returns `v` with final state `s'`,
`RetValOk6 v` (no provenance-free pointer) and `RetLive6` at `s'.mem` (Vellvm's returned value
satisfies `LiveValF6` after LLVM2Lean's frame pop). `retProd6` proves it from `CorrWith` and `InF6`.

* `ret op`: the operand is an F5 atom. LLVM2Lean's value is the operand's, which has no
  provenance-free pointer since the block's environment has none (`InvF6`'s (L4), through
  `TermF5Edge.opd_eval5`). Vellvm's value is `atomValT5`'s, whose pointer leaves are `null`'s, a
  global's (`GlobalsLive4`: a live, visible, unpadded global/const block, in `logG`), or a local's
  other than `argv` (`InvF6`'s (L0)/(L1), `ArgvOnly4`, and `LocalsInLogG`). The frame pop only
  kills the popped frame's blocks, which are stack blocks, so every clause of `LiveValF6` that
  reads the memory moves from `s.mem` to `s'.mem`.
* `ret void`: the value is `unit` and Vellvm's is `NONE`, with no pointer.
* `br`, `condBr`, `switch`, `unreachable`: the block never returns a value (`NoInr`).

Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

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
open Equiv.Whole.RunHypF3 (VPos SegAt)
open Equiv.Whole.RelF1 (HeadF1)
open Equiv.Whole.RelF6 (MemF6 InvF6 AtBlockF6 MidBlockF6 LockF6 LiveAgree AddrAgree AddrAgreeNoArgv
  StackOwned VFrameCover)
open Equiv.Whole.F6 (Reach6 VSteps6 VStep6 Rq6 OracleFrom6)
open Equiv.Whole.GlueF6Step (StepF6 R_F6R ExcusedV6 AtTermF6 RetK6 RetValOk6 RetLive6)
open Equiv.Whole.GlueF4 (GlobalsInv LibTable)
open Equiv.Whole.RelF6Lock (TermStep6)

open Equiv.Sim.TermF5 (atomValT5 phiVals5)
open Equiv.Whole.RelF3 (dvPtrs dvAids)
open Equiv.Sim.LocalsLive4 (GlobalPtr)

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

namespace Equiv.Whole.TermStepF6Ret

/-! ## A block that never returns a value -/

section NoInr
variable [Who]

/-- **No run of `x` returns a value** (`.inr`): it raises, jumps or diverges. -/
def NoInr {α β : Type} (x : M (α ⊕ β)) : Prop :=
  ∀ (o : Orc) (s : St) (l : List Event) (b : β) (s' : St), x.run o s ≠ .ret l (.ok (.inr b), s')

omit [Who] in
theorem noInr_pure_inl {α β : Type} (a : α) : NoInr (pure (.inl a) : M (α ⊕ β)) := by
  intro o s l b s' h
  rw [FVM.SemM.run_pure] at h
  simp at h

omit [Who] in
theorem noInr_bind {γ α β : Type} (x : M γ) (f : γ → M (α ⊕ β)) (h : ∀ a, NoInr (f a)) :
    NoInr (x >>= f) := by
  intro o s l b s' he
  rw [FVM.SemM.run_bind] at he
  rcases hx : x.run o s with ⟨l1, r, s1⟩ | str
  · rw [hx] at he
    cases r with
    | error e => simp at he
    | ok a =>
      simp only [FVM.T.ret_bind] at he
      rcases hf : (f a).run o s1 with ⟨l2, q⟩ | str2
      · rw [hf] at he
        simp only [FVM.T.prepend_ret, FVM.T.ret.injEq] at he
        exact h a o s1 l2 b s' (by rw [hf, he.2])
      · rw [hf] at he; simp at he
  · rw [hx] at he; simp at he

theorem noInr_jumpB (fn : Func) (ρ : Env) (j : Jump) :
    NoInr (blockStep (jumpB fn ρ [] [] j : BMl Ret)) := by
  simp only [jumpB, FVM.blockStep_lift_bind, FVM.blockStep_jump]
  exact noInr_bind _ _ fun _ => noInr_bind _ _ fun _ => noInr_pure_inl _

/-- **A terminator that is not a `ret` never returns a value.** -/
theorem noInr_termB {cfg : SemCfg} {m : Module} {call : CallTarget → M Ret} {f : FnId} {fn : Func}
    {ρ : Env} {t : Term} (ht : ∀ v, t ≠ .ret v)
    (hn : ∀ c n u, t ≠ .invoke c n u) (hr : ∀ e, t ≠ .resume e) (hi : ∀ a ts, t ≠ .indirectbr a ts) :
    NoInr (blockStep (termB cfg m call f fn ρ t)) := by
  cases t with
  | br j => exact noInr_jumpB _ _ _
  | condBr c t e =>
    simp only [termB, FVM.blockStep_lift_bind]
    exact noInr_bind _ _ fun _ => by split <;> exact noInr_jumpB _ _ _
  | switch w c dflt cs =>
    simp only [termB, FVM.blockStep_lift_bind]
    exact noInr_bind _ _ fun _ => by split <;> exact noInr_jumpB _ _ _
  | unreachable =>
    intro o s l b s' h
    rw [Equiv.Sim.L.blockStep_unreachable] at h
    simp at h
  | ret v => exact absurd rfl (ht v)
  | invoke c n u => exact absurd rfl (hn c n u)
  | resume e => exact absurd rfl (hr e)
  | indirectbr a ts => exact absurd rfl (hi a ts)

/-- **A `ret`'s leave**: the returned value is the one left with, and the memory after it is the
callee frame's pop. -/
theorem leave_ret_inv {m : Module} {g : FnId} {s0 s s' : St} {fn : Func} {ρ : Env} {w v : Val}
    {o : Orc} (hva : fn.ty.varargs = false) (hnr : fn.attrs.noreturn = false)
    (hpa : fn.paramAttrs.all (· == {}) = true) (hra : fn.retAttrs = {})
    (hFL : Equiv.Whole.RelF3.FramesF3 m g s0 s)
    (h : (blockStep (leaveB fn ρ (.ret w))).run o s = .ret [] (.ok (.inr (.ret v)), s')) :
    v = w ∧ ∃ fr, s.mem.frames = fr :: s0.mem.frames ∧ s.mem.popFrame = .ok s'.mem := by
  obtain ⟨⟨fr, hfr⟩, hac, ⟨a, hxs⟩, -⟩ := hFL
  obtain ⟨s'', hlv, hm', -⟩ :=
    Equiv.Sim.L.leaveU_ret_F1 (fn := fn) (o := o) (ρ := ρ) (v := w) hva hnr hpa hra hfr hac hxs
  have hp : s.mem.popFrame = .ok s''.mem := by
    rw [hm']; simp only [Mem.popFrame, hfr]
  have hL : (blockStep (leaveB fn ρ (.ret w))).run o s = .ret [] (.ok (.inr (.ret w)), s'') := by
    simp only [leaveB, FVM.blockStep_lift_bind, FVM.blockStep_pure]
    rw [run_bind_ret hlv]; rfl
  rw [hL] at h
  simp only [FVM.T.ret.injEq, Prod.mk.injEq, Except.ok.injEq, Sum.inr.injEq, Ret.ret.injEq,
    true_and] at h
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨rfl, fr, hfr, hp⟩

end NoInr

/-! ## `LiveValF6` across the frame pop -/

section Pop

theorem meta_pop {m m' : Mem} {fr : LLVM2Lean.IR.Frame} {frs : List LLVM2Lean.IR.Frame} (hf : m.frames = fr :: frs)
    (h : m.popFrame = .ok m') {b : BlockId} {k : BlockMeta} (hk : m.meta? b = some k) :
    ∃ k', m'.meta? b = some k' ∧ k'.kind = k.kind ∧ k'.hidden = k.hidden ∧
      k'.readOnly = k.readOnly := by
  rw [LLVM2Lean.IR.Mem.meta?_popFrame hf h, hk]
  by_cases hb : b ∈ fr.blks <;> simp [hb, BlockMeta.readOnly]

theorem meta_pop_rev {m m' : Mem} {fr : LLVM2Lean.IR.Frame} {frs : List LLVM2Lean.IR.Frame} (hf : m.frames = fr :: frs)
    (h : m.popFrame = .ok m') {b : BlockId} {k' : BlockMeta} (hk' : m'.meta? b = some k') :
    ∃ k, m.meta? b = some k ∧ k'.kind = k.kind := by
  rw [LLVM2Lean.IR.Mem.meta?_popFrame hf h] at hk'
  obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.1 hk'
  exact ⟨k, hk, by split <;> rfl⟩

/-- **`LiveValF6` survives the callee frame's pop**: the pop kills only the frame's blocks, which
are stack blocks; kinds, visibility and write permission are unchanged, and a global/const block
keeps its record. -/
theorem liveValF6_pop {q : mcfg dtyp} {μ : MemMap} {y : VPos} {m m' : Mem} {fr : LLVM2Lean.IR.Frame}
    {frs : List LLVM2Lean.IR.Frame} {v : dvalue} (hl : Equiv.Whole.GlueF6Step.LiveValF6 q μ y m v) (hw : m.Wf)
    (hf : m.frames = fr :: frs) (h : m.popFrame = .ok m') :
    Equiv.Whole.GlueF6Step.LiveValF6 q μ y m' v := by
  obtain ⟨h0, h1, h3, h4⟩ := hl
  refine ⟨h0, fun aid ha => ?_, fun aid ha hg => ?_, h4⟩
  · rcases h1 aid ha with ⟨b, r, k, hb, hk, hkind⟩ | ⟨b, r, k, fam, hb, hk, hkind, hpad, hlog⟩ |
      ⟨le, b, k, hl, hb, hk, hh, hr, hs, hp⟩
    · obtain ⟨k', hk', e1, -⟩ := meta_pop hf h hk
      exact .inl ⟨b, r, k', hb, hk', by rw [e1]; exact hkind⟩
    · obtain ⟨k', hk', e1, -⟩ := meta_pop hf h hk
      exact .inr (.inl ⟨b, r, k', fam, hb, hk', by rw [e1]; exact hkind, hpad, hlog⟩)
    · obtain ⟨k', hk', e1, e2, e3⟩ := meta_pop hf h hk
      exact .inr (.inr ⟨le, b, k', hl, hb, hk', by rw [e2]; exact hh, by rw [e3]; exact hr,
        by rw [e1]; exact hs, hp⟩)
  · obtain ⟨b, r, k', hb, hk', hkind'⟩ := hg
    obtain ⟨k, hk, e⟩ := meta_pop_rev hf h hk'
    have hkind : k.kind = .global ∨ k.kind = .const := by rw [← e]; exact hkind'
    obtain ⟨b2, r2, k2, hb2, hk2, hl2, hh2, hp2⟩ := h3 aid ha ⟨b, r, k, hb, hk, hkind⟩
    rw [hb] at hb2
    simp only [Option.some.injEq, Prod.mk.injEq] at hb2
    obtain ⟨rfl, rfl⟩ := hb2
    rw [hk] at hk2; cases hk2
    have hnb : b ∉ fr.blks := by
      intro hbf
      obtain ⟨k3, hk3, hst, -⟩ := hw.owned fr (by rw [hf]; simp) b hbf
      rw [hk] at hk3; cases hk3
      rcases hkind with hg | hg <;> rw [hg] at hst <;> cases hst
    refine ⟨b, r, k, hb, ?_, hl2, hh2, hp2⟩
    rw [LLVM2Lean.IR.Mem.meta?_popFrame hf h, hk]
    simp [hnb]

end Pop

section Steps
variable (p : Equiv.Fragment.Prog) (ws : List FnWit) (m : Module)
  (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc)

/-- **`RetProd6` holds** for every `InF6` program: the producer of CallDef6 (c)'s two resume
premises. At every request map `Rq`, `AtTermF6`'s oracle conjunct is not read, so no `RqStd`
hypothesis is needed; `retProd6` is the instance at `Rq6`. -/
theorem retProd6Rq {Rq : VPos → List Equiv.Whole.F6.Req6} {Ad : Equiv.Bridge.PtrMap → Mem → Prop}
    (hC : CorrWith ws (Equiv.Corr.lower p) m) (hp : Equiv.Fragment.InF6 p) :
    TermStepF6.RetProd6 p ws m F genv o (Rq := Rq) (Ad := Ad) := by
  intro μ x w d cv cl hH hRx hA v s' hrun'
  letI : Who := Who.main
  obtain ⟨hf, hd, hw, hR, hbmap, hTy, hT⟩ := hH
  obtain ⟨lb, b, vb, sc0, st, ρ, s, hb, hvb, hcur, hsc, hE, hV, hFV, hFL, hMF, hGL4, hAd, hPd, hInv, hrun,
    hS, hpos, hRoots, hActs, hLGx, hMLG, hCG, -⟩ := hA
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
  have hdm : d ∈ (Equiv.Corr.lower p).m_definitions := List.mem_of_getElem? hd
  obtain ⟨hpa0, hpa1, hfa⟩ := Equiv.Corr.FactsF6.hA_of_inF6 hp d hdm
  have hokt : Equiv.Corr.termOkD5 (Equiv.Corr.globNamesD (Equiv.Corr.lower p)) vb.blk_term.1.2 = true :=
    Equiv.Corr.FactsF6.termOkD5_of_inF6 hp hdm hmem
  have hFP := Equiv.Corr.FactsF6.termOpdPtrOk_of_inF6 hp hdm hmem
  have hGl : ∀ g ∈ Equiv.Corr.globNamesD (Equiv.Corr.lower p),
      Equiv.Sim.InstrF4Mem.GlobalOpd m (EXP_Ident (ID_Global g)) :=
    fun g hg => Equiv.Sim.TermF4Edge.globalOpd_of_mem hC hg
  have hva := hR.va
  have hra := hR.retAttrs_empty hpa0
  have hpa' : cl.fn.paramAttrs.all (· == {}) = true := by
    simpa [List.all_eq_true] using hR.paramAttrs_empty hpa1
  have hnr : cl.fn.attrs.noreturn = false := Equiv.Corr.inertAttrsL.noreturn (hR.attrs_inert hfa)
  have hX : (blockStep (termB {} m (Module.call {} m) cl.f cl.fn ρ b.term)).run o s =
      .ret [] (.ok (.inr (.ret v)), s') := by
    rw [← hrun' (Module.call {} m), hrun (Module.call {} m),
      Equiv.Whole.RelF1.termB_indep (Y := Module.call {} m) hterm, Equiv.Whole.GlueF4.declFix_call]
  have hnd0 : (∀ y ∈ Equiv.Corr.deadF4 (Equiv.Corr.lower p) d,
        Equiv.Corr.termMentionsD y vb.blk_term.1.2 = false) ∧
      (∀ y ∈ Equiv.Corr.deadF4 (Equiv.Corr.lower p) d, ∀ b ∈ d.df_instrs.blks,
        Equiv.Whole.RelF4.phisMentionsD y b.blk_phis = false) := by
    refine ⟨fun y hy => ?_, fun y hy b hb => ?_⟩
    · have h' := Equiv.Corr.FactsF6.noDead_of_inF6 hp hdm hy hmem
      simp only [Equiv.Corr.blockMentionsD, Bool.or_eq_false_iff] at h'
      exact h'.2
    · have h' := Equiv.Corr.FactsF6.noDead_of_inF6 hp hdm hy hb
      simp only [Equiv.Corr.blockMentionsD, Bool.or_eq_false_iff] at h'
      exact h'.1.1
  have hterm' := Equiv.Whole.RelF4.termRel_mask hnd0.1 hnd0.2 hterm
  have hA : ∀ p q, Equiv.Bridge.PtrRel μ.ι p q → (q.addr? s.mem).isSome = true :=
    fun _ _ hp => Equiv.Sim.TermF3.ptrAddr_of_memRel hMF.inv.rel hMF.inv.wf.nonnull hp
  -- `argv` is not mentioned by the block's terminator
  have hargv : ∀ y, Equiv.Corr.termMentionsD y vb.blk_term.1.2 = true → Equiv.Corr.argvOf d ≠ some y := by
    intro y hy hey
    have hnm := Equiv.Corr.argvUnusedD_of (Equiv.Corr.FactsF6.argvUnusedD_of_inF6 hp hdm) hey
    rw [List.any_eq_false] at hnm
    exact hnm vb hmem (by simp [Equiv.Corr.blockMentionsD, hy])
  have hwt := hfacts.term
  generalize hvt : vb.blk_term.1.2 = vt at hterm' hokt hFP hargv
  generalize htt : b.term = t at hterm' hwt hX
  cases hterm' with
  | @ret dt e op hty hO =>
    simp only [LLVM2Lean.IR.Term.wf, FVM.FrontendKit.Check.bind_eq_ok,
      LLVM2Lean.IR.Opd.checkAll_eq_ok, FVM.FrontendKit.Check.allOk_eq_ok] at hwt
    obtain ⟨hops, -, -⟩ := hwt
    simp only [Equiv.Corr.termOkD5, Equiv.Corr.tatomD5, Bool.and_eq_true] at hokt
    have hp0 : Equiv.Corr.opdPtrOkD (dt, e) = true := by simpa [Equiv.Corr.termOpdsD] using hFP
    obtain ⟨dv, w', hav, hev, hrel, hN⟩ :=
      Equiv.Sim.TermF5Edge.opd_eval5 (o := o) hE hO hokt.2 hokt.1 hp0 hGL4 hGl
    have hv := hrel cl.fn.ty.ret hty (hops (op, cl.fn.ty.ret) (by simp [LLVM2Lean.IR.Term.opdTys]))
    have hca := Equiv.Sim.TermF5Edge.checkAttrs_run_tyD5 hv hokt.1
      s!"return value of @{cl.fn.name}" o s hA
    have hL' : (blockStep (termB {} m (Module.call {} m) cl.f cl.fn ρ (.ret (some op)))).run o s =
        (blockStep (leaveB cl.fn ρ (.ret w'))).run o s := by
      simp only [termB, FVM.blockStep_lift_bind, bind_assoc, hra]
      rw [hev, FVM.SemM.run_bind, hca]
      simp only [FVM.T.ret_bind, FVM.T.prepend_nil]
    obtain ⟨rfl, fr, hfr, hpop⟩ := leave_ret_inv hva hnr hpa' hra hFL (hL'.symm.trans hX)
    refine ⟨hN hInv.1.1.2.1, fun v' st' h => ?_⟩
    rw [hpt, hpst] at h
    have hvt' : vb.blk_term = ((vb.blk_term.1.1, TERM_Ret (dt, e)), vb.blk_term.2) := by rw [← hvt]
    rw [hvt'] at h
    have hdv : Equiv.Whole.RunHypF3.RunsTo F
        (denote_terminator ((vb.blk_term.1.1, TERM_Ret (dt, e)), vb.blk_term.2)) st (.inr dv) st :=
      fun r _ k => Equiv.Sim.TermF5Edge.VRun_term_ret5 r _ _ e _ k st dv (by rw [hFV.2.1]; exact hav)
    obtain ⟨he, -⟩ := Equiv.Whole.RunHypF3Reach.RunsTo.det h hdv
    cases he
    have hy : ∀ y, Equiv.Corr.mentionsD y e = true → Equiv.Corr.argvOf d ≠ some y :=
      fun y hy => hargv y (by simpa [Equiv.Corr.termMentionsD] using hy)
    have horg := TermStepF6.ptrOrigin_atomVal5 (locals st) genv (some dt) e dv hokt.2 hav
    have hgx : globals x.st = genv := by rw [hpst]; exact hFV.2.1
    refine liveValF6_pop ⟨fun pt hpt' => ?_, fun aid ha => ?_, fun aid ha hgc => ?_, fun aid ha => ?_⟩
      hMF.inv.wf hfr hpop
    · rcases horg pt hpt' with h | ⟨g, gv, hg, hlk, hp'⟩ | ⟨y, v', -, hl, hp'⟩
      · exact .inr h
      · obtain ⟨pv, hlk', addr, aid, -, -, -, rfl, -⟩ := Equiv.Sim.TermF4Edge.genv_global hC hGL4 hg
        rw [hlk'] at hlk; cases hlk
        simp [dvPtrs] at hp'; subst hp'
        exact .inl ⟨aid, rfl⟩
      · exact hInv.1.1.1 y v' (by rw [hpst]; exact hl) pt hp'
    · obtain ⟨pt, hpt', hpa⟩ := Equiv.Whole.LiveBridgeF3.mem_dvPtrs_of_mem_dvAids ha
      rcases horg pt hpt' with h | ⟨g, gv, hg, hlk, hp'⟩ | ⟨y, v', -, hl, hp'⟩
      · rw [hpa] at h; cases h
      · obtain ⟨pv, hlk', addr, aid', b, base, k, rfl, hb, hk, hkind, -⟩ :=
          Equiv.Sim.TermF4Edge.genv_global hC hGL4 hg
        rw [hlk'] at hlk; cases hlk
        simp [dvPtrs] at hp'; subst hp'
        obtain rfl : aid' = aid := by simpa using hpa
        exact .inl ⟨b, base, k, hb, hk, hkind⟩
      · exact hInv.1.1.2.2.1 y v' (by rw [hpst]; exact hl) aid
          (Equiv.Whole.LiveBridgeF3.mem_dvAids_of_mem_dvPtrs hpa hp')
    · obtain ⟨pt, hpt', hpa⟩ := Equiv.Whole.LiveBridgeF3.mem_dvPtrs_of_mem_dvAids ha
      rcases horg pt hpt' with h | ⟨g, gv, hg, hlk, hp'⟩ | ⟨y, v', hym, hl, hp'⟩
      · rw [hpa] at h; cases h
      · obtain ⟨pv, hlk', addr, aid', b, base, k, rfl, hb, hk, -, hlv, hh, hpad⟩ :=
          Equiv.Sim.TermF4Edge.genv_global hC hGL4 hg
        rw [hlk'] at hlk; cases hlk
        simp [dvPtrs] at hp'; subst hp'
        obtain rfl : aid' = aid := by simpa using hpa
        exact ⟨b, base, k, hb, hk, hlv, hh, hpad⟩
      · exact hInv.1.2.2.2.1 y v' (by rw [hpst]; exact hl) (hy y hym) aid
          (Equiv.Whole.LiveBridgeF3.mem_dvAids_of_mem_dvPtrs hpa hp') hgc
    · obtain ⟨pt, hpt', hpa⟩ := Equiv.Whole.LiveBridgeF3.mem_dvPtrs_of_mem_dvAids ha
      rcases horg pt hpt' with h | ⟨g, gv, hg, hlk, hp'⟩ | ⟨y, v', hym, hl, hp'⟩
      · rw [hpa] at h; cases h
      · obtain ⟨pv, hlk', addr, aid', -, -, -, rfl, -⟩ := Equiv.Sim.TermF4Edge.genv_global hC hGL4 hg
        rw [hlk'] at hlk; cases hlk
        simp [dvPtrs] at hp'; subst hp'
        obtain rfl : aid' = aid := by simpa using hpa
        exact Equiv.Whole.RelF4.logG_global hg (by rw [hgx]; exact hlk')
          (by simp [dvAids, Equiv.Bridge.VPtr.aid?])
      · exact hLGx y v' (by rw [hpst]; exact hl) (hy y hym) aid
          (Equiv.Whole.LiveBridgeF3.mem_dvAids_of_mem_dvPtrs hpa hp')
  | retVoid h0 =>
    obtain ⟨rfl, fr, hfr, hpop⟩ := leave_ret_inv hva hnr hpa' hra hFL hX
    refine ⟨Equiv.Whole.GlueF6Step.retValOk6_unit, fun v' st' h => ?_⟩
    rw [hpt, hpst] at h
    have hvt' : vb.blk_term = ((vb.blk_term.1.1, TERM_Ret_void), vb.blk_term.2) := by rw [← hvt]
    rw [hvt'] at h
    have hdv : Equiv.Whole.RunHypF3.RunsTo F
        (denote_terminator ((vb.blk_term.1.1, TERM_Ret_void), vb.blk_term.2)) st
        (.inr Vellvm.Semantics.Denotation.NONE) st :=
      fun r _ k => .of_eq (VRun_term_ret_void r _ _ k st)
    obtain ⟨he, -⟩ := Equiv.Whole.RunHypF3Reach.RunsTo.det h hdv
    cases he
    refine ⟨fun _ h => ?_, fun _ h => ?_, fun _ h => ?_, fun _ h => ?_⟩ <;>
      simp [Vellvm.Semantics.Denotation.NONE, dvPtrs, dvAids] at h
  | condBr _ _ _ => exact absurd hX (noInr_termB (by simp) (by simp) (by simp) (by simp) o s _ _ _)
  | br _ => exact absurd hX (noInr_termB (by simp) (by simp) (by simp) (by simp) o s _ _ _)
  | switch _ _ _ => exact absurd hX (noInr_termB (by simp) (by simp) (by simp) (by simp) o s _ _ _)
  | unreachable => exact absurd hX (noInr_termB (by simp) (by simp) (by simp) (by simp) o s _ _ _)

/-- `retProd6Rq` at the default request map `Rq6`: the statement `StepPartsF6` consumes. -/
theorem retProd6 (hC : CorrWith ws (Equiv.Corr.lower p) m) (hp : Equiv.Fragment.InF6 p) :
    TermStepF6.RetProd6 p ws m F genv o :=
  retProd6Rq p ws m F genv o hC hp

end Steps

end Equiv.Whole.TermStepF6Ret
