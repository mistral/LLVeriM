import Equiv.Whole.PrefixLockGen

/-!
# the `ret` step at `J`

`PrefixLockRetStepX` over an abstract position invariant `J` (`PrefixLockGen.InvXJ`, `R_F4XJ`,
`logKXJ`). The proofs are `atTerm_ret4X`/`ret_step4X_gen`/`ret_step4X`. Their one use of
`Exact3`, which carries it across the frame pop (`logKX_of_pop`, i.e. `exact_pop`), is the premise
`hpop`: `J` at `x` after a `popFrame`, at the same `μ`, from `J` at `x` before it. `logKXJ`'s third
conjunct (`J` across the return step out of `x`, at the popped memory) is the premise `hret`, given
`LocalsLiveF4`/`ProvBound` at `x`. The leg (`PrefixLockGenRetLeg`) discharges `hpop` from
`ExactThread.pop` and `hret` from `ExactThread.step` then `ExactThread.pop`.

Standard axioms only; no `sorry`.
-/

namespace Equiv.Whole.PrefixLockGenRetStep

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
open Equiv.Whole.GlueF4 (StepF4 GlobalsInv LibTable )
open Equiv.Whole.RunHypF3 (FTab VPos SegAt VStep RunsTo)
open Equiv.Whole.RelF1 (HeadF1)
open Equiv.Whole.RelF4
open Equiv.Whole.UBFreePrefixLockProofF4 (RetStep)
open Equiv.Whole.PrefixLockGen (PosInv InvXJ R_F4XJ logKXJ)
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
open Equiv.Whole.RelF3 (AtBlockF3 MidBlockF3 LocalsLive)
open Equiv.Whole.RelEntry (ArgsRel)

set_option autoImplicit false

/-- **`ret`, F4, at `J`** (`PrefixLockRetStepX.atTerm_ret4X` with `J`): alternative 1 of `StepF3G`
with `logK := logKXJ J q F`, at `μ' = μ` and `y = x`. `J` moves across the pop by `hpop`. -/
theorem atTerm_ret4XJ (J : PosInv) {q : mcfg dtyp} {F : Vellvm.Utils.IntMaps.IntMap function_denotation}
    {m : Module} {o : Orc} {genv : rmap dvalue} {R : MemMap → VPos → SegV → SegL → Prop}
    {Ss : VPos → VPos → Prop}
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
    (hInv : InvF4 μ ex x cl ρ s.mem) (hEx : J q μ x s.mem)
    (hpop : ∀ mem mem', mem.popFrame = .ok mem' → J q μ x mem → J q μ x mem')
    (hret : ∀ mem', s.mem.popFrame = .ok mem' → ∀ x2, GlueF4.VStep4 q F x x2 →
      x2.callers.length + 1 = x.callers.length → x2.log = x.log → J q μ x2 mem')
    (hAd : s.addrs.globals = cl.s0.addrs.globals)
    (hMLG : GlueF4.MemInLogG q { x with st := st }) (hCG : GlueF4.ConstGlobals μ q genv s.mem)
    (hL : ∀ X, cl.run X = (haveI : Who := Who.main; blockStep (leaveB cl.fn ρ (.ret w))).run o s)
    (hos : s.os.started = false) (hSs : Ss x x) :
    Equiv.Whole.GlueF3.StepF3G Ss (GlueF4.VStep4 q F) F m o R μ x cv cl
      (GlueF4.declFix m) GlueF4.CalleeKeep4Os (logKXJ J q F) := by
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
    Equiv.Whole.GlueF3.FixedKept.pop hInv.2.2.1 hfr hp, hCK', hAF', x, hSs, rfl, hcode, hruns,
    Equiv.Whole.RunHypF3.LogExt.refl _, RelF3.logMatch_popFrame hInv.1.1.2.2.2 hp,
    RelF3.stackLogged_popFrame hInv.1.2.1 hp, RelF3.alignInv_popFrame hInv.1.2.2.2.2.2 hp,
    ⟨⟨heapLogged_popFrame hInv.1.2.2.1 hp,
      fun v' st'' h => (by obtain ⟨-, rfl⟩ := Equiv.Whole.RunHypF3Reach.RunsTo.det hruns h; exact hMLG),
      fun v' st'' h => (by
        obtain ⟨-, rfl⟩ := Equiv.Whole.RunHypF3Reach.RunsTo.det hruns h
        rw [hg1]; exact GlueF4.constGlobals_popFrame hCG hp),
      GlueF4.blockSane4_popFrame hInv.2.2.2.2.2 hp⟩, hpop _ _ hp hEx, hret _ hp⟩⟩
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


/-- A return step runs the terminator to some `.inr v`. -/
theorem retStep_term {q : mcfg dtyp} {F : FTab} {x x' : VPos} (h : RetStep q F x x') :
    ∃ s' v, RunsTo F (denote_terminator x.top.term) x.st (.inr v) s' := by
  obtain ⟨hv, hc, c, hcs⟩ := h
  cases hv with
  | instr fr i c cs s s' log log' hc' _ _ _ => rw [hc'] at hc; cases hc
  | call fr i c cs s s1 log dt cc fv args kV dfg b0 hc' _ _ _ _ _ _ => rw [hc'] at hc; cases hc
  | jump fr cs s s' s'' log tgt b hc' ht hf hp => simp at hcs
  | ret fr c cs s s2 s3 log v fm _ ht _ _ => exact ⟨s2, v, ht⟩

/-- **The `ret` step at `R_F4X`, any `Ss` and `R`**: at an empty code whose terminator returns,
`R_F4X` at `x` gives `StepF3G`'s alternative 1 at `y = x` (so any `Ss` with `Ss x x`) or its
alternative 2; alternatives 3 to 5 are never built, so `R` (alternatives 3 and 4) is arbitrary.
The return leg (`PrefixLockRetLeg`) takes `Ss := Eq` and `R := ⊥` to read off the two. -/
theorem ret_step4XJ_gen (J : PosInv) (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : FVM.Orc)
    (hC : CorrWith ws q m) (hD : InF4D q)
    {Ss : VPos → VPos → Prop} {R : MemMap → VPos → SegV → SegL → Prop}
    {μ : MemMap} {x : VPos} {cv : SegV} {cl : SegL} {sj : FusedS} {vj : dvalue}
    (hRX : R_F4XJ J q ws m F genv o μ x cv cl) (hx : x.top.code = [])
    (hjt : RunsTo F (denote_terminator x.top.term) x.st (.inr vj) sj) (hSs : Ss x x)
    (hpop : ∀ mem mem', mem.popFrame = .ok mem' → J q μ x mem → J q μ x mem')
    (hret : ∀ (ρ : LLVM2Lean.IR.Env) mem mem', LocalsLiveF4 μ x ρ mem → Equiv.Ops.ProvBound μ x.st.1 →
      J q μ x mem → mem.popFrame = .ok mem' → ∀ x2, GlueF4.VStep4 q F x x2 →
      x2.callers.length + 1 = x.callers.length → x2.log = x.log → J q μ x2 mem') :
    Equiv.Whole.GlueF3.StepF3G Ss (GlueF4.VStep4 q F) F m o R
      μ x cv cl (GlueF4.declFix m) GlueF4.CalleeKeep4Os (logKXJ J q F) := by
  letI : Who := Who.main
  obtain ⟨hS, d, w, hH, hG, hGLog, hLib, hA⟩ := hRX
  have hM : MidBlockF4Os q μ F m o genv w d (Equiv.Corr.deadF4 q d) cv cl (InvXJ J q genv μ d x cl) (some x) :=
    hA.elim (Equiv.Whole.RelF4.atBlock_mid4 _ ws m F genv o hH) id
  obtain ⟨hf, hd, hw, hR, hbmap, hTy, hT⟩ := hH
  -- `RelF4Lock.mid_term4` with `InvX`: the end of the block's code
  obtain ⟨lb, b, isp, isr, ρ, s, ⟨vb, sc0, pre, rest, st, hb, hvb, hcur, hsc, hcode, hins, hCR, hE0, hV0,
    hFV, hFL, hMF, hGL4, hAd, hPd, hLL, hrun0, -, hpos0, hRt, hActs, hLG⟩, hos⟩ := hM
  obtain ⟨hpc, hpcode, hpt, hpst⟩ := hpos0 x rfl
  have hr : rest = [] := hpcode ▸ hx
  subst hr
  cases hCR
  have hInv := hLL.1
  have hEx : J q μ x s.mem := hLL.2.1
  have hLGx := (hLG.1 x rfl).1
  have hMLG := (hLG.1 x rfl).2
  have hCG := hLG.2
  have hRoots : RootsF4 μ d (sc0 ++ Equiv.Corr.codeSlots vb.blk_code) (locals st) ρ s := by
    rw [hcode]; simpa using hRt
  have hV : ∀ {T O : Type} (r : Runner T O), @Eq (CallE ~> CFGtop) r.ctx (mcfg_ctx F) →
      ∀ k : block_id ⊕ dvalue → CFGtop T,
      TauTo (r.run (ITree.bind cv.seg k) cv.st)
        (r.run (ITree.bind (denote_terminator vb.blk_term) k) st) := by
    intro T O r hr k
    refine (hV0 r hr k).trans ?_
    rw [denote_code_nil, bind_ret_l]
    exact .refl _
  have hrun : ∀ X, cl.run X =
      (blockStep (termB {} m (Equiv.Whole.GlueF4.declFix m X) cl.f cl.fn ρ b.term)).run o s := by
    intro X; rw [hrun0]; rfl
  obtain ⟨d', w', hd', -, -, hW⟩ := Equiv.Whole.Scope.of_corrWith hC hf
  rw [hd] at hd'; cases hd'
  have hE : EnvRel μ.ι (maskSc (Equiv.Corr.deadF4 q d) (sc0 ++ Equiv.Corr.codeSlots vb.blk_code))
      (cl.fn.endCtx lb) (locals st) ρ := by
    have hctx : cl.fn.endCtx lb = cl.fn.inCtx lb ++ b.params.toArray ++ (isp.map Inst.resultTy).toArray := by
      rw [LLVM2Lean.IR.Func.endCtx_eq_ctx hb]
      simp only [LLVM2Lean.IR.Block.ctx]
      rw [hins]
      simp [Array.append_assoc, List.take_of_length_le]
    rw [hctx, hcode]
    simpa [Equiv.Corr.codeSlots] using hE0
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
    refine atTerm_ret4XJ J hTy hty hv hva hnr hpa' hra
      (fun r hr k => (hV r hr k).trans (hV' r k _ rfl hFV.2.1)) ?_ hpcode hFV hFL hMF
      hInv hEx hpop (hret ρ s.mem · hInv.1.1 (by rw [hpst]; exact hMF.inv.prov) hEx) hAd (by rw [← hpst]; exact hMLG) hCG (fun X => (hLX X).trans hL') hos hSs
    intro T O r hr k
    rw [hpt, hpst]
    exact hV' r k _ rfl hFV.2.1
  · -- ret void
    have hvt : vb.blk_term = ((vb.blk_term.1.1, TERM_Ret_void), vb.blk_term.2) := by
      rw [← hvt0]
    refine atTerm_ret4XJ J hTy (hvoid ▸ TyRel.void) Equiv.Bridge.ValRel.none hva hnr hpa' hra
      (fun r hr k => (hV r hr k).trans ?_) ?_ hpcode hFV hFL hMF hInv hEx hpop (hret ρ s.mem · hInv.1.1 (by rw [hpst]; exact hMF.inv.prov) hEx) hAd (by rw [← hpst]; exact hMLG)
      hCG (fun X => by rw [hrun X, ht]; rfl) hos hSs
    · rw [hvt, VRun_term_ret_void]; exact .refl _
    · intro T O r hr k
      rw [hpt, hpst, hvt, VRun_term_ret_void]; exact .refl _
  · -- UB in the terminator
    exact .inr (.inl ⟨msg, why, s, fun r hr _ _ k => (hV r hr k).trans (hV' r k _ rfl),
      fun X => (hLX X).trans hL'⟩)
  · -- jump: the terminator runs to `.inl tgt`, not the return step's `.inr`
    have hr : RunsTo F (denote_terminator x.top.term) x.st (.inl tgt) x.st := by
      intro T O r hr k
      rw [hpt, hpst]
      exact hV' r k _ rfl
    cases (Equiv.Whole.RunHypF3Reach.RunsTo.det hjt hr).1

/-- **The `ret` step at `R_F4X`** (`RelF4.atTerm_step4`'s `ret` alternative with `InvX`, single
step): `R_F4X` at `x` and a return step from `x` give `StepF3G`'s alternative 1 at `y = x` with
`logKX`, or its alternative 2 (UB in the terminator, both sides). `ret_step4X_gen` at
`Ss := VSteps4`, `R := R_F4X`. -/
theorem ret_step4XJ (J : PosInv) (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : FVM.Orc)
    (hC : CorrWith ws q m) (hD : InF4D q)
    {μ : MemMap} {x x' : VPos} {cv : SegV} {cl : SegL}
    (hRX : R_F4XJ J q ws m F genv o μ x cv cl) (hJ : RetStep q F x x')
    (hpop : ∀ mem mem', mem.popFrame = .ok mem' → J q μ x mem → J q μ x mem')
    (hret : ∀ (ρ : LLVM2Lean.IR.Env) mem mem', LocalsLiveF4 μ x ρ mem → Equiv.Ops.ProvBound μ x.st.1 →
      J q μ x mem → mem.popFrame = .ok mem' → ∀ x2, GlueF4.VStep4 q F x x2 →
      x2.callers.length + 1 = x.callers.length → x2.log = x.log → J q μ x2 mem') :
    Equiv.Whole.GlueF3.StepF3G (GlueF4.VSteps4 q F) (GlueF4.VStep4 q F) F m o (R_F4XJ J q ws m F genv o)
      μ x cv cl (GlueF4.declFix m) GlueF4.CalleeKeep4Os (logKXJ J q F) := by
  obtain ⟨sj, vj, hjt⟩ := retStep_term hJ
  exact ret_step4XJ_gen J q ws m F genv o hC hD hRX hJ.2.1 hjt (.refl x) hpop hret

end Equiv.Whole.PrefixLockGenRetStep
