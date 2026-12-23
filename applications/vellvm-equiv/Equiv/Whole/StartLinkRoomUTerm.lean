import Equiv.Whole.TermPin4
import Equiv.Whole.ArgvStrChainTerm
import Equiv.Whole.StartLinkRoomUStack
import Equiv.Whole.StartLinkRoomUChain

/-!
# case 3 helpers: the F4 terminator at pinned witnesses

`TermPin4.pinTerm4`'s argument with the successor's witnesses exposed and without the cursor `CurL`
(the chain `ChainF4` of `reachL_lockPairAt_stmt` carries LLVM2Lean's machine configuration itself):

* `midTerm4_jump`: at `MidBlockF4At … lb b isp isr ρ s` with the Vellvm code done
  (`x.top.code = []`), a run of the segment that jumps to `(lb', ρ')` at `s'` makes no event and keeps
  the state (`s' = s`); Vellvm's segment jumps to `tgt` by one `VStep4` (`VStep.jump`) to the target's
  entry `x'` (same callers, same log), and the pair is `AtBlockF4At … lb' b' ρ' s` there at the same `μ`.
  The other arms of `term_sim_edge4` contradict the jump (`TermF5EdgeSlot.noInl_leaveB` for `ret`
  and `ret void`, an error for UB).
-/

namespace Equiv.Whole.StartLinkRoomUTerm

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
open Equiv.Whole.TermPin4 (atTerm_ret4G)
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

/-- **The F4 terminator's jump at pinned witnesses** (`TermPin4.pinTerm4`'s jump arm, the successor's
witnesses exposed, no cursor). -/
theorem midTerm4_jump (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (hC : CorrWith ws q m) (hD : InF4D q)
    {F : Vellvm.Utils.IntMaps.IntMap function_denotation} {genv : rmap dvalue} {o : Orc}
    {μ : MemMap} {x : VPos} {w : FnWit} {d : VDef} {cv : SegV} {cl : SegL}
    {lb : Label} {b : Block} {isp isr : List Inst} {ρ : Env} {s : St}
    {X0 : CallTarget → M Ret} {l : List Event} {lb' : Label} {ρ' : Env} {s' : St}
    (hH : HeadF1 q ws m F genv w d cv cl) (hS : SegAt F cv x)
    (hM : MidBlockF4At q μ F m o genv w d (Equiv.Corr.deadF4 q d) cv cl
      (InvF4 μ (Equiv.Corr.argvOf d) x cl) (some x) lb b isp isr ρ s)
    (hx : x.top.code = [])
    (hJ : cl.run X0 = .ret l (.ok (.inl (lb', ρ')), s')) :
    l = [] ∧ s' = s ∧ ∃ (tgt : block_id) (vbt : block dtyp) (st' : FusedS) (x' : VPos) (b' : Block),
      RM.find tgt cv.bmap = some vbt ∧
      (∀ {T O : Type} (r : Runner T O), @Eq (CallE ~> CFGtop) r.ctx (mcfg_ctx F) →
        ∀ k : block_id ⊕ dvalue → CFGtop T,
        TauTo (r.run (ITree.bind cv.seg k) cv.st) (r.run (k (.inl tgt)) st')) ∧
      GlueF4.VStep4 q F x x' ∧ x'.callers = x.callers ∧ x'.log = x.log ∧
      cl.fn.blocks[lb']? = some b' ∧ SegAt F (jumpV cv tgt vbt st') x' ∧
      AtBlockF4At q μ m o genv w d (Equiv.Corr.deadF4 q d) (jumpV cv tgt vbt st')
        { cl with run := fun X => blockL m o cl.f cl.fn (lb', ρ') s (GlueF4.declFix m X),
                  fuel := Equiv.Whole.RelF1.nCalls vbt.blk_code }
        (InvF4 μ (Equiv.Corr.argvOf d) x'
          { cl with run := fun X => blockL m o cl.f cl.fn (lb', ρ') s (GlueF4.declFix m X),
                    fuel := Equiv.Whole.RelF1.nCalls vbt.blk_code })
        (some x') lb' b' ρ' s := by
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
  · -- ret: a `leaveB` never jumps
    exact absurd (hL'.symm.trans ((hLX X0).symm.trans hJ))
      (Equiv.Sim.TermF5EdgeSlot.noInl_leaveB cl.fn ρ _ o s l (lb', ρ') s')
  · -- ret void: likewise
    have h := (hLX X0).symm.trans hJ
    rw [ht] at h
    exact (Equiv.Sim.TermF5EdgeSlot.noInl_leaveB cl.fn ρ _ o s l (lb', ρ') s' h).elim
  · -- UB: an error, not a jump
    have h := hL'.symm.trans ((hLX X0).symm.trans hJ)
    simp at h
  · -- jump
    have hj := hL'.symm.trans ((hLX X0).symm.trans hJ)
    simp only [FVM.T.ret.injEq, Prod.mk.injEq, Except.ok.injEq, Sum.inl.injEq] at hj
    obtain ⟨rfl, ⟨rfl, rfl⟩, rfl⟩ := hj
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
    refine ⟨rfl, rfl, tgt, vbt, st, x', tb, hfind,
      fun r hr k => (hV r hr k).trans (hV' r k _ rfl),
      ⟨.inl ⟨hstep, fun i c hc => by rw [hpcode] at hc; cases hc⟩, by rw [hpst]; rfl⟩, rfl, rfl, htb,
      ⟨hS.1, hS.2.1, fun r hr k => ?_⟩, ?_⟩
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


/-- **`ret`, F4, as the return clause** (`TermPin4.atTerm_ret4G` with its conclusion `StepF3G`'s
alternative 1 itself, `StartLinkRoomUResume.RetF4At`'s body; the same proof). The ingredient of the F4
`retPin3`: F6's `ArgvStrChainTerm.retF6At_of_leave` against `TermStepF6.atTerm_ret6`. -/
theorem atTerm_retAt4 {q : mcfg dtyp} {F : Vellvm.Utils.IntMaps.IntMap function_denotation}
    {m : Module} {o : Orc} {genv : rmap dvalue}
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
    ∃ (v : dvalue) (w : Val) (st' : FusedS) (s' : St) (μ' : MemMap),
      (∀ {T O : Type} (r : Runner T O), @Eq (CallE ~> CFGtop) r.ctx (mcfg_ctx F) →
        ∀ k : block_id ⊕ dvalue → CFGtop T,
        TauTo (r.run (ITree.bind cv.seg k) cv.st) (r.run (k (.inr v)) st')) ∧
      Glue.RetFrame cv.s0 st' ∧ st'.2.2 = cv.s0.2.2 ∧
      (∀ X, cl.run X = .ret [] (.ok (.inr (.ret w)), s')) ∧
      FrameBack cl.s0 s' ∧ μ.Le μ' ∧ ValRel μ'.ι cv.dt v w ∧
      (∀ fm, st'.1.state_memory_stack.Memory_stack_frame_stack =
          .Snoc cv.s0.1.state_memory_stack.Memory_stack_frame_stack fm →
        MemF3 μ' (Equiv.Whole.GlueF3.memAfter cv.s0 st' fm) s'.mem) ∧
      Equiv.Whole.GlueF3.StackKept cl.s0.mem s'.mem ∧ Equiv.Whole.GlueF3.FixedKept cl.s0.mem s'.mem ∧
      GlueF4.CalleeKeep4Os cl.s0 s' ∧ s'.accessFree = true ∧
      ∃ y : VPos, GlueF4.VSteps4 q F x y ∧ y.callers = x.callers ∧ y.top.code = [] ∧
        Equiv.Whole.RunHypF3.RunsTo F (denote_terminator y.top.term) y.st (.inr v) st' ∧
        Equiv.Whole.RunHypF3.LogExt x.log y.log ∧ Equiv.Whole.GlueF3.LogMatch μ' y s'.mem ∧
        Equiv.Whole.GlueF3.StackLogged μ' y s'.mem ∧
        Equiv.Whole.GlueF3.AlignInv μ' y s'.mem ∧ GlueF4.HeapRetLog4 q F μ' y s'.mem := by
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
  refine ⟨v, w, st, s', μ, hV, hRF, ?_, fun X => ?_, ⟨h2, h3, h4.trans hat, h1⟩,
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



/-- **The F4 terminator's return at pinned witnesses** (`TermPin4.pinTerm4`'s `ret` and `ret void`
arms, no cursor): at `MidBlockF4At … lb b isp isr ρ s` with the Vellvm code done, a run of the segment
that returns makes `StepF3G`'s return alternative (`TermPin4.atTerm_ret4G`), at any relation `R`.
The jump arm of `term_sim_edge4` returns `.inl`, the UB arm an error. -/
theorem midTerm4_retAt (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (hC : CorrWith ws q m) (hD : InF4D q)
    {F : Vellvm.Utils.IntMaps.IntMap function_denotation} {genv : rmap dvalue} {o : Orc}
    {μ : MemMap} {x : VPos} {w : FnWit} {d : VDef} {cv : SegV} {cl : SegL}
    {lb : Label} {b : Block} {isp isr : List Inst} {ρ : Env} {s : St}
    {X0 : CallTarget → M Ret} {l : List Event} {r0 : Ret} {s' : St}
    (hH : HeadF1 q ws m F genv w d cv cl) (_hS : SegAt F cv x)
    (hM : MidBlockF4At q μ F m o genv w d (Equiv.Corr.deadF4 q d) cv cl
      (InvF4 μ (Equiv.Corr.argvOf d) x cl) (some x) lb b isp isr ρ s)
    (hos : s.os.started = false)
    (hx : x.top.code = [])
    (hJ : cl.run X0 = .ret l (.ok (.inr r0), s')) :
    ∃ (v : dvalue) (w : Val) (st' : FusedS) (s' : St) (μ' : MemMap),
      (∀ {T O : Type} (r : Runner T O), @Eq (CallE ~> CFGtop) r.ctx (mcfg_ctx F) →
        ∀ k : block_id ⊕ dvalue → CFGtop T,
        TauTo (r.run (ITree.bind cv.seg k) cv.st) (r.run (k (.inr v)) st')) ∧
      Glue.RetFrame cv.s0 st' ∧ st'.2.2 = cv.s0.2.2 ∧
      (∀ X, cl.run X = .ret [] (.ok (.inr (.ret w)), s')) ∧
      FrameBack cl.s0 s' ∧ μ.Le μ' ∧ ValRel μ'.ι cv.dt v w ∧
      (∀ fm, st'.1.state_memory_stack.Memory_stack_frame_stack =
          .Snoc cv.s0.1.state_memory_stack.Memory_stack_frame_stack fm →
        MemF3 μ' (Equiv.Whole.GlueF3.memAfter cv.s0 st' fm) s'.mem) ∧
      Equiv.Whole.GlueF3.StackKept cl.s0.mem s'.mem ∧ Equiv.Whole.GlueF3.FixedKept cl.s0.mem s'.mem ∧
      GlueF4.CalleeKeep4Os cl.s0 s' ∧ s'.accessFree = true ∧
      ∃ y : VPos, GlueF4.VSteps4 q F x y ∧ y.callers = x.callers ∧ y.top.code = [] ∧
        Equiv.Whole.RunHypF3.RunsTo F (denote_terminator y.top.term) y.st (.inr v) st' ∧
        Equiv.Whole.RunHypF3.LogExt x.log y.log ∧ Equiv.Whole.GlueF3.LogMatch μ' y s'.mem ∧
        Equiv.Whole.GlueF3.StackLogged μ' y s'.mem ∧
        Equiv.Whole.GlueF3.AlignInv μ' y s'.mem ∧ GlueF4.HeapRetLog4 q F μ' y s'.mem := by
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
    refine atTerm_retAt4 hTy hty hv hva hnr hpa' hra
      (fun r hr k => (hV r hr k).trans (hV' r k _ rfl hFV.2.1)) ?_ hpcode hFV hFL hMF
      hInv hAd (by rw [← hpst]; exact hMLG) hCG (fun X => (hLX X).trans hL') hos
    intro T O r hr k
    rw [hpt, hpst]
    exact hV' r k _ rfl hFV.2.1
  · -- ret void
    have hvt : vb.blk_term = ((vb.blk_term.1.1, TERM_Ret_void), vb.blk_term.2) := by
      rw [← hvt0]
    refine atTerm_retAt4 hTy (hvoid ▸ TyRel.void)
      Equiv.Bridge.ValRel.none hva hnr hpa' hra
      (fun r hr k => (hV r hr k).trans ?_) ?_ hpcode hFV hFL hMF hInv hAd (by rw [← hpst]; exact hMLG) hCG
      (fun X => by rw [hrun X, ht]; rfl) hos
    · rw [hvt, VRun_term_ret_void]; exact .refl _
    · intro T O r hr k
      rw [hpt, hpst, hvt, VRun_term_ret_void]; exact .refl _
  · -- UB: an error, not a return
    have h := hL'.symm.trans ((hLX X0).symm.trans hJ)
    simp at h
  · -- jump: `.inl`, not a return
    have h := hL'.symm.trans ((hLX X0).symm.trans hJ)
    simp at h

/-- **`ret`, F4, at `StepF3G`**: `midTerm4_retAt` in `StepF3G`'s alternative 1. -/
theorem midTerm4_ret (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (hC : CorrWith ws q m) (hD : InF4D q)
    {F : Vellvm.Utils.IntMaps.IntMap function_denotation} {genv : rmap dvalue} {o : Orc}
    {R : MemMap → VPos → SegV → SegL → Prop}
    {μ : MemMap} {x : VPos} {w : FnWit} {d : VDef} {cv : SegV} {cl : SegL}
    {lb : Label} {b : Block} {isp isr : List Inst} {ρ : Env} {s : St}
    {X0 : CallTarget → M Ret} {l : List Event} {r0 : Ret} {s' : St}
    (hH : HeadF1 q ws m F genv w d cv cl) (hS : SegAt F cv x)
    (hM : MidBlockF4At q μ F m o genv w d (Equiv.Corr.deadF4 q d) cv cl
      (InvF4 μ (Equiv.Corr.argvOf d) x cl) (some x) lb b isp isr ρ s)
    (hos : s.os.started = false)
    (hx : x.top.code = [])
    (hJ : cl.run X0 = .ret l (.ok (.inr r0), s')) :
    Equiv.Whole.GlueF3.StepF3G (GlueF4.VSteps4 q F) (GlueF4.VStep4 q F) F m o R μ x cv cl
      (GlueF4.declFix m) GlueF4.CalleeKeep4Os (GlueF4.HeapRetLog4 q F) :=
  .inl (midTerm4_retAt q ws m hC hD hH hS hM hos hx hJ)

/-- **A function frame at its terminator, F4** (`ArgvStrChainTerm.atTermF6At_of_frame` and
`atTermF6At_run_of_machineT` at `MidBlockF4At`): at the pinned witnesses of the frame `fr`
(`cl.f = fr.fn`, `isp.length = fr.pc`, block `fr.blk`, environment `fr.env`) with
`headInst m fr = none`, the Vellvm code is done (`x.top.code = []`), and a continuing machine step
`machineT … = .ret l (.inl y')` is `cl.run` jumping to `(lb', ρ')` with `y'` the successor's entry, or
`cl.run` returning `r` with `y'` the popped frame. -/
theorem midF4_run_of_machineT {q : mcfg dtyp} {ws : List FnWit} {μ : MemMap}
    {F : Vellvm.Utils.IntMaps.IntMap function_denotation} {m : Module} {o : Orc} {genv : rmap dvalue}
    {w : FnWit} {d : VDef} {dead : List local_id} {x : VPos} {cv : SegV} {cl : SegL}
    {inv : Env → Mem → Prop} {b : Block} {isp isr : List Inst} {s : St}
    {fr : FnFrame} {st : List CallFrame} {l : List Event} {y' : MCfg}
    (hH : HeadF1 q ws m F genv w d cv cl) (hfn : cl.f = fr.fn) (hlen : isp.length = fr.pc)
    (hM : MidBlockF4At q μ F m o genv w d dead cv cl inv (some x) fr.blk b isp isr fr.env s)
    (hT : Equiv.Whole.ArgvStrEq.headInst m fr = none)
    (hstep : machineT {} m o (.exec (.fn fr) st, s) = .ret l (.inl y')) :
    x.top.code = [] ∧
    ((∃ lb' ρ', y'.1 = .exec (.fn (Equiv.Whole.ArgvStrEq.jumpFr cl.f lb' ρ')) st ∧
      ∀ X, cl.run X = .ret l (.ok (.inl (lb', ρ')), y'.2)) ∨
    (∃ r, y'.1 = .ret r st ∧ ∀ X, cl.run X = .ret l (.ok (.inr r), y'.2))) := by
  letI : Who := Who.main
  obtain ⟨hf, -, -, hR, -, -, -⟩ := hH
  obtain ⟨vb, sc0, pre, rest, stv, hb, -, -, -, -, hins, hCR, -, -, -, -, -, -, -, -, -, hrun, -,
    hpos, -⟩ := hM
  have hf' : m.funcs[fr.fn]? = some cl.fn := hfn ▸ hf
  have hpc : b.insts[fr.pc]? = none := by
    simpa [Equiv.Whole.ArgvStrEq.headInst, hf', hb] using hT
  have hisr : isr = [] := by
    have h0 := hpc
    rw [hins, ← hlen, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at h0
    cases isr with
    | nil => rfl
    | cons i is => simp at h0
  subst hisr
  cases hCR
  obtain ⟨-, hpcode, -, -⟩ := hpos x rfl
  refine ⟨hpcode, ?_⟩
  obtain ⟨vb', -, sc0', -, -, -, -, -, hterm⟩ := Equiv.Whole.Scope.blockRel_at hR hb
  have hTs := Equiv.Whole.ArgvStrEq.simpleTerm_of_termRel hterm
  have hLX : ∀ X, cl.run X =
      (blockStep (termB {} m (Module.call {} m) fr.fn cl.fn fr.env b.term)).run o s := fun X => by
    rw [hrun X, ← hfn]
    exact congrArg (fun t => (blockStep t).run o s)
      (Equiv.Whole.RelF1.termB_indep (Y := Module.call {} m) hterm)
  rcases Equiv.Whole.ArgvStrEq.termB_of_machineT (Module.call {} m) hf' hb hpc hTs hstep with
    ⟨lb', ρ', hR', hx⟩ | ⟨r, hR', hx⟩
  · exact .inl ⟨lb', ρ', hfn ▸ hx, fun X => (hLX X).trans hR'⟩
  · exact .inr ⟨r, hx, fun X => (hLX X).trans hR'⟩

/-- `HeadF1` moves to the jump's successor segment (`jumpV`, the same `bmap`, return type and
function; `cl`'s run and fuel do not enter). -/
theorem headF1_jump {q : mcfg dtyp} {ws : List FnWit} {m : Module}
    {F : Vellvm.Utils.IntMaps.IntMap function_denotation} {genv : rmap dvalue} {w : FnWit} {d : VDef}
    {cv : SegV} {cl : SegL} (tgt : block_id) (vbt : block dtyp) (st' : FusedS)
    (run : (CallTarget → M Ret) → FVM.T Event (Except Outcome (Label × Env ⊕ Ret) × St)) (fuel : Nat)
    (hH : HeadF1 q ws m F genv w d cv cl) :
    HeadF1 q ws m F genv w d (jumpV cv tgt vbt st') { cl with run := run, fuel := fuel } := by
  obtain ⟨hf, hd, hw, hR, hbmap, hTy, hT⟩ := hH
  exact ⟨hf, hd, hw, hR, hbmap, hTy, hT⟩

/-- **The F4 jump into the successor's frame** (`midTerm4_jump`, then `RelF4Lock.atBlock_mid4_at` at
the successor with `headF1_jump`): the successor pair is `MidBlockF4At … lb' b' [] b'.insts ρ' s`
with its `HeadF1`, as the chain's frame clause wants it (F6: `atBlockF6At_mid`). -/
theorem midTerm4_jump_mid (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (hC : CorrWith ws q m) (hD : InF4D q)
    {F : Vellvm.Utils.IntMaps.IntMap function_denotation} {genv : rmap dvalue} {o : Orc}
    {μ : MemMap} {x : VPos} {w : FnWit} {d : VDef} {cv : SegV} {cl : SegL}
    {lb : Label} {b : Block} {isp isr : List Inst} {ρ : Env} {s : St}
    {X0 : CallTarget → M Ret} {l : List Event} {lb' : Label} {ρ' : Env} {s' : St}
    (hH : HeadF1 q ws m F genv w d cv cl) (hS : SegAt F cv x)
    (hM : MidBlockF4At q μ F m o genv w d (Equiv.Corr.deadF4 q d) cv cl
      (InvF4 μ (Equiv.Corr.argvOf d) x cl) (some x) lb b isp isr ρ s)
    (hx : x.top.code = [])
    (hJ : cl.run X0 = .ret l (.ok (.inl (lb', ρ')), s')) :
    l = [] ∧ s' = s ∧ ∃ (tgt : block_id) (vbt : block dtyp) (st' : FusedS) (x' : VPos) (b' : Block),
      RM.find tgt cv.bmap = some vbt ∧
      (∀ {T O : Type} (r : Runner T O), @Eq (CallE ~> CFGtop) r.ctx (mcfg_ctx F) →
        ∀ k : block_id ⊕ dvalue → CFGtop T,
        TauTo (r.run (ITree.bind cv.seg k) cv.st) (r.run (k (.inl tgt)) st')) ∧
      GlueF4.VStep4 q F x x' ∧ x'.callers = x.callers ∧ x'.log = x.log ∧
      cl.fn.blocks[lb']? = some b' ∧ SegAt F (jumpV cv tgt vbt st') x' ∧
      HeadF1 q ws m F genv w d (jumpV cv tgt vbt st')
        { cl with run := fun X => blockL m o cl.f cl.fn (lb', ρ') s (GlueF4.declFix m X),
                  fuel := Equiv.Whole.RelF1.nCalls vbt.blk_code } ∧
      MidBlockF4At q μ F m o genv w d (Equiv.Corr.deadF4 q d) (jumpV cv tgt vbt st')
        { cl with run := fun X => blockL m o cl.f cl.fn (lb', ρ') s (GlueF4.declFix m X),
                  fuel := Equiv.Whole.RelF1.nCalls vbt.blk_code }
        (InvF4 μ (Equiv.Corr.argvOf d) x'
          { cl with run := fun X => blockL m o cl.f cl.fn (lb', ρ') s (GlueF4.declFix m X),
                    fuel := Equiv.Whole.RelF1.nCalls vbt.blk_code })
        (some x') lb' b' [] b'.insts ρ' s := by
  obtain ⟨hl, hs, tgt, vbt, st', x', b', hf, hV, hv, hc, hlg, hb', hS', hA⟩ :=
    midTerm4_jump q ws m hC hD hH hS hM hx hJ
  have hH' := headF1_jump tgt vbt st'
    (fun X => blockL m o cl.f cl.fn (lb', ρ') s (GlueF4.declFix m X))
    (Equiv.Whole.RelF1.nCalls vbt.blk_code) hH
  exact ⟨hl, hs, tgt, vbt, st', x', b', hf, hV, hv, hc, hlg, hb', hS', hH',
    Equiv.Whole.RelF4.atBlock_mid4_at q ws m F genv o hH' hA⟩

/-! ## Case 3 of `ChainF4`, at the expected frame and stack shape

The assembly of case 3, written against the shape that the skeleton's clauses take (as in F6's
`FrameF6At`/`StackF6`):
* the top frame: `MidBlockF4At … fr.blk b isp isr fr.env s` at `(μ, x)` with
  `isp.length = fr.pc` and `cl.f = fr.fn`;
* the stack: `StackF4G … At Bot μ x lk st`.

Once the skeleton states a `ChainCase3`-style Prop, only its unfolding and renaming are left. -/

/-- **Case 3 of `ChainF4`, core** (F6 `chainStep3_of`, at F4): a running frame `fr` at its terminator
(`headInst m fr = none`) whose continuing machine step goes to `y'` either
* **jumps**: `y'` is the successor's entry `jumpFr fr.fn lb' ρ'` above the same frames, at the same
  state, with no event. Its pair is `MidBlockF4At … lb' b' [] b'.insts ρ' s` at the same `μ`, at
  Vellvm's next position `x'` (one `VStep4`, the same callers and log), on a segment with the same
  `s0`/`dt`, the same `cl.s0` and the same function (so the link is unchanged). The stack moves to
  `x'` by `stackMove4G`.
* **returns**: `y'` is `.ret r st`, `cl.run` returns `r` at `y'.2` with the step's events, and
  `StepF3G` holds at `(μ, x)` at any `R` (its return alternative, `midTerm4_ret`). The stack is
  unchanged.

UB is excluded by the continuing step (`machineT`'s `.inr`). -/
theorem chainStep3F4_core {L : Type} (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (hC : CorrWith ws q m) (hD : InF4D q)
    {F : Vellvm.Utils.IntMaps.IntMap function_denotation} {genv : rmap dvalue} {o : Orc}
    {At : MemMap → VPos → VPos → L → FnFrame → L → Prop} {Bot : EnvFrame → Prop}
    {R : MemMap → VPos → SegV → SegL → Prop}
    {μ : MemMap} {x : VPos} {lk : L} {w : FnWit} {d : VDef} {cv : SegV} {cl : SegL}
    {fr : FnFrame} {st : List CallFrame} {b : Block} {isp isr : List Inst} {s : St}
    {l : List Event} {y' : MCfg}
    (hH : HeadF1 q ws m F genv w d cv cl) (hS : SegAt F cv x)
    (hfn : cl.f = fr.fn) (hlen : isp.length = fr.pc)
    (hM : MidBlockF4At q μ F m o genv w d (Equiv.Corr.deadF4 q d) cv cl
      (InvF4 μ (Equiv.Corr.argvOf d) x cl) (some x) fr.blk b isp isr fr.env s)
    (hos : s.os.started = false)
    (hSt : Equiv.Whole.StartLinkRoomUChain.StackF4G q F At Bot μ x lk st)
    (hT : Equiv.Whole.ArgvStrEq.headInst m fr = none)
    (hstep : machineT {} m o (.exec (.fn fr) st, s) = .ret l (.inl y')) :
    (∃ (lb' : Label) (ρ' : Env) (b' : Block) (x' : VPos) (cv' : SegV) (cl' : SegL),
      y' = (.exec (.fn (Equiv.Whole.ArgvStrEq.jumpFr fr.fn lb' ρ')) st, s) ∧ l = [] ∧
      GlueF4.VStep4 q F x x' ∧ x'.callers = x.callers ∧ x'.log = x.log ∧
      HeadF1 q ws m F genv w d cv' cl' ∧ SegAt F cv' x' ∧
      cl'.f = fr.fn ∧ cl'.s0 = cl.s0 ∧ cv'.s0 = cv.s0 ∧ cv'.dt = cv.dt ∧
      ([] : List Inst).length = (Equiv.Whole.ArgvStrEq.jumpFr fr.fn lb' ρ').pc ∧
      MidBlockF4At q μ F m o genv w d (Equiv.Corr.deadF4 q d) cv' cl'
        (InvF4 μ (Equiv.Corr.argvOf d) x' cl') (some x') lb' b' [] b'.insts ρ' s ∧
      Equiv.Whole.StartLinkRoomUChain.StackF4G q F At Bot μ x' lk st) ∨
    (∃ r : Ret, y'.1 = .ret r st ∧ (∀ X, cl.run X = .ret l (.ok (.inr r), y'.2)) ∧
      Equiv.Whole.GlueF3.StepF3G (GlueF4.VSteps4 q F) (GlueF4.VStep4 q F) F m o R μ x cv cl
        (GlueF4.declFix m) GlueF4.CalleeKeep4Os (GlueF4.HeapRetLog4 q F)) := by
  obtain ⟨hx, ⟨lb', ρ', hy1, hL⟩ | ⟨r, hy1, hL⟩⟩ := midF4_run_of_machineT hH hfn hlen hM hT hstep
  · left
    obtain ⟨hl, hs, tgt, vbt, st', x', b', -, -, hv, hcal, hlog, -, hS', hH', hM'⟩ :=
      midTerm4_jump_mid q ws m hC hD hH hS hM hx (hL (haveI : Who := Who.main; Module.call {} m))
    obtain ⟨y1, s'⟩ := y'
    simp only at hy1 hs
    subst hy1 hs
    refine ⟨lb', ρ', b', x', _, _, by rw [hfn], hl, hv, hcal, hlog, hH', hS', hfn, rfl, rfl, rfl, rfl,
      hM', ?_⟩
    exact Equiv.Whole.StartLinkRoomUChain.stackMove4G At Bot μ μ x x' lk st hSt
      (Equiv.Bridge.MemMap.Le.refl μ) (.step hv (.refl _)) hcal
      (hlog ▸ Equiv.Whole.RunHypF3.LogExt.refl _)
  · right
    exact ⟨r, hy1, hL, midTerm4_ret q ws m hC hD hH hS hM hos hx
      (hL (haveI : Who := Who.main; Module.call {} m))⟩

/-- **Case 3 at the expected frame and stack, return as `RetF4At`** (`chainStep3F4_core` with the return
arm as `StepF3G`'s alternative 1 itself, i.e. `StartLinkRoomUResume.RetF4At`'s body, pinned to the
machine step: no events and `r = .ret w` at `y'.2`; the input of the F4 `retPin3`, F6's
`retF6_of_retF6At`). -/
theorem chainStep3F4_coreAt {L : Type} (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (hC : CorrWith ws q m) (hD : InF4D q)
    {F : Vellvm.Utils.IntMaps.IntMap function_denotation} {genv : rmap dvalue} {o : Orc}
    {At : MemMap → VPos → VPos → L → FnFrame → L → Prop} {Bot : EnvFrame → Prop}
    {μ : MemMap} {x : VPos} {lk : L} {w : FnWit} {d : VDef} {cv : SegV} {cl : SegL}
    {fr : FnFrame} {st : List CallFrame} {b : Block} {isp isr : List Inst} {s : St}
    {l : List Event} {y' : MCfg}
    (hH : HeadF1 q ws m F genv w d cv cl) (hS : SegAt F cv x)
    (hfn : cl.f = fr.fn) (hlen : isp.length = fr.pc)
    (hM : MidBlockF4At q μ F m o genv w d (Equiv.Corr.deadF4 q d) cv cl
      (InvF4 μ (Equiv.Corr.argvOf d) x cl) (some x) fr.blk b isp isr fr.env s)
    (hos : s.os.started = false)
    (hSt : Equiv.Whole.StartLinkRoomUChain.StackF4G q F At Bot μ x lk st)
    (hT : Equiv.Whole.ArgvStrEq.headInst m fr = none)
    (hstep : machineT {} m o (.exec (.fn fr) st, s) = .ret l (.inl y')) :
    (∃ (lb' : Label) (ρ' : Env) (b' : Block) (x' : VPos) (cv' : SegV) (cl' : SegL),
      y' = (.exec (.fn (Equiv.Whole.ArgvStrEq.jumpFr fr.fn lb' ρ')) st, s) ∧ l = [] ∧
      GlueF4.VStep4 q F x x' ∧ x'.callers = x.callers ∧ x'.log = x.log ∧
      HeadF1 q ws m F genv w d cv' cl' ∧ SegAt F cv' x' ∧
      cl'.f = fr.fn ∧ cl'.s0 = cl.s0 ∧ cv'.s0 = cv.s0 ∧ cv'.dt = cv.dt ∧
      ([] : List Inst).length = (Equiv.Whole.ArgvStrEq.jumpFr fr.fn lb' ρ').pc ∧
      MidBlockF4At q μ F m o genv w d (Equiv.Corr.deadF4 q d) cv' cl'
        (InvF4 μ (Equiv.Corr.argvOf d) x' cl') (some x') lb' b' [] b'.insts ρ' s ∧
      Equiv.Whole.StartLinkRoomUChain.StackF4G q F At Bot μ x' lk st) ∨
    (∃ r : Ret, y'.1 = .ret r st ∧ l = [] ∧ (∀ X, cl.run X = .ret [] (.ok (.inr r), y'.2)) ∧
      ∃ (v : dvalue) (w : Val) (st' : FusedS) (s' : St) (μ' : MemMap),
        (∀ {T O : Type} (r : Runner T O), @Eq (CallE ~> CFGtop) r.ctx (mcfg_ctx F) →
          ∀ k : block_id ⊕ dvalue → CFGtop T,
          TauTo (r.run (ITree.bind cv.seg k) cv.st) (r.run (k (.inr v)) st')) ∧
        Glue.RetFrame cv.s0 st' ∧ st'.2.2 = cv.s0.2.2 ∧
        (∀ X, cl.run X = .ret [] (.ok (.inr (.ret w)), s')) ∧
        FrameBack cl.s0 s' ∧ μ.Le μ' ∧ ValRel μ'.ι cv.dt v w ∧
        (∀ fm, st'.1.state_memory_stack.Memory_stack_frame_stack =
            .Snoc cv.s0.1.state_memory_stack.Memory_stack_frame_stack fm →
          MemF3 μ' (Equiv.Whole.GlueF3.memAfter cv.s0 st' fm) s'.mem) ∧
        Equiv.Whole.GlueF3.StackKept cl.s0.mem s'.mem ∧ Equiv.Whole.GlueF3.FixedKept cl.s0.mem s'.mem ∧
        GlueF4.CalleeKeep4Os cl.s0 s' ∧ s'.accessFree = true ∧
        ∃ y : VPos, GlueF4.VSteps4 q F x y ∧ y.callers = x.callers ∧ y.top.code = [] ∧
          Equiv.Whole.RunHypF3.RunsTo F (denote_terminator y.top.term) y.st (.inr v) st' ∧
          Equiv.Whole.RunHypF3.LogExt x.log y.log ∧ Equiv.Whole.GlueF3.LogMatch μ' y s'.mem ∧
          Equiv.Whole.GlueF3.StackLogged μ' y s'.mem ∧
          Equiv.Whole.GlueF3.AlignInv μ' y s'.mem ∧ GlueF4.HeapRetLog4 q F μ' y s'.mem) := by
  rcases chainStep3F4_core (R := fun _ _ _ _ => False) q ws m hC hD hH hS hfn hlen hM hos hSt hT hstep
    with hj | ⟨r, hy1, hL, -⟩
  · exact .inl hj
  · right
    letI : Who := Who.main
    obtain ⟨hx, -⟩ := midF4_run_of_machineT hH hfn hlen hM hT hstep
    have hA := midTerm4_retAt q ws m hC hD hH hS hM hos hx (hL (Module.call {} m))
    obtain ⟨v, w', st', s'', μ', hV, hRF, hg, hrun, hrest⟩ := hA
    have h := (hL (Module.call {} m)).symm.trans (hrun (Module.call {} m))
    simp only [FVM.T.ret.injEq, Prod.mk.injEq, Except.ok.injEq, Sum.inr.injEq] at h
    obtain ⟨rfl, rfl, hs⟩ := h
    subst hs
    exact ⟨_, hy1, rfl, hL, v, w', st', _, μ', hV, hRF, hg, hrun, hrest⟩

/-- A terminator in F4's language is one of `ArgvStrEq.SimpleTerm`'s (F6 `termB_of_machineT`'s premise). -/
theorem simpleTerm_of_termL4 {t : Term} (h : Equiv.Corr.termL4 t = true) :
    Equiv.Whole.ArgvStrEq.SimpleTerm t = true := by
  cases t <;> simp_all [Equiv.Corr.termL4, Equiv.Whole.ArgvStrEq.SimpleTerm]


/-! ## The F4 `retPin3` (case 3's return clause at the link)

F6's `ArgvStrEq.retF6_of_retF6At` / `RetPin3` / `retPin3` (ArgvStrChain.lean:386-414) over F4's names:
the skeleton's `RetF4At` and `RetF4Seg` (StartLinkRoomUChain.lean:152, :210). -/

/-- A link that agrees with a segment is not a declaration link (`LinkSeg (.decl ..) = False`). -/
theorem linkSeg_not_decl {lk : Equiv.Whole.ArgvStrEq.Link} {cv : SegV} {cl : SegL}
    (h : Equiv.Whole.ArgvStrEq.LinkSeg lk cv cl) :
    ∀ c s0 sv sl dt fc, lk ≠ .decl c s0 sv sl dt fc := by
  intro c s0 sv sl dt fc he; subst he; exact h

/-- `LinkSeg` reads only the segment's entry states and return type. -/
theorem linkSeg_congr {lk : Equiv.Whole.ArgvStrEq.Link} {cv cv' : SegV} {cl cl' : SegL}
    (h : Equiv.Whole.ArgvStrEq.LinkSeg lk cv cl) (h1 : cv'.s0 = cv.s0) (h2 : cl'.s0 = cl.s0)
    (h3 : cv'.dt = cv.dt) : Equiv.Whole.ArgvStrEq.LinkSeg lk cv' cl' := by
  cases lk with
  | base => trivial
  | fn st1 s1 dt' => obtain ⟨e1, e2, e3⟩ := h; exact ⟨h1.trans e1, h2.trans e2, h3.trans e3⟩
  | decl => exact h.elim

/-- **The F4 intro at a function link** (F6's `retF6_of_retF6At`): at a related terminator
position (`HeadF1`, `SegAt`, `Reach4`) whose segment agrees with the link `lk`, the return clause
`RetF4At` whose LLVM2Lean run returns `r` at `s` is `RetF4Seg … lk r s`, and `lk` is not a
declaration link. -/
theorem retF4_of_retF4At {p : Equiv.Fragment.Prog} {ws : List FnWit} {m : Module}
    {F : Vellvm.Utils.IntMaps.IntMap function_denotation} {genv : rmap dvalue}
    {μ : MemMap} {x : VPos} {lk : Equiv.Whole.ArgvStrEq.Link} {w : FnWit} {d : VDef} {cv : SegV}
    {cl : SegL} {r : Ret} {s : St} (hLk : Equiv.Whole.ArgvStrEq.LinkSeg lk cv cl)
    (hH : HeadF1 (Equiv.Corr.lower p) ws m F genv w d cv cl) (hS : SegAt F cv x)
    (hR : GlueF4.Reach4 p F x) (hRA : Equiv.Whole.StartLinkRoomUChain.RetF4At (Equiv.Corr.lower p) F μ x cv cl)
    (hrun : ∀ X, cl.run X = .ret [] (.ok (.inr r), s)) :
    Equiv.Whole.StartLinkRoomUChain.RetF4Seg p ws m F genv μ x lk r s ∧ ∀ c s0 sv sl dt fc, lk ≠ .decl c s0 sv sl dt fc :=
  ⟨⟨w, d, cv, cl, hLk, hH, hS, hR, hRA, hrun⟩, linkSeg_not_decl hLk⟩

/-- **The return clause's pin, case 3, F4** (F6's `RetPin3`, over F4's names). -/
def RetPin3F4 (p : Equiv.Fragment.Prog) (m : Module) : Prop :=
  ∀ (ws : List FnWit) (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue)
    (μ : MemMap) (x : VPos) (lk : Equiv.Whole.ArgvStrEq.Link) (w : FnWit) (d : VDef) (cv : SegV)
    (cl : SegL) (r : Ret) (s : St), Equiv.Whole.ArgvStrEq.LinkSeg lk cv cl →
    HeadF1 (Equiv.Corr.lower p) ws m F genv w d cv cl → SegAt F cv x → GlueF4.Reach4 p F x →
    Equiv.Whole.StartLinkRoomUChain.RetF4At (Equiv.Corr.lower p) F μ x cv cl →
    (∀ X, cl.run X = .ret [] (.ok (.inr r), s)) → Equiv.Whole.StartLinkRoomUChain.RetF4Seg p ws m F genv μ x lk r s

/-- **`RetPin3F4` holds** at every program and module (`retF4_of_retF4At`). -/
theorem retPin3F4 (p : Equiv.Fragment.Prog) (m : Module) : RetPin3F4 p m :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ hLk hH hS hR hRA hrun => (retF4_of_retF4At hLk hH hS hR hRA hrun).1

/-- `Reach4` is closed under one `VStep4`. -/
theorem reach4_step {p : Equiv.Fragment.Prog} {F : Vellvm.Utils.IntMaps.IntMap function_denotation}
    {x x' : VPos} (h : GlueF4.Reach4 p F x) (hv : GlueF4.VStep4 (Equiv.Corr.lower p) F x x') :
    GlueF4.Reach4 p F x' :=
  let ⟨fv, a, s0, x0, ht, he, hs, h1, h2, h3, h4⟩ := h
  ⟨fv, a, s0, x0, ht, he, GlueF4.VSteps4.trans hs (.step hv (.refl _)), h1, h2, h3, h4⟩

/-- **Case 3 at the link, F4** (F6's `chainStep3_of` body before its renaming into `ChainF6`): at the
top frame's position (`HeadF1`, `SegAt`, `Reach4`, `MidBlockF4At` pinned to `fr`, `LinkSeg lk`) with
the stack `StackF4G … lk st`, a continuing machine step from a frame at its terminator either jumps
(the successor's frame data, `Reach4` and `LinkSeg lk` at `x'`, the stack moved) or returns `r` with
no events, and then the return clause at the link is `RetF4Seg … lk r y'.2` (`retPin3F4`). -/
theorem chainStep3F4_link {L : Type} (p : Equiv.Fragment.Prog) (ws : List FnWit) (m : Module)
    (hC : CorrWith ws (Equiv.Corr.lower p) m) (hD : InF4D (Equiv.Corr.lower p))
    {F : Vellvm.Utils.IntMaps.IntMap function_denotation} {genv : rmap dvalue} {o : Orc}
    {At : MemMap → VPos → VPos → L → FnFrame → L → Prop} {Bot : EnvFrame → Prop}
    {μ : MemMap} {x : VPos} {lk : Equiv.Whole.ArgvStrEq.Link} {lkS : L} {w : FnWit} {d : VDef}
    {cv : SegV} {cl : SegL}
    {fr : FnFrame} {st : List CallFrame} {b : Block} {isp isr : List Inst} {s : St}
    {l : List Event} {y' : MCfg}
    (hLk : Equiv.Whole.ArgvStrEq.LinkSeg lk cv cl)
    (hH : HeadF1 (Equiv.Corr.lower p) ws m F genv w d cv cl) (hS : SegAt F cv x)
    (hR : GlueF4.Reach4 p F x)
    (hfn : cl.f = fr.fn) (hlen : isp.length = fr.pc)
    (hM : MidBlockF4At (Equiv.Corr.lower p) μ F m o genv w d
      (Equiv.Corr.deadF4 (Equiv.Corr.lower p) d) cv cl
      (InvF4 μ (Equiv.Corr.argvOf d) x cl) (some x) fr.blk b isp isr fr.env s)
    (hos : s.os.started = false)
    (hSt : Equiv.Whole.StartLinkRoomUChain.StackF4G (Equiv.Corr.lower p) F At Bot μ x lkS st)
    (hT : Equiv.Whole.ArgvStrEq.headInst m fr = none)
    (hstep : machineT {} m o (.exec (.fn fr) st, s) = .ret l (.inl y')) :
    (∃ (lb' : Label) (ρ' : Env) (b' : Block) (x' : VPos) (cv' : SegV) (cl' : SegL),
      y' = (.exec (.fn (Equiv.Whole.ArgvStrEq.jumpFr fr.fn lb' ρ')) st, s) ∧ l = [] ∧
      GlueF4.VStep4 (Equiv.Corr.lower p) F x x' ∧ x'.callers = x.callers ∧ x'.log = x.log ∧
      Equiv.Whole.ArgvStrEq.LinkSeg lk cv' cl' ∧
      HeadF1 (Equiv.Corr.lower p) ws m F genv w d cv' cl' ∧ SegAt F cv' x' ∧ GlueF4.Reach4 p F x' ∧
      cl'.f = fr.fn ∧ cl'.s0 = cl.s0 ∧ cv'.s0 = cv.s0 ∧ cv'.dt = cv.dt ∧
      ([] : List Inst).length = (Equiv.Whole.ArgvStrEq.jumpFr fr.fn lb' ρ').pc ∧
      MidBlockF4At (Equiv.Corr.lower p) μ F m o genv w d
        (Equiv.Corr.deadF4 (Equiv.Corr.lower p) d) cv' cl'
        (InvF4 μ (Equiv.Corr.argvOf d) x' cl') (some x') lb' b' [] b'.insts ρ' s ∧
      Equiv.Whole.StartLinkRoomUChain.StackF4G (Equiv.Corr.lower p) F At Bot μ x' lkS st) ∨
    (∃ r : Ret, y'.1 = .ret r st ∧ l = [] ∧ Equiv.Whole.StartLinkRoomUChain.RetF4Seg p ws m F genv μ x lk r y'.2 ∧
      ∀ c s0 sv sl dt fc, lk ≠ .decl c s0 sv sl dt fc) := by
  rcases chainStep3F4_coreAt (Equiv.Corr.lower p) ws m hC hD hH hS hfn hlen hM hos hSt hT hstep with
    ⟨lb', ρ', b', x', cv', cl', hy, hl, hv, hcal, hlog, hH', hS', hf', h1, h2, h3, hpc, hM', hSt'⟩ |
    ⟨r, hy1, hl, hrun, hRA⟩
  · exact .inl ⟨lb', ρ', b', x', cv', cl', hy, hl, hv, hcal, hlog, linkSeg_congr hLk h2 h1 h3, hH', hS',
      reach4_step hR hv, hf', h1, h2, h3, hpc, hM', hSt'⟩
  · exact .inr ⟨r, hy1, hl, retF4_of_retF4At hLk hH hS hR hRA hrun⟩


/-! ## Case 3 of the chain (`StartLinkRoomUChain.ChainStep3_4`)

F6's `ArgvStrEq.chainStep3_of` (ArgvStrChainTerm.lean:956) over the skeleton's names: unfold
`ChainF4` at the running frame, apply `chainStep3F4_link`, and fold the jump into `FrameF4At` /
`StackF4` at the successor `x'`, or the return into `RetF4`'s function arm at the same `μ`, `x`. -/

open Equiv.Whole.StartLinkRoomUChain in
/-- **Case 3 (terminators), F4**: `ChainStep3_4`. -/
theorem chainStep3_4 : ChainStep3_4 := by
  intro p ws m lm file f args o F genv _hSet oU _hA y y' l' _hy hCh _hAF hK hstep
  obtain ⟨fr, st, hy1, hT⟩ := hK
  obtain ⟨y1, s⟩ := y
  simp only at hy1
  subst hy1
  obtain ⟨μ, x, lk, hCtx, ⟨cv, cl, isp, hLk, hfn, hlen, hS, d, w, b, isr, hH, hG, hGLog, hLib, hM,
    hos, hR⟩, hSt⟩ := hCh
  obtain ⟨hC, hp, -⟩ := id hCtx
  have hD : InF4D (Equiv.Corr.lower p) := Equiv.Corr.lower_F4 p hp
  rcases chainStep3F4_link p ws m hC hD hLk hH hS hR hfn hlen hM hos hSt hT hstep with
    ⟨lb', ρ', b', x', cv', cl', hy, -, hv, hcal, hlog, hLk', hH', hS', hR', hf', h1, h2, h3, hpc, hM',
      hSt'⟩ |
    ⟨r, hy1, -, hRet, hnd⟩
  · subst hy
    refine ⟨μ, x', lk, hCtx, ⟨cv', cl', [], hLk', hf', hpc, hS', d, w, b', b'.insts, hH', ?_, ?_,
      hLib, hM', hos, hR'⟩, hSt'⟩
    · rw [h1]; exact hG
    · rw [h1]; exact hGLog
  · obtain ⟨y1', s'⟩ := y'
    simp only at hy1
    subst hy1
    refine ⟨μ, x, lk, hCtx, .inl ⟨?_, hSt⟩⟩
    cases lk with
    | base => exact hRet
    | fn st1 s1 dt' => exact hRet
    | decl c s0 sv sl dt fc => exact (hnd c s0 sv sl dt fc rfl).elim

end Equiv.Whole.StartLinkRoomUTerm
