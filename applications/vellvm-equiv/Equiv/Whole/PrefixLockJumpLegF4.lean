import Equiv.Whole.RunHypF3Reach
import Equiv.Whole.UBFreePrefixLockProofF4

/-!
# Layer 4, jump leg

The lock state's fact 1 is `R_F4X`
(`R_F4` with the widened invariant `InvX`), and fact 2 is LLVM2Lean's run of `main`, read as
`restL` of the segment. A jump of the lock (`JumpStep`) keeps both facts, unless LLVM2Lean's
segment ends in UB (`LUb`).

* `jump_leg`: `R_F4X` at `z`, plus a jump `z → z'`, gives `LUb cl` or `R_F4X` at `z'` with the
  same `μ`. The new segment has the same `restL`, function and entry state `s0`. The proof is
  `RelF4.atTerm_step4`'s jump branch re-done with `InvX`. Its four extra conjuncts carry over:
  a jump keeps the log, the globals (`withLocals`), `μ` and LLVM2Lean's memory. Its ret
  alternatives contradict the jump (`RunsTo.det`), and its UB alternative is `LUb`.
* `jump_leg_lockAt`: the same for `LockAt` (facts 1 and 2). This gives `DoneL ∨ LockAt z'` with
  the same events and continuation `K`.

Fact 4 (the resume stack: callers, `μ`, `cl.s0`, `K`) is unchanged by a jump, so the leg needs
no new `Lk` fact. The stop leg is `UBFreePrefixLockProofF4.stop_case`, which takes any `Lk` that
projects to `LockAt`.

Standard axioms only; no `sorry`.
-/

namespace Equiv.Whole.PrefixLockJumpLegF4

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
open Equiv.Whole.GlueF4 (StepF4 GlobalsInv LibTable logG globalLogE jumpL4 restL_jumpL4)
open Equiv.Whole.RunHypF3 (FTab VPos SegAt VStep RunsTo)
open Equiv.Whole.RelF1 (HeadF1)
open Equiv.Whole.RelF4
open Equiv.Whole.UBFreeF4Converse4 (LogExact ConstExact)
open Equiv.Whole.UBFreePrefixLockProofF4 (InvX LUb R_F4X JumpStep LockAt DoneL)
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

/-- A jump step is a `VStep.jump`: the terminator runs to `.inl tgt` (as `PrefixLockJumpF4`'s
private `JumpStep.inv`). -/
private theorem jumpStep_term {q : mcfg dtyp} {F : FTab} {x x' : VPos} (h : JumpStep q F x x') :
    ∃ s' tgt, RunsTo F (denote_terminator x.top.term) x.st (.inl tgt) s' := by
  obtain ⟨hv, hc, hcs⟩ := h
  cases hv with
  | instr fr i c cs s s' log log' hc' _ _ _ => rw [hc'] at hc; cases hc
  | call fr i c cs s s1 log dt cc fv args kV dfg b0 hc' _ _ _ _ _ _ => rw [hc'] at hc; cases hc
  | jump fr cs s s' s'' log tgt b hc' ht hf hp => exact ⟨s', tgt, ht⟩
  | ret fr c cs s s2 s3 log v fm _ _ _ _ => exact absurd hcs (by simp)

/-- **Two jumps from one position agree** (as `PrefixLockJumpF4`'s private `JumpStep.det`). -/
private theorem jumpStep_det {q : mcfg dtyp} {F : FTab} {x y y' : VPos} (h1 : JumpStep q F x y)
    (h2 : JumpStep q F x y') : y = y' := by
  obtain ⟨hv1, hc1, hcs1⟩ := h1
  obtain ⟨hv2, hc2, hcs2⟩ := h2
  cases hv1 with
  | instr fr i c cs s s' log log' hc' _ _ _ => rw [hc'] at hc1; cases hc1
  | call fr i c cs s s1 log dt cc fv args kV dfg b0 hc' _ _ _ _ _ _ => rw [hc'] at hc1; cases hc1
  | ret fr c cs s s2 s3 log v fm _ _ _ _ => exact absurd hcs1 (by simp)
  | jump fr cs s s' s'' log tgt b hc' ht hf hp =>
    cases hv2 with
    | instr fr i c cs s s' log log' hc' _ _ _ => rw [hc'] at hc2; cases hc2
    | call fr i c cs s s1 log dt cc fv args kV dfg b0 hc' _ _ _ _ _ _ => rw [hc'] at hc2; cases hc2
    | ret fr c cs s s2 s3 log v fm _ _ _ _ => exact absurd hcs2 (by simp)
    | jump fr' cs' s0 t' t'' log0 tgt' b' _ ht' hf' hp' =>
      obtain ⟨et, es⟩ := Equiv.Whole.RunHypF3Reach.RunsTo.det ht ht'
      cases et; cases es
      rw [hf] at hf'; cases hf'
      cases (Equiv.Whole.RunHypF3Reach.RunsTo.det hp hp').2
      rfl

/-- `LogExact` reads the position only through its log and globals. -/
private theorem logExact_congr {q : mcfg dtyp} {μ : MemMap} {x y : VPos} {mem : Mem} (hl : y.log = x.log)
    (hg : globals y.st = globals x.st) (h : LogExact q μ x mem) : LogExact q μ y mem := by
  have hG : logG q y = logG q x := by
    funext aid; simp only [logG, globalLogE, hl, hg]
  intro aid le hle
  rw [hG] at hle
  obtain ⟨b, k, h1, h2, h3, h4⟩ := h aid le hle
  refine ⟨b, k, h1, h2, h3, h4.imp id fun ha => ?_⟩
  unfold Equiv.Whole.UBFreeF4.AlignLCand at ha ⊢
  rw [hl, hg]; exact ha

/-- `ConstExact` reads the position only through its globals. -/
private theorem constExact_congr {q : mcfg dtyp} {μ : MemMap} {x y : VPos} {mem : Mem}
    (hg : globals y.st = globals x.st) (h : ConstExact q μ x mem) : ConstExact q μ y mem := by
  intro g gv gaddr aid hg1 hg2 hg3 hg4
  rw [hg] at hg3
  exact h g gv gaddr aid hg1 hg2 hg3 hg4

/-- **The jump leg** (J): `R_F4X` at `x` and a jump `x → x'` give LLVM2Lean's
UB (`LUb cl`) or `R_F4X` at `x'` with the same `μ`, over a segment with the same rest of the
function (`restL`), function and entry state. (`RelF4.atTerm_step4`'s jump branch with `InvX`.) -/
theorem jump_leg (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : FVM.Orc)
    (hC : CorrWith ws q m) (hD : InF4D q)
    {μ : MemMap} {x z' : VPos} {cv : SegV} {cl : SegL}
    (hRX : R_F4X q ws m F genv o μ x cv cl) (hJ : JumpStep q F x z') :
    LUb cl ∨ ∃ cv' cl', R_F4X q ws m F genv o μ z' cv' cl' ∧ restL m o cl' = restL m o cl ∧
      cl'.f = cl.f ∧ cl'.fn = cl.fn ∧ cl'.s0 = cl.s0 ∧ cv'.s0 = cv.s0 ∧ cv'.dt = cv.dt ∧
      z'.st.2.2 = x.st.2.2 ∧ z'.log = x.log := by
  letI : Who := Who.main
  obtain ⟨hS, d, w, hH, hG, hGLog, hLib, hA⟩ := hRX
  have hM : Equiv.Whole.RelF4.MidBlockF4Os q μ F m o genv w d (Equiv.Corr.deadF4 q d) cv cl
      (InvX q genv μ d x cl) (some x) :=
    hA.elim (Equiv.Whole.RelF4.atBlock_mid4 _ ws m F genv o hH) id
  have hx : x.top.code = [] := hJ.2.1
  obtain ⟨sj, tj, hjt⟩ := jumpStep_term hJ
  obtain ⟨hf, hd, hw, hR, hbmap, hTy, hT⟩ := hH
  -- `RelF4Lock.mid_term4` with `InvX`: the end of the block's code
  obtain ⟨lb, b, isp, isr, ρ, s, ⟨vb, sc0, pre, rest, st, hb, hvb, hcur, hsc, hcode, hins, hCR, hE0, hV0,
    hFV, hFL, hMF, hGL4, hAd, hPd, hLL, hrun0, -, hpos0, hRt, hActs, hLG⟩, hos⟩ := hM
  obtain ⟨hpc, hpcode, hpt, hpst⟩ := hpos0 x rfl
  have hr : rest = [] := hpcode ▸ hx
  subst hr
  cases hCR
  have hInv := hLL.1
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
  · -- ret: the terminator runs to `.inr v`, not the jump's `.inl`
    have hr : RunsTo F (denote_terminator x.top.term) x.st (.inr v) x.st := by
      intro T O r _ k
      rw [hpt, hpst]
      exact hV' r k _ rfl hFV.2.1
    cases (Equiv.Whole.RunHypF3Reach.RunsTo.det hjt hr).1
  · -- ret void: likewise
    have hr : RunsTo F (denote_terminator x.top.term) x.st (.inr Vellvm.Semantics.Denotation.NONE) x.st := by
      intro T O r _ k
      rw [hpt, hpst]
      exact hV' r k _
    cases (Equiv.Whole.RunHypF3Reach.RunsTo.det hjt hr).1
  · -- UB in the terminator: LLVM2Lean's segment ends in UB
    exact .inl ⟨why, s, fun X => (hLX X).trans hL'⟩
  · obtain ⟨tt, htt, hne, -, -, -, p, hp, hdom⟩ := LLVM2Lean.IR.Edge.wf_ok hedge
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
    have hJx : JumpStep q F x x' := ⟨hstep, hpcode, rfl⟩
    obtain rfl : z' = x' := jumpStep_det hJ hJx
    have hrest : restL m o (jumpL4 m o cl (jj.target, ρ'') s (Equiv.Whole.RelF1.nCalls vbt.blk_code)) =
        restL m o cl := by
      rw [restL_jumpL4, restL_blockL]
      unfold restL
      rw [(hLX _).trans hL']
      simp only [T.ret_bind, T.prepend_nil]
      rfl
    have hglx : globals x'.st = globals x.st := by
      show globals (withLocals st _) = _
      rw [hpst]; rfl
    refine .inr ⟨jumpV cv tgt vbt st, jumpL4 m o cl (jj.target, ρ'') s (Equiv.Whole.RelF1.nCalls vbt.blk_code),
      ?_, hrest, rfl, rfl, rfl, rfl, rfl, hglx, rfl⟩
    refine ⟨⟨hS.1, hS.2.1, fun r hr k => ?_⟩, d, w, ⟨hf, hd, hw, hR, hbmap, hTy, hT⟩, hG, hGLog,
      hLib, Or.inl ?_⟩
    · show TauTo (r.run (ITree.bind (denote_block vbt cv.cur cv.va) k) st) _
      rw [denote_block_eq, bind_bind, ← hS.2.1]
      refine (Equiv.Sim.TermF4.VRun_phis4 r cv.cur _ _ st vs' hφc).trans ?_
      simp only [bind_bind]; exact .refl _
    · refine ⟨jj.target, tb, ρ'', s, ⟨vbt, _, vs', htb, hvbt, hid, rfl, hsc2, hφc, ?_,
        hFV, hFL, hMF, hGL4, hAd, hPd, ⟨⟨?_, hInv.2.1, hInv.2.2.1, ?_, hInv.2.2.2.2.1, hInv.2.2.2.2.2⟩,
          logExact_congr (x := x) rfl hglx hLL.2.1, constExact_congr hglx hLL.2.2.1, hLL.2.2.2.1, hLL.2.2.2.2⟩, fun _ => rfl,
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

/-- **The jump leg on the lock's facts 1 and 2** (`LockAt`): a jump keeps them, with the same
events and continuation, or LLVM2Lean's run of `main` is UB (`DoneL`, as in `stop_case`'s tail).
Fact 4 (`ResumeOK μ z.callers cl.s0 K`) is read at the same `μ`, callers (`JumpStep`), `cl.s0` and
`K`: `jump_leg` keeps all four. -/
theorem jump_leg_lockAt (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : FVM.Orc)
    (f : LLVM2Lean.IR.FnId) (args : LLVM2Lean.IR.M (List LLVM2Lean.IR.Val))
    (hC : CorrWith ws q m) (hD : InF4D q) {z z' : VPos}
    (hz : LockAt q ws m F genv o f args z) (hJ : JumpStep q F z z') :
    DoneL m f args o ∨ LockAt q ws m F genv o f args z' := by
  obtain ⟨μ, cv, cl, hRX, evs, K, hK0, hrun⟩ := hz
  rcases jump_leg q ws m F genv o hC hD hRX hJ with ⟨msg, s', hub⟩ | ⟨cv', cl', hRX', hrest, -, -, -, -, -, -, -⟩
  · refine .inl ⟨evs, msg, s', ?_⟩
    rw [hrun]
    unfold restL
    rw [hub]
    simp [contL, hK0]
  · exact .inr ⟨μ, cv', cl', hRX', evs, K, hK0, by rw [hrest]; exact hrun⟩

end Equiv.Whole.PrefixLockJumpLegF4
