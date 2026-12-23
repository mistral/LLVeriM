import Equiv.Whole.UBFreeF4VecPadOnlyCall
import Equiv.Whole.RelF4Walk

/-!
# `VecPadOnly` at other instructions and jumps

* `vecPadOnly_other : vecPadOnly_other_stmt`. In F4 (`instrOkD4`) a non-call instruction other than
  `alloca`/`load`/`store` is a comment (state kept, `comment_run`) or an operation `%id = op`
  (`denote_instr_op`). `RelF4.opLeaves4` traces an aid of the result to a local `op` mentions or to a
  global (`globalLogE`). `VecPadOnly` excludes the global and puts the local at a vecPad `alloca`
  of the top frame's definition, which `AllocEndVecElemD` (`elemUseOkD`'s last case) forbids `op`
  from mentioning. So the result holds no aid of `V` and `vecPadOnly_frame` applies.
* `vecPadOnly_jump : vecPadOnly_jump_stmt`. An F4 terminator (`termOkD4`, the top frame's block's by
  `VPOCtx.term`) keeps the state (`keepS_term`). The target block's φs (`phiOkD4`) read F4 atoms
  without changing the state (`phis_read`) and then write them (`VRun_phis_write`). An aid of a
  written value comes from a local the atom mentions or a global (`RelF4.atomAids4`); the first is a
  vecPad `alloca` that `elemUsesOkD` forbids every φ of the block from mentioning, the second is
  excluded by `VecPadOnly`. So `vecPadOnly_frame` applies.
-/

namespace Equiv.Whole.UBFreeF4VecPadOnly

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
open Vellvm.Semantics.TopLevel Equiv.Sim.VInstr Vellvm.Semantics.EOU
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
open Equiv.Whole.RunHypF3 (FTab VPos VFrm VCaller VInstrT RunsTo logAfter isCall LogE ptrOf)
open Equiv.Whole.UBFreeF4AllocEndVecE (VecPadOnly VecPadDef vecPadD)

set_option autoImplicit false

/-- The top frame's head instruction is in a block of a definition, and `elemUsesOkD` read at that
block says it does not mention a vecPad `alloca` (outside `load`/`store`). -/
theorem top_instr_block {q : mcfg dtyp} {x : VPos} (hC : VPOCtx q x) {i : VInstrT} {c : code dtyp}
    (hcode : x.top.code = i :: c) :
    ∃ d ∈ q.m_definitions, ∃ b ∈ (df_instrs d).blks, i ∈ b.blk_code ∧
      x.top.bmap = ocfg_map (blks (df_instrs d)) ∧ ∃ b', RM.find x.top.cur x.top.bmap = some b' ∧
        i ∈ b'.blk_code := by
  obtain ⟨b, pre, hb, hbc⟩ := hC.suffix.1
  obtain ⟨d, hd, hbm⟩ := hC.defs (x.top.bmap, x.st) (List.mem_cons_self ..)
  simp only at hbm
  have hii : i ∈ b.blk_code := by rw [hbc, hcode]; simp
  refine ⟨d, hd, b, ?_, hii, hbm, b, hb, hii⟩
  rw [hbm] at hb; exact RunHypF3NoMem.mem_of_find_ocfg_map hb

/-- **(2a)** `VecPadOnly` at any other non-call instruction. -/
theorem vecPadOnly_other : vecPadOnly_other_stmt := by
  intro q F V fr i c cs s s' log log' hC hcode hmem hcall hrun hlog hgl h
  obtain ⟨d, hd, b, hbd, hii, hbm, b', hb', hii'⟩ := top_instr_block (x := ⟨fr, cs, s, log⟩) hC hcode
  have hok := Equiv.Corr.defOkD4_of_f4frD hC.f4 hd
  simp only [Equiv.Corr.defOkD4, Bool.and_eq_true, List.all_eq_true] at hok
  have hbok := hok.1.1.2 b hbd
  simp only [Equiv.Corr.blockOkD4, Bool.and_eq_true, List.all_eq_true] at hbok
  have hF := (hbok.1.2 i hii).1
  obtain ⟨⟨iid, ins⟩, md⟩ := i
  cases ins with
  | INSTR_Comment str =>
    have hst : s = s' := (RelF4.comment_run F iid str md _ _ _ hrun).symm
    subst hst
    have hl : log = log' := by cases iid <;> exact hlog.symm
    subst hl
    refine vecPadOnly_frame (x := ⟨fr, cs, s, log⟩) (fun _ _ => rfl) rfl ?_ h
    intro fs' hfs' y v hy _ _ _
    simp only [frames, List.mem_cons] at hfs'
    rcases hfs' with rfl | hfs'
    · exact ⟨(fr.bmap, s), List.mem_cons_self .., rfl, hy⟩
    · exact ⟨fs', List.mem_cons_of_mem _ hfs', rfl, hy⟩
  | INSTR_Op op =>
    cases iid with
    | IVoid _ => simp [Equiv.Corr.instrOkD4] at hF
    | IId id =>
      have hl : log = log' := (show log' = log from hlog).symm
      subst hl
      have h0 := hrun (VRunner (mcfg_ctx F) Unit) rfl (fun _ => Ret ())
      simp only [VRunner, VRun_ret] at h0
      rw [denote_instr_op, bind_bind, VRun_bind] at h0
      obtain ⟨⟨s1, v⟩, hev, hk⟩ := RelF4.tauTo_bind_ret_inv4 h0
      simp only [lwrite_eq, bind_vis, bind_ret_l, VRun_write, VRun_ret] at hk
      have hst := Equiv.Whole.RunHypF3.TauTo.ret_ret (Equiv.Whole.RunHypF3.TauTo.tau_inv
        (Equiv.Whole.RunHypF3.TauTo.tau_inv (Equiv.Whole.RunHypF3.TauTo.tau_inv hk)))
      simp only [Prod.mk.injEq, and_true] at hst
      subst hst
      have hF' : Equiv.Corr.opOkD4 false (Equiv.Corr.globNamesD q) op = true := by
        simpa [Equiv.Corr.instrOkD4] using hF
      obtain ⟨hs1, hv⟩ := RelF4.opLeaves4 (q := q) F ⟨fr, cs, s, log⟩ none op s1 v hC.globs hF' hev
        (fun _ h => by cases h)
      simp only at hs1
      subst s1
      -- the result holds no aid of `V`
      have hnv : ∀ a, V a → a ∉ RelF3.dvAids v := by
        intro a ha hav
        rcases RelF4.opAids4 (mcfg_ctx F) q ⟨fr, cs, s, log⟩ hC.globs op _ v hF' hev a hav with
          ⟨y, u, hy, hm, hau⟩ | hg
        · obtain ⟨le, -, hL, -⟩ := h a ha
          obtain ⟨-, d', hd', hbm', blk, hblk, t, anns, md', hal, hvp, -⟩ :=
            hL (fr.bmap, s) (List.mem_cons_self ..) y u hy hau
          have hel := hC.elem d' hd' blk hblk y t anns md' hal hvp
          have h1 := (elemUses_block hb' hbm' hel).1 _ hii'
          simp only [elemUseOkD, Equiv.Corr.instrMentionsD, Bool.not_eq_true'] at h1
          simp only at hm
          rw [h1] at hm; cases hm
        · exact notV_of_globalLogE h ha hg
      refine vecPadOnly_frame (x := ⟨fr, cs, s, log⟩) (fun _ _ => rfl) hgl ?_ h
      intro fs' hfs' y w hy a ha hav
      simp only [frames, List.mem_cons] at hfs'
      rcases hfs' with rfl | hfs'
      · simp only [locals_withLocals] at hy
        by_cases hyi : id = y
        · subst hyi
          rw [Equiv.Sim.RMLaw.lookup_add_eq] at hy; cases hy
          exact absurd hav (hnv a ha)
        · rw [Equiv.Sim.RMLaw.lookup_add_ne _ _ hyi] at hy
          exact ⟨(fr.bmap, s), List.mem_cons_self .., rfl, hy⟩
      · exact ⟨fs', List.mem_cons_of_mem _ hfs', rfl, hy⟩
  | INSTR_Alloca _ _ => simp [memInstr] at hmem
  | INSTR_Load _ _ _ => simp [memInstr] at hmem
  | INSTR_Store _ _ _ => simp [memInstr] at hmem
  | INSTR_Call _ _ _ _ => simp [isCall] at hcall
  | _ => cases iid <;> simp [Equiv.Corr.instrOkD4] at hF

/-! ## (2b) jumps -/

theorem keepS_raiseUB (ctx : CallE ~> CFGtop) {X : Type} (m : string) : RelF4.KeepS ctx (raiseUB m : CFGtop X) :=
  RelF4.KeepS.eou ctx (raise_ub m)

theorem keepS_raise (ctx : CallE ~> CFGtop) {X : Type} (m : string) : RelF4.KeepS ctx (raise m : CFGtop X) := by
  have := RelF4.KeepS.eou (X := X) ctx (raise_error m)
  intro s s1 v h
  exact this s s1 v h

/-- An F4 terminator keeps Vellvm's state. -/
theorem keepS_term (ctx : CallE ~> CFGtop) (gl : List global_id)
    (t : (instr_id × terminator dtyp) × List (metadata dtyp))
    (ht : Equiv.Corr.termOkD4 gl t.1.2 = true) : RelF4.KeepS ctx (denote_terminator t) := by
  obtain ⟨⟨iid, tm⟩, md⟩ := t
  cases tm with
  | TERM_Ret te =>
    obtain ⟨dt, e⟩ := te
    simp only [Equiv.Corr.termOkD4, Equiv.Corr.tatomD4, Bool.and_eq_true] at ht
    simp only [denote_terminator, ITree.bind_eq, ITree.pure_eq]
    exact RelF4.KeepS.bind (RelF4.KeepS.atom4 ctx gl dt e ht.2) fun _ => RelF4.KeepS.ret ctx _
  | TERM_Ret_void => simp only [denote_terminator, ITree.pure_eq]; exact RelF4.KeepS.ret ctx _
  | TERM_Br te b1 b2 =>
    obtain ⟨dt, e⟩ := te
    simp only [Equiv.Corr.termOkD4, Equiv.Corr.termOkD, Bool.and_eq_true] at ht
    simp only [denote_terminator, ITree.bind_eq]
    refine RelF4.KeepS.bind (RelF4.KeepS.atom4 ctx gl dt e (RelF4.atomD4_of_atomD ht.2)) fun v => ?_
    split
    · split <;> exact RelF4.KeepS.ret ctx _
    · exact keepS_raiseUB ctx _
    · exact keepS_raise ctx _
  | TERM_Br_1 b => simp only [denote_terminator, ITree.pure_eq]; exact RelF4.KeepS.ret ctx _
  | TERM_Switch te dflt dests =>
    obtain ⟨dt, e⟩ := te
    simp only [Equiv.Corr.termOkD4, Equiv.Corr.termOkD, Equiv.Corr.intAtomD, Bool.and_eq_true] at ht
    simp only [denote_terminator, ITree.bind_eq]
    refine RelF4.KeepS.bind (RelF4.KeepS.atom4 ctx gl dt e (RelF4.atomD4_of_atomD ht.2)) fun v => ?_
    split
    · exact keepS_raiseUB ctx _
    · exact RelF4.KeepS.bind (RelF4.KeepS.eou ctx _) fun _ => RelF4.KeepS.ret ctx _
  | TERM_Unreachable => simp only [denote_terminator]; exact keepS_raiseUB ctx _
  | _ => simp [Equiv.Corr.termOkD4, Equiv.Corr.termOkD] at ht

theorem noret_raise {Y : Type} (ctx : CallE ~> CFGtop) (m : string) (s : FusedS) (p : FusedS × Y) :
    ¬ TauTo (VRun ctx (raise m : CFGtop Y) s) (Ret p) := by
  intro h
  simp only [raise, Vellvm.Utils.ITreeUtil.trigger_cast', VRun, interp_mcfg,
    Vellvm.Semantics.Handlers.Intrinsics.interp_intrinsics, interp_mrec_vis_inr, interp_vis,
    interp_state_vis, subevent, ReSum.resum,
    Vellvm.Semantics.Handlers.Intrinsics.interp_intrinsics_h, case_,
    Vellvm.Semantics.Handlers.Intrinsics.F_trigger, interp_vellvm_h, ITree.bind_eq, ITree.pure_eq,
    bind_ret_l, bind_vis, fused_trigger, ITree.trigger] at h
  exact Equiv.Whole.RunHypF3.TauTo.not_vis_ret h

/-- **Reading F4 φs keeps the state**, and each value read is an F4 operand's value at `s`. -/
theorem phis_read (ctx : CallE ~> CFGtop) (gl : List global_id) (f : block_id) :
    ∀ (ps : List ((local_id × phi dtyp) × List (metadata dtyp))),
    (∀ p ∈ ps, Equiv.Corr.phiOkD4 gl p.1.2 = true) →
    ∀ (s s1 : FusedS) (vs : List (local_id × dvalue)),
    TauTo (VRun ctx (Vellvm.Utils.ListUtil.map_monad (denote_phi f) ps) s) (Ret (s1, vs)) →
    s1 = s ∧ ∀ iv ∈ vs, ∃ p ∈ ps, ∃ dt e, Equiv.Corr.atomD4 gl e = true ∧
      (∃ k, (k, e) ∈ (match p.1.2 with | Phi _ _ args => args)) ∧
      TauTo (VRun ctx (denote_exp' (some dt) e) s) (Ret (s, iv.2))
  | [], _, s, s1, vs, h => by
    simp only [Vellvm.Utils.ListUtil.map_monad, ITree.pure_eq, VRun_ret] at h
    cases Equiv.Whole.RunHypF3.TauTo.ret_ret h
    exact ⟨rfl, fun _ h => by cases h⟩
  | ((id, Phi tf dt args), md) :: ps, hok, s, s1, vs, h => by
    simp only [Vellvm.Utils.ListUtil.map_monad, ITree.bind_eq, ITree.pure_eq, VRun_bind] at h
    obtain ⟨⟨s2, iv⟩, h1, h2⟩ := RelF4.tauTo_bind_ret_inv4 h
    obtain ⟨⟨s3, vs'⟩, h3, h4⟩ := RelF4.tauTo_bind_ret_inv4 h2
    rw [VRun_ret] at h4
    cases Equiv.Whole.RunHypF3.TauTo.ret_ret h4
    have hp := hok _ (List.mem_cons_self ..)
    simp only [Equiv.Corr.phiOkD4, Bool.and_eq_true, List.all_eq_true] at hp
    simp only [denote_phi] at h1
    split at h1
    · rename_i e he
      have hA : Equiv.Corr.atomD4 gl e = true := by
        obtain ⟨k, hk⟩ := RelF3.assoc_mem f args e he
        exact hp.2 _ hk
      simp only [ITree.bind_eq, ITree.pure_eq, VRun_bind] at h1
      obtain ⟨⟨s4, v⟩, h5, h6⟩ := RelF4.tauTo_bind_ret_inv4 h1
      rw [VRun_ret] at h6
      have e6 := Equiv.Whole.RunHypF3.TauTo.ret_ret h6
      simp only [Prod.mk.injEq] at e6
      obtain ⟨rfl, rfl⟩ := e6
      have e4 := RelF4.KeepS.atom4 ctx gl dt e hA s s4 v h5
      subst e4
      obtain ⟨e3, ih⟩ := phis_read ctx gl f ps (fun p hp => hok p (List.mem_cons_of_mem _ hp)) s4 s3 vs' h3
      subst e3
      refine ⟨rfl, fun iv' hiv => ?_⟩
      rcases List.mem_cons.1 hiv with rfl | hiv
      · exact ⟨_, List.mem_cons_self .., dt, e, hA, RelF3.assoc_mem f args e he, h5⟩
      · obtain ⟨p, hp, r⟩ := ih iv' hiv
        exact ⟨p, List.mem_cons_of_mem _ hp, r⟩
    · exact (noret_raise ctx _ s _ h1).elim


/-- A block of a frame's map, `ocfg_map` of a definition's blocks, is one of them. -/
theorem blk_mem_of_find {bs : List (block dtyp)} {bm : rmap (block dtyp)} {cur : block_id}
    {b : block dtyp} (hb : RM.find cur bm = some b) (hbm : bm = ocfg_map bs) : b ∈ bs := by
  rw [hbm] at hb; exact RunHypF3NoMem.mem_of_find_ocfg_map hb

/-- **(2b)** `VecPadOnly` across a jump and the target's φs. -/
theorem vecPadOnly_jump : vecPadOnly_jump_stmt := by
  intro q F V fr cs s s' s'' log tgt b hC _hcode hterm hb hphis hgl h
  obtain ⟨b0, hb0, hfterm⟩ := hC.term
  obtain ⟨d, hd, hbm⟩ := hC.defs (fr.bmap, s) (List.mem_cons_self ..)
  simp only at hbm
  have hok := Equiv.Corr.defOkD4_of_f4frD hC.f4 hd
  simp only [Equiv.Corr.defOkD4, Bool.and_eq_true, List.all_eq_true] at hok
  have hb0ok := hok.1.1.2 b0 (blk_mem_of_find hb0 hbm)
  have hbok := hok.1.1.2 b (blk_mem_of_find hb hbm)
  simp only [Equiv.Corr.blockOkD4, Bool.and_eq_true, List.all_eq_true] at hb0ok hbok
  -- the terminator keeps the state
  have hT : Equiv.Corr.termOkD4 (Equiv.Corr.globNamesD q) fr.term.1.2 = true := by
    rw [hfterm]; exact hb0ok.2.1
  have hs' : s' = s := keepS_term (mcfg_ctx F) _ fr.term hT s s' _ (RunHypF3Reach.RunsTo.vrun hterm)
  subst hs'
  -- the φs read F4 operands at `s'`, then write them
  have hrun := RunHypF3Reach.RunsTo.vrun hphis
  simp only [denote_phis, ITree.bind_eq, ITree.pure_eq, VRun_bind] at hrun
  obtain ⟨⟨s1, vs⟩, hr1, hr2⟩ := RelF4.tauTo_bind_ret_inv4 hrun
  obtain ⟨e1, hvs⟩ := phis_read (mcfg_ctx F) (Equiv.Corr.globNamesD q) fr.cur b.blk_phis
    (fun p hp => (hbok.1.1 p hp).1) s' s1 vs hr1
  subst e1
  have hw := VRun_phis_write (VRunner (mcfg_ctx F) Unit) vs (Ret ()) s1
  simp only [VRunner, VRun_ret] at hw
  have hs'' : s'' = withLocals s1 (addAll (locals s1) vs) := by
    have hr2' : TauTo (VRun (mcfg_ctx F) (ITree.bind (Vellvm.Utils.ListUtil.map_monad
        (fun (p : local_id × dvalue) => (lwrite p.1 p.2 : CFGtop Unit)) vs) (fun _ => Ret ())) s1)
        (Ret (s'', ())) := by
      rw [VRun_bind]; simpa only [VRun_ret] using hr2
    have := Equiv.Whole.GlueExamples.TauTo_ret_det hr2' hw
    simp only [Prod.mk.injEq] at this; exact this.1
  subst hs''
  refine vecPadOnly_frame (x := ⟨fr, cs, s1, log⟩) (fun _ _ => rfl) hgl ?_ h
  intro fs' hfs' y w hy a ha hav
  simp only [frames, List.mem_cons] at hfs'
  rcases hfs' with rfl | hfs'
  · simp only [locals_withLocals] at hy
    rcases RelF3.lookup_addAll_cases y w vs (locals s1) hy with hin | hy0
    · exfalso
      obtain ⟨p, hp, dt, e, hA, ⟨k, hke⟩, hev⟩ := hvs (y, w) hin
      rcases RelF4.atomAids4 (mcfg_ctx F) q ⟨fr, cs, s1, log⟩ hC.globs dt e hA s1 w hev a hav with
        ⟨z, u, hz, hm, hau⟩ | hg
      · obtain ⟨le, -, hL, -⟩ := h a ha
        obtain ⟨-, d', hd', hbm', blk, hblk, t, anns, md', hal, hvp, -⟩ :=
          hL (fr.bmap, s1) (List.mem_cons_self ..) z u hz hau
        have hel := hC.elem d' hd' blk hblk z t anns md' hal hvp
        simp only [elemUsesOkD, List.all_eq_true, Bool.and_eq_true] at hel
        have h1 := (hel b (blk_mem_of_find hb hbm')).1.1
        simp only [Bool.not_eq_true', List.any_eq_false] at h1
        obtain ⟨⟨pid, ph⟩, pmd⟩ := p
        cases ph
        have h2 := h1 _ hp
        simp only at hm hke h2
        exact h2 (List.any_eq_true.2 ⟨_, hke, hm⟩)
      · exact notV_of_globalLogE h ha hg
    · exact ⟨(fr.bmap, s1), List.mem_cons_self .., rfl, hy0⟩
  · exact ⟨fs', List.mem_cons_of_mem _ hfs', rfl, hy⟩

end Equiv.Whole.UBFreeF4VecPadOnly
