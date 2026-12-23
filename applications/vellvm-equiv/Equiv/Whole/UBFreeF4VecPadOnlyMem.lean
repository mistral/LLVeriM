import Equiv.Whole.UBFreeF4VecPadOnlyStmts
import Equiv.Whole.RunHypF3NoMem
import Equiv.Whole.WalkLibF4

/-!
# `VecPadOnly` across `alloca`, `load` and `store`

Proof of `vecPadOnly_mem_stmt` (`UBFreeF4VecPadOnlyStmts`).

* `alloca %y`: the step binds `%y` to a pointer at the fresh aid `next_provenance` with the log
  entry of `logAfter` (`logAfter_cases`, `alloca_run_inv`); `vecPadOnly_alloca` with
  `P := vecPadD t` adds it to `V`, and the frame pin `VecPadDef` is the `alloca` itself in the
  frame's definition (`FramesDef`, `CodeSuffix`, F4's `instrOkD4`: one element).
* `load`: F4 loads no pointer (`load_keeps` at `memTyD`), so the new binding carries no aid
  (`vecPadOnly_frame`).
* `store`: the locals are kept (`s' = (σ', s.2)`), so `vecPadOnly_frame` applies directly.

The address (and stored value) are F4 atoms (`atomD4`), whose run keeps the state
(`RelF4.KeepS.atom4`); the rest of each run is `RelF4.load_run_inv`/`store_run_inv`'s.
-/

namespace Equiv.Whole.UBFreeF4VecPadOnly

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
open Vellvm.Semantics.TopLevel Equiv.Sim.VInstr
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
open Equiv.Whole.RunHypF3 (FTab VPos VFrm VCaller VInstrT RunsTo logAfter isCall LogE TauTo.ret_of
  TauTo.not_vis_ret TauTo.ret_ret TauTo.tau_inv VRun_mem_bind)
open Equiv.Whole.UBFreeF4AllocEndVecE (VecPadOnly VecPadDef vecPadD)

set_option autoImplicit false

namespace MemStep

/-- An instruction of an F4 definition's block is `instrOkD4`, with only source-position metadata. -/
theorem instrOk_of_mem {q : mcfg dtyp} (h4 : Equiv.Corr.InF4D q) {d : definition dtyp (cfg dtyp)}
    (hd : d ∈ q.m_definitions) {b : block dtyp} (hb : b ∈ blks (df_instrs d)) {i : VInstrT}
    (hi : i ∈ b.blk_code) :
    Equiv.Corr.instrOkD4 false (Equiv.Corr.defNamesD q ++ Equiv.Corr.declNamesD q)
      (Equiv.Corr.declNamesD q) (Equiv.Corr.globNamesD q) (Equiv.Corr.hasAllocaD d) i.1 = true ∧
      Equiv.Corr.mdPosOnly i.2 = true := by
  have hdo := List.all_eq_true.1 (Equiv.Corr.f4frD?_defOk h4) d hd
  simp only [Equiv.Corr.defOkD4, Bool.and_eq_true, List.all_eq_true] at hdo
  have hbo := hdo.1.1.2 b hb
  simp only [Equiv.Corr.blockOkD4, Bool.and_eq_true, List.all_eq_true] at hbo
  exact hbo.1.2 i hi

/-- Source-position metadata is `loadMdNone`. -/
theorem loadMdNone_of_posOnly : ∀ (md : List (metadata dtyp)), Equiv.Corr.mdPosOnly md = true →
    Equiv.Corr.loadMdNone md = true
  | [], _ => rfl
  | m :: md, h => by
    simp only [Equiv.Corr.mdPosOnly, List.all_cons, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    have ih := loadMdNone_of_posOnly md (by simpa [Equiv.Corr.mdPosOnly] using h2)
    cases m <;> simp at h1
    simpa [Equiv.Corr.loadMdNone, load_metadata_attrs, load_metadata_attr, metadata_range,
      load_metadata_dereferenceable, Vellvm.Utils.ListUtil.find_option] using ih

/-- An F4 atom's run from `s` returns in `s` (`RelF4.KeepS.atom4`): the rest of the run starts at `s`. -/
theorem atom_step {F : FTab} (gl : List global_id) (dt : dtyp) (e : exp dtyp)
    (he : Equiv.Corr.atomD4 gl e = true) {X : Type} (k : dvalue → CFGtop X) (s s' : FusedS) (x : X)
    (h : TauTo ((VRunner (mcfg_ctx F) X).run (ITree.bind (denote_exp' (some dt) e) k) s) (Ret (s', x))) :
    ∃ a, TauTo ((VRunner (mcfg_ctx F) X).run (k a) s) (Ret (s', x)) := by
  obtain ⟨s1, a, h1, h2⟩ := Equiv.Whole.RelF4.vrun_bind_ret h
  cases Equiv.Whole.RelF4.KeepS.atom4 (mcfg_ctx F) gl dt e he s s1 a h1
  exact ⟨a, h2⟩

/-- **A returning `load` at an F4 address atom**: `RelF4.load_run_inv` with `atomD4` for the
address's value. -/
theorem load_run (F : FTab) (gl : List global_id) (id : raw_id) (t pt : dtyp) (p : exp dtyp)
    (anns : List (annotation dtyp)) (md : List (metadata dtyp)) (va : Option _) (s s' : FusedS)
    (hmd : Equiv.Corr.loadMdNone md = true) (hp : Equiv.Corr.atomD4 gl p = true)
    (hrun : RunsTo F (denote_instr ((IId id, INSTR_Load t (pt, p) anns), md) va) s () s') :
    ∃ a σ' v, Equiv.Ops.runMemE (handle_memoryM (Load t a)) s.1 = .raise_ret (σ', v) ∧
      s' = withLocals (σ', s.2) (Maps.add id v (locals s)) := by
  have h0 := hrun (VRunner (mcfg_ctx F) Unit) rfl (fun _ => Ret ())
  rw [Equiv.Sim.InstrF3.denote_instr_load id t pt p anns md va hmd, bind_bind] at h0
  obtain ⟨a, h2⟩ := atom_step gl pt p hp _ s s' () (by simpa only [VRunner, VRun_ret] using h0)
  refine ⟨a, ?_⟩
  rcases Equiv.Sim.InstrF3.assert_alignment_cases a anns (Equiv.Sim.InstrF3.loadAlignMsg md) with hal | hal <;>
    rw [hal, bind_bind] at h2
  · rw [VRun_EOU_ret] at h2
    simp only [VRunner] at h2
    rw [bind_bind, Equiv.Sim.InstrF3.load_eq, bind_vis, VRun_mem_bind, Equiv.Ops.memM_interp_eq_runMemE] at h2
    generalize hR : Equiv.Ops.runMemE (handle_memoryM (Load t a)) s.1 = R at h2
    cases R with
    | raise_ret r =>
      obtain ⟨σ', v⟩ := r
      simp only [EOU_to_itree, ITree.pure_eq, bind_ret_l, lwrite_eq, bind_vis] at h2
      have h3 := TauTo.tau_inv (TauTo.tau_inv (TauTo.tau_inv h2))
      rw [VRun_write] at h3
      simp only [VRun_ret] at h3
      have := TauTo.ret_ret (TauTo.tau_inv (TauTo.tau_inv (TauTo.tau_inv h3)))
      cases this
      exact ⟨σ', v, rfl, rfl⟩
    | _ =>
      simp only [EOU_to_itree, raise, raiseUB, raiseOOM, Vellvm.Utils.ITreeUtil.trigger_cast', ITree.trigger, bind_vis, bind_bind] at h2
      exact (TauTo.not_vis_ret h2).elim
  · rw [VRun_EOU_ub] at h2
    simp only [raiseUB, Vellvm.Utils.ITreeUtil.trigger_cast', ITree.trigger, bind_vis] at h2
    exact (TauTo.not_vis_ret h2).elim

/-- **A returning `store` of F4 atoms**: `RelF4.store_run_inv` with `atomD4` for the operands'
values; the locals and globals are kept (`s' = (σ', s.2)`). -/
theorem store_run (F : FTab) (gl : List global_id) (n : int_ast) (t pt : dtyp) (v p : exp dtyp)
    (anns : List (annotation dtyp)) (md : List (metadata dtyp)) (va : Option _) (s s' : FusedS)
    (hpt : Equiv.Corr.ptrD pt = true) (hv : Equiv.Corr.atomD4 gl v = true)
    (hp : Equiv.Corr.atomD4 gl p = true)
    (hrun : RunsTo F (denote_instr ((IVoid n, INSTR_Store (t, v) (pt, p) anns), md) va) s () s') :
    ∃ σ', s' = (σ', s.2) := by
  have hpt' : pt = .DTYPE_Base .DTYPE_Pointer := by
    cases pt <;> simp [Equiv.Corr.ptrD] at hpt
    rename_i b; cases b <;> simp at hpt ⊢
  subst hpt'
  have h0 := hrun (VRunner (mcfg_ctx F) Unit) rfl (fun _ => Ret ())
  rw [Equiv.Sim.InstrF3.denote_instr_store n t v p anns md va, bind_bind] at h0
  obtain ⟨w, h1⟩ := atom_step gl t v hv _ s s' () (by simpa only [VRunner, VRun_ret] using h0)
  rw [bind_bind] at h1
  obtain ⟨a, h2⟩ := atom_step gl _ p hp _ s s' () h1
  rcases Equiv.Sim.InstrF3.assert_alignment_cases a anns (Equiv.Sim.InstrF3.storeAlignMsg md) with hal | hal <;>
    rw [hal, bind_bind] at h2
  · rw [VRun_EOU_ret] at h2
    simp only [VRunner] at h2
    by_cases hnp : a = DVALUE_Base DVALUE_Poison
    · subst hnp
      simp only [Equiv.Sim.InstrF3.storeV] at h2
      have e : ∀ {Y Z : Type} (k : Y → CFGtop Z),
          ITree.bind (raiseUB (Equiv.Sim.InstrF3.storePoisonMsg md) : CFGtop Y) k =
            raiseUB (Equiv.Sim.InstrF3.storePoisonMsg md) := fun k => bind_void _ k
      rw [e, e, VRun_raiseUB] at h2
      simp only [raiseUB, Vellvm.Utils.ITreeUtil.trigger_cast', ITree.trigger, bind_vis] at h2
      exact (TauTo.not_vis_ret h2).elim
    rw [bind_bind, Equiv.Sim.InstrF3.storeV_ne md t a w hnp, Equiv.Sim.InstrF3.store_eq, bind_vis,
      VRun_mem_bind, Equiv.Ops.memM_interp_eq_runMemE] at h2
    generalize hR : Equiv.Ops.runMemE (handle_memoryM (Store t a w)) s.1 = R at h2
    cases R with
    | raise_ret r =>
      obtain ⟨σ', u⟩ := r
      cases u
      simp only [EOU_to_itree, ITree.pure_eq, bind_ret_l, VRun_ret] at h2
      have := TauTo.ret_ret (TauTo.tau_inv (TauTo.tau_inv (TauTo.tau_inv h2)))
      cases this
      exact ⟨σ', rfl⟩
    | _ =>
      simp only [EOU_to_itree, raise, raiseUB, raiseOOM, Vellvm.Utils.ITreeUtil.trigger_cast', ITree.trigger, bind_vis, bind_bind] at h2
      exact (TauTo.not_vis_ret h2).elim
  · rw [VRun_EOU_ub] at h2
    simp only [raiseUB, Vellvm.Utils.ITreeUtil.trigger_cast', ITree.trigger, bind_vis] at h2
    exact (TauTo.not_vis_ret h2).elim

/-- `VecPadOnly` is antitone in the ghost set. -/
theorem vecPadOnly_mono {q : mcfg dtyp} {V W : N → Prop} {x : VPos} (hVW : ∀ a, V a → W a)
    (h : VecPadOnly q W x) : VecPadOnly q V x := fun a ha => h a (hVW a ha)

/-- **A step that changes only the top frame's locals**, each new binding either an old one or a
value with no aid of `V`, keeps `VecPadOnly` (`vecPadOnly_frame`). -/
theorem vecPadOnly_top {q : mcfg dtyp} {V : N → Prop} {x x' : VPos}
    (hb : x'.top.bmap = x.top.bmap) (hc : x'.callers = x.callers) (hlog : x'.log = x.log)
    (hgl : globals x'.st = globals x.st)
    (hloc : ∀ y v, Maps.lookup y (locals x'.st) = some v →
      (∀ a, V a → a ∉ RelF3.dvAids v) ∨ Maps.lookup y (locals x.st) = some v)
    (h : VecPadOnly q V x) : VecPadOnly q V x' := by
  refine vecPadOnly_frame (fun a _ => by rw [hlog]) hgl ?_ h
  intro fs' hfs' y v hy a ha hav
  simp only [frames, hc, hb, List.mem_cons] at hfs'
  rcases hfs' with rfl | hfs'
  · rcases hloc y v hy with hn | hold
    · exact absurd hav (hn a ha)
    · exact ⟨(x.top.bmap, x.st), by simp [frames], rfl, hold⟩
  · exact ⟨fs', by simp only [frames, List.mem_cons]; exact .inr hfs', rfl, hy⟩

end MemStep

open MemStep in
/-- **Stub (1)**: `VecPadOnly` across `alloca`, `load` and `store` (statement:
`vecPadOnly_mem_stmt`, unchanged). -/
theorem vecPadOnly_mem : vecPadOnly_mem_stmt := by
  intro q F V fr i c cs s s' log log' hctx hcode hmem hrun hlog hgl hfresh h
  -- The instruction is in a block of the frame's definition, so it is `instrOkD4`.
  obtain ⟨b, pre, hfind, hbc⟩ := hctx.suffix.1
  obtain ⟨d, hd, hbm⟩ := hctx.defs (fr.bmap, s) (by simp [frames])
  simp only at hbm hfind
  rw [hbm] at hfind
  have hb := Equiv.Whole.RunHypF3NoMem.mem_of_find_ocfg_map hfind
  have hi : i ∈ b.blk_code := by rw [hbc, hcode]; simp
  obtain ⟨hok, hpos⟩ := instrOk_of_mem hctx.f4 hd hb hi
  obtain ⟨⟨iid, ins⟩, md⟩ := i
  cases ins with
  | INSTR_Alloca t anns =>
    cases iid with
    | IVoid _ => simp [Equiv.Corr.instrOkD4] at hok
    | IId y =>
      simp only [Equiv.Corr.instrOkD4, Bool.and_eq_true] at hok
      obtain ⟨hmt, hanns⟩ := hok
      have hne := Equiv.Corr.numElems_none hanns
      obtain ⟨σ', v, -, rfl⟩ := Equiv.Whole.RelF4.alloca_run_inv F y t anns md fr.va s s' hne
        (Equiv.Whole.RelF4.dtyp_eqb_void_of_memTyD hmt) hrun
      rcases Equiv.Whole.RunHypF3.logAfter_cases F _ fr.va s _ log log' hrun hlog with
        ⟨hn, -⟩ | ⟨y', t', anns', n, base, aid, haid, heq, hcnt, hlk, hlog'⟩
      · exact absurd rfl (hn y t anns)
      simp only [Prod.mk.injEq, instr_id.IId.injEq, instr.INSTR_Alloca.injEq] at heq
      obtain ⟨rfl, rfl, rfl⟩ := heq
      have hn1 : n = 1 := by simpa [Equiv.Whole.RunHypF3.AllocaCount, hne] using hcnt
      subst hn1 haid
      simp only [locals_withLocals, Equiv.Sim.RMLaw.lookup_add, ↓reduceIte,
        Option.some.injEq] at hlk
      subst hlk
      obtain ⟨hfV, hfL, hfG⟩ := hfresh
      refine vecPadOnly_mono (W := fun a => V a ∨
        (a = Vellvm.Semantics.Interfaces.Provenance.next_provenance s.1.state_provenance ∧
          vecPadD t = true)) ?_ ?_
      · rintro a (ha | ⟨y1, t1, anns1, heq1, rfl, hvp⟩)
        · exact .inl ha
        · simp only [Prod.mk.injEq, instr_id.IId.injEq, instr.INSTR_Alloca.injEq] at heq1
          obtain ⟨-, rfl, -⟩ := heq1
          exact .inr ⟨rfl, hvp⟩
      refine vecPadOnly_alloca (x := ⟨fr, cs, s, log⟩) y base _
        ⟨base, 1 * Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp t, Equiv.Whole.RunHypF3.declAlign t anns⟩
        (vecPadD t = true) ?_ rfl rfl ?_ ?_ rfl rfl ?_ hfV hfL hfG h
      · intro hvp
        refine ⟨d, hd, hbm, b, hb, t, anns, md, hi, hvp, Equiv.Bridge.Num.N_toNat_inj ?_⟩
        show _ = (N.mul 1 _).toNat
        rw [Equiv.Bridge.Num.N_mul_toNat]
        exact (Nat.one_mul _).symm
      · intro a ha
        have hne' : a ≠ Vellvm.Semantics.Interfaces.Provenance.next_provenance s.1.state_provenance :=
          fun e => hfV (e ▸ ha)
        simp [hlog', hne']
      · simp [hlog']
      · intro z
        simp only [locals_withLocals, Equiv.Sim.RMLaw.lookup_add]
        by_cases hz : z = y
        · subst hz; simp
        · simp [hz, Ne.symm hz]
  | INSTR_Load t pp anns =>
    obtain ⟨pt, p⟩ := pp
    cases iid with
    | IVoid _ => simp [Equiv.Corr.instrOkD4] at hok
    | IId y =>
      simp only [Equiv.Corr.instrOkD4, Bool.and_eq_true] at hok
      obtain ⟨⟨⟨hmt, -⟩, hp⟩, -⟩ := hok
      simp only [logAfter] at hlog
      subst hlog
      obtain ⟨a, σ', v, hR, rfl⟩ := load_run F _ y t pt p anns md fr.va s s'
        (loadMdNone_of_posOnly md hpos) hp hrun
      have hna : RelF3.dvAids v = [] := RelF3.dvAids_nil_of_dvPtrs
        (by simp [(Equiv.Whole.RelF4.load_keeps t a s.1 σ' v hR).2 hmt])
      refine vecPadOnly_mono (W := V) ?_ ?_
      · rintro a' (ha | ⟨y1, t1, anns1, heq1, -, -⟩)
        · exact ha
        · simp at heq1
      refine vecPadOnly_top (x := ⟨fr, cs, s, _⟩) rfl rfl rfl rfl ?_ h
      intro z w hz
      simp only [locals_withLocals, Equiv.Sim.RMLaw.lookup_add] at hz
      by_cases hyz : y = z
      · simp only [hyz, ↓reduceIte, Option.some.injEq] at hz
        subst hz
        exact .inl fun a _ => by simp [hna]
      · simp only [hyz, ↓reduceIte] at hz
        exact .inr hz
  | INSTR_Store tv pp anns =>
    obtain ⟨t, v⟩ := tv
    obtain ⟨pt, p⟩ := pp
    cases iid with
    | IId _ => simp [Equiv.Corr.instrOkD4] at hok
    | IVoid n =>
      simp only [Equiv.Corr.instrOkD4, Bool.and_eq_true] at hok
      obtain ⟨⟨⟨⟨-, hv⟩, hpt⟩, hp⟩, -⟩ := hok
      simp only [logAfter] at hlog
      subst hlog
      obtain ⟨σ', rfl⟩ := store_run F _ n t pt v p anns md fr.va s s' hpt hv hp hrun
      refine vecPadOnly_mono (W := V) ?_ ?_
      · rintro a' (ha | ⟨y1, t1, anns1, heq1, -, -⟩)
        · exact ha
        · simp at heq1
      exact vecPadOnly_top (x := ⟨fr, cs, s, _⟩) rfl rfl rfl rfl (fun _ _ hz => .inr hz) h
  | _ => simp [memInstr] at hmem

end Equiv.Whole.UBFreeF4VecPadOnly
