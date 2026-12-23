import Equiv.Whole.RunHypF3Pairs
import Equiv.Sim.InstrF3
import Equiv.Sim.AtomF3
/-! Aggregate pairs: generic load/store inversion steps for RunHypF3 discharges. -/
open ITree Vellvm.Numeric Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.TopLevel
open Vellvm.Semantics.Handlers.Memory (memM_interp next_key_with_alignment)
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.EOU
open Vellvm.Syntax.RawIdMaps
open Equiv Equiv.Corr Equiv.Whole
open Equiv.Sim Equiv.Sim.VInstr Equiv.Whole.RunHypF3 Equiv.Whole.RunHypF3Reach Equiv.Whole.RunHypF3Ctl
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
set_option autoImplicit false
set_option linter.unusedSimpArgs false
open Vellvm.Semantics.Handlers.Intrinsics Vellvm.Semantics.Handlers.Stack Vellvm.Semantics.Handlers.Local
open Vellvm.Semantics.Handlers.Memory

theorem VRun_mem_gen (ctx : CallE ~> CFGtop) {R X : Type} (e : MemoryE X) (k : X → CFGtop R) (s : FusedS) :
    VRun ctx (Vis (memE e) k) s = ITree.bind (memM_interp (E := MCFGEbot) (handle_memoryM e) s.1)
      (fun p => Tau (Tau (Tau (VRun ctx (k p.2) (p.1, s.2))))) := by
  obtain ⟨m, rest⟩ := s
  simp only [VRun, memE, interp_mcfg, interp_intrinsics, interp_mrec_vis_inr, interp_vis, interp_tau,
    interp_state_vis, interp_state_tau, subevent, ReSum.resum, interp_intrinsics_h, case_,
    Vellvm.Semantics.Handlers.Intrinsics.F_trigger, interp_vellvm_h, fused_memory, on_mem, handle_memory,
    ITree.bind_eq, ITree.pure_eq, bind_ret_l, bind_vis, bind_bind, unfold_trigger]

open Equiv.Whole.RunHypF3frExamples (loadAlignMsg denote_instr_load load_eq) in
theorem load_inv {F : FTab} {id : raw_id} {dt du : dtyp} {e : exp dtyp} {anns : List (annotation dtyp)}
    {md : List (metadata dtyp)} {va : Option _} {s s' : FusedS} {a : dvalue}
    (hmd : Equiv.Corr.loadMdNone md = true) (ha : atomVal (locals s) (some du) e = some a)
    (hal : Vellvm.Semantics.Attributes.assert_alignment a anns (loadAlignMsg md) = raise_ret ())
    (h : RunsTo F (denote_instr ((IId id, INSTR_Load dt (du, e) anns), md) va) s () s') :
    ∃ σ' v, memM_interp (E := MCFGEbot) (handle_memoryM (Load dt a)) s.1 = Ret (σ', v) ∧
      s' = withLocals (σ', s.2) (Maps.add id v (locals s)) := by
  have hv := RunsTo.vrun h
  rw [denote_instr_load id dt du e anns md va hmd] at hv
  have hv' := TauTo.ret_of (VRun_atom (VRunner (mcfg_ctx F) Unit) _ e _ s a ha) hv
  simp only [VRunner] at hv'
  rw [hal] at hv'
  simp only [EOU_to_itree, ITree.pure_eq, bind_ret_l, load_eq, bind_vis] at hv'
  rw [VRun_mem_gen] at hv'
  obtain ⟨⟨σ', v⟩, hm, hk⟩ := RunHypF3Reach.TauTo_bind_ret_inv hv'
  have hm' : memM_interp (E := MCFGEbot) (handle_memoryM (Load dt a)) s.1 = Ret (σ', v) := by
    rw [Equiv.Ops.memM_interp_eq_runMemE] at hm ⊢
    revert hm
    cases Equiv.Ops.runMemE (handle_memoryM (Load dt a)) s.1 with
    | raise_ret x => intro hm; simp only [EOU_to_itree, ITree.pure_eq] at hm ⊢; rw [TauTo.ret_ret hm]
    | raise_ub m =>
      intro hm; obtain ⟨X, e, k, he⟩ := Equiv.Whole.GlueExamples.raiseUB_vis (T := state × dvalue) m
      simp only [EOU_to_itree] at hm; rw [he] at hm; exact (TauTo.not_vis_ret hm).elim
    | raise_oom m => intro hm; simp only [EOU_to_itree, raiseOOM, Vellvm.Utils.ITreeUtil.trigger_cast', ITree.trigger, bind_vis] at hm; exact (TauTo.not_vis_ret hm).elim
    | raise_error m => intro hm; simp only [EOU_to_itree, raise, Vellvm.Utils.ITreeUtil.trigger_cast', ITree.trigger, bind_vis] at hm; exact (TauTo.not_vis_ret hm).elim
  refine ⟨σ', v, hm', ?_⟩
  simp only [bind_ret_l, lwrite_eq, bind_vis] at hk
  rw [VRun_write, VRun_ret] at hk
  have := Equiv.Whole.GlueExamples.TauTo_ret_det hk (.tau (.tau (.tau (.tau (.tau (.tau (.refl _)))))))
  simp only [Prod.mk.injEq, and_true] at this
  exact this

theorem owned_load {dt : dtyp} {p v : dvalue} {σ σ' : state}
    (h : memM_interp (E := MCFGEbot) (handle_memoryM (Load dt p)) σ = Ret (σ', v)) (aid : N) (z : Z)
    (ho : ∃ mb, read_byte_raw_mem (Equiv.Ops.memV σ) z = some (mb, some aid)) :
    ∃ mb, read_byte_raw_mem (Equiv.Ops.memV σ') z = some (mb, some aid) := by
  have hk : Equiv.Ops.KeepsOwn (handle_memoryM (Load dt p)) := by
    simp only [handle_memoryM]; keeps_own
  have e := (hk σ σ' v (Equiv.Ops.MemInvInitMain.runMemE_of_memM_interp h)).2 z
  obtain ⟨mb, hm⟩ := ho
  unfold Equiv.Ops.memV at hm e ⊢
  rw [hm] at e
  cases h' : read_byte_raw_mem (Memory_stack_memory (state_memory_stack σ')) z with
  | none => rw [h'] at e; cases e
  | some p => rw [h'] at e; obtain ⟨mb', o⟩ := p; simp at e; subst e; exact ⟨mb', rfl⟩

open Equiv.Sim.InstrF3 (storeAlignMsg storeV_ne denote_instr_store) in
/-- **A `store` run, inverted**: the value is any F3 operand (`atomValT3`: aggregate constants too),
the pointer a local pointer; the run is Vellvm's memory `Store` and nothing else, so the locals do
not change. The stored bytes are left existential. -/
theorem store_inv {F : FTab} {n : int_ast} {dt : dtyp} {ve e : exp dtyp} {anns : List (annotation dtyp)}
    {md : List (metadata dtyp)} {va : Option _} {s s' : FusedS} {w : dvalue} {p : Vellvm.Semantics.Interfaces.Pointer.ptr}
    (hw : Equiv.Sim.AtomF3.atomValT3 (locals s) (some dt) ve = some w)
    (ha : atomVal (locals s) (some (DTYPE_Base DTYPE_Pointer)) e = some (DVALUE_Base (DVALUE_Pointer p)))
    (hal : Vellvm.Semantics.Attributes.assert_alignment (DVALUE_Base (DVALUE_Pointer p)) anns (storeAlignMsg md) = raise_ret ())
    (h : RunsTo F (denote_instr ((IVoid n, INSTR_Store (dt, ve) (DTYPE_Base DTYPE_Pointer, e) anns), md) va) s () s') :
    memM_interp (E := MCFGEbot) (handle_memoryM (Store dt (DVALUE_Base (DVALUE_Pointer p)) w)) s.1 = Ret (s'.1, ()) ∧
      s' = (s'.1, s.2) := by
  have hv := RunsTo.vrun h
  rw [denote_instr_store n dt ve e anns md va] at hv
  have hv1 := TauTo.ret_of (Equiv.Sim.AtomF3.VRun_atomT3 (VRunner (mcfg_ctx F) Unit) _ ve _ s w hw) hv
  have hv2 := TauTo.ret_of (VRun_atom (VRunner (mcfg_ctx F) Unit) _ e _ s _ ha) hv1
  simp only [VRunner] at hv2
  rw [hal] at hv2
  simp only [EOU_to_itree, ITree.pure_eq, bind_ret_l] at hv2
  rw [storeV_ne md dt _ w (by intro h; cases h), store_eq, bind_vis, VRun_mem_gen] at hv2
  obtain ⟨⟨σ', u⟩, hm, hk⟩ := RunHypF3Reach.TauTo_bind_ret_inv hv2
  have hm' : memM_interp (E := MCFGEbot) (handle_memoryM (Store dt (DVALUE_Base (DVALUE_Pointer p)) w)) s.1 = Ret (σ', u) := by
    rw [Equiv.Ops.memM_interp_eq_runMemE] at hm ⊢
    revert hm
    cases Equiv.Ops.runMemE (handle_memoryM (Store dt (DVALUE_Base (DVALUE_Pointer p)) w)) s.1 with
    | raise_ret x => intro hm; simp only [EOU_to_itree, ITree.pure_eq] at hm ⊢; rw [TauTo.ret_ret hm]
    | raise_ub m =>
      intro hm; obtain ⟨X, e, k, he⟩ := Equiv.Whole.GlueExamples.raiseUB_vis (T := state × Unit) m
      simp only [EOU_to_itree] at hm; rw [he] at hm; exact (TauTo.not_vis_ret hm).elim
    | raise_oom m => intro hm; simp only [EOU_to_itree, raiseOOM, Vellvm.Utils.ITreeUtil.trigger_cast', ITree.trigger, bind_vis] at hm; exact (TauTo.not_vis_ret hm).elim
    | raise_error m => intro hm; simp only [EOU_to_itree, raise, Vellvm.Utils.ITreeUtil.trigger_cast', ITree.trigger, bind_vis] at hm; exact (TauTo.not_vis_ret hm).elim
  simp only [bind_ret_l] at hk
  rw [VRun_ret] at hk
  have := Equiv.Whole.GlueExamples.TauTo_ret_det hk (.tau (.tau (.tau (.refl _))))
  simp only [Prod.mk.injEq] at this
  obtain ⟨rfl, -⟩ := this
  exact ⟨hm', rfl⟩

/-! ## Multi-index `getelementptr` -/

open Vellvm.Semantics.Operations.Gep in
/-- **A `gep_steps` result checked by `decide`**: every index non-negative and small, every stride
non-negative, every partial offset in `[0, size]`, the object test `gepInObject` passes from offset
0, and the total offset is `off`. -/
def gepChk (size : Nat) (off : Int) : EOUP (List (Z × Z)) → Bool
  | raise_ret (some steps) =>
      steps.all (fun s => 0 ≤ s.1.toInt && s.1.toInt < 2 ^ 62 && 0 ≤ s.2.toInt) &&
      (List.range (steps.length + 1)).all (fun j => 0 ≤ Equiv.Ops.vsum (steps.take j) &&
        Equiv.Ops.vsum (steps.take j) ≤ size) &&
      gepInObject false false 0 size steps && Equiv.Ops.vsum steps == off
  | _ => false

theorem gepChk_spec {size : Nat} {off : Int} {r : EOUP (List (Z × Z))} (h : gepChk size off r = true) :
    ∃ steps, r = raise_ret (some steps) ∧
      (∀ s ∈ steps, 0 ≤ s.1.toInt ∧ s.1.toInt < 2 ^ 62 ∧ 0 ≤ s.2.toInt) ∧
      (∀ j ≤ steps.length, 0 ≤ Equiv.Ops.vsum (steps.take j) ∧ Equiv.Ops.vsum (steps.take j) ≤ size) ∧
      gepInObject false false 0 size steps = true ∧ Equiv.Ops.vsum steps = off := by
  match r, h with
  | raise_ret (some steps), h =>
    simp only [gepChk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, beq_iff_eq,
      List.mem_range] at h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
    refine ⟨steps, rfl, fun s hs => ?_, fun j hj => h2 j (by omega), h3, h4⟩
    have := h1 s hs; exact ⟨this.1.1, this.1.2, this.2⟩

theorem vsum_take_len (steps : List (Z × Z)) : Equiv.Ops.vsum (steps.take steps.length) = Equiv.Ops.vsum steps := by
  rw [List.take_length]

open Vellvm.Semantics.Operations.Gep in
/-- **An N-index `gep`** (no `nuw`) from a nonzero address, as checked by `gepChk`. -/
theorem gepN (fl : gep_flags) (t : dtyp) (vs : List dvalue) (size : Nat) (off : Int) (addr : Z) (pr : _)
    (hst : gepChk size off (gep_steps t vs) = true) (hnuw : fl.gep_nuw = false)
    (ht : gep_trunc_violated fl vs = false)
    (h0 : 0 < addr.toInt) (h1 : addr.toInt + size < 2 ^ 62) :
    ∃ a', a'.toInt = addr.toInt + off ∧
      eval_gep fl t (DVALUE_Base (DVALUE_Pointer (addr, pr))) vs =
        raise_ret (DVALUE_Base (DVALUE_Pointer (a', pr))) := by
  obtain ⟨steps, hst', hs, hp, -, hoff⟩ := gepChk_spec hst
  have e := Equiv.Ops.eval_gep_steps fl t (addr, pr) vs _ hst'
  have ham : addr % Z.pow 2 gep_index_bits = addr := by
    apply Equiv.Bridge.Num.Z_toInt_inj
    have e : addr % Z.pow 2 gep_index_bits = Z.modulo addr (Z.pow 2 gep_index_bits) := rfl
    rw [e, Equiv.Bridge.Num.Z_modulo_toInt_of_nonneg _ _ (by rw [Equiv.Ops.pow64_toInt']; omega), Equiv.Ops.pow64_toInt']
    exact Int.emod_eq_of_lt (by omega) (by omega)
  have hp' : ∀ j ≤ steps.length, (0:Int) ≤ (0 : Z).toInt + Equiv.Ops.vsum (steps.take j) ∧
      (0 : Z).toInt + Equiv.Ops.vsum (steps.take j) ≤ (size : Int) := by
    intro j hj; have := hp j hj; have : (0:Z).toInt = 0 := rfl; omega
  have hnusw := Equiv.Ops.nusw_ok_true steps addr 0 0 size
    (fun s hs' => by have := hs s hs'; omega) hp' (by omega) (by omega) (by omega) (by omega) (by omega)
  have hviol : gep_flags_violated fl addr steps = false := by
    have hne : Z.eqb addr 0 = false := by
      rw [Equiv.Bridge.Num.Z_eqb_toInt]; simp only [beq_eq_false_iff_ne]; show addr.toInt ≠ 0; omega
    simp only [gep_flags_violated, ham, hnusw, hnuw, hne, Bool.not_true, Bool.and_false, Bool.or_false,
      Bool.false_and, Bool.false_or]
  rw [hviol, ht] at e
  refine ⟨_, ?_, e⟩
  show (addr + gep_offset steps).toInt = _
  rw [Z.toInt_add', Equiv.Ops.gep_offset_toInt, hoff]

open Vellvm.Semantics.Operations.Gep in
/-- **The N-index `gep` step** `%dst = getelementptr fl t, ptr %src, idxs` for constant indices. -/
theorem gepN_step (F : FTab) (dst src : raw_id) (fl : gep_flags) (t : dtyp) (idxs : List (dtyp × exp dtyp))
    (md : List (metadata dtyp)) (va : Option _) (s : FusedS) (vs : List dvalue)
    (hc : Equiv.Sim.AtomF3.atomValT3L (locals s) idxs = some vs) (size : Nat) (off : Int)
    (hst : gepChk size off (gep_steps t vs) = true) (hnuw : fl.gep_nuw = false)
    (ht : gep_trunc_violated fl vs = false)
    (a : Z) (pr : _) (hx : Maps.lookup src (locals s) = some (DVALUE_Base (DVALUE_Pointer (a, pr))))
    (h0 : 0 < a.toInt) (h1 : a.toInt + size < 2 ^ 62) :
    ∃ a', a'.toInt = a.toInt + off ∧
      RunsTo F (denote_instr ((IId dst, INSTR_Op (OP_GetElementPtr fl t (DTYPE_Base DTYPE_Pointer, EXP_Ident (ID_Local src)) idxs)), md) va) s ()
        (withLocals s (Maps.add dst (DVALUE_Base (DVALUE_Pointer (a', pr))) (locals s))) := by
  obtain ⟨a', ha', hg⟩ := gepN fl t vs size off a pr hst hnuw ht h0 h1
  refine ⟨a', ha', ?_⟩
  intro T O r _ kk
  rw [denote_instr_op, bind_bind, denote_exp'_gep, bind_bind]
  refine (VRun_atom r (some (DTYPE_Base DTYPE_Pointer)) (EXP_Ident (ID_Local src)) _ s _ hx).trans ?_
  simp only [ITree.bind_eq, bind_bind]
  refine (Equiv.Sim.AtomF3.VRun_atomT3L r idxs _ s vs hc).trans ?_
  rw [hg, VRun_EOU_ret, lwrite_eq, bind_vis]
  refine (r.write _ _ _ s).trans (.of_eq ?_)
  simp only [bind_ret_l]

theorem atomValT3L_zip {l : Vellvm.Semantics.Handlers.Local.local_env} :
    ∀ {es : List (dtyp × exp dtyp)} {vs : List dvalue}, Equiv.Sim.AtomF3.atomValT3L l es = some vs →
      es.length = vs.length ∧ ∀ ie w, (ie, w) ∈ es.zip vs → Equiv.Sim.AtomF3.atomValT3 l (some ie.1) ie.2 = some w
  | [], vs, h => by simp only [Equiv.Sim.AtomF3.atomValT3L, Option.some.injEq] at h; subst h; simp
  | (t, e) :: es, vs, h => by
    rw [Equiv.Sim.AtomF3.atomValT3L] at h
    split at h
    · rename_i v vs' hv hvs
      cases h
      obtain ⟨hl, hz⟩ := atomValT3L_zip hvs
      refine ⟨by simp [hl], ?_⟩
      intro ie w hm
      simp only [List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at hm
      rcases hm with ⟨rfl, rfl⟩ | hm
      · exact hv
      · exact hz ie w hm
    · cases h

theorem evalL_det {F : FTab} {s : FusedS} :
    ∀ {es : List (dtyp × exp dtyp)} {vs vs' : List dvalue}, Equiv.Sim.AtomF3.atomValT3L (locals s) es = some vs →
      es.length = vs'.length → (∀ ie w, (ie, w) ∈ es.zip vs' → EvalTo F (some ie.1) ie.2 s w) → vs' = vs := by
  intro es vs vs' h hlen hev
  obtain ⟨hl, hz⟩ := atomValT3L_zip h
  induction es generalizing vs vs' with
  | nil => cases vs <;> cases vs' <;> simp_all
  | cons ie es ih =>
    obtain _ | ⟨w, vs⟩ := vs; · simp at hl
    obtain _ | ⟨w', vs'⟩ := vs'; · simp at hlen
    have hw : EvalTo F (some ie.1) ie.2 s w := fun r _ k =>
      Equiv.Sim.AtomF3.VRun_atomT3 r _ _ k _ _ (hz ie w (by simp))
    have e1 := EvalTo.det hw (hev ie w' (by simp))
    subst e1
    have htl : Equiv.Sim.AtomF3.atomValT3L (locals s) es = some vs := by
      rw [Equiv.Sim.AtomF3.atomValT3L] at h
      split at h
      · rename_i v vs2 hv hvs; cases h; exact hvs
      · cases h
    have := ih (vs := vs) (vs' := vs') htl (by simpa using hlen) (fun ie w h => hev ie w (by simp [h]))
      (by simpa using hl) (fun ie w h => hz ie w (by simp [h]))
    rw [this]

open Vellvm.Semantics.Operations.Gep in
/-- **That N-index `gep` is not `Bad`** when its base is the start of its logged allocation and
`gepChk` passes at the logged size. -/
theorem gepN_ok {F : FTab} {x : VPos} {dst src : raw_id} {fl : gep_flags} {t : dtyp}
    {idxs : List (dtyp × exp dtyp)} {md : List (metadata dtyp)} {cd : code dtyp} {vs : List dvalue}
    (h : x.top.code = ((IId dst, INSTR_Op (OP_GetElementPtr fl t (DTYPE_Base DTYPE_Pointer, EXP_Ident (ID_Local src)) idxs)), md) :: cd)
    (hc : Equiv.Sim.AtomF3.atomValT3L (locals x.st) idxs = some vs) (off : Int)
    (a : Z) (aid : N) (le : LogE)
    (hst : gepChk le.size.toNat off (gep_steps t vs) = true) (hnuw : fl.gep_nuw = false)
    (hx : Maps.lookup src (locals x.st) = some (DVALUE_Base (DVALUE_Pointer (a, some [aid]))))
    (hlog : x.log aid = some le) (hbase : le.base = a) : ¬ Bad F x := by
  have hacc : headAccess x = none := by unfold headAccess; rw [h]
  have hev : EvalTo F (some (DTYPE_Base DTYPE_Pointer)) (EXP_Ident (ID_Local src)) x.st
      (DVALUE_Base (DVALUE_Pointer (a, some [aid]))) := fun r _ k => VRun_atom r _ _ k _ _ hx
  rintro (hb | hb | hb | hb)
  · exact not_badAccess_of_none hacc hb
  · rcases hb with ⟨id, fl', t', du, e, idxs', md', c', v, vs', b, aid', le', steps, h', -, he, hp, hle, hlen, hidx, hst', hin'⟩ |
        ⟨id, fl', t', du, e, idxs', md', c', b, vs', steps, h', -, he, -⟩
    · rw [h] at h'; cases h'
      cases EvalTo.det hev he
      cases hp
      have hle' : x.log aid = some le' := hle
      rw [hlog] at hle'; cases hle'
      cases evalL_det hc hlen hidx
      obtain ⟨steps', hs', -, -, hin, -⟩ := gepChk_spec hst
      rw [hs'] at hst'; cases hst'
      subst hbase
      rw [hnuw, Int.sub_self] at hin'
      revert hin' hin
      unfold gepInObject
      generalize (vs.all fun w => gep_index w == some 0) = bz
      cases bz <;> simp
    · rw [h] at h'; cases h'
      have e := EvalTo.det hev he
      simp [Equiv.Ops.vptr] at e
      have e2 := congrArg Prod.snd e
      injection e2 with e3
      cases e3
  · exact not_badAlign_of_none hacc hb
  · exact not_badBound_of_head h (by intros; simp) hb


/-! ## Shared steps: preferred-alignment `alloca`, F2 operations -/

open Vellvm.Semantics.Interfaces.Provenance (next_provenance) in
/-- Vellvm's `alloca dt` (non-void) without an alignment annotation: Vellvm uses `dt`'s preferred
alignment. -/
theorem alloca_pref (dt : dtyp) (σ : state)
    (hv : dtyp_eqb dt (DTYPE_Base DTYPE_Void) = false) :
    memM_interp (E := MCFGEbot) (handle_memoryM (Alloca dt 1 none)) σ =
      Ret (Equiv.Bridge.VState.allocStack { state_memory_stack := σ.state_memory_stack, state_provenance := next_provenance σ.state_provenance }
          (next_provenance σ.state_provenance) (next_key_with_alignment σ.state_memory_stack.Memory_stack_memory
            (Vellvm.Semantics.Interfaces.Sizeof.dtyp_alignment dt).preferred_alignment)
          (Vellvm.Utils.ListUtil.concat_acc (Vellvm.Utils.ListUtil.repeatN 1 (generate_poison_bytes dt))),
        DVALUE_Base (DVALUE_Pointer (next_key_with_alignment σ.state_memory_stack.Memory_stack_memory
          (Vellvm.Semantics.Interfaces.Sizeof.dtyp_alignment dt).preferred_alignment,
          some [next_provenance σ.state_provenance]))) := by
  rw [Equiv.Ops.memM_interp_eq_runMemE, Equiv.Ops.AllocaAux.alloca_run _ _ _ _ hv]
  rfl

theorem nk4_le {A : Type} (mem : Vellvm.Utils.IntMaps.IM.t A)
    (hk : ∀ k, Vellvm.Utils.IntMaps.IM.find k mem ≠ none → k.toInt < 64) :
    (next_key_with_alignment mem 4).toInt ≤ 68 := by
  have := Equiv.Ops.EntryBound.nextKey_le mem 4 4 (by decide) (by intro k h; have := hk k h; push_cast; omega)
  have h4 : (4 : N).toNat = 4 := rfl
  rw [h4] at this; push_cast at this; omega

/-- **An F2 operation step** (`opVal2`: aggregate and element operations too). -/
theorem op2_run (F : FTab) (id : raw_id) (op : exp dtyp) (md : List (metadata dtyp)) (va : Option _) (s : FusedS) (v : dvalue)
    (h : Equiv.Sim.InstrF2.opVal2 (locals s) op = some (raise_ret v)) :
    RunsTo F (denote_instr ((IId id, INSTR_Op op), md) va) s () (withLocals s (Maps.add id v (locals s))) := by
  intro T O r _ k
  rw [denote_instr_op, bind_bind]
  refine (Equiv.Sim.InstrF2.VRun_op2 r op _ s _ h).trans ?_
  rw [VRun_EOU_ret, bind_bind, lwrite_eq, bind_vis]
  refine (r.write _ _ _ s).trans (.of_eq ?_)
  simp only [bind_ret_l]

/-! ## `array_gep.ll` -/

namespace Equiv.Whole.RunHypF3Agg
open Equiv.Whole.RunHypF3Pairs Equiv.Examples.P3dF3
open Equiv.Whole.RunHypF3Flags23 (quiet_head)

def agDf : definition dtyp (cfg dtyp) := F3_array_gepV.m_definitions[0]!
def agB0 : block dtyp := (blks (df_instrs agDf))[0]!
set_option maxRecDepth 10000 in
theorem ag_defs : F3_array_gepV.m_definitions = [agDf] := by unfold agDf F3_array_gepV; rfl
theorem ag_decls : F3_array_gepV.m_declarations = [] := by decide +kernel
theorem ag_globals : F3_array_gepV.m_globals = [] := by decide +kernel

abbrev aI : raw_id := Name (string% "a")
abbrev a4i32 : dtyp := DTYPE_Array false 4 i32
abbrev cI (c : Decimal.uint) : exp dtyp := EXP_Integer (Number.IntDecimal (Decimal.Pos c))
abbrev arr1234 : exp dtyp := EXP_Array [(i32, cI Decimal.Nil.D1), (i32, cI Decimal.Nil.D2),
  (i32, cI Decimal.Nil.D3), (i32, cI Decimal.Nil.D4)]
abbrev idxs02 : List (dtyp × exp dtyp) := [(i64, cI Decimal.Nil.D0), (i64, cI Decimal.Nil.D2)]
abbrev opQag : exp dtyp := OP_GetElementPtr flIb a4i32 (RunHypF3Pairs.ptrT, pE) idxs02
abbrev opYag : exp dtyp := OP_ExtractValue (a4i32, EXP_Ident (ID_Local aI)) [Number.IntDecimal (Decimal.Pos Decimal.Nil.D2)]
abbrev opRag : exp dtyp := OP_IBinop (ibinop.Add false false) i32 (EXP_Ident (ID_Local xI)) (EXP_Ident (ID_Local yI))

set_option maxRecDepth 10000 in
theorem ag_facts : RM.find (init (df_instrs agDf)) (ocfg_map (blks (df_instrs agDf))) = some agB0 ∧
    (df_args agDf).length = 0 ∧ ∃ mdA mdS mdG mdL mdS2 mdL2 mdY mdR mdT,
    blk_code agB0 = [((IId pId, INSTR_Alloca a4i32 [al8]), mdA),
      ((IVoid 0, INSTR_Store (a4i32, arr1234) (RunHypF3Pairs.ptrT, pE) [al4]), mdS),
      ((IId qI, INSTR_Op opQag), mdG),
      ((IId xI, INSTR_Load i32 (RunHypF3Pairs.ptrT, qE) [al4]), mdL),
      ((IVoid 1, INSTR_Store (i32, cI Decimal.Nil.D0.D3) (RunHypF3Pairs.ptrT, qE) [al4]), mdS2),
      ((IId aI, INSTR_Load a4i32 (RunHypF3Pairs.ptrT, pE) [al4]), mdL2),
      ((IId yI, INSTR_Op opYag), mdY),
      ((IId rI, INSTR_Op opRag), mdR)] ∧
    blk_term agB0 = ((IVoid 2, TERM_Ret (i32, EXP_Ident (ID_Local rI))), mdT) ∧
    loadMdNone mdL = true ∧ loadMdNone mdL2 = true :=
  by refine ⟨rfl, rfl, _, _, _, _, _, _, _, _, _, rfl, rfl, ?_, ?_⟩ <;> rfl

def dvI64 (c : Decimal.uint) : dvalue := DVALUE_Base (DVALUE_I 64 (Vellvm.Semantics.VellvmIntegers.repr
  (Vellvm.Semantics.Attributes.denote_int_syntax (Number.IntDecimal (Decimal.Pos c)))))
def vs02 : List dvalue := [dvI64 Decimal.Nil.D0, dvI64 Decimal.Nil.D2]
theorem atom_vs02 (l : Vellvm.Semantics.Handlers.Local.local_env) :
    Equiv.Sim.AtomF3.atomValT3L l idxs02 = some vs02 := rfl

/-- The log entry of an `alloca [4 x i32], align 8` at `addr`. -/
def leA16 (addr : Z) : LogE :=
  ⟨addr, 1 * Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp a4i32, declAlign a4i32 [al8]⟩

open Equiv.Whole.RunHypF3frExamples (loadAlignMsg) in
open Equiv.Sim.InstrF3 (storeAlignMsg) in
/-- **`RunHypF3` holds on `array_gep.ll`** at every position `Reach` admits. -/
theorem runHypF3_array_gep : GlueF3.RunHypF3 F3_array_gepP := by
  have key : ∀ F x, Reach F3_array_gepP F x → ¬ Bad F x := by
    intro F x hx
    obtain ⟨fv, a, s0, x0, -, hVE, hs, hpin, hpa⟩ := hx
    rw [lower_F3_array_gep] at hVE hs hpin
    obtain ⟨hfind, hlen, mdA, mdS, mdG, mdL, mdS2, mdL2, mdY, mdR, mdT, hcode, hterm, hmdL, hmdL2⟩ := ag_facts
    obtain ⟨va, s, rfl, hkeys, hlive⟩ := main0_entry ag_defs ag_decls ag_globals hfind hlen hVE hpin hpa
    have ss16 : (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp a4i32).toNat = 16 := by
      decide +kernel
    have ss4 : (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp i32).toNat = 4 := by
      decide +kernel
    -- the alloca
    have hAl := alloca_al a4i32 8 s.1 rfl
    generalize haddr : next_key_with_alignment s.1.state_memory_stack.Memory_stack_memory 8 = addr at hAl
    have hpos : 0 < addr.toInt := haddr ▸ Equiv.Sim.VMainF1.next_key_pos _ _
    have h72 : addr.toInt ≤ 72 := haddr ▸ nk8_le _ hkeys
    have hdvd : (8:Int) ∣ addr.toInt := haddr ▸ RunHypF3frExamples.nk_dvd8 _
    generalize haid : Vellvm.Semantics.Interfaces.Provenance.next_provenance s.1.state_provenance = aid at hAl
    generalize hσ1 : Equiv.Bridge.VState.allocStack _ aid addr
      (Vellvm.Utils.ListUtil.concat_acc (Vellvm.Utils.ListUtil.repeatN 1 (generate_poison_bytes a4i32))) = σ1 at hAl
    let pv : dvalue := DVALUE_Base (DVALUE_Pointer (addr, some [aid]))
    let s1 := withLocals (σ1, s.2) (Maps.add pId pv (locals s))
    have hrunA : ∀ va, RunsTo F (denote_instr ((IId pId, INSTR_Alloca a4i32 [al8]), mdA) va) s () s1 :=
      fun va => alloca_step F pId a4i32 [al8] mdA va rfl s σ1 pv hAl
    have hlp : Maps.lookup pId (locals s1) = some pv := RMLaw.lookup_add_eq _ _ _
    have hc0 : (entryFrm agDf agB0 (some va)).code = ((IId pId, INSTR_Alloca a4i32 [al8]), mdA) ::
        [((IVoid 0, INSTR_Store (a4i32, arr1234) (RunHypF3Pairs.ptrT, pE) [al4]), mdS),
         ((IId qI, INSTR_Op opQag), mdG),
         ((IId RunHypF3Pairs.xI, INSTR_Load i32 (RunHypF3Pairs.ptrT, qE) [al4]), mdL),
         ((IVoid 1, INSTR_Store (i32, cI Decimal.Nil.D0.D3) (RunHypF3Pairs.ptrT, qE) [al4]), mdS2),
         ((IId aI, INSTR_Load a4i32 (RunHypF3Pairs.ptrT, pE) [al4]), mdL2),
         ((IId yI, INSTR_Op opYag), mdY),
         ((IId rI, INSTR_Op opRag), mdR)] := hcode
    -- position 0: the alloca
    cases hs with
    | refl =>
      refine alloca_ok hc0 rfl ?_
      have ha : nextAddr s.1 8 ≤ 72 := by
        unfold nextAddr; rw [show N.ofNat 8 = (8 : N) from rfl, haddr]; exact h72
      rw [ss16, show (declAlign a4i32 [al8]).toNat = 8 by decide +kernel]
      show AllocOk (vlive s.1) 16 8 (nextAddr s.1 8)
      unfold AllocOk BV Equiv.Ops.PlaceOk.B; omega
    | step h1 hs =>
    obtain ⟨s1', log1, rfl, hr1, hl1⟩ := vstep_instr_inv hc0 rfl h1.1
    cases (RunsTo.det hr1 (hrunA _)).2
    have hlog1 : log1 aid = some (leA16 addr) := by
      obtain ⟨n, v, base, aid', hn, hv, hp, rfl⟩ := hl1
      have hn1 : n = 1 := hn
      subst hn1
      rw [hlp] at hv; cases hv; cases hp
      simp [leA16]
    have hsz : (leA16 addr).size.toNat = 16 := by simp only [leA16]; decide +kernel
    have hal4 : ∀ (b : Z) msg, (4:Int) ∣ b.toInt →
        Vellvm.Semantics.Attributes.assert_alignment (DVALUE_Base (DVALUE_Pointer (b, some [aid]))) [al4] msg = raise_ret () :=
      fun b msg h => halK b _ _ 4 rfl (by simpa using h) msg
    -- position 1: the aggregate store
    cases hs with
    | refl =>
      exact access_bad_ok addr aid (leA16 addr) rfl hlp hlog1 (by omega)
        (by rw [ss16]; omega) (by rw [ss16, hsz]; simp only [leA16, Int.sub_self]; decide +kernel)
        (by simp only [leA16, Int.sub_self]; exact ⟨by decide +kernel, Int.dvd_zero _⟩)
    | step h2 hs =>
    obtain ⟨s2, log2, rfl, hr2, hl2⟩ := vstep_instr_inv rfl rfl h2.1
    have hlog2 : log2 = _ := hl2
    subst hlog2
    obtain ⟨w0, hw0⟩ : ∃ w, Equiv.Sim.AtomF3.atomValT3 (locals s1) (some a4i32) arr1234 = some w := ⟨_, rfl⟩
    obtain ⟨-, hs2⟩ := store_inv hw0 (e := pE) hlp (hal4 addr _ (Int.dvd_trans (by decide) hdvd)) hr2
    have hlp2 : Maps.lookup pId (locals s2) = some pv := by rw [hs2]; exact hlp
    -- position 2: the gep
    have hchk : gepChk 16 8 (Vellvm.Semantics.Operations.Gep.gep_steps a4i32 vs02) = true := by decide +kernel
    obtain ⟨a', ha', hrunG⟩ := gepN_step F qI pId flIb a4i32 idxs02 mdG (some va) s2 vs02 (atom_vs02 _) 16 8 hchk rfl
      (by decide +kernel) addr (some [aid]) hlp2 hpos (by omega)
    cases hs with
    | refl =>
      exact gepN_ok rfl (atom_vs02 _) 8 addr aid (leA16 addr) (by rw [hsz]; exact hchk) rfl hlp2 hlog1 rfl
    | step h3 hs =>
    obtain ⟨s3', log3, rfl, hr3, hl3⟩ := vstep_instr_inv rfl rfl h3.1
    cases (RunsTo.det hr3 hrunG).2
    have hlog3 : log3 = _ := hl3
    subst hlog3
    generalize hs3 : withLocals s2 _ = s3 at hs
    have hq3 : Maps.lookup qI (locals s3) = some (DVALUE_Base (DVALUE_Pointer (a', some [aid]))) := by
      rw [← hs3]; exact RMLaw.lookup_add_eq _ _ _
    have hp3 : Maps.lookup pId (locals s3) = some pv := by
      rw [← hs3, locals_withLocals, RMLaw.lookup_add_ne _ _ (by decide)]; exact hlp2
    have hoff : a'.toInt - addr.toInt = 8 := by omega
    have hd4 : (4:Int) ∣ a'.toInt := by omega
    -- position 3: the load of `%q`
    cases hs with
    | refl =>
      exact access_bad_ok a' aid (leA16 addr) rfl hq3 hlog1 (by omega)
        (by rw [ss4]; omega) (by rw [ss4, hsz]; simp only [leA16, hoff]; decide +kernel)
        (by simp only [leA16, hoff]; exact ⟨by decide +kernel, by decide +kernel⟩)
    | step h4 hs =>
    obtain ⟨s4, log4, rfl, hr4, hl4⟩ := vstep_instr_inv rfl rfl h4.1
    have hlog4 : log4 = _ := hl4
    subst hlog4
    obtain ⟨σ4, v4, -, hs4⟩ := load_inv (e := qE) hmdL hq3 (hal4 a' _ hd4) hr4
    subst hs4
    have hq4 : Maps.lookup qI (locals (withLocals (σ4, s3.2) (Maps.add RunHypF3Pairs.xI v4 (locals s3)))) =
        some (DVALUE_Base (DVALUE_Pointer (a', some [aid]))) := by
      rw [locals_withLocals, RMLaw.lookup_add_ne _ _ (by decide)]; exact hq3
    have hp4 : Maps.lookup pId (locals (withLocals (σ4, s3.2) (Maps.add RunHypF3Pairs.xI v4 (locals s3)))) = some pv := by
      rw [locals_withLocals, RMLaw.lookup_add_ne _ _ (by decide)]; exact hp3
    generalize withLocals (σ4, s3.2) (Maps.add RunHypF3Pairs.xI v4 (locals s3)) = s4 at hq4 hp4 hs
    -- position 4: the store through `%q`
    cases hs with
    | refl =>
      exact access_bad_ok a' aid (leA16 addr) rfl hq4 hlog1 (by omega)
        (by rw [ss4]; omega) (by rw [ss4, hsz]; simp only [leA16, hoff]; decide +kernel)
        (by simp only [leA16, hoff]; exact ⟨by decide +kernel, by decide +kernel⟩)
    | step h5 hs =>
    obtain ⟨s5, log5, rfl, hr5, hl5⟩ := vstep_instr_inv rfl rfl h5.1
    have hlog5 : log5 = _ := hl5
    subst hlog5
    obtain ⟨w1, hw1⟩ : ∃ w, Equiv.Sim.AtomF3.atomValT3 (locals s4) (some i32) (cI Decimal.Nil.D0.D3) = some w := ⟨_, rfl⟩
    obtain ⟨-, hs5⟩ := store_inv hw1 (e := qE) hq4 (hal4 a' _ hd4) hr5
    have hp5 : Maps.lookup pId (locals s5) = some pv := by rw [hs5]; exact hp4
    -- position 5: the aggregate load of `%p`
    cases hs with
    | refl =>
      exact access_bad_ok addr aid (leA16 addr) rfl hp5 hlog1 (by omega)
        (by rw [ss16]; omega) (by rw [ss16, hsz]; simp only [leA16, Int.sub_self]; decide +kernel)
        (by simp only [leA16, Int.sub_self]; exact ⟨by decide +kernel, Int.dvd_zero _⟩)
    | step h6 hs =>
    obtain ⟨s6, log6, rfl, -, -⟩ := vstep_instr_inv rfl rfl h6.1
    -- positions 6, 7: the extractvalue and the add
    cases hs with
    | refl => exact quiet_head rfl rfl
    | step h7 hs =>
    obtain ⟨s7, log7, rfl, -, -⟩ := vstep_instr_inv rfl rfl h7.1
    cases hs with
    | refl => exact quiet_head rfl rfl
    | step h8 hs =>
    obtain ⟨s8, log8, rfl, -, -⟩ := vstep_instr_inv rfl rfl h8.1
    -- position 8: the `ret`; no further step
    cases hs with
    | refl => exact not_bad_of_quiet (fun i c h => by cases h)
    | step h9 _ => exact absurd h9.1 (vstep_ret_nil rfl _ _ _ _ hterm)
  exact ⟨fun F x hx hb => key F x hx (.inl hb), fun F x hx hb => key F x hx (.inr (.inl hb)),
    fun F x hx hb => key F x hx (.inr (.inr (.inl hb))), fun F x hx hb => key F x hx (.inr (.inr (.inr hb)))⟩

/-! ## `vec_mem.ll` -/

def vmDf : definition dtyp (cfg dtyp) := F3_vec_memV.m_definitions[0]!
def vmB0 : block dtyp := (blks (df_instrs vmDf))[0]!
set_option maxRecDepth 10000 in
theorem vm_defs : F3_vec_memV.m_definitions = [vmDf] := by unfold vmDf F3_vec_memV; rfl
theorem vm_decls : F3_vec_memV.m_declarations = [] := by decide +kernel
theorem vm_globals : F3_vec_memV.m_globals = [] := by decide +kernel

abbrev vI : raw_id := Name (string% "v")
abbrev v4i32 : dtyp := DTYPE_Array true 4 i32
abbrev vec1234 : exp dtyp := EXP_Vector [(i32, cI Decimal.Nil.D1), (i32, cI Decimal.Nil.D2),
  (i32, cI Decimal.Nil.D3), (i32, cI Decimal.Nil.D4)]
abbrev idxs3 : List (dtyp × exp dtyp) := [(i64, cI Decimal.Nil.D3)]
abbrev opQvm : exp dtyp := OP_GetElementPtr flIb i32 (RunHypF3Pairs.ptrT, pE) idxs3
abbrev opYvm : exp dtyp := OP_ExtractElement (v4i32, EXP_Ident (ID_Local vI)) (i32, cI Decimal.Nil.D1)
abbrev opRvm : exp dtyp := OP_IBinop (ibinop.Mul false false) i32 (EXP_Ident (ID_Local RunHypF3Pairs.xI)) (EXP_Ident (ID_Local yI))

def vs3 : List dvalue := [dvI64 Decimal.Nil.D3]
theorem atom_vs3 (l : Vellvm.Semantics.Handlers.Local.local_env) :
    Equiv.Sim.AtomF3.atomValT3L l idxs3 = some vs3 := rfl

set_option maxRecDepth 10000 in
theorem vm_facts : RM.find (init (df_instrs vmDf)) (ocfg_map (blks (df_instrs vmDf))) = some vmB0 ∧
    (df_args vmDf).length = 0 ∧ ∃ mdA mdS mdG mdL mdL2 mdY mdR mdT,
    blk_code vmB0 = [((IId pId, INSTR_Alloca v4i32 [al8]), mdA),
      ((IVoid 0, INSTR_Store (v4i32, vec1234) (RunHypF3Pairs.ptrT, pE) [al4]), mdS),
      ((IId qI, INSTR_Op opQvm), mdG),
      ((IId RunHypF3Pairs.xI, INSTR_Load i32 (RunHypF3Pairs.ptrT, qE) [al4]), mdL),
      ((IId vI, INSTR_Load v4i32 (RunHypF3Pairs.ptrT, pE) [al4]), mdL2),
      ((IId yI, INSTR_Op opYvm), mdY),
      ((IId rI, INSTR_Op opRvm), mdR)] ∧
    blk_term vmB0 = ((IVoid 1, TERM_Ret (i32, EXP_Ident (ID_Local rI))), mdT) ∧
    loadMdNone mdL = true ∧ loadMdNone mdL2 = true :=
  by refine ⟨rfl, rfl, _, _, _, _, _, _, _, _, rfl, rfl, ?_, ?_⟩ <;> rfl

/-- The log entry of an `alloca <4 x i32>, align 8` at `addr`. -/
def leV16 (addr : Z) : LogE :=
  ⟨addr, 1 * Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp v4i32, declAlign v4i32 [al8]⟩

/-- **`RunHypF3` holds on `vec_mem.ll`** at every position `Reach` admits. -/
theorem runHypF3_vec_mem : GlueF3.RunHypF3 F3_vec_memP := by
  have key : ∀ F x, Reach F3_vec_memP F x → ¬ Bad F x := by
    intro F x hx
    obtain ⟨fv, a, s0, x0, -, hVE, hs, hpin, hpa⟩ := hx
    rw [lower_F3_vec_mem] at hVE hs hpin
    obtain ⟨hfind, hlen, mdA, mdS, mdG, mdL, mdL2, mdY, mdR, mdT, hcode, hterm, hmdL, hmdL2⟩ := vm_facts
    obtain ⟨va, s, rfl, hkeys, hlive⟩ := main0_entry vm_defs vm_decls vm_globals hfind hlen hVE hpin hpa
    have ss16 : (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp v4i32).toNat = 16 := by
      decide +kernel
    have ss4 : (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp i32).toNat = 4 := by
      decide +kernel
    -- the alloca
    have hAl := alloca_al v4i32 8 s.1 rfl
    generalize haddr : next_key_with_alignment s.1.state_memory_stack.Memory_stack_memory 8 = addr at hAl
    have hpos : 0 < addr.toInt := haddr ▸ Equiv.Sim.VMainF1.next_key_pos _ _
    have h72 : addr.toInt ≤ 72 := haddr ▸ nk8_le _ hkeys
    have hdvd : (8:Int) ∣ addr.toInt := haddr ▸ RunHypF3frExamples.nk_dvd8 _
    generalize haid : Vellvm.Semantics.Interfaces.Provenance.next_provenance s.1.state_provenance = aid at hAl
    generalize hσ1 : Equiv.Bridge.VState.allocStack _ aid addr
      (Vellvm.Utils.ListUtil.concat_acc (Vellvm.Utils.ListUtil.repeatN 1 (generate_poison_bytes v4i32))) = σ1 at hAl
    let pv : dvalue := DVALUE_Base (DVALUE_Pointer (addr, some [aid]))
    let s1 := withLocals (σ1, s.2) (Maps.add pId pv (locals s))
    have hrunA : ∀ va, RunsTo F (denote_instr ((IId pId, INSTR_Alloca v4i32 [al8]), mdA) va) s () s1 :=
      fun va => alloca_step F pId v4i32 [al8] mdA va rfl s σ1 pv hAl
    have hlp : Maps.lookup pId (locals s1) = some pv := RMLaw.lookup_add_eq _ _ _
    have hc0 : (entryFrm vmDf vmB0 (some va)).code = ((IId pId, INSTR_Alloca v4i32 [al8]), mdA) ::
        [((IVoid 0, INSTR_Store (v4i32, vec1234) (RunHypF3Pairs.ptrT, pE) [al4]), mdS),
         ((IId qI, INSTR_Op opQvm), mdG),
         ((IId RunHypF3Pairs.xI, INSTR_Load i32 (RunHypF3Pairs.ptrT, qE) [al4]), mdL),
         ((IId vI, INSTR_Load v4i32 (RunHypF3Pairs.ptrT, pE) [al4]), mdL2),
         ((IId yI, INSTR_Op opYvm), mdY),
         ((IId rI, INSTR_Op opRvm), mdR)] := hcode
    -- position 0: the alloca
    cases hs with
    | refl =>
      refine alloca_ok hc0 rfl ?_
      have ha : nextAddr s.1 8 ≤ 72 := by
        unfold nextAddr; rw [show N.ofNat 8 = (8 : N) from rfl, haddr]; exact h72
      rw [ss16, show (declAlign v4i32 [al8]).toNat = 8 by decide +kernel]
      show AllocOk (vlive s.1) 16 8 (nextAddr s.1 8)
      unfold AllocOk BV Equiv.Ops.PlaceOk.B; omega
    | step h1 hs =>
    obtain ⟨s1', log1, rfl, hr1, hl1⟩ := vstep_instr_inv hc0 rfl h1.1
    cases (RunsTo.det hr1 (hrunA _)).2
    have hlog1 : log1 aid = some (leV16 addr) := by
      obtain ⟨n, v, base, aid', hn, hv, hp, rfl⟩ := hl1
      have hn1 : n = 1 := hn
      subst hn1
      rw [hlp] at hv; cases hv; cases hp
      simp [leV16]
    have hsz : (leV16 addr).size.toNat = 16 := by simp only [leV16]; decide +kernel
    have hal4 : ∀ (b : Z) msg, (4:Int) ∣ b.toInt →
        Vellvm.Semantics.Attributes.assert_alignment (DVALUE_Base (DVALUE_Pointer (b, some [aid]))) [al4] msg = raise_ret () :=
      fun b msg h => halK b _ _ 4 rfl (by simpa using h) msg
    -- position 1: the vector store
    cases hs with
    | refl =>
      exact access_bad_ok addr aid (leV16 addr) rfl hlp hlog1 (by omega)
        (by rw [ss16]; omega) (by rw [ss16, hsz]; simp only [leV16, Int.sub_self]; decide +kernel)
        (by simp only [leV16, Int.sub_self]; exact ⟨by decide +kernel, Int.dvd_zero _⟩)
    | step h2 hs =>
    obtain ⟨s2, log2, rfl, hr2, hl2⟩ := vstep_instr_inv rfl rfl h2.1
    have hlog2 : log2 = _ := hl2
    subst hlog2
    obtain ⟨w0, hw0⟩ : ∃ w, Equiv.Sim.AtomF3.atomValT3 (locals s1) (some v4i32) vec1234 = some w := ⟨_, rfl⟩
    obtain ⟨-, hs2⟩ := store_inv hw0 (e := pE) hlp (hal4 addr _ (Int.dvd_trans (by decide) hdvd)) hr2
    have hlp2 : Maps.lookup pId (locals s2) = some pv := by rw [hs2]; exact hlp
    -- position 2: the gep
    have hchk : gepChk 16 12 (Vellvm.Semantics.Operations.Gep.gep_steps i32 vs3) = true := by decide +kernel
    obtain ⟨a', ha', hrunG⟩ := gepN_step F qI pId flIb i32 idxs3 mdG (some va) s2 vs3 (atom_vs3 _) 16 12 hchk rfl
      (by decide +kernel) addr (some [aid]) hlp2 hpos (by omega)
    cases hs with
    | refl =>
      exact gepN_ok rfl (atom_vs3 _) 12 addr aid (leV16 addr) (by rw [hsz]; exact hchk) rfl hlp2 hlog1 rfl
    | step h3 hs =>
    obtain ⟨s3', log3, rfl, hr3, hl3⟩ := vstep_instr_inv rfl rfl h3.1
    cases (RunsTo.det hr3 hrunG).2
    have hlog3 : log3 = _ := hl3
    subst hlog3
    generalize hs3 : withLocals s2 _ = s3 at hs
    have hq3 : Maps.lookup qI (locals s3) = some (DVALUE_Base (DVALUE_Pointer (a', some [aid]))) := by
      rw [← hs3]; exact RMLaw.lookup_add_eq _ _ _
    have hp3 : Maps.lookup pId (locals s3) = some pv := by
      rw [← hs3, locals_withLocals, RMLaw.lookup_add_ne _ _ (by decide)]; exact hlp2
    have hoff : a'.toInt - addr.toInt = 12 := by omega
    have hd4 : (4:Int) ∣ a'.toInt := by omega
    -- position 3: the load of `%q`
    cases hs with
    | refl =>
      exact access_bad_ok a' aid (leV16 addr) rfl hq3 hlog1 (by omega)
        (by rw [ss4]; omega) (by rw [ss4, hsz]; simp only [leV16, hoff]; decide +kernel)
        (by simp only [leV16, hoff]; exact ⟨by decide +kernel, by decide +kernel⟩)
    | step h4 hs =>
    obtain ⟨s4, log4, rfl, hr4, hl4⟩ := vstep_instr_inv rfl rfl h4.1
    have hlog4 : log4 = _ := hl4
    subst hlog4
    obtain ⟨σ4, v4, -, hs4⟩ := load_inv (e := qE) hmdL hq3 (hal4 a' _ hd4) hr4
    subst hs4
    have hp4 : Maps.lookup pId (locals (withLocals (σ4, s3.2) (Maps.add RunHypF3Pairs.xI v4 (locals s3)))) = some pv := by
      rw [locals_withLocals, RMLaw.lookup_add_ne _ _ (by decide)]; exact hp3
    generalize withLocals (σ4, s3.2) (Maps.add RunHypF3Pairs.xI v4 (locals s3)) = s4 at hp4 hs
    -- position 4: the vector load of `%p`
    cases hs with
    | refl =>
      exact access_bad_ok addr aid (leV16 addr) rfl hp4 hlog1 (by omega)
        (by rw [ss16]; omega) (by rw [ss16, hsz]; simp only [leV16, Int.sub_self]; decide +kernel)
        (by simp only [leV16, Int.sub_self]; exact ⟨by decide +kernel, Int.dvd_zero _⟩)
    | step h5 hs =>
    obtain ⟨s5, log5, rfl, -, -⟩ := vstep_instr_inv rfl rfl h5.1
    -- positions 5, 6: the extractelement and the mul
    cases hs with
    | refl => exact quiet_head rfl rfl
    | step h6 hs =>
    obtain ⟨s6, log6, rfl, -, -⟩ := vstep_instr_inv rfl rfl h6.1
    cases hs with
    | refl => exact quiet_head rfl rfl
    | step h7 hs =>
    obtain ⟨s7, log7, rfl, -, -⟩ := vstep_instr_inv rfl rfl h7.1
    -- position 7: the `ret`; no further step
    cases hs with
    | refl => exact not_bad_of_quiet (fun i c h => by cases h)
    | step h8 _ => exact absurd h8.1 (vstep_ret_nil rfl _ _ _ _ hterm)
  exact ⟨fun F x hx hb => key F x hx (.inl hb), fun F x hx hb => key F x hx (.inr (.inl hb)),
    fun F x hx hb => key F x hx (.inr (.inr (.inl hb))), fun F x hx hb => key F x hx (.inr (.inr (.inr hb)))⟩

/-! ## `struct_field.ll` -/

def sfDf : definition dtyp (cfg dtyp) := F3_struct_fieldV.m_definitions[0]!
def sfB0 : block dtyp := (blks (df_instrs sfDf))[0]!
set_option maxRecDepth 10000 in
theorem sf_defs : F3_struct_fieldV.m_definitions = [sfDf] := by unfold sfDf F3_struct_fieldV; rfl
theorem sf_decls : F3_struct_fieldV.m_declarations = [] := by decide +kernel
theorem sf_globals : F3_struct_fieldV.m_globals = [] := by decide +kernel

abbrev f1I : raw_id := Name (string% "f1")
abbrev f2I : raw_id := Name (string% "f2")
abbrev sI : raw_id := Name (string% "s")
abbrev bbI : raw_id := Name (string% "b")
abbrev st3 : dtyp := DTYPE_Struct false [i32, i32, i32]
abbrev idxs01 : List (dtyp × exp dtyp) := [(i32, cI Decimal.Nil.D0), (i32, cI Decimal.Nil.D1)]
abbrev idxs02s : List (dtyp × exp dtyp) := [(i32, cI Decimal.Nil.D0), (i32, cI Decimal.Nil.D2)]
abbrev opF1 : exp dtyp := OP_GetElementPtr flIb st3 (RunHypF3Pairs.ptrT, pE) idxs01
abbrev opF2 : exp dtyp := OP_GetElementPtr flIb st3 (RunHypF3Pairs.ptrT, pE) idxs02s
abbrev f1E : exp dtyp := EXP_Ident (ID_Local f1I)
abbrev f2E : exp dtyp := EXP_Ident (ID_Local f2I)

def dvI32 (c : Decimal.uint) : dvalue := DVALUE_Base (DVALUE_I 32 (Vellvm.Semantics.VellvmIntegers.repr
  (Vellvm.Semantics.Attributes.denote_int_syntax (Number.IntDecimal (Decimal.Pos c)))))
def vs01s : List dvalue := [dvI32 Decimal.Nil.D0, dvI32 Decimal.Nil.D1]
def vs02s : List dvalue := [dvI32 Decimal.Nil.D0, dvI32 Decimal.Nil.D2]
theorem atom_vs01s (l : Vellvm.Semantics.Handlers.Local.local_env) :
    Equiv.Sim.AtomF3.atomValT3L l idxs01 = some vs01s := rfl
theorem atom_vs02s (l : Vellvm.Semantics.Handlers.Local.local_env) :
    Equiv.Sim.AtomF3.atomValT3L l idxs02s = some vs02s := rfl

set_option maxRecDepth 10000 in
theorem sf_facts : RM.find (init (df_instrs sfDf)) (ocfg_map (blks (df_instrs sfDf))) = some sfB0 ∧
    (df_args sfDf).length = 0 ∧ ∃ mdA mdG1 mdS1 mdG2 mdS2 mdL mdX1 mdX2 mdR mdT,
    blk_code sfB0 = [((IId pId, INSTR_Alloca st3 []), mdA),
      ((IId f1I, INSTR_Op opF1), mdG1),
      ((IVoid 0, INSTR_Store (i32, cI Decimal.Nil.D9) (RunHypF3Pairs.ptrT, f1E) [al4]), mdS1),
      ((IId f2I, INSTR_Op opF2), mdG2),
      ((IVoid 1, INSTR_Store (i32, cI Decimal.Nil.D4) (RunHypF3Pairs.ptrT, f2E) [al4]), mdS2),
      ((IId sI, INSTR_Load st3 (RunHypF3Pairs.ptrT, pE) [al4]), mdL),
      ((IId aI, INSTR_Op (OP_ExtractValue (st3, EXP_Ident (ID_Local sI)) [Number.IntDecimal (Decimal.Pos Decimal.Nil.D1)])), mdX1),
      ((IId bbI, INSTR_Op (OP_ExtractValue (st3, EXP_Ident (ID_Local sI)) [Number.IntDecimal (Decimal.Pos Decimal.Nil.D2)])), mdX2),
      ((IId rI, INSTR_Op (OP_IBinop (ibinop.Sub false false) i32 (EXP_Ident (ID_Local aI)) (EXP_Ident (ID_Local bbI)))), mdR)] ∧
    blk_term sfB0 = ((IVoid 2, TERM_Ret (i32, EXP_Ident (ID_Local rI))), mdT) ∧
    loadMdNone mdL = true :=
  by refine ⟨rfl, rfl, _, _, _, _, _, _, _, _, _, _, rfl, rfl, ?_⟩; rfl

/-- The log entry of an `alloca {i32, i32, i32}` (preferred alignment 4) at `addr`. -/
def leS12 (addr : Z) : LogE :=
  ⟨addr, 1 * Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp st3, declAlign st3 []⟩

/-- **`RunHypF3` holds on `struct_field.ll`** at every position `Reach` admits. -/
theorem runHypF3_struct_field : GlueF3.RunHypF3 F3_struct_fieldP := by
  have key : ∀ F x, Reach F3_struct_fieldP F x → ¬ Bad F x := by
    intro F x hx
    obtain ⟨fv, a, s0, x0, -, hVE, hs, hpin, hpa⟩ := hx
    rw [lower_F3_struct_field] at hVE hs hpin
    obtain ⟨hfind, hlen, mdA, mdG1, mdS1, mdG2, mdS2, mdL, mdX1, mdX2, mdR, mdT, hcode, hterm, hmdL⟩ := sf_facts
    obtain ⟨va, s, rfl, hkeys, hlive⟩ := main0_entry sf_defs sf_decls sf_globals hfind hlen hVE hpin hpa
    have ss12 : (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp st3).toNat = 12 := by
      decide +kernel
    have ss4 : (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp i32).toNat = 4 := by
      decide +kernel
    -- the alloca
    have hAl := alloca_pref st3 s.1 rfl
    have hpref : (Vellvm.Semantics.Interfaces.Sizeof.dtyp_alignment st3).preferred_alignment = 4 := by
      decide +kernel
    rw [hpref] at hAl
    generalize haddr : next_key_with_alignment s.1.state_memory_stack.Memory_stack_memory 4 = addr at hAl
    have hpos : 0 < addr.toInt := haddr ▸ Equiv.Sim.VMainF1.next_key_pos _ _
    have h68 : addr.toInt ≤ 68 := haddr ▸ nk4_le _ hkeys
    have hdvd : (4:Int) ∣ addr.toInt := haddr ▸ nk_dvd4 _
    generalize haid : Vellvm.Semantics.Interfaces.Provenance.next_provenance s.1.state_provenance = aid at hAl
    generalize hσ1 : Equiv.Bridge.VState.allocStack _ aid addr
      (Vellvm.Utils.ListUtil.concat_acc (Vellvm.Utils.ListUtil.repeatN 1 (generate_poison_bytes st3))) = σ1 at hAl
    let pv : dvalue := DVALUE_Base (DVALUE_Pointer (addr, some [aid]))
    let s1 := withLocals (σ1, s.2) (Maps.add pId pv (locals s))
    have hrunA : ∀ va, RunsTo F (denote_instr ((IId pId, INSTR_Alloca st3 []), mdA) va) s () s1 :=
      fun va => alloca_step F pId st3 [] mdA va rfl s σ1 pv hAl
    have hlp : Maps.lookup pId (locals s1) = some pv := RMLaw.lookup_add_eq _ _ _
    have hc0 : (entryFrm sfDf sfB0 (some va)).code = ((IId pId, INSTR_Alloca st3 []), mdA) ::
      [((IId f1I, INSTR_Op opF1), mdG1),
      ((IVoid 0, INSTR_Store (i32, cI Decimal.Nil.D9) (RunHypF3Pairs.ptrT, f1E) [al4]), mdS1),
      ((IId f2I, INSTR_Op opF2), mdG2),
      ((IVoid 1, INSTR_Store (i32, cI Decimal.Nil.D4) (RunHypF3Pairs.ptrT, f2E) [al4]), mdS2),
      ((IId sI, INSTR_Load st3 (RunHypF3Pairs.ptrT, pE) [al4]), mdL),
      ((IId aI, INSTR_Op (OP_ExtractValue (st3, EXP_Ident (ID_Local sI)) [Number.IntDecimal (Decimal.Pos Decimal.Nil.D1)])), mdX1),
      ((IId bbI, INSTR_Op (OP_ExtractValue (st3, EXP_Ident (ID_Local sI)) [Number.IntDecimal (Decimal.Pos Decimal.Nil.D2)])), mdX2),
      ((IId rI, INSTR_Op (OP_IBinop (ibinop.Sub false false) i32 (EXP_Ident (ID_Local aI)) (EXP_Ident (ID_Local bbI)))), mdR)] := hcode
    -- position 0: the alloca
    cases hs with
    | refl =>
      refine alloca_ok hc0 rfl ?_
      have ha : nextAddr s.1 4 ≤ 68 := by
        unfold nextAddr; rw [show N.ofNat 4 = (4 : N) from rfl, haddr]; exact h68
      rw [ss12, show (declAlign st3 []).toNat = 4 by decide +kernel]
      show AllocOk (vlive s.1) 12 4 (nextAddr s.1 4)
      unfold AllocOk BV Equiv.Ops.PlaceOk.B; omega
    | step h1 hs =>
    obtain ⟨s1', log1, rfl, hr1, hl1⟩ := vstep_instr_inv hc0 rfl h1.1
    cases (RunsTo.det hr1 (hrunA _)).2
    have hlog1 : log1 aid = some (leS12 addr) := by
      obtain ⟨n, v, base, aid', hn, hv, hp, rfl⟩ := hl1
      have hn1 : n = 1 := hn
      subst hn1
      rw [hlp] at hv; cases hv; cases hp
      simp [leS12]
    have hsz : (leS12 addr).size.toNat = 12 := by simp only [leS12]; decide +kernel
    have hal4 : ∀ (b : Z) msg, (4:Int) ∣ b.toInt →
        Vellvm.Semantics.Attributes.assert_alignment (DVALUE_Base (DVALUE_Pointer (b, some [aid]))) [al4] msg = raise_ret () :=
      fun b msg h => halK b _ _ 4 rfl (by simpa using h) msg
    -- position 1: the gep to field 1
    have hchk1 : gepChk 12 4 (Vellvm.Semantics.Operations.Gep.gep_steps st3 vs01s) = true := by decide +kernel
    obtain ⟨a1, ha1, hrunG1⟩ := gepN_step F f1I pId flIb st3 idxs01 mdG1 (some va) s1 vs01s (atom_vs01s _) 12 4 hchk1 rfl
      (by decide +kernel) addr (some [aid]) hlp hpos (by omega)
    cases hs with
    | refl =>
      exact gepN_ok rfl (atom_vs01s _) 4 addr aid (leS12 addr) (by rw [hsz]; exact hchk1) rfl hlp hlog1 rfl
    | step h2 hs =>
    obtain ⟨s2', log2, rfl, hr2, hl2⟩ := vstep_instr_inv rfl rfl h2.1
    cases (RunsTo.det hr2 hrunG1).2
    have hlog2 : log2 = _ := hl2
    subst hlog2
    generalize hs2 : withLocals s1 _ = s2 at hs
    have hf2 : Maps.lookup f1I (locals s2) = some (DVALUE_Base (DVALUE_Pointer (a1, some [aid]))) := by
      rw [← hs2]; exact RMLaw.lookup_add_eq _ _ _
    have hp2 : Maps.lookup pId (locals s2) = some pv := by
      rw [← hs2, locals_withLocals, RMLaw.lookup_add_ne _ _ (by decide)]; exact hlp
    have hoff1 : a1.toInt - addr.toInt = 4 := by omega
    -- position 2: the store through `%f1`
    cases hs with
    | refl =>
      exact access_bad_ok a1 aid (leS12 addr) rfl hf2 hlog1 (by omega)
        (by rw [ss4]; omega) (by rw [ss4, hsz]; simp only [leS12, hoff1]; decide +kernel)
        (by simp only [leS12, hoff1]; exact ⟨by decide +kernel, by decide +kernel⟩)
    | step h3 hs =>
    obtain ⟨s3, log3, rfl, hr3, hl3⟩ := vstep_instr_inv rfl rfl h3.1
    have hlog3 : log3 = _ := hl3
    subst hlog3
    obtain ⟨w1, hw1⟩ : ∃ w, Equiv.Sim.AtomF3.atomValT3 (locals s2) (some i32) (cI Decimal.Nil.D9) = some w := ⟨_, rfl⟩
    obtain ⟨-, hs3⟩ := store_inv hw1 (e := f1E) hf2 (hal4 a1 _ (by omega)) hr3
    have hp3 : Maps.lookup pId (locals s3) = some pv := by rw [hs3]; exact hp2
    -- position 3: the gep to field 2
    have hchk2 : gepChk 12 8 (Vellvm.Semantics.Operations.Gep.gep_steps st3 vs02s) = true := by decide +kernel
    obtain ⟨a2, ha2, hrunG2⟩ := gepN_step F f2I pId flIb st3 idxs02s mdG2 (some va) s3 vs02s (atom_vs02s _) 12 8 hchk2 rfl
      (by decide +kernel) addr (some [aid]) hp3 hpos (by omega)
    cases hs with
    | refl =>
      exact gepN_ok rfl (atom_vs02s _) 8 addr aid (leS12 addr) (by rw [hsz]; exact hchk2) rfl hp3 hlog1 rfl
    | step h4 hs =>
    obtain ⟨s4', log4, rfl, hr4, hl4⟩ := vstep_instr_inv rfl rfl h4.1
    cases (RunsTo.det hr4 hrunG2).2
    have hlog4 : log4 = _ := hl4
    subst hlog4
    generalize hs4 : withLocals s3 _ = s4 at hs
    have hf4 : Maps.lookup f2I (locals s4) = some (DVALUE_Base (DVALUE_Pointer (a2, some [aid]))) := by
      rw [← hs4]; exact RMLaw.lookup_add_eq _ _ _
    have hp4 : Maps.lookup pId (locals s4) = some pv := by
      rw [← hs4, locals_withLocals, RMLaw.lookup_add_ne _ _ (by decide)]; exact hp3
    have hoff2 : a2.toInt - addr.toInt = 8 := by omega
    -- position 4: the store through `%f2`
    cases hs with
    | refl =>
      exact access_bad_ok a2 aid (leS12 addr) rfl hf4 hlog1 (by omega)
        (by rw [ss4]; omega) (by rw [ss4, hsz]; simp only [leS12, hoff2]; decide +kernel)
        (by simp only [leS12, hoff2]; exact ⟨by decide +kernel, by decide +kernel⟩)
    | step h5 hs =>
    obtain ⟨s5, log5, rfl, hr5, hl5⟩ := vstep_instr_inv rfl rfl h5.1
    have hlog5 : log5 = _ := hl5
    subst hlog5
    obtain ⟨w2, hw2⟩ : ∃ w, Equiv.Sim.AtomF3.atomValT3 (locals s4) (some i32) (cI Decimal.Nil.D4) = some w := ⟨_, rfl⟩
    obtain ⟨-, hs5⟩ := store_inv hw2 (e := f2E) hf4 (hal4 a2 _ (by omega)) hr5
    have hp5 : Maps.lookup pId (locals s5) = some pv := by rw [hs5]; exact hp4
    -- position 5: the struct load of `%p`
    cases hs with
    | refl =>
      exact access_bad_ok addr aid (leS12 addr) rfl hp5 hlog1 (by omega)
        (by rw [ss12]; omega) (by rw [ss12, hsz]; simp only [leS12, Int.sub_self]; decide +kernel)
        (by simp only [leS12, Int.sub_self]; exact ⟨by decide +kernel, Int.dvd_zero _⟩)
    | step h6 hs =>
    obtain ⟨s6, log6, rfl, -, -⟩ := vstep_instr_inv rfl rfl h6.1
    -- positions 6..8: two extractvalues and the sub
    cases hs with
    | refl => exact quiet_head rfl rfl
    | step h7 hs =>
    obtain ⟨s7, log7, rfl, -, -⟩ := vstep_instr_inv rfl rfl h7.1
    cases hs with
    | refl => exact quiet_head rfl rfl
    | step h8 hs =>
    obtain ⟨s8, log8, rfl, -, -⟩ := vstep_instr_inv rfl rfl h8.1
    cases hs with
    | refl => exact quiet_head rfl rfl
    | step h9 hs =>
    obtain ⟨s9, log9, rfl, -, -⟩ := vstep_instr_inv rfl rfl h9.1
    -- position 9: the `ret`; no further step
    cases hs with
    | refl => exact not_bad_of_quiet (fun i c h => by cases h)
    | step h10 _ => exact absurd h10.1 (vstep_ret_nil rfl _ _ _ _ hterm)
  exact ⟨fun F x hx hb => key F x hx (.inl hb), fun F x hx hb => key F x hx (.inr (.inl hb)),
    fun F x hx hb => key F x hx (.inr (.inr (.inl hb))), fun F x hx hb => key F x hx (.inr (.inr (.inr hb)))⟩

/-! ## `struct_roundtrip.ll` -/

def srDf : definition dtyp (cfg dtyp) := F3_struct_roundtripV.m_definitions[0]!
def srB0 : block dtyp := (blks (df_instrs srDf))[0]!
set_option maxRecDepth 10000 in
theorem sr_defs : F3_struct_roundtripV.m_definitions = [srDf] := by unfold srDf F3_struct_roundtripV; rfl
theorem sr_decls : F3_struct_roundtripV.m_declarations = [] := by decide +kernel
theorem sr_globals : F3_struct_roundtripV.m_globals = [] := by decide +kernel

abbrev s0I : raw_id := Name (string% "s0")
abbrev s1I : raw_id := Name (string% "s1")
abbrev st2 : dtyp := DTYPE_Struct false [i32, i32]
abbrev opS0 : exp dtyp := OP_InsertValue (st2, EXP_Undef) (i32, cI Decimal.Nil.D6) [Number.IntDecimal (Decimal.Pos Decimal.Nil.D0)]
abbrev opS1 : exp dtyp := OP_InsertValue (st2, EXP_Ident (ID_Local s0I)) (i32, cI Decimal.Nil.D7) [Number.IntDecimal (Decimal.Pos Decimal.Nil.D1)]

set_option maxRecDepth 10000 in
theorem sr_facts : RM.find (init (df_instrs srDf)) (ocfg_map (blks (df_instrs srDf))) = some srB0 ∧
    (df_args srDf).length = 0 ∧ ∃ mdA mdI0 mdI1 mdS mdL mdX1 mdX2 mdR mdT,
    blk_code srB0 = [((IId pId, INSTR_Alloca st2 []), mdA),
      ((IId s0I, INSTR_Op opS0), mdI0),
      ((IId s1I, INSTR_Op opS1), mdI1),
      ((IVoid 0, INSTR_Store (st2, EXP_Ident (ID_Local s1I)) (RunHypF3Pairs.ptrT, pE) [al4]), mdS),
      ((IId sI, INSTR_Load st2 (RunHypF3Pairs.ptrT, pE) [al4]), mdL),
      ((IId aI, INSTR_Op (OP_ExtractValue (st2, EXP_Ident (ID_Local sI)) [Number.IntDecimal (Decimal.Pos Decimal.Nil.D0)])), mdX1),
      ((IId bbI, INSTR_Op (OP_ExtractValue (st2, EXP_Ident (ID_Local sI)) [Number.IntDecimal (Decimal.Pos Decimal.Nil.D1)])), mdX2),
      ((IId rI, INSTR_Op (OP_IBinop (ibinop.Mul false false) i32 (EXP_Ident (ID_Local aI)) (EXP_Ident (ID_Local bbI)))), mdR)] ∧
    blk_term srB0 = ((IVoid 1, TERM_Ret (i32, EXP_Ident (ID_Local rI))), mdT) ∧
    loadMdNone mdL = true :=
  by refine ⟨rfl, rfl, _, _, _, _, _, _, _, _, _, rfl, rfl, ?_⟩; rfl

/-- `isRet o` holds when `o` is `some (raise_ret _)`. -/
def isRet : Option (EOU dvalue) → Bool
  | some (raise_ret _) => true
  | _ => false

theorem of_isRet {o : Option (EOU dvalue)} (h : isRet o = true) : ∃ v, o = some (raise_ret v) := by
  match o, h with
  | some (raise_ret v), _ => exact ⟨v, rfl⟩

/-- `%s0`'s value does not read the locals. -/
theorem opS0_any (l : Vellvm.Semantics.Handlers.Local.local_env) :
    Equiv.Sim.InstrF2.opVal2 l opS0 = Equiv.Sim.InstrF2.opVal2 (RM.empty) opS0 := by
  simp only [Equiv.Sim.InstrF2.opVal2, Equiv.Sim.InstrF2.atomVal2, atomVal]

/-- `%s1`'s value reads only `%s0`. -/
theorem opS1_any (l : Vellvm.Semantics.Handlers.Local.local_env) (v : dvalue) (h : Maps.lookup s0I l = some v) :
    Equiv.Sim.InstrF2.opVal2 l opS1 = Equiv.Sim.InstrF2.opVal2 (Maps.add s0I v RM.empty) opS1 := by
  simp only [Equiv.Sim.InstrF2.opVal2, Equiv.Sim.InstrF2.atomVal2, atomVal, h, RMLaw.lookup_add_eq]

/-- Both `insertvalue`s return. -/
def srChk : Option (EOU dvalue) → Bool
  | some (raise_ret v) => isRet (Equiv.Sim.InstrF2.opVal2 (Maps.add s0I v RM.empty) opS1)
  | _ => false

theorem sr_chk : srChk (Equiv.Sim.InstrF2.opVal2 (RM.empty) opS0) = true := by decide +kernel

/-- The log entry of an `alloca {i32, i32}` (preferred alignment 4) at `addr`. -/
def leS8 (addr : Z) : LogE :=
  ⟨addr, 1 * Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp st2, declAlign st2 []⟩

/-- **`RunHypF3` holds on `struct_roundtrip.ll`** at every position `Reach` admits. -/
theorem runHypF3_struct_roundtrip : GlueF3.RunHypF3 F3_struct_roundtripP := by
  have key : ∀ F x, Reach F3_struct_roundtripP F x → ¬ Bad F x := by
    intro F x hx
    obtain ⟨fv, a, s0, x0, -, hVE, hs, hpin, hpa⟩ := hx
    rw [lower_F3_struct_roundtrip] at hVE hs hpin
    obtain ⟨hfind, hlen, mdA, mdI0, mdI1, mdS, mdL, mdX1, mdX2, mdR, mdT, hcode, hterm, hmdL⟩ := sr_facts
    obtain ⟨va, s, rfl, hkeys, hlive⟩ := main0_entry sr_defs sr_decls sr_globals hfind hlen hVE hpin hpa
    have ss8 : (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp st2).toNat = 8 := by
      decide +kernel
    -- the alloca
    have hAl := alloca_pref st2 s.1 rfl
    have hpref : (Vellvm.Semantics.Interfaces.Sizeof.dtyp_alignment st2).preferred_alignment = 4 := by
      decide +kernel
    rw [hpref] at hAl
    generalize haddr : next_key_with_alignment s.1.state_memory_stack.Memory_stack_memory 4 = addr at hAl
    have hpos : 0 < addr.toInt := haddr ▸ Equiv.Sim.VMainF1.next_key_pos _ _
    have h68 : addr.toInt ≤ 68 := haddr ▸ nk4_le _ hkeys
    have hdvd : (4:Int) ∣ addr.toInt := haddr ▸ nk_dvd4 _
    generalize haid : Vellvm.Semantics.Interfaces.Provenance.next_provenance s.1.state_provenance = aid at hAl
    generalize hσ1 : Equiv.Bridge.VState.allocStack _ aid addr
      (Vellvm.Utils.ListUtil.concat_acc (Vellvm.Utils.ListUtil.repeatN 1 (generate_poison_bytes st2))) = σ1 at hAl
    let pv : dvalue := DVALUE_Base (DVALUE_Pointer (addr, some [aid]))
    let s1 := withLocals (σ1, s.2) (Maps.add pId pv (locals s))
    have hrunA : ∀ va, RunsTo F (denote_instr ((IId pId, INSTR_Alloca st2 []), mdA) va) s () s1 :=
      fun va => alloca_step F pId st2 [] mdA va rfl s σ1 pv hAl
    have hlp : Maps.lookup pId (locals s1) = some pv := RMLaw.lookup_add_eq _ _ _
    have hc0 : (entryFrm srDf srB0 (some va)).code = ((IId pId, INSTR_Alloca st2 []), mdA) ::
      [((IId s0I, INSTR_Op opS0), mdI0),
      ((IId s1I, INSTR_Op opS1), mdI1),
      ((IVoid 0, INSTR_Store (st2, EXP_Ident (ID_Local s1I)) (RunHypF3Pairs.ptrT, pE) [al4]), mdS),
      ((IId sI, INSTR_Load st2 (RunHypF3Pairs.ptrT, pE) [al4]), mdL),
      ((IId aI, INSTR_Op (OP_ExtractValue (st2, EXP_Ident (ID_Local sI)) [Number.IntDecimal (Decimal.Pos Decimal.Nil.D0)])), mdX1),
      ((IId bbI, INSTR_Op (OP_ExtractValue (st2, EXP_Ident (ID_Local sI)) [Number.IntDecimal (Decimal.Pos Decimal.Nil.D1)])), mdX2),
      ((IId rI, INSTR_Op (OP_IBinop (ibinop.Mul false false) i32 (EXP_Ident (ID_Local aI)) (EXP_Ident (ID_Local bbI)))), mdR)] := hcode
    -- position 0: the alloca
    cases hs with
    | refl =>
      refine alloca_ok hc0 rfl ?_
      have ha : nextAddr s.1 4 ≤ 68 := by
        unfold nextAddr; rw [show N.ofNat 4 = (4 : N) from rfl, haddr]; exact h68
      rw [ss8, show (declAlign st2 []).toNat = 4 by decide +kernel]
      show AllocOk (vlive s.1) 8 4 (nextAddr s.1 4)
      unfold AllocOk BV Equiv.Ops.PlaceOk.B; omega
    | step h1 hs =>
    obtain ⟨s1', log1, rfl, hr1, hl1⟩ := vstep_instr_inv hc0 rfl h1.1
    cases (RunsTo.det hr1 (hrunA _)).2
    have hlog1 : log1 aid = some (leS8 addr) := by
      obtain ⟨n, v, base, aid', hn, hv, hp, rfl⟩ := hl1
      have hn1 : n = 1 := hn
      subst hn1
      rw [hlp] at hv; cases hv; cases hp
      simp [leS8]
    have hsz : (leS8 addr).size.toNat = 8 := by simp only [leS8]; decide +kernel
    have hal4 : ∀ (b : Z) msg, (4:Int) ∣ b.toInt →
        Vellvm.Semantics.Attributes.assert_alignment (DVALUE_Base (DVALUE_Pointer (b, some [aid]))) [al4] msg = raise_ret () :=
      fun b msg h => halK b _ _ 4 rfl (by simpa using h) msg
    -- position 1: `%s0 = insertvalue undef`
    have hchk := sr_chk
    rw [← opS0_any (locals s1)] at hchk
    generalize ho0 : Equiv.Sim.InstrF2.opVal2 (locals s1) opS0 = o0 at hchk
    obtain _ | (_ | _ | _ | v0) := o0 <;> simp only [srChk, Bool.false_eq_true] at hchk
    have hv0 := ho0
    cases hs with
    | refl => exact quiet_head rfl rfl
    | step h2 hs =>
    obtain ⟨s2', log2, rfl, hr2, hl2⟩ := vstep_instr_inv rfl rfl h2.1
    cases (RunsTo.det hr2 (op2_run F s0I opS0 mdI0 (some va) s1 v0 hv0)).2
    have hlog2 : log2 = _ := hl2
    subst hlog2
    generalize hs2 : withLocals s1 (Maps.add s0I v0 (locals s1)) = s2 at hs
    have hl0 : Maps.lookup s0I (locals s2) = some v0 := by
      rw [← hs2]; exact RMLaw.lookup_add_eq _ _ _
    have hp2 : Maps.lookup pId (locals s2) = some pv := by
      rw [← hs2, locals_withLocals, RMLaw.lookup_add_ne _ _ (by decide)]; exact hlp
    -- position 2: `%s1 = insertvalue %s0`
    obtain ⟨v1, hv1⟩ : ∃ v, Equiv.Sim.InstrF2.opVal2 (locals s2) opS1 = some (raise_ret v) := by
      rw [opS1_any _ _ hl0]; exact of_isRet hchk
    cases hs with
    | refl => exact quiet_head rfl rfl
    | step h3 hs =>
    obtain ⟨s3', log3, rfl, hr3, hl3⟩ := vstep_instr_inv rfl rfl h3.1
    cases (RunsTo.det hr3 (op2_run F s1I opS1 mdI1 (some va) s2 v1 hv1)).2
    have hlog3 : log3 = _ := hl3
    subst hlog3
    generalize hs3 : withLocals s2 (Maps.add s1I v1 (locals s2)) = s3 at hs
    have hl1' : Maps.lookup s1I (locals s3) = some v1 := by
      rw [← hs3]; exact RMLaw.lookup_add_eq _ _ _
    have hp3 : Maps.lookup pId (locals s3) = some pv := by
      rw [← hs3, locals_withLocals, RMLaw.lookup_add_ne _ _ (by decide)]; exact hp2
    -- position 3: the struct store
    cases hs with
    | refl =>
      exact access_bad_ok addr aid (leS8 addr) rfl hp3 hlog1 (by omega)
        (by rw [ss8]; omega) (by rw [ss8, hsz]; simp only [leS8, Int.sub_self]; decide +kernel)
        (by simp only [leS8, Int.sub_self]; exact ⟨by decide +kernel, Int.dvd_zero _⟩)
    | step h4 hs =>
    obtain ⟨s4, log4, rfl, hr4, hl4⟩ := vstep_instr_inv rfl rfl h4.1
    have hlog4 : log4 = _ := hl4
    subst hlog4
    have hw : Equiv.Sim.AtomF3.atomValT3 (locals s3) (some st2) (EXP_Ident (ID_Local s1I)) = some v1 := hl1'
    obtain ⟨-, hs4⟩ := store_inv hw (e := pE) hp3 (hal4 addr _ hdvd) hr4
    have hp4 : Maps.lookup pId (locals s4) = some pv := by rw [hs4]; exact hp3
    -- position 4: the struct load
    cases hs with
    | refl =>
      exact access_bad_ok addr aid (leS8 addr) rfl hp4 hlog1 (by omega)
        (by rw [ss8]; omega) (by rw [ss8, hsz]; simp only [leS8, Int.sub_self]; decide +kernel)
        (by simp only [leS8, Int.sub_self]; exact ⟨by decide +kernel, Int.dvd_zero _⟩)
    | step h5 hs =>
    obtain ⟨s5, log5, rfl, -, -⟩ := vstep_instr_inv rfl rfl h5.1
    -- positions 5..7: two extractvalues and the mul
    cases hs with
    | refl => exact quiet_head rfl rfl
    | step h6 hs =>
    obtain ⟨s6, log6, rfl, -, -⟩ := vstep_instr_inv rfl rfl h6.1
    cases hs with
    | refl => exact quiet_head rfl rfl
    | step h7 hs =>
    obtain ⟨s7, log7, rfl, -, -⟩ := vstep_instr_inv rfl rfl h7.1
    cases hs with
    | refl => exact quiet_head rfl rfl
    | step h8 hs =>
    obtain ⟨s8, log8, rfl, -, -⟩ := vstep_instr_inv rfl rfl h8.1
    -- position 8: the `ret`; no further step
    cases hs with
    | refl => exact not_bad_of_quiet (fun i c h => by cases h)
    | step h9 _ => exact absurd h9.1 (vstep_ret_nil rfl _ _ _ _ hterm)
  exact ⟨fun F x hx hb => key F x hx (.inl hb), fun F x hx hb => key F x hx (.inr (.inl hb)),
    fun F x hx hb => key F x hx (.inr (.inr (.inl hb))), fun F x hx hb => key F x hx (.inr (.inr (.inr hb)))⟩

end Equiv.Whole.RunHypF3Agg
