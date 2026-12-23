import Equiv.Whole.FnF4AggI64RunHypStep
import Equiv.Whole.RelF4Walk

/-!
# Pure operations return or get stuck

`RS ctx t`: from every state, the run of `t` either returns or reaches a stuck tree (`StuckV`, a
`Vis` with an empty answer type). It is closed under `bind`, and holds for `Ret`, `EOU_to_itree`,
local and global reads, so for an F4 pure operation (`rs_op4`, the same case analysis as
`RelF4.opState4`). `retOrStuck_op` then gives `RetOrStuck` at an `IId id, INSTR_Op op` head, the
premise of `FnF4AggI64RunHypStep.vstep4_inv_rs`.
-/

namespace Equiv.Whole.FnF4AggI64RunHypPtrRun

open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Semantics.DynamicValues
open Vellvm.Semantics.LLVMEvents Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.EOU
open ITree Vellvm.Syntax.CFG
open Equiv.Whole.RunHypF3 Equiv.Whole.GlueF4 Equiv.Sim.VInstr
open Equiv.Whole.FnF4Examples.RecurseRH (StuckV)
open Equiv.Whole.FnF4AggI64RunHypStep
attribute [local instance] Vellvm.Semantics.Implementations.IPtrInfinite.IPZ
  Vellvm.Semantics.Implementations.IPtrInfinite.IPZTheory
  Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
set_option autoImplicit false
set_option linter.unusedSimpArgs false

/-- From every state, `t`'s run returns or reaches a stuck tree. -/
def RS (ctx : CallE ~> CFGtop) {X : Type} (t : CFGtop X) : Prop :=
  ∀ s, (∃ r, TauTo (VRun ctx t s) (Ret r)) ∨ ∃ u, StuckV u ∧ TauTo (VRun ctx t s) u

theorem RS.ret (ctx : CallE ~> CFGtop) {X : Type} (x : X) : RS ctx (Ret x : CFGtop X) := fun s =>
  .inl ⟨_, TauTo.of_eq (VRun_ret ctx x s)⟩

theorem RS.bind {ctx : CallE ~> CFGtop} {X Y : Type} {t : CFGtop X} {k : X → CFGtop Y}
    (ht : RS ctx t) (hk : ∀ a, RS ctx (k a)) : RS ctx (ITree.bind t k) := by
  intro s
  rw [VRun_bind]
  rcases ht s with ⟨⟨s1, a⟩, h⟩ | ⟨u, ⟨X', e, k', hX, rfl⟩, h⟩
  · have h1 := TauTo.bind_left h (fun p => VRun ctx (k p.2) p.1)
    rw [bind_ret_l] at h1
    rcases hk a s1 with ⟨r, h2⟩ | ⟨u, hu, h2⟩
    · exact .inl ⟨r, h1.trans h2⟩
    · exact .inr ⟨u, hu, h1.trans h2⟩
  · have h1 := TauTo.bind_left h (fun p => VRun ctx (k p.2) p.1)
    rw [bind_vis] at h1
    exact .inr ⟨_, ⟨X', e, _, hX, rfl⟩, h1⟩

theorem RS.eou (ctx : CallE ~> CFGtop) {X : Type} (r : EOU X) : RS ctx (EOU_to_itree r : CFGtop X) := by
  intro s
  cases r with
  | raise_ret x => exact RS.ret ctx x s
  | raise_ub m =>
    have e : (EOU_to_itree (raise_ub m) : CFGtop X) = raiseUB m := rfl
    rw [e, VRun_raiseUB]
    exact .inr ⟨_, Equiv.Whole.FnF4Examples.RecurseRH.raiseUB_stuck m, .refl _⟩
  | raise_error m =>
    exact .inr ⟨_, Equiv.Whole.FnF4Examples.RecurseRH.VRun_raise ctx m s, .refl _⟩
  | raise_oom m =>
    exact .inr ⟨_, Equiv.Whole.FnF4Examples.RecurseRH.VRun_raiseOOM ctx m s, .refl _⟩

theorem RS.lread (ctx : CallE ~> CFGtop) (x : raw_id) : RS ctx (Vis (lrE x) Ret) := by
  intro s
  cases hl : Maps.lookup x (locals s) with
  | some w =>
    rw [VRun_read ctx x Ret s w hl, VRun_ret]
    exact .inl ⟨_, .tau (.tau (.tau (.refl _)))⟩
  | none => exact .inr ⟨_, Equiv.Whole.FnF4Examples.RecurseRH.VRun_read_none ctx x Ret s hl, .refl _⟩

/-- A read of an unbound global is stuck (copy of `FnF4AggI64RunHypPuts.VRun_gread_none`, which
is outside this file's import closure). -/
theorem VRun_gread_none (ctx : CallE ~> CFGtop) {R : Type} (x : raw_id) (k : dvalue → CFGtop R)
    (s : FusedS) (h : Maps.lookup x (globals s) = none) :
    StuckV (VRun ctx (Vis (glE (GlobalRead x)) k) s) := by
  obtain ⟨m, ls, g⟩ := s
  simp only [globals] at h
  simp only [VRun, glE, interp_mcfg, Vellvm.Semantics.Handlers.Intrinsics.interp_intrinsics,
    interp_mrec_vis_inr, interp_vis, interp_tau,
    interp_state_vis, interp_state_tau, subevent, ReSum.resum,
    Vellvm.Semantics.Handlers.Intrinsics.interp_intrinsics_h, case_,
    Vellvm.Semantics.Handlers.Intrinsics.F_trigger, interp_vellvm_h, fused_global, on_genv,
    ITree.bind_eq, ITree.pure_eq, bind_ret_l, bind_vis, bind_bind, unfold_trigger]
  simp only [Vellvm.Semantics.Handlers.handle_global_debug, Vellvm.Semantics.Handlers.handle_global,
    Vellvm.Semantics.Handlers.update_globals_ref, h, ITree.pure_eq, ITree.bind_eq, bind_ret_l,
    ITree.stateT_bind_app, ITree.stateT_pure_app]
  simp only [raise, Vellvm.Utils.ITreeUtil.trigger_cast', ITree.trigger, bind_vis]
  refine ⟨_, _, _, ?_, rfl⟩; intro x; exact nomatch x

theorem RS.gread (ctx : CallE ~> CFGtop) (x : raw_id) : RS ctx (Vis (glE (GlobalRead x)) Ret) := by
  intro s
  cases hl : Maps.lookup x (globals s) with
  | some w =>
    rw [VRun_gread ctx x Ret s w hl, VRun_ret]
    exact .inl ⟨_, .tau (.tau (.tau (.refl _)))⟩
  | none => exact .inr ⟨_, VRun_gread_none ctx x Ret s hl, .refl _⟩

theorem RS.mapM {ctx : CallE ~> CFGtop} (es : List (dtyp × exp dtyp))
    (h : ∀ te ∈ es, RS ctx (denote_exp' (some te.1) te.2)) :
    RS ctx (Vellvm.Utils.ListUtil.map_monad (fun te => denote_exp' (some te.1) te.2) es) := by
  induction es with
  | nil => simp only [Vellvm.Utils.ListUtil.map_monad, ITree.pure_eq]; exact RS.ret ctx _
  | cons a es ih =>
    simp only [Vellvm.Utils.ListUtil.map_monad, ITree.bind_eq, ITree.pure_eq]
    exact RS.bind (h a (by simp)) fun _ =>
      RS.bind (ih fun te hte => h te (by simp [hte])) fun _ => RS.ret ctx _

open Equiv.Sim.InstrF2 in
mutual
theorem RS.atom4 (ctx : CallE ~> CFGtop) (gl : List global_id) (dt : dtyp) (e : exp dtyp)
    (h : Equiv.Corr.atomD4 gl e = true) : RS ctx (denote_exp' (some dt) e) := by
  cases e with
  | EXP_Ident i =>
    cases i with
    | ID_Global g => rw [Equiv.Sim.Call.denote_exp'_global]; exact RS.gread ctx g
    | ID_Local x => rw [denote_exp'_local]; exact RS.lread ctx x
  | EXP_Integer n => rw [denote_exp'_int]; exact RS.eou ctx _
  | EXP_Bool b => cases b
                  · rw [denote_exp'_false]; exact RS.ret ctx _
                  · rw [denote_exp'_true]; exact RS.ret ctx _
  | EXP_Null => rw [Equiv.Sim.InstrF3.denote_exp'_null]; exact RS.ret ctx _
  | EXP_Zero_initializer => rw [denote_exp'_zero]; exact RS.eou ctx _
  | EXP_Undef => rw [denote_exp'_undef]; exact RS.ret ctx _
  | EXP_Poison => rw [denote_exp'_poison]; exact RS.ret ctx _
  | EXP_Struct es =>
    rw [denote_exp'_struct]
    exact RS.bind (RS.atom4L ctx gl es (by simpa [Equiv.Corr.atomD4] using h)) fun _ => RS.ret ctx _
  | EXP_Array es =>
    rw [denote_exp'_array]
    exact RS.bind (RS.atom4L ctx gl es (by simpa [Equiv.Corr.atomD4] using h)) fun _ => RS.ret ctx _
  | EXP_Vector es =>
    rw [denote_exp'_vector]
    exact RS.bind (RS.atom4L ctx gl es (by simpa [Equiv.Corr.atomD4] using h)) fun _ => RS.ret ctx _
  | EXP_Cstring es =>
    rw [denote_exp'_cstring]
    exact RS.bind (RS.atom4L ctx gl es (by simpa [Equiv.Corr.atomD4] using h)) fun _ => RS.ret ctx _
  | _ => simp [Equiv.Corr.atomD4, Equiv.Corr.atomD] at h
theorem RS.atom4L (ctx : CallE ~> CFGtop) (gl : List global_id) (es : List (dtyp × exp dtyp))
    (h : Equiv.Corr.atomD4L gl es = true) :
    RS ctx (Vellvm.Utils.ListUtil.map_monad (fun te => denote_exp' (some te.1) te.2) es) := by
  match es, h with
  | [], _ => simp only [Vellvm.Utils.ListUtil.map_monad, ITree.pure_eq]; exact RS.ret ctx _
  | (t, e) :: es, h =>
    simp only [Equiv.Corr.atomD4L, Bool.and_eq_true] at h
    simp only [Vellvm.Utils.ListUtil.map_monad, ITree.bind_eq, ITree.pure_eq]
    exact RS.bind (RS.atom4 ctx gl t e h.1.2) fun _ =>
      RS.bind (RS.atom4L ctx gl es h.2) fun _ => RS.ret ctx _
end

open Equiv.Sim.InstrF2 in
/-- **An F4 pure operation returns or is stuck** (the case analysis of `RelF4.opState4`). -/
theorem rs_op4 (ctx : CallE ~> CFGtop) (gl : List global_id) (op : exp dtyp)
    (hF : Equiv.Corr.opOkD4 false gl op = true) : RS ctx (denote_exp' none op) := by
  have A := fun dt e (h : Equiv.Corr.atomD4 gl e = true) => RS.atom4 ctx gl dt e h
  have D := fun e (h : Equiv.Corr.atomD e = true) => RelF4.atomD4_of_atomD (gl := gl) h
  cases op with
  | OP_IBinop iop t a b =>
    have ⟨ha, hb⟩ : Equiv.Corr.atomD4 gl a = true ∧ Equiv.Corr.atomD4 gl b = true := by
      simp only [Equiv.Corr.opOkD4, Equiv.Corr.opOkD, Bool.or_eq_true, Bool.and_eq_true] at hF
      rcases hF with ⟨⟨_, ha⟩, hb⟩ | ⟨⟨_, ha⟩, hb⟩
      · exact ⟨D _ ha, D _ hb⟩
      · exact ⟨ha, hb⟩
    rw [denote_exp'_ibinop]
    exact RS.bind (A _ _ ha) fun _ => RS.bind (A _ _ hb) fun _ => RS.eou ctx _
  | OP_ICmp ss c t a b =>
    have ⟨ha, hb⟩ : Equiv.Corr.atomD4 gl a = true ∧ Equiv.Corr.atomD4 gl b = true := by
      simp only [Equiv.Corr.opOkD4, Equiv.Corr.opOkD, Bool.or_eq_true, Bool.and_eq_true] at hF
      rcases hF with ⟨⟨_, ha⟩, hb⟩ | ⟨⟨_, ha⟩, hb⟩
      · exact ⟨D _ ha, D _ hb⟩
      · exact ⟨ha, hb⟩
    rw [denote_exp'_icmp]
    exact RS.bind (A _ _ ha) fun _ => RS.bind (A _ _ hb) fun _ => RS.eou ctx _
  | OP_Conversion cv t a t' =>
    cases cv with
    | CONV_Pure c =>
      have ha : Equiv.Corr.atomD4 gl a = true := by
        cases c <;> simp only [Equiv.Corr.opOkD4, Equiv.Corr.opOkD, Bool.or_eq_true, Bool.and_eq_true,
          Bool.false_eq_true, false_or, or_false] at hF
        all_goals first
          | (rcases hF with ⟨⟨_, ha⟩, _⟩ | ⟨⟨_, _⟩, ha⟩ <;> first | exact D _ ha | exact ha)
          | trivial
      rw [denote_exp'_conv]
      exact RS.bind (A _ _ ha) fun _ => RS.eou ctx _
    | _ => simp [Equiv.Corr.opOkD4, Equiv.Corr.opOkD] at hF
  | OP_Select fm c x y =>
    obtain ⟨tc, c⟩ := c; obtain ⟨tx, x⟩ := x; obtain ⟨ty, y⟩ := y
    have ⟨hc, hx, hy⟩ : Equiv.Corr.atomD4 gl c = true ∧ Equiv.Corr.atomD4 gl x = true ∧
        Equiv.Corr.atomD4 gl y = true := by
      simp only [Equiv.Corr.opOkD4, Equiv.Corr.opOkD, Equiv.Corr.intAtomD, Equiv.Corr.tatomD4,
        Bool.or_eq_true, Bool.and_eq_true] at hF
      rcases hF with ⟨⟨⟨⟨_, _⟩, hc⟩, _, hx⟩, _, hy⟩ | ⟨⟨⟨⟨_, _⟩, hc⟩, _, hx⟩, _, hy⟩
      · exact ⟨D _ hc, D _ hx, D _ hy⟩
      · exact ⟨hc, hx, hy⟩
    rw [denote_exp'_select]
    exact RS.bind (A _ _ hc) fun _ => RS.bind (A _ _ hx) fun _ =>
      RS.bind (A _ _ hy) fun _ => RS.eou ctx _
  | OP_ExtractValue x idxs =>
    obtain ⟨tx, x⟩ := x
    have hx : Equiv.Corr.atomD4 gl x = true := by
      simp only [Equiv.Corr.opOkD4, Equiv.Corr.opOkD, Equiv.Corr.tatomD4, Bool.or_eq_true,
        Bool.and_eq_true, Bool.false_eq_true, false_or] at hF
      exact hF.2
    rw [denote_exp'_extractvalue]
    exact RS.bind (A _ _ hx) fun _ => RS.eou ctx _
  | OP_InsertValue x e idxs =>
    obtain ⟨tx, x⟩ := x; obtain ⟨te, e⟩ := e
    have ⟨hx, he⟩ : Equiv.Corr.atomD4 gl x = true ∧ Equiv.Corr.atomD4 gl e = true := by
      simp only [Equiv.Corr.opOkD4, Equiv.Corr.opOkD, Equiv.Corr.tatomD4, Bool.or_eq_true,
        Bool.and_eq_true, Bool.false_eq_true, false_or] at hF
      exact ⟨hF.1.2, hF.2.2⟩
    rw [denote_exp'_insertvalue]
    exact RS.bind (A _ _ hx) fun _ => RS.bind (A _ _ he) fun _ => RS.eou ctx _
  | OP_ExtractElement x i =>
    obtain ⟨tx, x⟩ := x; obtain ⟨ti, i⟩ := i
    have ⟨hx, hi⟩ : Equiv.Corr.atomD4 gl x = true ∧ Equiv.Corr.atomD4 gl i = true := by
      simp only [Equiv.Corr.opOkD4, Equiv.Corr.opOkD, Equiv.Corr.tatomD4, Bool.or_eq_true,
        Bool.and_eq_true, Bool.false_eq_true, false_or] at hF
      exact ⟨hF.1.1.2.2, hF.2⟩
    rw [denote_exp'_extractelement]
    exact RS.bind (A _ _ hx) fun _ => RS.bind (A _ _ hi) fun _ => RS.eou ctx _
  | OP_InsertElement x e i =>
    obtain ⟨tx, x⟩ := x; obtain ⟨te, e⟩ := e; obtain ⟨ti, i⟩ := i
    have ⟨hx, he, hi⟩ : Equiv.Corr.atomD4 gl x = true ∧ Equiv.Corr.atomD4 gl e = true ∧
        Equiv.Corr.atomD4 gl i = true := by
      simp only [Equiv.Corr.opOkD4, Equiv.Corr.opOkD, Equiv.Corr.tatomD4, Bool.or_eq_true,
        Bool.and_eq_true, Bool.false_eq_true, false_or] at hF
      exact ⟨hF.1.1.1.2.2, hF.1.1.2.2, hF.2⟩
    rw [denote_exp'_insertelement]
    exact RS.bind (A _ _ hx) fun _ => RS.bind (A _ _ he) fun _ =>
      RS.bind (RS.eou ctx _) fun _ => RS.bind (A _ _ hi) fun _ => RS.eou ctx _
  | OP_ShuffleVector x y mk =>
    obtain ⟨tx, x⟩ := x; obtain ⟨ty, y⟩ := y; obtain ⟨tm, mk⟩ := mk
    have ⟨hx, hy, hm⟩ : Equiv.Corr.atomD4 gl x = true ∧ Equiv.Corr.atomD4 gl y = true ∧
        Equiv.Corr.atomD4 gl mk = true := by
      simp only [Equiv.Corr.opOkD4, Equiv.Corr.opOkD, Equiv.Corr.tatomD4, Bool.or_eq_true,
        Bool.and_eq_true, Bool.false_eq_true, false_or] at hF
      exact ⟨hF.1.1.1.2.2, hF.1.1.2.2, hF.2⟩
    rw [denote_exp'_shuffle]
    exact RS.bind (A _ _ hx) fun _ => RS.bind (A _ _ hy) fun _ =>
      RS.bind (A _ _ hm) fun _ => RS.eou ctx _
  | OP_GetElementPtr fl t p idxs =>
    obtain ⟨tp, p⟩ := p
    have ⟨hp, hi⟩ : Equiv.Corr.atomD4 gl p = true ∧ ∀ te ∈ idxs, Equiv.Corr.atomD4 gl te.2 = true := by
      simp only [Equiv.Corr.opOkD4, Equiv.Corr.opOkD, Bool.or_eq_true, List.all_eq_true,
        Bool.and_eq_true, Bool.false_eq_true, false_or] at hF
      exact ⟨hF.1.1.1.2, fun te h => (hF.1.2 te h).2⟩
    rw [Equiv.Sim.InstrF3.denote_exp'_gep]
    exact RS.bind (A _ _ hp) fun _ =>
      RS.bind (RS.mapM idxs fun te h => A _ _ (hi te h)) fun _ => RS.eou ctx _
  | _ => simp [Equiv.Corr.opOkD4, Equiv.Corr.opOkD] at hF

/-- **`RetOrStuck` at an F4 pure-operation head.** -/
theorem retOrStuck_op (F : FTab) (gl : List global_id) (id : raw_id) (op : exp dtyp)
    (md : List (metadata dtyp)) (va : Option Vellvm.Semantics.Interfaces.Pointer.ptr) (s : FusedS)
    (hF : Equiv.Corr.opOkD4 false gl op = true) :
    RetOrStuck F ((IId id, INSTR_Op op), md) va s := by
  have h := RS.bind (k := fun uv => ITree.bind (lwrite id uv) (fun _ => (Ret () : CFGtop Unit)))
    (rs_op4 (mcfg_ctx F) gl op hF) (fun uv => fun s' => by
      rw [lwrite_eq, bind_vis, VRun_write]; simp only [bind_ret_l, VRun_ret]
      exact .inl ⟨_, .tau (.tau (.tau (.refl _)))⟩) s
  rw [← denote_instr_op] at h
  rcases h with ⟨⟨s1, u⟩, h⟩ | h
  · exact .inl ⟨s1, h⟩
  · exact .inr h

end Equiv.Whole.FnF4AggI64RunHypPtrRun

namespace Equiv.Whole.FnF4AggI64RunHypPtrRun
open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Semantics.DynamicValues
open Vellvm.Semantics.LLVMEvents Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open ITree Vellvm.Syntax.CFG
open Equiv.Whole.RunHypF3 Equiv.Whole.GlueF4 Equiv.Sim.VInstr
attribute [local instance] Vellvm.Semantics.Implementations.IPtrInfinite.IPZ
  Vellvm.Semantics.Implementations.IPtrInfinite.IPZTheory
  Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
set_option autoImplicit false

/-- **The run of an F4 pure-operation head** only writes its result local. -/
theorem op_runsTo_inv {F : FTab} {gl : List global_id} {id : raw_id} {op : exp dtyp}
    {md : List (metadata dtyp)} {va : Option Vellvm.Semantics.Interfaces.Pointer.ptr} {s s' : FusedS}
    (hF : Equiv.Corr.opOkD4 false gl op = true)
    (hr : RunsTo F (denote_instr ((IId id, INSTR_Op op), md) va) s () s') :
    ∃ v, s' = withLocals s (Maps.add id v (locals s)) := by
  have h0 := hr (VRunner (mcfg_ctx F) Unit) rfl (fun _ => Ret ())
  simp only [VRunner, VRun_ret] at h0
  rw [denote_instr_op, bind_bind, VRun_bind] at h0
  obtain ⟨⟨s1, v⟩, hev, hk⟩ := RelF4.tauTo_bind_ret_inv4 h0
  simp only [lwrite_eq, bind_vis, bind_ret_l, VRun_write, VRun_ret] at hk
  have hst := Equiv.Whole.RunHypF3.TauTo.ret_ret (Equiv.Whole.RunHypF3.TauTo.tau_inv
    (Equiv.Whole.RunHypF3.TauTo.tau_inv (Equiv.Whole.RunHypF3.TauTo.tau_inv hk)))
  simp only [Prod.mk.injEq, and_true] at hst
  subst hst
  cases RelF4.opState4 (mcfg_ctx F) gl op s s1 v hF hev
  exact ⟨v, rfl⟩

end Equiv.Whole.FnF4AggI64RunHypPtrRun
