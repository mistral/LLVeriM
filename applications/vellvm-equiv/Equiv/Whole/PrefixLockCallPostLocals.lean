import Equiv.Whole.RunHypF3Reach
import Equiv.Sim.Call
import Equiv.Whole.PrefixLockRetSpec

/-!
# A call's post-processing writes only the current local frame

Sub-lemma of `CallSide`'s `kV` locals conjunct (`callSide_kV_locals`): after a call returns `y`, the
call instruction's remainder
`Equiv.Sim.Call.callPost id dt anns md y` keeps the locals stack's tail `s.2.1.2`.
- On `.inr v` it is `callWrite id v` (`VRun_call_post`), a `withLocals` of the current frame.
- On `.inl e` (an unwind) it raises `LLVMExc`, so it has no `RunsTo` (`not_runsTo_callPost_inl`).
  With `ann_fun_attributes anns = []`, `check_call_result` raises no UB, so this branch is the only
  non-returning one.
-/

namespace Equiv.Whole.PrefixLockCallPostLocals

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Syntax.RawIdMaps Vellvm.Semantics.TopLevel
open Vellvm.Semantics.Handlers.Intrinsics Vellvm.Semantics.Handlers.Stack Vellvm.Semantics.Handlers.Local
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
open Equiv.Sim Equiv.Sim.VInstr Equiv.Sim.Call
open Equiv.Whole.RunHypF3 (FTab RunsTo)

set_option autoImplicit false

/-- `raiseLLVM` under `VRun` is the `LLVMExc` event: it never returns. -/
theorem VRun_raiseLLVM_eq (ctx : CallE ~> CFGtop) {T : Type} (e : exc) (s : FusedS) :
    ∃ k : Empty → MCFGbot (FusedS × T),
      VRun ctx (raiseLLVM e : CFGtop T) s = Vis (.inr1 (.inr1 (.inl1 (LLVMExc e)))) k := by
  simp only [VRun, raiseLLVM, Vellvm.Utils.ITreeUtil.trigger_cast', interp_mcfg, interp_intrinsics,
    interp_mrec_vis_inr, interp_vis, interp_state_vis, subevent, ReSum.resum, interp_intrinsics_h, case_,
    Vellvm.Semantics.Handlers.Intrinsics.F_trigger, interp_vellvm_h, ITree.bind_eq, ITree.pure_eq, bind_ret_l,
    bind_vis, fused_trigger, ITree.trigger]
  exact ⟨_, rfl⟩

/-- `raiseLLVM` under `VRun` is a visible event. -/
theorem VRun_raiseLLVM (ctx : CallE ~> CFGtop) {T : Type} (e : exc) (s : FusedS) :
    ∃ (X : Type) (ev : MCFGEbot X) (k : X → MCFGbot (FusedS × T)),
      VRun ctx (raiseLLVM e : CFGtop T) s = Vis ev k :=
  let ⟨k, hk⟩ := VRun_raiseLLVM_eq ctx (T := T) e s
  ⟨_, _, k, hk⟩

/-- An `LLVMExc` event is not a step of `OutTo`: no `OutTo` from it reaches a `Ret`. -/
theorem not_outTo_exc {X : Type} (e : exc) (k : Empty → MCFGbot X) {w : Equiv.Out} {a : X} :
    ¬ Equiv.Whole.GlueF4.OutTo (Vis (.inr1 (.inr1 (.inl1 (LLVMExc e)))) k : MCFGbot X) w (Ret a) := by
  intro h
  generalize ht : (Vis (.inr1 (.inr1 (.inl1 (LLVMExc e)))) k : MCFGbot X) = t at h
  cases h with
  | refl => exact Equiv.Whole.GlueExamples.ret_ne_vis _ _ _ ht.symm
  | tau => exact Equiv.Whole.GlueExamples.vis_ne_tau _ _ _ ht
  | out =>
    have := congrArg ITree.observe ht
    simp at this
    exact (cast this.1.symm ()).elim

/-- `callWrite` touches only the current local frame. -/
theorem callWrite_locals_tail (id : instr_id) (v : dvalue) (s : FusedS) :
    (callWrite id v s).2.1.2 = s.2.1.2 := by
  cases id <;> rfl


/-- An unwind result: `callPost` is `raiseLLVM` (no function attributes, so no UB check fires). -/
theorem callPost_inl_eq (id : instr_id) (dt : dtyp) (anns : List (annotation dtyp)) (md : List (metadata dtyp))
    (hfa : ann_fun_attributes anns = []) (e : exc) {T : Type} (k : Unit → CFGtop T) :
    ITree.bind (callPost id dt anns md (.inl e)) k = (raiseLLVM e : CFGtop T) := by
  simp only [callPost, hfa, Vellvm.Semantics.Attributes.check_call_return,
    Vellvm.Semantics.Attributes.check_call_result, List.any_nil, Bool.false_eq_true, ite_false]
  show ITree.bind (ITree.bind (ITree.bind (Ret ()) fun _ => Ret (Sum.inl e)) _) k = _
  simp only [bind_ret_l, raiseLLVM, Vellvm.Utils.ITreeUtil.trigger_cast', bind_bind]
  congr 1; funext x; exact nomatch x


/-- The `.inl` (unwind) branch of `callPost` never returns: no `RunsTo`. -/
theorem not_runsTo_callPost_inl {F : FTab} (id : instr_id) (dt : dtyp) (anns : List (annotation dtyp))
    (md : List (metadata dtyp)) (hfa : ann_fun_attributes anns = []) (e : exc) (s s' : FusedS) :
    ¬ RunsTo F (callPost id dt anns md (.inl e)) s () s' := by
  intro h
  have h1 := h (VRunner (mcfg_ctx F) Unit) rfl Ret
  simp only [VRunner, VRun_ret] at h1
  rw [callPost_inl_eq id dt anns md hfa e Ret] at h1
  obtain ⟨X, ev, k', hv⟩ := VRun_raiseLLVM (mcfg_ctx F) (T := Unit) e s
  rw [hv] at h1
  exact Equiv.Whole.GlueExamples.TauTo_ret_vis h1 (.refl _)

/-- **`callPost` writes only the current local frame**: after the call's result `y`, a run of
`callPost` keeps the locals stack's tail `s.2.1.2`. On `.inr v` it is `callWrite`; on `.inl` it
never returns. -/
theorem runsTo_callPost_locals {F : FTab} (id : instr_id) (dt : dtyp) (anns : List (annotation dtyp))
    (md : List (metadata dtyp)) (hfa : ann_fun_attributes anns = [])
    (hra : (ann_ret_attributes anns).isEmpty = true) (hmd : metadata_range md = none)
    (y : exc ⊕ dvalue) (s s' : FusedS) (h : RunsTo F (callPost id dt anns md y) s () s') :
    s'.2.1.2 = s.2.1.2 := by
  cases y with
  | inl e => exact (not_runsTo_callPost_inl id dt anns md hfa e s s' h).elim
  | inr v =>
    have h1 := h (VRunner (mcfg_ctx F) Unit) rfl Ret
    have h2 := VRun_call_post (VRunner (mcfg_ctx F) Unit) id dt anns md hfa hra hmd Ret s v
    simp only [VRunner, VRun_ret] at h1 h2
    have := Equiv.Whole.GlueExamples.TauTo_ret_det h2 h1
    simp only [Prod.mk.injEq, and_true] at this
    rw [← this]; exact callWrite_locals_tail id v s

/-- **`callPost_locals_out`**: the `OutTo` form of
`runsTo_callPost_locals`. A `VRun` of `callPost` that reaches `Ret (s'', ())` after any output keeps the
locals stack's tail. On `.inr v` the run is `TauTo` to `callWrite`; on `.inl` it is an `LLVMExc` event. -/
theorem callPost_locals_out (id : instr_id) (dt : dtyp) (anns : List (annotation dtyp))
    (md : List (metadata dtyp)) (hfa : ann_fun_attributes anns = [])
    (hra : (ann_ret_attributes anns).isEmpty = true) (hmd : metadata_range md = none)
    {F : FTab} {y : exc ⊕ dvalue} {s' s'' : FusedS} {w : Equiv.Out}
    (h : Equiv.Whole.GlueF4.OutTo (VRun (mcfg_ctx F) (Equiv.Sim.Call.callPost id dt anns md y) s') w
      (Ret (s'', ()))) :
    s''.2.1.2 = s'.2.1.2 := by
  cases y with
  | inl e =>
    have he := callPost_inl_eq id dt anns md hfa e (T := Unit) Ret
    rw [bind_ret_r] at he
    rw [he] at h
    obtain ⟨k, hk⟩ := VRun_raiseLLVM_eq (mcfg_ctx F) (T := Unit) e s'
    rw [hk] at h
    exact (not_outTo_exc e k h).elim
  | inr v =>
    have h2 := VRun_call_post (VRunner (mcfg_ctx F) Unit) id dt anns md hfa hra hmd Ret s' v
    simp only [VRunner, VRun_ret, bind_ret_r] at h2
    have := Equiv.Whole.PrefixLockRetSpec.OutTo_ret_det (Equiv.Whole.GlueF4.OutTo.of_TauTo h2) h
    simp only [Prod.mk.injEq, and_true] at this
    rw [← this]; exact callWrite_locals_tail id v s'

end Equiv.Whole.PrefixLockCallPostLocals
