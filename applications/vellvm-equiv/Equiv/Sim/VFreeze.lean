import Equiv.Sim.VCfg

/-!
# `freeze` of `poison` on Vellvm's side, for any `dtyp`

Vellvm's `freeze` of a `poison` operand triggers a `Draw dt` event (`denote_freeze_poison`), and the
fused handler answers it with `default_dvalue_of_dtyp dt` (`VRun_draw`; inside a callee's body,
`excRun_draw`). So Vellvm's `freeze poison` is the type's default value (zero for integers), at every
oracle. See `Equiv/Whole/ExamplesRun.lean` for `freeze` at `Orc.zero`.
-/

namespace Equiv.Sim.VFreeze

open ITree Vellvm.Numeric Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.TopLevel Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation Vellvm.Semantics.Handlers.Intrinsics
open Equiv.Sim Equiv.Sim.VInstr
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

theorem denote_freeze_poison (dt : dtyp) (h : dtyp_is_empty dt = false) :
    denote_exp' none (OP_Freeze (dt, EXP_Poison)) = withCall (draw dt) := by
  simp only [denote_exp', denote_exp, Vellvm.Semantics.Operations.Freeze.freeze, poison_of_dtyp, h]
  simp only [Bool.false_eq_true, ite_false, ITree.pure_eq, ITree.bind_eq, bind_ret_l, Vellvm.Semantics.Operations.Freeze.freeze.freeze_h,
    Vellvm.Semantics.Operations.Freeze.freeze_base]

/-- The event of a `freeze` choice, in `CFGEtop`. -/
def drawE (dt : dtyp) : CFGEtop dvalue := .inr1 (.inr1 (.inr1 (.inr1 (.inr1 (.inr1 (.inl1 (Draw dt)))))))

theorem withCall_draw (dt : dtyp) : (withCall (draw dt) : CFGtop dvalue) = Vis (drawE dt) Ret := by
  simp only [withCall, draw, ITree.trigger, translate_vis, translate_ret, subevent, ReSum.resum]; rfl

/-- **A `freeze` choice**: Vellvm's handler answers `default_dvalue_of_dtyp dt`. -/
theorem VRun_draw (ctx : CallE ~> CFGtop) {R : Type} (dt : dtyp) (k : dvalue → CFGtop R) (s : FusedS) (v : dvalue)
    (h : default_dvalue_of_dtyp dt = Vellvm.Semantics.EOU.raise_ret v) :
    VRun ctx (Vis (drawE dt) k) s = Tau (Tau (Tau (VRun ctx (k v) s))) := by
  obtain ⟨m, ⟨f, stk⟩, g⟩ := s
  simp only [drawE, VRun, interp_mcfg, interp_intrinsics, interp_mrec_vis_inr, interp_vis, interp_tau,
    interp_state_vis, interp_state_tau, subevent, ReSum.resum, interp_intrinsics_h, case_,
    Vellvm.Semantics.Handlers.Intrinsics.F_trigger, interp_vellvm_h, fused_draw,
    ITree.bind_eq, ITree.pure_eq, bind_ret_l, bind_vis, bind_bind, unfold_trigger,
    Vellvm.Semantics.Handlers.Draw.handle_draw, h]
  simp only [EOU_to_itree, ITree.pure_eq, bind_ret_l]

/-- The same inside a callee's body (`excRunner`). -/
theorem excRun_draw (F : Vellvm.Utils.IntMaps.IntMap function_denotation) {T A : Type} (K : exc ⊕ A → CFGtop T)
    (dt : dtyp) (k : dvalue → CFGtop A) (s : FusedS) (v : dvalue)
    (h : default_dvalue_of_dtyp dt = Vellvm.Semantics.EOU.raise_ret v) :
    TauTo ((excRunner (VRunner (mcfg_ctx F) T) K).run (Vis (drawE dt) k) s)
      ((excRunner (VRunner (mcfg_ctx F) T) K).run (k v) s) := by
  simp only [excRunner, VRunner, run_exc_vis, show exc_of_event (drawE dt) = none from rfl, bind_vis]
  rw [VRun_draw _ _ _ _ v h]
  simp only [bind_tau, VRun_tau]
  exact .tau (.tau (.tau (.tau (.refl _))))

end Equiv.Sim.VFreeze
