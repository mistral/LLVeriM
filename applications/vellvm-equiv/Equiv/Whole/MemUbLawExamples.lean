import Equiv.Whole.GlueF3
import Equiv.Whole.GlueExamples
import Equiv.Sim.InstrF3LoadGep

/-!
# The memory-UB law is not implied by the call handler (mutation)

`VInstr.MemUbLaw r` says that a memory event whose handler raises undefined behaviour is that UB in
`r.run`. It is a `Prop` over `Runner`, as `InstrFr.DrawLaw`, not a field. F3's UB alternatives
(`InstrF3.CodeSim3`, `GlueF3.StepF3G`) quantify over runners with it.
This file shows that the quantification is not vacuous:

* `swapRunner ctx R` satisfies every law of `Runner` and has call handler `ctx`, so
  `ctx = mcfg_ctx F` holds by `rfl` (`swapRunner_ctx`). It runs `VRun ctx` after rewriting a
  `load` through `poison` (UB in every memory) to a failure (`raise`).
* `not_memUbLaw_swap`: `swapRunner` violates `MemUbLaw`. A `load` through `poison` reaches a
  `FailureE` event, never the UB that `MemUbLaw` asks for.
* The runners that `equiv_F3` instantiates have the law (`memUbLaw_VRunner`, `MemUbLaw.exc`,
  `MemUbLaw.bind`, `GlueF3.memUbLaw_rK`, `GlueF3.memUbLaw_main`), so the law adds no premise to
  `equiv_F3`; the `example` at the end restates `memUbLaw_rK`.
-/

open ITree Vellvm.Numeric Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Handlers.Memory
open Equiv.Sim.VInstr

set_option autoImplicit false

namespace Equiv.Whole.MemUbLawExamples
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

/-- The mutated memory events: a `load` through `poison` fails instead of being Vellvm's UB. -/
def swapMem {X : Type} : MemoryE X → CFGtop X
  | Load _ (DVALUE_Base DVALUE_Poison) => raise (string% "swapped: load through poison")
  | e => trigger (memE e)

/-- The pre-handler of `swapRunner`: `swapMem` on memory events, every other event unchanged. -/
def swapH : CFGEtop ~> CFGtop := fun e =>
  match e with
  | .inr1 (.inr1 (.inr1 (.inr1 (.inr1 (.inl1 m))))) => swapMem m
  | e => trigger e

/-- The tree with `load`s through `poison` replaced by failures. -/
def pre {R : Type} (t : CFGtop R) : CFGtop R := interp swapH t

theorem pre_vis_other {R X : Type} (e : CFGEtop X) (k : X → CFGtop R) (he : swapH e = trigger e) :
    pre (Vis e k) = Vis e (fun x => Tau (pre (k x))) := by
  simp only [pre, interp_vis, he, bind_trigger]; rfl

theorem pre_raiseUB {R : Type} (m : string) : pre (raiseUB m : CFGtop R) = raiseUB m := by
  simp only [raiseUB, Vellvm.Utils.ITreeUtil.trigger_cast', bind_trigger]
  rw [pre_vis_other _ _ rfl]
  congr 1; funext x; exact nomatch x

/-- The mutant runner: `VRun ctx` after `pre`. -/
def swapRunner (ctx : CallE ~> CFGtop) (R : Type) : Runner R (FusedS × R) where
  run t s := VRun ctx (pre t) s
  tau t s := by simp only [pre, interp_tau]; exact VRun_tau ctx _ s
  read x k s v h := by
    rw [pre_vis_other _ _ rfl, VRun_read ctx x _ s v h, VRun_tau]
    exact .tau (.tau (.tau (.tau (.refl _))))
  write x v k s := by
    rw [pre_vis_other _ _ rfl, VRun_write, VRun_tau]
    exact .tau (.tau (.tau (.tau (.refl _))))
  gread x k s v h := by
    rw [pre_vis_other _ _ rfl, VRun_gread ctx x _ s v h, VRun_tau]
    exact .tau (.tau (.tau (.tau (.refl _))))
  ub m s := by rw [pre_raiseUB]; exact VRun_raiseUB ctx m s
  ctx := ctx
  call c k s y s' h := by
    rw [pre_vis_other _ _ rfl, VRun_call_event]
    refine .tau ((h _).trans ?_)
    rw [VRun_tau]; exact .tau (.refl _)
  mem e k s σ' x h := by
    have he : swapH (memE e) = trigger (memE e) := by
      show swapMem e = _
      unfold swapMem
      split
      · exfalso
        obtain ⟨msg, hm⟩ := Equiv.Sim.InstrF3.load_nonptr_ub _ (DVALUE_Base DVALUE_Poison) s.1
          (by intro q h; cases h)
        rw [Equiv.Ops.memM_interp_eq_runMemE, hm] at h
        obtain ⟨_, _, _, hv⟩ := Equiv.Whole.GlueExamples.raiseUB_vis (T := state × dvalue) msg
        exact Equiv.Whole.GlueExamples.ret_ne_vis _ _ _ (h.symm.trans hv)
      · rfl
    rw [pre_vis_other _ _ he, VRun_mem ctx e _ s σ' x h, VRun_tau]
    exact .tau (.tau (.tau (.tau (.refl _))))
  intr t f args va fam hf hfam k s σ' x h := by
    rw [pre_vis_other _ _ rfl]
    refine (VRun_intr ctx t f args va fam hf hfam _ s σ' x h).trans ?_
    rw [VRun_tau]; exact .tau (.refl _)
  stack e k s ls' x h := by
    rw [pre_vis_other _ _ rfl, VRun_stack ctx e _ s ls' x h, VRun_tau]
    exact .tau (.tau (.tau (.tau (.refl _))))

/-- `swapRunner`'s call handler is `ctx`: with `ctx = mcfg_ctx F`, it meets `StepF3G`'s other
premise. -/
theorem swapRunner_ctx (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (R : Type) :
    @Eq (CallE ~> CFGtop) (swapRunner (mcfg_ctx F) R).ctx (mcfg_ctx F) := rfl

theorem TauTo_vis_inv {E : Type → Type} {A X : Type} {e : E X} {k : X → itree E A} {u : itree E A}
    (h : TauTo (Vis e k) u) (hu : ∀ w, u ≠ Tau w) : u = Vis e k :=
  Equiv.Whole.GlueExamples.TauTo_det h (.refl _) hu (Equiv.Whole.GlueExamples.vis_ne_tau e k)

/-- **Mutation**: `swapRunner (mcfg_ctx F)` has `ctx = mcfg_ctx F` and all of `Runner`'s laws, but
not the memory-UB law: `MemUbLaw` is not implied by the call handler. -/
theorem not_memUbLaw_swap (ctx : CallE ~> CFGtop) (R : Type) (s : FusedS) :
    ¬ MemUbLaw (swapRunner ctx R) := by
  intro hU
  obtain ⟨msg, hm⟩ := Equiv.Sim.InstrF3.load_nonptr_ub (DTYPE_I 8) (DVALUE_Base DVALUE_Poison) s.1
    (by intro q h; cases h)
  have h := hU (Load (DTYPE_I 8) (DVALUE_Base DVALUE_Poison)) (fun _ => ITree.spin) s msg
    (Equiv.Sim.InstrF3.memM_interp_ub_of _ _ _ hm)
  change TauTo (VRun ctx (pre (Vis (memE (Load (DTYPE_I 8) (DVALUE_Base DVALUE_Poison))) _)) s) _ at h
  simp only [pre, interp_vis] at h
  change TauTo (VRun ctx (ITree.bind (raise _) _) s) _ at h
  simp only [VRun, raise, Vellvm.Utils.ITreeUtil.trigger_cast', bind_vis, interp_mcfg,
    Vellvm.Semantics.Handlers.Intrinsics.interp_intrinsics, interp_mrec_vis_inr, interp_vis,
    interp_state_vis, subevent, ReSum.resum, Vellvm.Semantics.Handlers.Intrinsics.interp_intrinsics_h,
    case_, Vellvm.Semantics.Handlers.Intrinsics.F_trigger, interp_vellvm_h, ITree.bind_eq,
    ITree.pure_eq, bind_ret_l, fused_trigger, ITree.trigger] at h
  have h2 := TauTo_vis_inv h (by
    obtain ⟨_, _, _, hv⟩ := Equiv.Whole.GlueExamples.raiseUB_vis (T := FusedS × R) msg
    intro w; rw [hv]; exact Equiv.Whole.GlueExamples.vis_ne_tau _ _ w)
  simp only [raiseUB, Vellvm.Utils.ITreeUtil.trigger_cast', unfold_trigger, subevent, ReSum.resum] at h2
  have := congrArg observe h2
  simp at this

/-- The F3 glue's runners have the law (`GlueF3.memUbLaw_rK`): no premise reaches `equiv_F3`. -/
example (F : Vellvm.Utils.IntMaps.IntMap function_denotation) {T : Type}
    (K : exc ⊕ dvalue → CFGtop T) : MemUbLaw (Equiv.Whole.GlueF1.rK F K) :=
  Equiv.Whole.GlueF3.memUbLaw_rK F K

end Equiv.Whole.MemUbLawExamples
