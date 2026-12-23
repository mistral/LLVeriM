import Equiv.Whole.MemUbLawExamples

/-!
# The intrinsic-UB law is not implied by the call handler (mutation)

`VInstr.IntrUbLaw r` says that a memory intrinsic event (`MemFam`: `llvm.memcpy`/`memmove`/`memset`,
`malloc`, `free`) whose handler `handle_intrinsicM` raises undefined behaviour is that UB in
`r.run`. It is a `Prop` over `Runner`, as `VInstr.MemUbLaw` (replacing the former
`Runner.intrUb` field). This file shows that it is not vacuous:

* `swapRunner ctx R` satisfies every law of `Runner` and has call handler `ctx`
  (`swapRunner_ctx`, so `ctx = mcfg_ctx F` holds by `rfl`). It runs `VRun ctx` after rewriting
  an intrinsic call with the single argument `poison` (`free(poison)` is UB in every memory,
  `Implementations/Memory.lean:341-344`) to a failure (`raise`).
* `not_intrUbLaw_swap`: `swapRunner` violates `IntrUbLaw`: `free(poison)` reaches a `FailureE`
  event, never the UB that `IntrUbLaw` asks for.
* The runners that the glue instantiates have the law (`intrUbLaw_VRunner`, `IntrUbLaw.exc`,
  `IntrUbLaw.bind`; `GlueF3.intrUbLaw_rK`, `GlueF3.intrUbLaw_main`); the `example`s at the end
  restate them.
-/

open ITree Vellvm.Numeric Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Handlers.Memory
open Equiv.Sim.VInstr
open Equiv.Bridge (VState)
open Vellvm.Semantics.EOU (EOU)
open Equiv.Whole.MemUbLawExamples (TauTo_vis_inv)

set_option autoImplicit false

namespace Equiv.Whole.IntrUbLawExamples
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

/-- The mutated intrinsic events: one with the single argument `poison` fails. -/
def poison1 : List (dtyp × dvalue) → Bool
  | [(_, DVALUE_Base DVALUE_Poison)] => true
  | _ => false

theorem poison1_eq {args : List (dtyp × dvalue)} (h : poison1 args = true) :
    ∃ dt, args = [(dt, DVALUE_Base DVALUE_Poison)] := by
  match args, h with
  | [(dt, DVALUE_Base DVALUE_Poison)], _ => exact ⟨dt, rfl⟩

def swapIntr {X : Type} : IntrinsicE X → CFGtop X
  | e@(Intrinsic _ _ args _) =>
    if poison1 args then raise (string% "swapped: intrinsic of poison") else trigger (intrE e)

/-- The pre-handler of `swapRunner`: `swapIntr` on intrinsic events, every other event unchanged. -/
def swapH : CFGEtop ~> CFGtop := fun e =>
  match e with
  | .inr1 (.inr1 (.inl1 i)) => swapIntr i
  | e => trigger e

/-- The tree with intrinsic calls of `poison` replaced by failures. -/
def pre {R : Type} (t : CFGtop R) : CFGtop R := interp swapH t

theorem pre_vis_other {R X : Type} (e : CFGEtop X) (k : X → CFGtop R) (he : swapH e = trigger e) :
    pre (Vis e k) = Vis e (fun x => Tau (pre (k x))) := by
  simp only [pre, interp_vis, he, bind_trigger]; rfl

theorem pre_raiseUB {R : Type} (m : string) : pre (raiseUB m : CFGtop R) = raiseUB m := by
  simp only [raiseUB, Vellvm.Utils.ITreeUtil.trigger_cast', bind_trigger]
  rw [pre_vis_other _ _ rfl]
  congr 1; funext x; exact nomatch x

theorem EOU_to_itree_ne_ret {T : Type} (r : EOU T) (hr : ∀ v, r ≠ .raise_ret v) {v : T} :
    (EOU_to_itree r : MCFGbot T) ≠ Ret v := by
  intro h
  cases r with
  | raise_ret w => exact hr w rfl
  | _ =>
    have := congrArg observe h
    simp [EOU_to_itree, raise, raiseOOM, raiseUB, Vellvm.Utils.ITreeUtil.trigger_cast', ITree.trigger,
      bind_vis] at this

/-- `handle_intrinsicM` never returns on a single `poison` argument, for a memory intrinsic. -/
theorem intr_poison_noret (t dt : dtyp) (f : string) (va : Option _)
    (fam : Vellvm.Semantics.IntrinsicsDefinitions.intrinsic_family)
    (hf : Vellvm.Semantics.IntrinsicsDefinitions.lookup_intrinsic f = some fam) (hfam : MemFam fam)
    (σ : VState) (σ' : VState) (x : exc ⊕ dvalue) :
    memM_interp (E := MCFGEbot)
      (handle_intrinsicM (Intrinsic t f [(dt, DVALUE_Base DVALUE_Poison)] va)) σ ≠ Ret (σ', x) := by
  intro h
  rw [Equiv.Ops.memM_interp_eq_runMemE] at h
  rcases hfam with rfl | rfl | rfl | rfl | rfl <;>
  simp only [handle_intrinsicM, hf] at h <;>
  exact EOU_to_itree_ne_ret _ (fun v hv => by cases hv) h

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
    rw [pre_vis_other _ _ rfl, VRun_mem ctx e _ s σ' x h, VRun_tau]
    exact .tau (.tau (.tau (.tau (.refl _))))
  intr t f args va fam hf hfam k s σ' x h := by
    have he : swapH (intrE (Intrinsic t f args va)) = trigger (intrE (Intrinsic t f args va)) := by
      show swapIntr (Intrinsic t f args va) = _
      unfold swapIntr
      by_cases hp : poison1 args = true
      · exfalso
        obtain ⟨dt, rfl⟩ := poison1_eq hp
        exact intr_poison_noret t dt f va fam hf hfam s.1 σ' x h
      · simp only [hp]; rfl
    rw [pre_vis_other _ _ he]
    refine (VRun_intr ctx t f args va fam hf hfam _ s σ' x h).trans ?_
    rw [VRun_tau]; exact .tau (.refl _)
  stack e k s ls' x h := by
    rw [pre_vis_other _ _ rfl, VRun_stack ctx e _ s ls' x h, VRun_tau]
    exact .tau (.tau (.tau (.tau (.refl _))))

/-- `swapRunner`'s call handler is `ctx`. -/
theorem swapRunner_ctx (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (R : Type) :
    @Eq (CallE ~> CFGtop) (swapRunner (mcfg_ctx F) R).ctx (mcfg_ctx F) := rfl

/-- `free(poison)` is UB in every memory. -/
theorem free_poison_ub (t dt : dtyp) (va : Option _) (σ : VState) :
    memM_interp (E := MCFGEbot)
      (handle_intrinsicM (Intrinsic t (string% "free") [(dt, DVALUE_Base DVALUE_Poison)] va)) σ =
      raiseUB (string% "Free of a poison pointer.") :=
  Equiv.Sim.InstrF3.memM_interp_ub_of _ _ _ rfl

/-- **Mutation**: `swapRunner (mcfg_ctx F)` has `ctx = mcfg_ctx F` and all of `Runner`'s laws, but
not the intrinsic-UB law. -/
theorem not_intrUbLaw_swap (ctx : CallE ~> CFGtop) (R : Type) (s : FusedS) :
    ¬ IntrUbLaw (swapRunner ctx R) := by
  intro hU
  have h := hU DTYPE_Void (string% "free") [(DTYPE_Pointer, DVALUE_Base DVALUE_Poison)] none
    .Intr_free Equiv.Ops.heap_names_intrinsic.2.1 (.inr (.inr (.inr (.inr rfl))))
    (fun _ => ITree.spin) s _ (free_poison_ub _ _ _ s.1)
  change TauTo (VRun ctx (pre (Vis (intrE (Intrinsic _ _ _ _)) _)) s) _ at h
  simp only [pre, interp_vis] at h
  change TauTo (VRun ctx (ITree.bind (raise _) _) s) _ at h
  simp only [VRun, raise, Vellvm.Utils.ITreeUtil.trigger_cast', bind_vis, interp_mcfg,
    Vellvm.Semantics.Handlers.Intrinsics.interp_intrinsics, interp_mrec_vis_inr, interp_vis,
    interp_state_vis, subevent, ReSum.resum, Vellvm.Semantics.Handlers.Intrinsics.interp_intrinsics_h,
    case_, Vellvm.Semantics.Handlers.Intrinsics.F_trigger, interp_vellvm_h, ITree.bind_eq,
    ITree.pure_eq, bind_ret_l, fused_trigger, ITree.trigger] at h
  have h2 := TauTo_vis_inv h (by
    obtain ⟨_, _, _, hv⟩ := Equiv.Whole.GlueExamples.raiseUB_vis (T := FusedS × R)
      (string% "Free of a poison pointer.")
    intro w; rw [hv]; exact Equiv.Whole.GlueExamples.vis_ne_tau _ _ w)
  simp only [raiseUB, Vellvm.Utils.ITreeUtil.trigger_cast', unfold_trigger, subevent, ReSum.resum] at h2
  have := congrArg observe h2
  simp at this

/-- The glue's callee runner (`GlueF1.rK`) has the law. -/
example (F : Vellvm.Utils.IntMaps.IntMap function_denotation) {T : Type}
    (K : exc ⊕ dvalue → CFGtop T) : IntrUbLaw (Equiv.Whole.GlueF1.rK F K) :=
  Equiv.Whole.GlueF3.intrUbLaw_rK F K

/-- `@main`'s runner (`bindRunner` with `mainK`, under `run_exc`) has the law. -/
example (F : Vellvm.Utils.IntMaps.IntMap function_denotation) {A : Type}
    (K : exc ⊕ A → CFGtop (exc ⊕ dvalue)) :
    IntrUbLaw (excRunner (bindRunner (VRunner (mcfg_ctx F) (exc ⊕ dvalue)) mainK) K) :=
  Equiv.Whole.GlueF3.intrUbLaw_main F K

end Equiv.Whole.IntrUbLawExamples
