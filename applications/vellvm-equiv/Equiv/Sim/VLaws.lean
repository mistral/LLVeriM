import Equiv.Obs

/-!
# Symbolic execution of Vellvm's trees: the laws

The kernel cannot evaluate Vellvm's whole-program tree: well-founded
definitions are opaque to it, and observing a `CoInd` tree is exponential. A run is instead
computed by **rewriting**, with the unfolding equations of the ITree library (`ITree/Laws.lean`,
`ITree/Hetero.lean`) and the equations Lean generates for the well-founded definitions. This file
gives what the library lacks:

* `ITree.interp_bind`, `ITree.interp_state_bind`, `ITree.interp_mrec_bind`: the interpreters
  distribute over `bind` (Rocq: `interp_bind`, `interp_state_bind`, `interp_mrec_bind`, up to
  `eq_itree`, here equalities), proved by coinduction;
* `run_exc` as an `iterH` (`run_exc_eq_iterH`), so `unfold_iterH` unfolds it;
* the observation of a tree from its first node: `ObsV` of a `Tau`, of a `Ret`, of a `Vis` of each
  family (`ObsV_tau`, `ObsV_ret`, ...), so that a tree rewritten to `Tau (Tau ... (Ret r))`
  is observed by `simp`.

None of these is an equivalence statement.
-/

namespace ITree

universe u v w

variable {E F : Type → Type}

/-- A tree is a `Ret`, a `Tau` or a `Vis`. -/
theorem itree_cases {R : Type} (t : itree E R) :
    (∃ r, t = Ret r) ∨ (∃ t', t = Tau t') ∨ (∃ (X : Type) (e : E X) (k : X → itree E R), t = Vis e k) := by
  cases h : observe t with
  | RetF r => exact .inl ⟨r, observe_eq_RetF h⟩
  | TauF t' => exact .inr (.inl ⟨t', observe_eq_TauF h⟩)
  | VisF e k => exact .inr (.inr ⟨_, e, k, observe_eq_VisF h⟩)

theorem interp_bind {T U : Type} (h : E ~> itree F) (t : itree E T) (k : T → itree E U) :
    interp h (ITree.bind t k) = ITree.bind (interp h t) (fun x => interp h (k x)) := by
  refine coinduct_upto (fun a b =>
    (∃ t, a = interp h (ITree.bind t k) ∧ b = ITree.bind (interp h t) (fun x => interp h (k x))) ∨
    (∃ (X : Type) (u : itree F X) (kk : X → itree E T),
      a = ITree.bind u (fun x => Tau (interp h (ITree.bind (kk x) k))) ∧
      b = ITree.bind u (fun x => Tau (ITree.bind (interp h (kk x)) (fun x => interp h (k x)))))) ?_ (.inl ⟨t, rfl, rfl⟩)
  have hu : ∀ (X : Type) (u : itree F X) (kk : X → itree E T), eqF (fun a b => ((∃ t, a = interp h (ITree.bind t k) ∧ b = ITree.bind (interp h t) (fun x => interp h (k x))) ∨
    (∃ (X : Type) (u : itree F X) (kk : X → itree E T),
      a = ITree.bind u (fun x => Tau (interp h (ITree.bind (kk x) k))) ∧
      b = ITree.bind u (fun x => Tau (ITree.bind (interp h (kk x)) (fun x => interp h (k x)))))) ∨ a = b)
      (observe (ITree.bind u (fun x => Tau (interp h (ITree.bind (kk x) k)))))
      (observe (ITree.bind u (fun x => Tau (ITree.bind (interp h (kk x)) (fun x => interp h (k x)))))) := by
    intro X u kk
    rcases itree_cases u with ⟨x, rfl⟩ | ⟨u', rfl⟩ | ⟨Y, e, g, rfl⟩
    · simp only [bind_ret_l, observe_Tau]; exact .tau (.inl (.inl ⟨kk x, rfl, rfl⟩))
    · simp only [bind_tau, observe_Tau]; exact .tau (.inl (.inr ⟨_, u', kk, rfl, rfl⟩))
    · simp only [bind_vis, observe_Vis]; exact .vis e (fun y => .inl (.inr ⟨_, g y, kk, rfl, rfl⟩))
  rintro a b (⟨t, rfl, rfl⟩ | ⟨X, u, kk, rfl, rfl⟩)
  · rcases itree_cases t with ⟨r, rfl⟩ | ⟨t', rfl⟩ | ⟨Y, e, kk, rfl⟩
    · simp only [bind_ret_l, interp_ret]; exact eqF.refl (fun _ => .inr rfl) _
    · simp only [bind_tau, interp_tau, observe_Tau]; exact .tau (.inl (.inl ⟨t', rfl, rfl⟩))
    · simp only [bind_vis, interp_vis, bind_bind, bind_tau]; exact hu _ _ _
  · exact hu X u kk

theorem interp_state_bind {S T U : Type} (h : E ~> stateT S (itree F)) (t : itree E T)
    (k : T → itree E U) (s : S) :
    interp_state h (ITree.bind t k) s =
      ITree.bind (interp_state h t s) (fun sx => interp_state h (k sx.2) sx.1) := by
  let sim := fun (a b : itree F (S × U)) =>
    (∃ t s, a = interp_state h (ITree.bind t k) s ∧ b = ITree.bind (interp_state h t s) (fun sx => interp_state h (k sx.2) sx.1)) ∨
    (∃ (X : Type) (u : itree F (S × X)) (kk : X → itree E T),
      a = ITree.bind u (fun sx => Tau (interp_state h (ITree.bind (kk sx.2) k) sx.1)) ∧
      b = ITree.bind u (fun sx => Tau (ITree.bind (interp_state h (kk sx.2) sx.1) (fun sx => interp_state h (k sx.2) sx.1))))
  have hu : ∀ (X : Type) (u : itree F (S × X)) (kk : X → itree E T), eqF (fun a b => sim a b ∨ a = b)
      (observe (ITree.bind u (fun sx => Tau (interp_state h (ITree.bind (kk sx.2) k) sx.1))))
      (observe (ITree.bind u (fun sx => Tau (ITree.bind (interp_state h (kk sx.2) sx.1) (fun sx => interp_state h (k sx.2) sx.1))))) := by
    intro X u kk
    rcases itree_cases u with ⟨x, rfl⟩ | ⟨u', rfl⟩ | ⟨Y, e, g, rfl⟩
    · simp only [bind_ret_l, observe_Tau]; exact .tau (.inl (.inl ⟨kk x.2, x.1, rfl, rfl⟩))
    · simp only [bind_tau, observe_Tau]; exact .tau (.inl (.inr ⟨_, u', kk, rfl, rfl⟩))
    · simp only [bind_vis, observe_Vis]; exact .vis e (fun y => .inl (.inr ⟨_, g y, kk, rfl, rfl⟩))
  refine coinduct_upto sim ?_ (.inl ⟨t, s, rfl, rfl⟩)
  rintro a b (⟨t, s, rfl, rfl⟩ | ⟨X, u, kk, rfl, rfl⟩)
  · rcases itree_cases t with ⟨r, rfl⟩ | ⟨t', rfl⟩ | ⟨Y, e, kk, rfl⟩
    · simp only [bind_ret_l, interp_state_ret]; exact eqF.refl (fun _ => .inr rfl) _
    · simp only [bind_tau, interp_state_tau, observe_Tau]; exact .tau (.inl (.inl ⟨t', s, rfl, rfl⟩))
    · simp only [bind_vis, interp_state_vis, bind_bind, bind_tau]; exact hu _ _ _
  · exact hu X u kk


/-- Rocq: `interp_mrec_bind`. -/
theorem interp_mrec_bind {D : Type → Type} {T U : Type} (ctx : D ~> itree (D +' E))
    (t : itree (D +' E) T) (k : T → itree (D +' E) U) :
    interp_mrec ctx (ITree.bind t k) = ITree.bind (interp_mrec ctx t) (fun x => interp_mrec ctx (k x)) := by
  refine coinduct_upto (fun a b => ∃ t, a = interp_mrec ctx (ITree.bind t k) ∧
      b = ITree.bind (interp_mrec ctx t) (fun x => interp_mrec ctx (k x))) ?_ ⟨t, rfl, rfl⟩
  rintro a b ⟨t, rfl, rfl⟩
  cases h : observe t with
  | RetF r => rw [observe_eq_RetF h]; simp only [bind_ret_l, interp_mrec_ret]; exact eqF.refl (fun _ => .inr rfl) _
  | TauF t' => rw [observe_eq_TauF h]; simp only [bind_tau, interp_mrec_tau, observe_Tau]; exact .tau (.inl ⟨t', rfl, rfl⟩)
  | VisF e kk =>
    rw [observe_eq_VisF h]
    cases e with
    | inl1 d =>
      simp only [bind_vis, interp_mrec_vis_inl, bind_tau, observe_Tau]
      exact .tau (.inl ⟨_, by rw [bind_bind], rfl⟩)
    | inr1 e =>
      simp only [bind_vis, interp_mrec_vis_inr, observe_Vis, bind_tau]
      refine .vis e (fun x => .inl ⟨Tau (kk x), ?_, ?_⟩)
      · simp only [interp_mrec_tau, bind_tau]
      · simp only [interp_mrec_tau, bind_tau]

/-! ### Sequencing and iteration, step by step

`unfold_iter` cannot be a `simp` lemma: its right side contains `ITree.iter` again, under a
binder, so `simp` would unfold it forever. `iter_step` names the continuation `iter_k body`
instead, which unfolds only on a constructor (`iter_k_inl`, `iter_k_inr`): an iteration is
unfolded once per round that the run actually takes. Likewise for `iterH`. -/

/-- The continuation of one round of `ITree.iter body`. -/
def iter_k {I R : Type} (body : I → itree E (I ⊕ R)) : I ⊕ R → itree E R
  | .inl i' => Tau (ITree.iter body i')
  | .inr r => Ret r

theorem iter_step {I R : Type} (body : I → itree E (I ⊕ R)) (i : I) :
    ITree.iter body i = ITree.bind (body i) (iter_k body) := by
  rw [unfold_iter]; rfl

@[simp] theorem iter_k_inl {I R : Type} (body : I → itree E (I ⊕ R)) (i : I) :
    iter_k body (.inl i) = Tau (ITree.iter body i) := rfl

@[simp] theorem iter_k_inr {I R : Type} (body : I → itree E (I ⊕ R)) (r : R) :
    iter_k body (.inr r) = Ret r := rfl

@[simp] theorem bindH_ret {T : Type u} {U : Type v} (r : T) (k : T → itree E U) :
    bindH (Ret r) k = k r := by
  apply observe_inj; rw [unfold_bindH, observe_Ret]

@[simp] theorem bindH_tau {T : Type u} {U : Type v} (t : itree E T) (k : T → itree E U) :
    bindH (Tau t) k = Tau (bindH t k) := by
  apply observe_inj; rw [unfold_bindH, observe_Tau, observe_Tau]

@[simp] theorem bindH_vis {T : Type u} {U : Type v} {X : Type} (e : E X) (h : X → itree E T)
    (k : T → itree E U) : bindH (Vis e h) k = Vis e (fun x => bindH (h x) k) := by
  apply observe_inj; rw [unfold_bindH, observe_Vis, observe_Vis]

/-- The continuation of one round of `iterH body`. -/
def iterH_k {I : Type w} {R : Type u} (body : I → itree E (I ⊕ R)) : I ⊕ R → itree E R
  | .inl i' => Tau (iterH body i')
  | .inr r => Ret r

theorem iterH_step {I : Type w} {R : Type u} (body : I → itree E (I ⊕ R)) (i : I) :
    iterH body i = bindH (body i) (iterH_k body) := by
  rw [unfold_iterH]; rfl

@[simp] theorem iterH_k_inl {I : Type w} {R : Type u} (body : I → itree E (I ⊕ R)) (i : I) :
    iterH_k body (.inl i) = Tau (iterH body i) := rfl

@[simp] theorem iterH_k_inr {I : Type w} {R : Type u} (body : I → itree E (I ⊕ R)) (r : R) :
    iterH_k body (.inr r) = Ret r := rfl

end ITree

namespace Vellvm.Semantics.Denotation
open ITree Vellvm.Semantics.LLVMEvents

variable [Vellvm.Semantics.Interfaces.Params.Params]

/-- `run_exc` (`Denotation.lean`, a `corecU`) as an `iterH`, so that `unfold_iterH` unfolds it. The
body is `run_exc`'s, literally. -/
theorem run_exc_eq_iterH {A : Type} (t : CFGtop A) : run_exc t = iterH (fun (u : CFGtop A) =>
       (match observe u with
        | .RetF a => Ret (.inr (.inr a))
        | .TauF u' => Ret (.inl u')
        | .VisF e k =>
            match exc_of_event e with
            | some x => Ret (.inr (.inl x))
            | none => Vis e (fun y => Ret (.inl (k y))) : CFGtop (CFGtop A ⊕ (exc ⊕ A)))) t := by
  unfold run_exc iterH
  rw [corecU_eq_corec]
  rfl


/-! `run_exc` on each constructor: these unfold it one node at a time. -/

@[simp] theorem run_exc_ret {A : Type} (a : A) : run_exc (Ret a : CFGtop A) = Ret (.inr a) := by
  rw [run_exc_eq_iterH, iterH_step]; simp only [observe_Ret, bindH_ret, iterH_k_inr]

@[simp] theorem run_exc_tau {A : Type} (t : CFGtop A) : run_exc (Tau t) = Tau (run_exc t) := by
  rw [run_exc_eq_iterH, iterH_step]; simp only [observe_Tau, bindH_ret, iterH_k_inl]
  rw [← run_exc_eq_iterH]

@[simp] theorem run_exc_vis {A X : Type} (e : CFGEtop X) (k : X → CFGtop A) :
    run_exc (Vis e k) = match exc_of_event e with
      | some x => Ret (.inl x)
      | none => Vis e (fun y => Tau (run_exc (k y))) := by
  rw [run_exc_eq_iterH, iterH_step]; simp only [observe_Vis]
  split <;> simp only [bindH_ret, bindH_vis, iterH_k_inr, iterH_k_inl, ← run_exc_eq_iterH]

end Vellvm.Semantics.Denotation

namespace Equiv

open ITree
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite

attribute [local instance] IPZ IPZTheory

@[simp] theorem Out.empty_append (o : Out) : ({} : Out) ++ o = o := rfl

/-! ## The observation of a tree, from its first node -/

@[simp] theorem V.node_Ret (r : Vellvm.Semantics.InterpretationStack.FusedS × dvalue) : V.node (Ret r : V.Tree) = .inr (.ret r.2) := by
  simp [V.node, observe_Ret]

@[simp] theorem V.node_Tau (t : V.Tree) : V.node (Tau t) = .inl ({}, t) := by
  simp [V.node, observe_Tau]

/-- A node that ends the run: its observation is its end, with no output. -/
theorem ObsV_of_node_inr {t : V.Tree} {e : End dvalue} (h : V.node t = .inr e) (o : Obs dvalue) :
    ObsV t o ↔ o = .fin {} e := by
  constructor
  · intro ho; exact ObsV.unique ho (.done h)
  · rintro rfl; exact .done h

/-- A node that continues: the run ends after its output and the rest's. -/
theorem ObsV_of_node_inl {t t' : V.Tree} {w : Out} (h : V.node t = .inl (w, t')) (o : Out)
    (e : End dvalue) : ObsV t (.fin o e) ↔ ∃ o', o = w ++ o' ∧ ObsV t' (.fin o' e) := by
  constructor
  · intro ho
    generalize hx : Obs.fin o e = x at ho
    cases ho with
    | done h' => rw [h] at h'; cases h'
    | step h' ho' =>
      rw [h] at h'; cases h'; cases hx; exact ⟨_, rfl, ho'⟩
    | div => cases hx
  · rintro ⟨o', rfl, ho⟩; exact .step h ho

/-- A `Tau` is skipped. -/
@[simp] theorem ObsV_Tau (t : V.Tree) (o : Out) (e : End dvalue) :
    ObsV (Tau t) (.fin o e) ↔ ObsV t (.fin o e) := by
  rw [ObsV_of_node_inl (V.node_Tau t)]; simp

/-- A `Ret` ends the run with its value. The output is `{}`: a `Ret` writes nothing. -/
@[simp] theorem ObsV_Ret (r : Vellvm.Semantics.InterpretationStack.FusedS × dvalue) (o : Out)
    (e : End dvalue) : ObsV (Ret r : V.Tree) (.fin o e) ↔ o = {} ∧ e = .ret r.2 := by
  rw [ObsV_of_node_inr (V.node_Ret r)]; simp

/-- An undefined-behaviour event ends the run with `ub`. -/
@[simp] theorem ObsV_Vis_UB (u : Unit) (k : Empty → V.Tree) (o : Out) (e : End dvalue) :
    ObsV (Vis (.inr1 (.inr1 (.inr1 (.inl1 (UBE.ThrowUB u))))) k : V.Tree) (.fin o e) ↔
      o = {} ∧ e = .ub := by
  rw [ObsV_of_node_inr (t := (Vis (.inr1 (.inr1 (.inr1 (.inl1 (UBE.ThrowUB u))))) k : V.Tree))
    (e := .ub) (by simp [V.node, observe_Vis])]
  simp

/-- An `IO_stdout` event writes its bytes to `stdout` and continues (`V.node`, Obs.lean). -/
theorem ObsV_Vis_stdout (b : List Vellvm.Semantics.VellvmIntegers.int8) (k : Unit → V.Tree) (o : Out)
    (e : End dvalue) :
    ObsV (Vis (.inl1 (IO_stdout b)) k : V.Tree) (.fin o e) ↔
      ∃ o', o = { out := V.bytes b } ++ o' ∧ ObsV (k ()) (.fin o' e) :=
  ObsV_of_node_inl (t := (Vis (.inl1 (IO_stdout b)) k : V.Tree)) (by simp [V.node, observe_Vis]) o e

end Equiv

namespace ITree

universe u v

/-- `stateT`'s `bind`, unfolded. -/
theorem stateT_bind_eq {S A B : Type u} {M : Type u → Type v} [Monad M] (m : stateT S M A)
    (k : A → stateT S M B) : (m >>= k) = fun s => m s >>= fun sa => k sa.2 sa.1 := rfl

/-- `stateT`'s `pure`, unfolded. -/
theorem stateT_pure_eq {S A : Type u} {M : Type u → Type v} [Monad M] (a : A) :
    (pure a : stateT S M A) = fun s => pure (s, a) := rfl

/-- `stateT`'s `bind`, applied to a state (simp does not rewrite over-applied `bind`). -/
@[simp] theorem stateT_bind_app {S A B : Type u} {M : Type u → Type v} [Monad M] (m : stateT S M A)
    (k : A → stateT S M B) (s : S) : (m >>= k) s = (m s >>= fun sa => k sa.2 sa.1) := rfl

/-- `stateT`'s `pure`, applied to a state. -/
@[simp] theorem stateT_pure_app {S A : Type u} {M : Type u → Type v} [Monad M] (a : A) (s : S) :
    (pure a : stateT S M A) s = pure (s, a) := rfl

end ITree
