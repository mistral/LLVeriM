/- SPDX-License-Identifier: MIT
This file is a Lean 4 translation of part of InteractionTrees 5.2.1, copyright DeepSpec, distributed
under the MIT licence (LICENSES/InteractionTrees-MIT.txt). The translation, by Mistral AI (2026), is
distributed under the same licence. THIRD-PARTY.md lists the sources and the changes. -/
import ITree.Core
import ITree.Laws

/-!
# Corecursion and sequencing across universes

Rocq's `ITree.bind` and `ITree.iter` take their types in any universes: cumulativity lets a tree
returning a `Type 1` value (a `function_denotation`, say) be bound to a continuation returning a
`Type` value, and back. `ITree.bind` and `ITree.iter` of `ITree.Core` take both types in one
universe, because `corec` keeps its state in the tree's own universe (`Coinductive.cofix` applies the
functor to the state type).

This file gives `corecU`, a corecursion whose state lives in any universe, built from its
approximations directly (the state is consumed when the approximations are built, never stored), and
on it `ITree.bindH` and `ITree.iterH`, Rocq's `ITree.bind` and `ITree.iter` with independent
universes. Each satisfies its Rocq unfolding equation, and each equals `ITree.bind` / `ITree.iter`
when the universes coincide (`bindH_eq_bind`, `iterH_eq_iter`), so these are the same combinators.
-/

universe u v w x

namespace ITree

open Coinductive

variable {E : Type → Type}

namespace itreeF

/-- Map over the subtrees of one layer, between any two universes. -/
def hmap {R : Type u} {α : Type v} {β : Type w} (f : α → β) : itreeF E R α → itreeF E R β
  | .RetF r => .RetF r
  | .TauF t => .TauF (f t)
  | .VisF e k => .VisF e (fun x => f (k x))

theorem map_hmap {R : Type u} {α : Type v} {β γ : Type w} (g : α → β) (h : β → γ)
    (x : itreeF E R α) : (x.hmap g).map h = x.hmap (fun a => h (g a)) := by
  cases x <;> rfl

theorem hmap_hmap {R : Type u} {α : Type v} {β : Type w} {γ : Type x} (g : α → β) (h : β → γ)
    (x : itreeF E R α) : (x.hmap g).hmap h = x.hmap (fun a => h (g a)) := by
  cases x <;> rfl

theorem hmap_id' {R : Type u} {α : Type v} (x : itreeF E R α) : x.hmap (fun a => a) = x := by
  cases x <;> rfl

theorem hmap_eq_map {R : Type u} {α β : Type v} (f : α → β) (x : itreeF E R α) :
    x.hmap f = x.map f := by
  cases x <;> rfl

theorem hmap_congr {R : Type u} {α : Type v} {β : Type w} {f g : α → β} (h : ∀ a, f a = g a)
    (x : itreeF E R α) : x.hmap f = x.hmap g := by
  rw [show f = g from funext h]

end itreeF

section corecU

variable {R : Type u}

/-- The approximations of the tree unfolded from `s` by the coalgebra `f`. -/
def corecApprox {σ : Type w} (f : σ → itreeF E R σ) :
    σ → (n : Nat) → CoIndN (itreeF.{u, max 1 u} E R) n
  | _, 0 => PUnit.unit
  | s, n + 1 => (f s).hmap (fun s' => corecApprox f s' n)

theorem corecApprox_coherent {σ : Type w} (f : σ → itreeF E R σ) :
    ∀ (n m : Nat) (s : σ), coherent (itreeF.{u, max 1 u} E R) (corecApprox f s n) (corecApprox f s m)
  | 0, _, _ => by simp only [coherent]
  | _ + 1, 0, _ => by simp only [coherent]
  | n + 1, m + 1, s => by
    simp only [coherent, corecApprox]
    cases hfs : f s with
    | RetF r => exact .single (Shape.ret r) _ _ _ _ rfl rfl (fun x => nomatch x)
    | TauF s' =>
      exact .single (Shape.tau : Shape E R) _ _ _ _ rfl rfl (fun _ => corecApprox_coherent f n m s')
    | @VisF X e k =>
      refine .single (Shape.vis X e : Shape E R) _ _ _ _ rfl rfl ?_
      intro x
      exact corecApprox_coherent f n m (k (ULift.down (x : ULift.{max 1 u} X)))

/-- Corecursion with the state in any universe: the tree unfolded from `s` by `f`. -/
def corecU {σ : Type w} (f : σ → itreeF E R σ) (s : σ) : itree E R :=
  (CoInd.mk (corecApprox f s) (fun n m => corecApprox_coherent f n m s) () :
    CoInd (itreeF.{u, max 1 u} E R))

theorem corecU_approx {σ : Type w} (f : σ → itreeF E R σ) (s : σ) (n : Nat) :
    CoInd.approx (corecU f s) n = corecApprox f s n := rfl

theorem corecU_eq_go {σ : Type w} (f : σ → itreeF E R σ) (s : σ) :
    corecU f s = go ((f s).hmap (corecU f)) := by
  apply CoInd.ext
  intro n
  cases n with
  | zero => rfl
  | succ n =>
    rw [corecU_approx]
    show _ = CoInd.approx (CoInd.fold (itreeF.{u, max 1 u} E R) ((f s).hmap (corecU f))) (n + 1)
    rw [CoInd.fold_approx, pf_map_eq]
    simp only [corecApprox]
    generalize f s = y
    cases y <;> rfl

theorem observe_corecU {σ : Type w} (f : σ → itreeF E R σ) (s : σ) :
    observe (corecU f s) = (f s).hmap (corecU f) := by
  rw [corecU_eq_go, observe_go]

/-- `corecU` is `corec` when the state is in the tree's universe. -/
theorem corecU_eq_corec {σ : Type (max 1 u)} (f : σ → itreeF E R σ) (s : σ) :
    corecU f s = corec f s :=
  corec_unique f (corecU f) (fun s => by rw [observe_corecU, itreeF.hmap_eq_map]) s

end corecU

/-! ## Sequencing -/

section bindH

/-- The coalgebra of `bindH`: a state `.inl t` is a position in `t`, a state `.inr u` a position in
a continuation tree `u` (as `ITree.subst`). -/
def bindH.step {T : Type u} {U : Type v} (k : T → itree E U) :
    itree E T ⊕ itree E U → itreeF E U (itree E T ⊕ itree E U)
  | .inl t =>
    match observe t with
    | .RetF r => (observe (k r)).hmap .inr
    | .TauF t => .TauF (.inl t)
    | .VisF e h => .VisF e (fun x => .inl (h x))
  | .inr u => (observe u).hmap .inr

/-- Sequencing across universes (Rocq: `ITree.bind`, which cumulativity lets take its types in any
universes). -/
def bindH {T : Type u} {U : Type v} (t : itree E T) (k : T → itree E U) : itree E U :=
  corecU (bindH.step k) (.inl t)

theorem bindH_inr {T : Type u} {U : Type v} (k : T → itree E U) (u : itree E U) :
    corecU (bindH.step k) (.inr u) = u := by
  refine coinduct (fun a b => ∃ u, a = corecU (bindH.step k) (.inr u) ∧ b = u) ?_ ⟨u, rfl, rfl⟩
  rintro a b ⟨u, ha, hb⟩
  rw [ha, hb, observe_corecU]
  simp only [bindH.step, itreeF.hmap_hmap]
  generalize observe u = o
  cases o with
  | RetF r => exact .ret r
  | TauF t => exact .tau ⟨t, rfl, rfl⟩
  | VisF e h => exact .vis e (fun x => ⟨h x, rfl, rfl⟩)

/-- Rocq's `unfold_bind` (`observe_bind`), across universes. -/
theorem unfold_bindH {T : Type u} {U : Type v} (t : itree E T) (k : T → itree E U) :
    observe (bindH t k) = match observe t with
      | .RetF r => observe (k r)
      | .TauF t' => .TauF (bindH t' k)
      | .VisF e h => .VisF e (fun x => bindH (h x) k) := by
  unfold bindH
  rw [observe_corecU]
  simp only [bindH.step]
  generalize observe t = o
  cases o with
  | RetF r =>
    simp only [itreeF.hmap_hmap]
    rw [itreeF.hmap_congr (bindH_inr k), itreeF.hmap_id']
  | TauF t' => rfl
  | VisF e h => rfl

/-- `bindH` is `ITree.bind` when both types are in one universe. -/
theorem bindH_eq_bind {T U : Type u} (t : itree E T) (k : T → itree E U) :
    bindH t k = ITree.bind t k := by
  refine bind_unique k (fun t => bindH t k) (fun t => ?_) t
  apply observe_inj
  rw [unfold_bindH]
  generalize observe t = o
  cases o with
  | RetF r => rfl
  | TauF t' => rw [observe_Tau]
  | VisF e h => rw [observe_Vis]

end bindH

/-! ## Iteration -/

section iterH

/-- The coalgebra of `iterH`: the state is the position in the current iteration's tree. -/
def iterH.step {I : Type w} {R : Type u} (body : I → itree E (I ⊕ R)) :
    itree E (I ⊕ R) → itreeF E R (itree E (I ⊕ R))
  | t =>
    match observe t with
    | .RetF (.inl i') => .TauF (body i')
    | .RetF (.inr r) => .RetF r
    | .TauF t' => .TauF t'
    | .VisF e k => .VisF e k

/-- Iteration across universes (Rocq: `ITree.iter`, whose state type cumulativity lets live in any
universe). -/
def iterH {I : Type w} {R : Type u} (body : I → itree E (I ⊕ R)) (i : I) : itree E R :=
  corecU (iterH.step body) (body i)

theorem iterH_step_bind {I : Type w} {R : Type u} (body : I → itree E (I ⊕ R))
    (t : itree E (I ⊕ R)) :
    corecU (iterH.step body) t = bindH t (fun lr => match lr with
      | .inl i' => Tau (iterH body i')
      | .inr r => Ret r) := by
  refine coinduct_upto (fun a b => ∃ t, a = corecU (iterH.step body) t ∧
    b = bindH t (fun lr => match lr with
      | .inl i' => Tau (iterH body i')
      | .inr r => Ret r)) ?_ ⟨t, rfl, rfl⟩
  rintro a b ⟨t, ha, hb⟩
  rw [ha, hb, observe_corecU, unfold_bindH]
  simp only [iterH.step]
  generalize observe t = o
  cases o with
  | RetF lr =>
    cases lr with
    | inl i' => simp only [observe_Tau, itreeF.hmap]; exact .tau (.inr rfl)
    | inr r => simp only [observe_Ret, itreeF.hmap]; exact .ret r
  | TauF t' => exact .tau (.inl ⟨t', rfl, rfl⟩)
  | VisF e k => exact .vis e (fun x => .inl ⟨k x, rfl, rfl⟩)

/-- Rocq's `unfold_iter`, across universes. -/
theorem unfold_iterH {I : Type w} {R : Type u} (body : I → itree E (I ⊕ R)) (i : I) :
    iterH body i = bindH (body i) (fun lr => match lr with
      | .inl i' => Tau (iterH body i')
      | .inr r => Ret r) :=
  iterH_step_bind body (body i)

/-- `iterH` is `ITree.iter` when both types are in one universe. -/
theorem iterH_eq_iter {I R : Type u} (body : I → itree E (I ⊕ R)) (i : I) :
    iterH body i = ITree.iter body i := by
  refine iter_unique body (fun i => iterH body i) (fun i => ?_) i
  rw [unfold_iterH, bindH_eq_bind]
  rfl

end iterH

end ITree
