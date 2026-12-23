/- SPDX-License-Identifier: MIT
This file is a Lean 4 translation of part of InteractionTrees 5.2.1, copyright DeepSpec, distributed
under the MIT licence (LICENSES/InteractionTrees-MIT.txt). The translation, by Mistral AI (2026), is
distributed under the same licence. THIRD-PARTY.md lists the sources and the changes. -/
import Coinductive.CoInd

/-!
# Interaction trees

The part of the Rocq ITree library (InteractionTrees 5.2.1) that Vellvm's semantics uses, with the
same names and the same meaning.

An interaction tree is the final coalgebra of `itreeF`, built with `Coinductive.CoInd` (coherent
approximation sequences), so equality of interaction trees is strong bisimilarity: Rocq's
`eq_itree` is `=` here. Every combinator that Rocq defines with `cofix` is defined here by plain
corecursion (`corec`), and `ITree.Laws` proves that it satisfies the unfolding equation that the
Rocq library proves of it (`unfold_bind`, `unfold_iter`, `unfold_interp`, ...). A guarded
unfolding equation has one solution in the final coalgebra, so each combinator is the Rocq one.

Universes. Event families are `E : Type → Type`, as in Rocq. A node `VisF {X : Type} e k` stores
the answer type `X`, so `itree E R` lives in `Type (max 1 u)` when `R : Type u`. Rocq hides this
level behind cumulativity; here it is explicit.
-/

universe u v

namespace ITree

open Coinductive

/-! ## The functor and the type -/

/-- One layer of an interaction tree (Rocq: `itreeF`). -/
inductive itreeF (E : Type → Type) (R : Type u) (itree : Type v) : Type (max 1 u v) where
  | RetF (r : R)
  | TauF (t : itree)
  | VisF {X : Type} (e : E X) (k : X → itree)

namespace itreeF

variable {E : Type → Type} {R : Type u}

/-- Map over the subtrees of one layer. -/
def map {α : Type v} {β : Type v} (f : α → β) : itreeF E R α → itreeF E R β
  | .RetF r => .RetF r
  | .TauF t => .TauF (f t)
  | .VisF e k => .VisF e (fun x => f (k x))

@[simp] theorem map_RetF {α β : Type v} (f : α → β) (r : R) :
    (RetF r : itreeF E R α).map f = .RetF r := rfl
@[simp] theorem map_TauF {α β : Type v} (f : α → β) (t : α) :
    (TauF t : itreeF E R α).map f = .TauF (f t) := rfl
@[simp] theorem map_VisF {α β : Type v} (f : α → β) {X : Type} (e : E X) (k : X → α) :
    (VisF e k : itreeF E R α).map f = .VisF e (fun x => f (k x)) := rfl

theorem map_map {α β γ : Type v} (f : α → β) (g : β → γ) (x : itreeF E R α) :
    (x.map f).map g = x.map (fun a => g (f a)) := by
  cases x <;> rfl

theorem map_id' {α : Type v} (x : itreeF E R α) : x.map (fun a => a) = x := by
  cases x <;> rfl

end itreeF

/-- The shapes of a layer: what a layer holds besides its subtrees. -/
inductive Shape (E : Type → Type) (R : Type u) : Type (max 1 u) where
  | ret (r : R)
  | tau
  | vis (X : Type) (e : E X)

/-- The positions of the subtrees of a layer of each shape. -/
def Shape.Out {E : Type → Type} {R : Type u} : Shape E R → Type (max 1 u)
  | .ret _ => PEmpty
  | .tau => PUnit
  | .vis X _ => ULift X

instance instPF (E : Type → Type) (R : Type u) : PF (itreeF.{u, max 1 u} E R) where
  P := ⟨Shape E R, Shape.Out⟩
  unpack
    | .RetF r => .obj (.ret r) (fun x => nomatch x)
    | .TauF t => .obj .tau (fun _ => t)
    | .VisF (X := X) e k => .obj (.vis X e) (fun x => k x.down)
  pack
    | .obj (.ret r) _ => .RetF r
    | .obj .tau k => .TauF (k ⟨⟩)
    | .obj (.vis _ e) k => .VisF e (fun x => k ⟨x⟩)
    | .obj_dummy e => nomatch e
  unpack_pack x := by cases x <;> rfl
  pack_unpack x := by
    rcases x with ⟨i, k⟩ | ⟨⟨⟩⟩
    cases i with
    | ret r => simp only; congr; funext x; exact nomatch x
    | tau => rfl
    | vis X e => rfl

/-- Interaction trees (Rocq: `CoInductive itree E R := go { _observe : itreeF E R (itree E R) }`). -/
def itree (E : Type → Type) (R : Type u) : Type (max 1 u) :=
  CoInd (itreeF.{u, max 1 u} E R)

section basics

variable {E : Type → Type} {R : Type u}

/-- Build a tree from its first layer (Rocq: `go`). -/
def go (t : itreeF E R (itree E R)) : itree E R :=
  CoInd.fold (itreeF.{u, max 1 u} E R) t

/-- The first layer of a tree (Rocq: `observe`). -/
def observe (t : itree E R) : itreeF E R (itree E R) :=
  CoInd.unfold (itreeF.{u, max 1 u} E R) t

@[simp] theorem observe_go (t : itreeF E R (itree E R)) : observe (go t) = t :=
  unfold_fold _ t

@[simp] theorem go_observe (t : itree E R) : go (observe t) = t :=
  fold_unfold _ t

theorem observe_inj {t₁ t₂ : itree E R} (h : observe t₁ = observe t₂) : t₁ = t₂ := by
  rw [← go_observe t₁, ← go_observe t₂, h]

/-- A tree that returns `r` (Rocq notation: `Ret r`). -/
def Ret (r : R) : itree E R := go (.RetF r)

/-- A silent step (Rocq notation: `Tau t`). -/
def Tau (t : itree E R) : itree E R := go (.TauF t)

/-- An event `e`, continued by `k` with its answer (Rocq notation: `Vis e k`). -/
def Vis {X : Type} (e : E X) (k : X → itree E R) : itree E R := go (.VisF e k)

@[simp] theorem observe_Ret (r : R) : observe (Ret r : itree E R) = .RetF r := observe_go _
@[simp] theorem observe_Tau (t : itree E R) : observe (Tau t) = .TauF t := observe_go _
@[simp] theorem observe_Vis {X : Type} (e : E X) (k : X → itree E R) :
    observe (Vis e k) = .VisF e k := observe_go _

theorem pf_map_eq {α β : Type (max 1 u)} (f : α → β) (x : itreeF.{u, max 1 u} E R α) :
    PF.map (itreeF.{u, max 1 u} E R) f x = x.map f := by
  cases x <;> rfl

/-- Corecursion: the tree unfolded from the state `s` by the coalgebra `f`. -/
def corec {σ : Type (max 1 u)} (f : σ → itreeF E R σ) (s : σ) : itree E R :=
  cofix (itreeF.{u, max 1 u} E R) f s

theorem observe_corec {σ : Type (max 1 u)} (f : σ → itreeF E R σ) (s : σ) :
    observe (corec f s) = (f s).map (corec f) := by
  unfold observe corec
  rw [cofix_eq, unfold_fold, pf_map_eq]
  rfl

end basics

/-! ## Event families -/

/-- The sum of two event families (Rocq: `sum1`, notation `E +' F`). -/
inductive sum1 (E₁ E₂ : Type → Type) (X : Type) : Type where
  | inl1 (e : E₁ X)
  | inr1 (e : E₂ X)

@[inherit_doc] infixr:60 " +' " => sum1

/-- The empty event family (Rocq: `void1`). -/
inductive void1 : Type → Type

/-- An embedding of the events `E` into the events `F` (Rocq: `ReSum`, notation `E -< F`). -/
class ReSum (E F : Type → Type) where
  resum : {X : Type} → E X → F X

@[inherit_doc] infix:59 " -< " => ReSum

/-- Embed an event (Rocq: `subevent`). -/
def subevent {E F : Type → Type} [ReSum E F] {X : Type} (e : E X) : F X := ReSum.resum e

instance (priority := high) ReSum_id {E : Type → Type} : E -< E := ⟨fun e => e⟩

instance ReSum_sum {E F G : Type → Type} [E -< G] [F -< G] : (E +' F) -< G :=
  ⟨fun e => match e with
    | .inl1 a => ReSum.resum a
    | .inr1 b => ReSum.resum b⟩

instance ReSum_inl {E F G : Type → Type} [E -< F] : E -< (F +' G) := ⟨fun e => .inl1 (ReSum.resum e)⟩

instance ReSum_inr {E F G : Type → Type} [E -< G] : E -< (F +' G) := ⟨fun e => .inr1 (ReSum.resum e)⟩

instance ReSum_empty {E : Type → Type} : void1 -< E := ⟨fun e => nomatch e⟩

/-- A handler: events of `E` interpreted in the monad `M` (Rocq: `E ~> M`). Rocq's `M` has type
`Type → Type` and takes `itree F : Type → Type 1` by cumulativity; here `M`'s codomain is a
universe parameter. -/
abbrev Handler (E : Type → Type) (M : Type → Type v) : Type (max 1 v) := {X : Type} → E X → M X

@[inherit_doc] infixr:50 " ~> " => Handler

/-- Case analysis on a sum of events (Rocq: `case_`). -/
def case_ {E F : Type → Type} {M : Type → Type v} (h₁ : E ~> M) (h₂ : F ~> M) : (E +' F) ~> M :=
  fun e => match e with
    | .inl1 e => h₁ e
    | .inr1 e => h₂ e

/-! ## Monadic structure -/

section monad

variable {E : Type → Type}

/-- Substitution (Rocq: `ITree.subst`): run `t`, then continue with `k` on its result. The state
`.inl t` is a position in `t`; the state `.inr u` a position in a continuation tree `u`. -/
def subst {T U : Type u} (k : T → itree E U) (t : itree E T) : itree E U :=
  corec (σ := itree E T ⊕ itree E U)
    (fun s => match s with
      | .inl t =>
        match observe t with
        | .RetF r => (observe (k r)).map .inr
        | .TauF t => .TauF (.inl t)
        | .VisF e h => .VisF e (fun x => .inl (h x))
      | .inr u => (observe u).map .inr)
    (.inl t)

/-- Sequencing (Rocq: `ITree.bind`). -/
def bind {T U : Type u} (t : itree E T) (k : T → itree E U) : itree E U := subst k t

instance : Monad (itree E) where
  pure := Ret
  bind := bind

/-- Map over the result (Rocq: `ITree.map`). -/
def map {R S : Type u} (f : R → S) (t : itree E R) : itree E S := bind t (fun x => Ret (f x))

/-- Trigger an event of a family embedded in the tree's (Rocq: `trigger`, which is
`ITree.trigger` after `subevent`; Rocq's `ITree.trigger e` is `trigger e` at the identity
embedding `ReSum_id`). -/
def trigger {F : Type → Type} [F -< E] {X : Type} (e : F X) : itree E X :=
  Vis (subevent e) (fun x => Ret x)

/-- Iteration (Rocq: `ITree.iter`): run `body` from `i`; on `inl i'` take a silent step and loop
from `i'`, on `inr r` return `r`. The state is the position in the current iteration's tree. -/
def iter {I R : Type u} (body : I → itree E (I ⊕ R)) (i : I) : itree E R :=
  corec (σ := itree E (I ⊕ R))
    (fun t => match observe t with
      | .RetF (.inl i') => .TauF (body i')
      | .RetF (.inr r) => .RetF r
      | .TauF t' => .TauF t'
      | .VisF e k => .VisF e k)
    (body i)

/-- A silent loop (Rocq: `ITree.spin`). -/
def spin {R : Type u} : itree E R :=
  corec (σ := PUnit) (fun _ => .TauF ⟨⟩) ⟨⟩

/-- Translate the events of a tree (Rocq: `translate`). -/
def translate {F : Type → Type} {R : Type u} (h : {X : Type} → E X → F X) :
    itree E R → itree F R :=
  corec (fun t => match observe t with
    | .RetF r => .RetF r
    | .TauF t => .TauF t
    | .VisF e k => .VisF (h e) k)

end monad

/-! ## Interpreters -/

section interp

variable {E F : Type → Type}

/-- Interpret the events of a tree as trees of other events (Rocq: `interp` at the monad
`itree F`). Rocq defines it with `ITree.iter` over the source tree; it unfolds as
`interp h t ≅ match observe t with RetF r => Ret r | TauF t => Tau (interp h t)
| VisF e k => h e >>= fun x => Tau (interp h (k x))` (`unfold_interp`), and so does this
definition (`ITree.Laws`). A state `.inl t` is a position in the source tree, a state
`.inr ⟨X, u, k⟩` a position in the handler's tree `u` with the source continuation `k`. -/
def interp {R : Type u} (h : E ~> itree F) (t : itree E R) : itree F R :=
  corec (σ := itree E R ⊕ ((X : Type) × itree F X × (X → itree E R)))
    (fun s =>
      let handler (X : Type) (u : itree F X) (k : X → itree E R) :
          itreeF F R (itree E R ⊕ ((X : Type) × itree F X × (X → itree E R))) :=
        match observe u with
        | .RetF x => .TauF (.inl (k x))
        | .TauF u' => .TauF (.inr ⟨X, u', k⟩)
        | .VisF e g => .VisF e (fun y => .inr ⟨X, g y, k⟩)
      match s with
      | .inl t =>
        match observe t with
        | .RetF r => .RetF r
        | .TauF t => .TauF (.inl t)
        | .VisF (X := X) e k => handler X (h e) k
      | .inr ⟨X, u, k⟩ => handler X u k)
    (.inl t)

/-- The state monad transformer of the ITree library (Rocq: `Monads.stateT`): the state comes
first in the result pair. -/
def stateT (S : Type u) (M : Type u → Type v) (A : Type u) : Type (max u v) := S → M (S × A)

instance {S : Type u} {M : Type u → Type v} [Monad M] : Monad (stateT S M) where
  pure a := fun s => pure (s, a)
  bind m k := fun s => m s >>= fun sa => k sa.2 sa.1

/-- Interpret the events of a tree as state transformers over trees of other events (Rocq:
`interp_state`). It unfolds as `interp_state h t s ≅ match observe t with
RetF r => Ret (s, r) | TauF t => Tau (interp_state h t s)
| VisF e k => h e s >>= fun sx => Tau (interp_state h (k sx.2) sx.1)` (`unfold_interp_state`). -/
def interp_state {S : Type} {R : Type} (h : E ~> stateT S (itree F)) (t : itree E R) :
    stateT S (itree F) R := fun s =>
  corec (σ := (itree E R × S) ⊕ ((X : Type) × itree F (S × X) × (X → itree E R)))
    (fun st =>
      let handler (X : Type) (u : itree F (S × X)) (k : X → itree E R) :
          itreeF F (S × R) ((itree E R × S) ⊕ ((X : Type) × itree F (S × X) × (X → itree E R))) :=
        match observe u with
        | .RetF sx => .TauF (.inl (k sx.2, sx.1))
        | .TauF u' => .TauF (.inr ⟨X, u', k⟩)
        | .VisF e g => .VisF e (fun y => .inr ⟨X, g y, k⟩)
      match st with
      | .inl (t, s) =>
        match observe t with
        | .RetF r => .RetF (s, r)
        | .TauF t => .TauF (.inl (t, s))
        | .VisF (X := X) e k => handler X (h e s) k
      | .inr ⟨X, u, k⟩ => handler X u k)
    (.inl (t, s))

/-- Tie the knot of mutually recursive calls (Rocq: `interp_mrec`): the events of `D` are calls,
answered by running their bodies `ctx d`. It unfolds as `interp_mrec ctx t ≅ match observe t with
RetF r => Ret r | TauF t => Tau (interp_mrec ctx t)
| VisF (inl1 d) k => Tau (interp_mrec ctx (ctx d >>= k))
| VisF (inr1 e) k => Vis e (fun x => Tau (interp_mrec ctx (k x)))`. -/
def interp_mrec {D : Type → Type} {R : Type} (ctx : D ~> itree (D +' E)) :
    itree (D +' E) R → itree E R :=
  corec (fun t => match observe t with
    | .RetF r => .RetF r
    | .TauF t => .TauF t
    | .VisF (.inl1 d) k => .TauF (bind (ctx d) k)
    | .VisF (.inr1 e) k => .VisF e (fun x => go (.TauF (k x))))

/-- Run a call of the mutually recursive family `ctx` (Rocq: `mrec`). -/
def mrec {D : Type → Type} (ctx : D ~> itree (D +' E)) : D ~> itree E :=
  fun d => interp_mrec ctx (ctx d)

end interp

end ITree
