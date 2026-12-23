/- SPDX-License-Identifier: MIT
This file is a Lean 4 translation of part of InteractionTrees 5.2.1, copyright DeepSpec, distributed
under the MIT licence (LICENSES/InteractionTrees-MIT.txt). The translation, by Mistral AI (2026), is
distributed under the same licence. THIRD-PARTY.md lists the sources and the changes. -/
import ITree.Core

/-!
# Laws of interaction trees

Equality of interaction trees is strong bisimilarity (Rocq's `eq_itree`, notation `≅`). This file
proves:

* a **coinduction principle** (`coinduct`, and `coinduct_upto`, up to equality): a relation `sim`
  such that `sim t₁ t₂` relates the first layers `observe t₁` and `observe t₂` by `eqF sim` (the
  same constructor, equal `RetF` values, the same event, `sim`-related subtrees) relates only equal
  trees. It is proved from `CoInd.ext` by induction on the approximation depth;
* the **unfolding equations** that the Rocq ITree library proves of each combinator
  (`Eq/Shallow.v`, `Eq/Eqit.v`, `Interp/TranslateFacts.v`, `Interp/InterpFacts.v`,
  `Interp/RecursionFacts.v`, `Events/StateFacts.v`), under Rocq's names, with `≅` read as `=`:
  `unfold_bind`, `bind_ret_l`, `bind_ret_r`, `bind_bind`, `bind_tau`, `bind_vis`,
  `bind_trigger`, `unfold_iter`, `unfold_translate`, `unfold_interp`, `unfold_interp_state`,
  `unfold_interp_mrec`, and their corollaries (`interp_vis`, `interp_state_trigger_eqit`, ...),
  and the instance `LawfulMonad (itree E)`. `unfold_bind` and `unfold_translate` are stated on
  `observe` (Rocq: `observe_bind`, `unfold_translate_`); their forms as equations of trees, which
  Rocq calls `unfold_bind` and `unfold_translate`, are `unfold_bind'` and `unfold_translate'`.
  Rocq's `interp_trigger` holds only up to `euttge` (`≳`), not `≅`: the equation here is
  `interp_trigger_eqit`, with the final `Tau`;
* that each of these unfolding equations has **one solution** (`corec_unique`, `bind_unique`,
  `iter_unique`, `translate_unique`, `interp_unique`, `interp_state_unique`,
  `interp_mrec_unique`, `spin_unique`): a function that satisfies the equation is the combinator.
  Since the Rocq combinators satisfy the same equations up to `eq_itree`, the Lean combinators
  are the Rocq ones.

The equations of `interp` and `interp_state` involve `ITree.bind` from a tree with answers in
`Type` (the handler's) to the result type, and `ITree.bind` takes both types in one universe, so
these are stated for `R : Type`, as in Rocq.
-/

universe u v

namespace ITree

open Coinductive

/-! ## Coinduction -/

section coinduction

variable {E : Type → Type} {R : Type u}

/-- One layer of strong bisimilarity (Rocq: `eqitF eq false false id sim`): two layers have the
same constructor, equal `RetF` values, the same event in `VisF` (at the same answer type), and
subtrees related by `sim` (pointwise in the answer for `VisF`). -/
inductive eqF {α : Type v} (sim : α → α → Prop) : itreeF E R α → itreeF E R α → Prop where
  | ret (r : R) : eqF sim (.RetF r) (.RetF r)
  | tau {t₁ t₂ : α} : sim t₁ t₂ → eqF sim (.TauF t₁) (.TauF t₂)
  | vis {X : Type} (e : E X) {k₁ k₂ : X → α} :
      (∀ x, sim (k₁ x) (k₂ x)) → eqF sim (.VisF e k₁) (.VisF e k₂)

theorem eqF.mono {α : Type v} {sim sim' : α → α → Prop} (h : ∀ a b, sim a b → sim' a b)
    {o₁ o₂ : itreeF E R α} : eqF sim o₁ o₂ → eqF sim' o₁ o₂
  | .ret r => .ret r
  | .tau h' => .tau (h _ _ h')
  | .vis e hk => .vis e (fun x => h _ _ (hk x))

/-- A layer mapped by two pointwise `sim`-related functions gives `eqF sim`-related layers. -/
theorem eqF.map {α β : Type v} {sim : β → β → Prop} {g₁ g₂ : α → β}
    (h : ∀ a, sim (g₁ a) (g₂ a)) (o : itreeF E R α) : eqF sim (o.map g₁) (o.map g₂) := by
  cases o with
  | RetF r => exact .ret r
  | TauF t => exact .tau (h t)
  | VisF e k => exact .vis e (fun x => h (k x))

theorem eqF.refl {α : Type v} {sim : α → α → Prop} (h : ∀ a, sim a a) (o : itreeF E R α) :
    eqF sim o o := by
  have := eqF.map (sim := sim) (g₁ := fun a => a) (g₂ := fun a => a) h o
  rwa [itreeF.map_id'] at this

/-- The depth-`n+1` approximation of a tree is determined by its first layer and the depth-`n`
approximations of its subtrees. -/
theorem approx_succ (t : itree E R) (n : Nat) :
    CoInd.approx t (n + 1) = (observe t).map (fun c : itree E R => CoInd.approx c n) := by
  have h1 : CoInd.approx t (n + 1) = CoInd.approx (go (observe t)) (n + 1) := by
    rw [go_observe]
  exact h1.trans ((CoInd.fold_approx (itreeF E R) (observe t) n).trans
    (pf_map_eq (fun c : itree E R => CoInd.approx c n) (observe t)))

/-- **Coinduction.** A bisimulation relates only equal trees: if `sim t₁ t₂` implies that
`observe t₁` and `observe t₂` are related by `eqF sim`, then `sim t₁ t₂ → t₁ = t₂`. -/
theorem coinduct (sim : itree E R → itree E R → Prop)
    (step : ∀ t₁ t₂, sim t₁ t₂ → eqF sim (observe t₁) (observe t₂))
    {t₁ t₂ : itree E R} (h : sim t₁ t₂) : t₁ = t₂ := by
  suffices H : ∀ n (a b : itree E R), sim a b → CoInd.approx a n = CoInd.approx b n from
    CoInd.ext _ _ _ (fun n => H n _ _ h)
  intro n
  induction n with
  | zero => intro _ _ _; rfl
  | succ n ih =>
    intro a b hab
    have hs := step _ _ hab
    refine (approx_succ a n).trans (Eq.trans ?_ (approx_succ b n).symm)
    generalize observe a = o₁ at hs ⊢
    generalize observe b = o₂ at hs ⊢
    cases hs with
    | ret r => rfl
    | tau h' => exact congrArg itreeF.TauF (ih _ _ h')
    | vis e hk => exact congrArg (itreeF.VisF e) (funext fun x => ih _ _ (hk x))

/-- **Coinduction up to equality**: the subtrees may also be related by equality. -/
theorem coinduct_upto (sim : itree E R → itree E R → Prop)
    (step : ∀ t₁ t₂, sim t₁ t₂ → eqF (fun a b => sim a b ∨ a = b) (observe t₁) (observe t₂))
    {t₁ t₂ : itree E R} (h : sim t₁ t₂) : t₁ = t₂ := by
  refine coinduct (fun a b => sim a b ∨ a = b) ?_ (.inl h)
  rintro a b (hab | rfl)
  · exact step a b hab
  · exact eqF.refl (fun _ => .inr rfl) _

/-- Rocq: `itree_eta`. -/
theorem itree_eta (t : itree E R) : t = go (observe t) := (go_observe t).symm

theorem observe_eq_RetF {t : itree E R} {r : R} (h : observe t = .RetF r) : t = Ret r :=
  observe_inj (h.trans (observe_Ret r).symm)

theorem observe_eq_TauF {t t' : itree E R} (h : observe t = .TauF t') : t = Tau t' :=
  observe_inj (h.trans (observe_Tau t').symm)

theorem observe_eq_VisF {t : itree E R} {X : Type} {e : E X} {k : X → itree E R}
    (h : observe t = .VisF e k) : t = Vis e k :=
  observe_inj (h.trans (observe_Vis e k).symm)

/-- A function that satisfies the equation of `corec f` is `corec f`. -/
theorem corec_unique {σ : Type (max 1 u)} (f : σ → itreeF E R σ) (g : σ → itree E R)
    (hg : ∀ s, observe (g s) = (f s).map g) (s : σ) : g s = corec f s := by
  refine coinduct (fun a b => ∃ s, a = g s ∧ b = corec f s) ?_ ⟨s, rfl, rfl⟩
  rintro a b ⟨s, ha, hb⟩
  rw [ha, hb, hg, observe_corec]
  exact eqF.map (fun s => ⟨s, rfl, rfl⟩) _

/-- Two functions that satisfy the same guarded corecursive equation are equal. -/
theorem corec_unique' {σ : Type (max 1 u)} (f : σ → itreeF E R σ) (g₁ g₂ : σ → itree E R)
    (h₁ : ∀ s, observe (g₁ s) = (f s).map g₁) (h₂ : ∀ s, observe (g₂ s) = (f s).map g₂) :
    g₁ = g₂ :=
  funext fun s => (corec_unique f g₁ h₁ s).trans (corec_unique f g₂ h₂ s).symm

end coinduction

/-! ## Sequencing -/

section monad

variable {E : Type → Type}

/-- The coalgebra of `subst k` (the body of its `corec`). -/
def subst.step {T U : Type u} (k : T → itree E U) (s : itree E T ⊕ itree E U) :
    itreeF E U (itree E T ⊕ itree E U) :=
  match s with
  | .inl t =>
    match observe t with
    | .RetF r => (observe (k r)).map .inr
    | .TauF t => .TauF (.inl t)
    | .VisF e h => .VisF e (fun x => .inl (h x))
  | .inr u => (observe u).map .inr

theorem bind_eq_corec {T U : Type u} (t : itree E T) (k : T → itree E U) :
    ITree.bind t k = corec (subst.step k) (.inl t) := rfl

/-- A position `.inr u` in a continuation tree unfolds to `u`. -/
theorem corec_subst_step_inr {T U : Type u} (k : T → itree E U) (u : itree E U) :
    corec (subst.step k) (.inr u) = u := by
  refine coinduct (fun a b => ∃ u, a = corec (subst.step k) (.inr u) ∧ b = u) ?_ ⟨u, rfl, rfl⟩
  rintro a b ⟨w, ha, hb⟩
  rw [ha, hb, observe_corec]
  simp only [subst.step, itreeF.map_map]
  have := eqF.map (sim := fun a b => ∃ u, a = corec (subst.step k) (.inr u) ∧ b = u)
    (g₁ := fun x => corec (subst.step k) (.inr x)) (g₂ := fun x => x) (fun x => ⟨x, rfl, rfl⟩)
    (observe w)
  rwa [itreeF.map_id'] at this

/-- Unfolding of `bind`, on `observe` (Rocq: `observe_bind`). -/
theorem unfold_bind {T U : Type u} (t : itree E T) (k : T → itree E U) :
    observe (ITree.bind t k) = match observe t with
      | .RetF r => observe (k r)
      | .TauF t' => .TauF (ITree.bind t' k)
      | .VisF e h => .VisF e (fun x => ITree.bind (h x) k) := by
  rw [bind_eq_corec, observe_corec]
  simp only [subst.step]
  cases observe t with
  | RetF r => simp only [itreeF.map_map, corec_subst_step_inr, itreeF.map_id']
  | TauF t' => rfl
  | VisF e h => rfl

/-- Unfolding of `bind`, as an equation of trees (Rocq: `unfold_bind`). -/
theorem unfold_bind' {T U : Type u} (t : itree E T) (k : T → itree E U) :
    ITree.bind t k = match observe t with
      | .RetF r => k r
      | .TauF t' => Tau (ITree.bind t' k)
      | .VisF e h => Vis e (fun x => ITree.bind (h x) k) := by
  apply observe_inj
  rw [unfold_bind]
  cases observe t <;> simp only [observe_Tau, observe_Vis]

theorem subst_eq_bind {T U : Type u} (k : T → itree E U) (t : itree E T) :
    subst k t = ITree.bind t k := rfl

@[simp] theorem bind_ret_l {T U : Type u} (r : T) (k : T → itree E U) :
    ITree.bind (Ret r) k = k r := by
  apply observe_inj
  rw [unfold_bind, observe_Ret]

@[simp] theorem bind_tau {T U : Type u} (t : itree E T) (k : T → itree E U) :
    ITree.bind (Tau t) k = Tau (ITree.bind t k) := by
  apply observe_inj
  rw [unfold_bind, observe_Tau, observe_Tau]

@[simp] theorem bind_vis {T U : Type u} {X : Type} (e : E X) (h : X → itree E T)
    (k : T → itree E U) :
    ITree.bind (Vis e h) k = Vis e (fun x => ITree.bind (h x) k) := by
  apply observe_inj
  rw [unfold_bind, observe_Vis, observe_Vis]

@[simp] theorem bind_ret_r {T : Type u} (t : itree E T) : ITree.bind t Ret = t := by
  refine coinduct (fun a b => ∃ t, a = ITree.bind t Ret ∧ b = t) ?_ ⟨t, rfl, rfl⟩
  rintro a b ⟨t, ha, hb⟩
  rw [ha, hb, unfold_bind]
  cases observe t with
  | RetF r => dsimp only; rw [observe_Ret]; exact .ret r
  | TauF t' => exact .tau ⟨t', rfl, rfl⟩
  | VisF e h => exact .vis e (fun x => ⟨h x, rfl, rfl⟩)

@[simp] theorem bind_bind {T U V : Type u} (t : itree E T) (k : T → itree E U)
    (h : U → itree E V) :
    ITree.bind (ITree.bind t k) h = ITree.bind t (fun x => ITree.bind (k x) h) := by
  refine coinduct_upto (fun a b => ∃ t, a = ITree.bind (ITree.bind t k) h ∧
    b = ITree.bind t (fun x => ITree.bind (k x) h)) ?_ ⟨t, rfl, rfl⟩
  rintro a b ⟨t, ha, hb⟩
  rw [ha, hb]
  cases ht : observe t with
  | RetF r =>
    rw [observe_eq_RetF ht, bind_ret_l, bind_ret_l]
    exact eqF.refl (fun _ => .inr rfl) _
  | TauF t' =>
    rw [observe_eq_TauF ht, bind_tau, bind_tau, bind_tau, observe_Tau, observe_Tau]
    exact .tau (.inl ⟨t', rfl, rfl⟩)
  | VisF e g =>
    rw [observe_eq_VisF ht, bind_vis, bind_vis, bind_vis, observe_Vis, observe_Vis]
    exact .vis e (fun x => .inl ⟨g x, rfl, rfl⟩)

/-- `bind t k` is the only function of `t` that satisfies the equation `unfold_bind'`. -/
theorem bind_unique {T U : Type u} (k : T → itree E U) (g : itree E T → itree E U)
    (hg : ∀ t, g t = match observe t with
      | .RetF r => k r
      | .TauF t' => Tau (g t')
      | .VisF e h => Vis e (fun x => g (h x)))
    (t : itree E T) : g t = ITree.bind t k := by
  refine coinduct_upto (fun a b => ∃ t, a = g t ∧ b = ITree.bind t k) ?_ ⟨t, rfl, rfl⟩
  rintro a b ⟨t, ha, hb⟩
  rw [ha, hb, hg t, unfold_bind]
  cases observe t with
  | RetF r => exact eqF.refl (fun _ => .inr rfl) _
  | TauF t' => dsimp only; rw [observe_Tau]; exact .tau (.inl ⟨t', rfl, rfl⟩)
  | VisF e h => dsimp only; rw [observe_Vis]; exact .vis e (fun x => .inl ⟨h x, rfl, rfl⟩)

/-! ### The monad instance and `ITree.map` -/

theorem pure_eq {R : Type u} (r : R) : (pure r : itree E R) = Ret r := rfl

theorem bind_eq {T U : Type u} (t : itree E T) (k : T → itree E U) :
    (t >>= k) = ITree.bind t k := rfl

theorem map_eq_bind {R S : Type u} (f : R → S) (t : itree E R) :
    ITree.map f t = ITree.bind t (fun x => Ret (f x)) := rfl

/-- The functor of the monad instance is `ITree.map` (Rocq: `Functor_itree`). -/
theorem fmap_eq {R S : Type u} (f : R → S) (t : itree E R) : (f <$> t) = ITree.map f t := rfl

instance LawfulMonad_itree : LawfulMonad (itree E) := LawfulMonad.mk' (itree E)
  (id_map := fun x => bind_ret_r x)
  (pure_bind := fun x f => bind_ret_l x f)
  (bind_assoc := fun x f g => bind_bind x f g)

@[simp] theorem map_ret {R S : Type u} (f : R → S) (r : R) :
    ITree.map f (Ret r : itree E R) = Ret (f r) := bind_ret_l _ _

@[simp] theorem map_tau {R S : Type u} (f : R → S) (t : itree E R) :
    ITree.map f (Tau t) = Tau (ITree.map f t) := bind_tau _ _

@[simp] theorem map_vis {R S : Type u} (f : R → S) {X : Type} (e : E X) (k : X → itree E R) :
    ITree.map f (Vis e k) = Vis e (fun x => ITree.map f (k x)) := bind_vis _ _ _

theorem map_map {R S T : Type u} (f : R → S) (g : S → T) (t : itree E R) :
    ITree.map g (ITree.map f t) = ITree.map (fun x => g (f x)) t := by
  simp only [map_eq_bind, bind_bind, bind_ret_l]

theorem bind_map {R S T : Type u} (f : R → S) (k : S → itree E T) (t : itree E R) :
    ITree.bind (ITree.map f t) k = ITree.bind t (fun x => k (f x)) := by
  simp only [map_eq_bind, bind_bind, bind_ret_l]

theorem map_bind {X Y Z : Type u} (t : itree E X) (k : X → itree E Y) (f : Y → Z) :
    ITree.map f (ITree.bind t k) = ITree.bind t (fun x => ITree.map f (k x)) := by
  simp only [map_eq_bind, bind_bind]

/-! ### `trigger` -/

/-- Rocq: `trigger e` is `ITree.trigger (subevent _ e)`, and `ITree.trigger e` is
`Vis e (fun x => Ret x)`. -/
theorem unfold_trigger {F : Type → Type} [F -< E] {X : Type} (e : F X) :
    (trigger e : itree E X) = Vis (subevent e) (fun x => Ret x) := rfl

/-- At the identity embedding, `subevent` is the identity (Rocq's `ITree.trigger e` is
`trigger e` at `ReSum_id`). -/
@[simp] theorem subevent_id {X : Type} (e : E X) : @subevent E E ReSum_id X e = e := rfl

@[simp] theorem bind_trigger {F : Type → Type} [F -< E] {X : Type} {R : Type}
    (e : F X) (k : X → itree E R) :
    ITree.bind (trigger e) k = Vis (subevent e) (fun x => k x) := by
  simp only [unfold_trigger, bind_vis, bind_ret_l]

/-! ### `iter` -/

/-- The coalgebra of `ITree.iter body`. -/
def iter.step {I R : Type u} (body : I → itree E (I ⊕ R)) (t : itree E (I ⊕ R)) :
    itreeF E R (itree E (I ⊕ R)) :=
  match observe t with
  | .RetF (.inl i') => .TauF (body i')
  | .RetF (.inr r) => .RetF r
  | .TauF t' => .TauF t'
  | .VisF e k => .VisF e k

theorem iter_eq_corec {I R : Type u} (body : I → itree E (I ⊕ R)) (i : I) :
    ITree.iter body i = corec (iter.step body) (body i) := rfl

/-- A position `t` in an iteration's tree unfolds to `t`, continued by the loop. -/
theorem corec_iter_step {I R : Type u} (body : I → itree E (I ⊕ R)) (t : itree E (I ⊕ R)) :
    corec (iter.step body) t = ITree.bind t (fun lr => match lr with
      | .inl i' => Tau (ITree.iter body i')
      | .inr r => Ret r) := by
  refine coinduct_upto (fun a b => ∃ t, a = corec (iter.step body) t ∧ b = ITree.bind t
    (fun lr => match lr with
      | .inl i' => Tau (ITree.iter body i')
      | .inr r => Ret r)) ?_ ⟨t, rfl, rfl⟩
  rintro a b ⟨t, ha, hb⟩
  rw [ha, hb, observe_corec, unfold_bind]
  simp only [iter.step]
  cases observe t with
  | RetF lr =>
    cases lr with
    | inl i' => dsimp only; rw [observe_Tau]; exact .tau (.inr rfl)
    | inr r => dsimp only; rw [observe_Ret]; exact .ret r
  | TauF t' => exact .tau (.inl ⟨t', rfl, rfl⟩)
  | VisF e k => exact .vis e (fun x => .inl ⟨k x, rfl, rfl⟩)

/-- Unfolding of `ITree.iter` (Rocq: `unfold_iter`). -/
theorem unfold_iter {I R : Type u} (body : I → itree E (I ⊕ R)) (i : I) :
    ITree.iter body i = ITree.bind (body i) (fun lr => match lr with
      | .inl i' => Tau (ITree.iter body i')
      | .inr r => Ret r) :=
  corec_iter_step body (body i)

/-- `ITree.iter body` is the only function that satisfies the equation `unfold_iter`. -/
theorem iter_unique {I R : Type u} (body : I → itree E (I ⊕ R)) (g : I → itree E R)
    (hg : ∀ i, g i = ITree.bind (body i) (fun lr => match lr with
      | .inl i' => Tau (g i')
      | .inr r => Ret r))
    (i : I) : g i = ITree.iter body i := by
  refine coinduct (fun a b => ∃ t, a = ITree.bind t (fun lr => match lr with
      | .inl i' => Tau (g i')
      | .inr r => Ret r) ∧
    b = ITree.bind t (fun lr => match lr with
      | .inl i' => Tau (ITree.iter body i')
      | .inr r => Ret r)) ?_ ⟨body i, hg i, unfold_iter body i⟩
  rintro a b ⟨t, ha, hb⟩
  rw [ha, hb, unfold_bind, unfold_bind]
  cases observe t with
  | RetF lr =>
    cases lr with
    | inl i' =>
      dsimp only; rw [observe_Tau, observe_Tau]
      exact .tau ⟨body i', hg i', unfold_iter body i'⟩
    | inr r => dsimp only; rw [observe_Ret]; exact .ret r
  | TauF t' => exact .tau ⟨t', rfl, rfl⟩
  | VisF e k => exact .vis e (fun x => ⟨k x, rfl, rfl⟩)

/-! ### `spin` -/

/-- Rocq: `CoFixpoint spin := Tau spin`. -/
theorem unfold_spin {R : Type u} : (spin : itree E R) = Tau spin := by
  apply observe_inj
  rw [observe_Tau]
  exact observe_corec _ _

theorem spin_unique {R : Type u} (t : itree E R) (ht : t = Tau t) : t = spin := by
  refine coinduct (fun a b => a = t ∧ b = spin) ?_ ⟨rfl, rfl⟩
  rintro a b ⟨rfl, rfl⟩
  rw [ht, unfold_spin, observe_Tau, observe_Tau, ← ht, ← unfold_spin]
  exact .tau ⟨rfl, rfl⟩

/-! ### `translate` -/

/-- Unfolding of `translate` (Rocq: `unfold_translate_`). -/
theorem unfold_translate {F : Type → Type} {R : Type u} (h : {X : Type} → E X → F X)
    (t : itree E R) :
    observe (translate h t) = match observe t with
      | .RetF r => .RetF r
      | .TauF t => .TauF (translate h t)
      | .VisF e k => .VisF (h e) (fun x => translate h (k x)) := by
  unfold translate
  rw [observe_corec]
  cases observe t <;> rfl

/-- Unfolding of `translate`, as an equation of trees (Rocq: `unfold_translate`). -/
theorem unfold_translate' {F : Type → Type} {R : Type u} (h : {X : Type} → E X → F X)
    (t : itree E R) :
    translate h t = match observe t with
      | .RetF r => Ret r
      | .TauF t => Tau (translate h t)
      | .VisF e k => Vis (h e) (fun x => translate h (k x)) := by
  apply observe_inj
  rw [unfold_translate]
  cases observe t <;> simp only [observe_Ret, observe_Tau, observe_Vis]

@[simp] theorem translate_ret {F : Type → Type} {R : Type u} (h : {X : Type} → E X → F X)
    (r : R) : translate h (Ret r : itree E R) = Ret r := by
  rw [unfold_translate', observe_Ret]

@[simp] theorem translate_tau {F : Type → Type} {R : Type u} (h : {X : Type} → E X → F X)
    (t : itree E R) : translate h (Tau t) = Tau (translate h t) := by
  rw [unfold_translate', observe_Tau]

@[simp] theorem translate_vis {F : Type → Type} {R : Type u} (h : {X : Type} → E X → F X)
    {X : Type} (e : E X) (k : X → itree E R) :
    translate (E := E) h (Vis e k) = Vis (h e) (fun x => translate h (k x)) := by
  rw [unfold_translate', observe_Vis]

/-- `translate h` is the only function that satisfies the equation `unfold_translate'`. -/
theorem translate_unique {F : Type → Type} {R : Type u} (h : {X : Type} → E X → F X)
    (g : itree E R → itree F R)
    (hg : ∀ t, g t = match observe t with
      | .RetF r => Ret r
      | .TauF t => Tau (g t)
      | .VisF e k => Vis (h e) (fun x => g (k x)))
    (t : itree E R) : g t = translate h t := by
  refine coinduct (fun a b => ∃ t, a = g t ∧ b = translate h t) ?_ ⟨t, rfl, rfl⟩
  rintro a b ⟨t, ha, hb⟩
  rw [ha, hb, hg t, unfold_translate]
  cases observe t with
  | RetF r => dsimp only; rw [observe_Ret]; exact .ret r
  | TauF t' => dsimp only; rw [observe_Tau]; exact .tau ⟨t', rfl, rfl⟩
  | VisF e k => dsimp only; rw [observe_Vis]; exact .vis (h e) (fun x => ⟨k x, rfl, rfl⟩)

end monad

/-! ## Interpreters -/

section interp

variable {E F : Type → Type}

/-! ### `interp` -/

/-- The coalgebra of `interp h` at a position in the handler's tree `u`, with the source
continuation `k`. -/
def interp.handlerStep {R : Type u} (X : Type) (u : itree F X) (k : X → itree E R) :
    itreeF F R (itree E R ⊕ ((X : Type) × itree F X × (X → itree E R))) :=
  match observe u with
  | .RetF x => .TauF (.inl (k x))
  | .TauF u' => .TauF (.inr ⟨X, u', k⟩)
  | .VisF e g => .VisF e (fun y => .inr ⟨X, g y, k⟩)

/-- The coalgebra of `interp h`. -/
def interp.step {R : Type u} (h : E ~> itree F)
    (s : itree E R ⊕ ((X : Type) × itree F X × (X → itree E R))) :
    itreeF F R (itree E R ⊕ ((X : Type) × itree F X × (X → itree E R))) :=
  match s with
  | .inl t =>
    match observe t with
    | .RetF r => .RetF r
    | .TauF t => .TauF (.inl t)
    | .VisF (X := X) e k => interp.handlerStep X (h e) k
  | .inr ⟨X, u, k⟩ => interp.handlerStep X u k

theorem interp_eq_corec {R : Type u} (h : E ~> itree F) (t : itree E R) :
    interp h t = corec (interp.step h) (.inl t) := rfl

/-- A position in the handler's tree `u` unfolds to `u`, continued by `interp` after a `Tau`. -/
theorem corec_interp_step_inr {R : Type} (h : E ~> itree F) {X : Type} (u : itree F X)
    (k : X → itree E R) :
    corec (interp.step h) (.inr ⟨X, u, k⟩) = ITree.bind u (fun x => Tau (interp h (k x))) := by
  refine coinduct_upto (fun a b => ∃ (u : itree F X),
    a = corec (interp.step h) (.inr ⟨X, u, k⟩) ∧
    b = ITree.bind u (fun x => Tau (interp h (k x)))) ?_ ⟨u, rfl, rfl⟩
  rintro a b ⟨u, ha, hb⟩
  rw [ha, hb, observe_corec, unfold_bind]
  simp only [interp.step, interp.handlerStep]
  cases observe u with
  | RetF x => dsimp only; rw [observe_Tau]; exact .tau (.inr rfl)
  | TauF u' => exact .tau (.inl ⟨u', rfl, rfl⟩)
  | VisF e g => exact .vis e (fun y => .inl ⟨g y, rfl, rfl⟩)

/-- Unfolding of `interp` (Rocq: `unfold_interp`, with `_interp`). -/
theorem unfold_interp {R : Type} (h : E ~> itree F) (t : itree E R) :
    interp h t = match observe t with
      | .RetF r => Ret r
      | .TauF t => Tau (interp h t)
      | .VisF e k => ITree.bind (h e) (fun x => Tau (interp h (k x))) := by
  cases ht : observe t with
  | RetF r =>
    apply observe_inj
    rw [interp_eq_corec, observe_corec, observe_Ret]
    simp only [interp.step, ht]
    rfl
  | TauF t' =>
    apply observe_inj
    rw [interp_eq_corec, observe_corec, observe_Tau]
    simp only [interp.step, ht]
    rfl
  | VisF e k =>
    dsimp only
    rw [← corec_interp_step_inr]
    apply observe_inj
    rw [interp_eq_corec, observe_corec, observe_corec]
    simp only [interp.step, ht]

@[simp] theorem interp_ret {R : Type} (h : E ~> itree F) (r : R) :
    interp h (Ret r : itree E R) = Ret r := by
  rw [unfold_interp, observe_Ret]

@[simp] theorem interp_tau {R : Type} (h : E ~> itree F) (t : itree E R) :
    interp h (Tau t) = Tau (interp h t) := by
  rw [unfold_interp, observe_Tau]

@[simp] theorem interp_vis {R : Type} (h : E ~> itree F) {X : Type} (e : E X)
    (k : X → itree E R) :
    interp h (Vis e k) = ITree.bind (h e) (fun x => Tau (interp h (k x))) := by
  rw [unfold_interp, observe_Vis]

/-- `interp` of a `trigger`, up to `eq_itree`. Rocq's `interp_trigger` states
`interp f (ITree.trigger e) ≳ f _ e`, up to `euttge`, which drops the final `Tau`. -/
theorem interp_trigger_eqit {G : Type → Type} [G -< E] {R : Type} (h : E ~> itree F)
    (e : G R) :
    interp h (trigger e : itree E R) = ITree.bind (h (subevent e)) (fun x => Tau (Ret x)) := by
  simp only [unfold_trigger, interp_vis, interp_ret]

/-- `interp h` is the only function that satisfies the equation `unfold_interp`. -/
theorem interp_unique {R : Type} (h : E ~> itree F) (g : itree E R → itree F R)
    (hg : ∀ t, g t = match observe t with
      | .RetF r => Ret r
      | .TauF t => Tau (g t)
      | .VisF e k => ITree.bind (h e) (fun x => Tau (g (k x))))
    (t : itree E R) : g t = interp h t := by
  let sim : itree F R → itree F R → Prop := fun a b =>
    (∃ t, a = g t ∧ b = interp h t) ∨
    (∃ (X : Type) (u : itree F X) (k : X → itree E R),
      a = ITree.bind u (fun x => Tau (g (k x))) ∧
      b = ITree.bind u (fun x => Tau (interp h (k x))))
  have hbind : ∀ (X : Type) (u : itree F X) (k : X → itree E R),
      eqF sim (observe (ITree.bind u (fun x => Tau (g (k x)))))
        (observe (ITree.bind u (fun x => Tau (interp h (k x))))) := by
    intro X u k
    rw [unfold_bind, unfold_bind]
    cases observe u with
    | RetF x => dsimp only; rw [observe_Tau, observe_Tau]; exact .tau (.inl ⟨k x, rfl, rfl⟩)
    | TauF u' => exact .tau (.inr ⟨X, u', k, rfl, rfl⟩)
    | VisF e g' => exact .vis e (fun y => .inr ⟨X, g' y, k, rfl, rfl⟩)
  refine coinduct sim ?_ (.inl ⟨t, rfl, rfl⟩)
  rintro a b (⟨t, ha, hb⟩ | ⟨X, u, k, ha, hb⟩)
  · rw [ha, hb, hg t, unfold_interp h t]
    cases observe t with
    | RetF r => dsimp only; rw [observe_Ret]; exact .ret r
    | TauF t' => dsimp only; rw [observe_Tau, observe_Tau]; exact .tau (.inl ⟨t', rfl, rfl⟩)
    | VisF e k => exact hbind _ (h e) k
  · rw [ha, hb]
    exact hbind X u k

/-! ### `interp_state` -/

/-- The coalgebra of `interp_state h` at a position in the handler's tree `u`, with the source
continuation `k`. -/
def interp_state.handlerStep {S R : Type} (X : Type) (u : itree F (S × X))
    (k : X → itree E R) :
    itreeF F (S × R) ((itree E R × S) ⊕ ((X : Type) × itree F (S × X) × (X → itree E R))) :=
  match observe u with
  | .RetF sx => .TauF (.inl (k sx.2, sx.1))
  | .TauF u' => .TauF (.inr ⟨X, u', k⟩)
  | .VisF e g => .VisF e (fun y => .inr ⟨X, g y, k⟩)

/-- The coalgebra of `interp_state h`. -/
def interp_state.step {S R : Type} (h : E ~> stateT S (itree F))
    (st : (itree E R × S) ⊕ ((X : Type) × itree F (S × X) × (X → itree E R))) :
    itreeF F (S × R) ((itree E R × S) ⊕ ((X : Type) × itree F (S × X) × (X → itree E R))) :=
  match st with
  | .inl (t, s) =>
    match observe t with
    | .RetF r => .RetF (s, r)
    | .TauF t => .TauF (.inl (t, s))
    | .VisF (X := X) e k => interp_state.handlerStep X (h e s) k
  | .inr ⟨X, u, k⟩ => interp_state.handlerStep X u k

theorem interp_state_eq_corec {S R : Type} (h : E ~> stateT S (itree F)) (t : itree E R)
    (s : S) : interp_state h t s = corec (interp_state.step h) (.inl (t, s)) := rfl

/-- A position in the handler's tree `u` unfolds to `u`, continued by `interp_state` after a
`Tau`. -/
theorem corec_interp_state_step_inr {S R : Type} (h : E ~> stateT S (itree F)) {X : Type}
    (u : itree F (S × X)) (k : X → itree E R) :
    corec (interp_state.step h) (.inr ⟨X, u, k⟩) =
      ITree.bind u (fun sx => Tau (interp_state h (k sx.2) sx.1)) := by
  refine coinduct_upto (fun a b => ∃ (u : itree F (S × X)),
    a = corec (interp_state.step h) (.inr ⟨X, u, k⟩) ∧
    b = ITree.bind u (fun sx => Tau (interp_state h (k sx.2) sx.1))) ?_ ⟨u, rfl, rfl⟩
  rintro a b ⟨u, ha, hb⟩
  rw [ha, hb, observe_corec, unfold_bind]
  simp only [interp_state.step, interp_state.handlerStep]
  cases observe u with
  | RetF sx => dsimp only; rw [observe_Tau]; exact .tau (.inr rfl)
  | TauF u' => exact .tau (.inl ⟨u', rfl, rfl⟩)
  | VisF e g => exact .vis e (fun y => .inl ⟨g y, rfl, rfl⟩)

/-- Unfolding of `interp_state` (Rocq: `unfold_interp_state`, with `_interp_state`). -/
theorem unfold_interp_state {S R : Type} (h : E ~> stateT S (itree F)) (t : itree E R) (s : S) :
    interp_state h t s = match observe t with
      | .RetF r => Ret (s, r)
      | .TauF t => Tau (interp_state h t s)
      | .VisF e k => ITree.bind (h e s) (fun sx => Tau (interp_state h (k sx.2) sx.1)) := by
  cases ht : observe t with
  | RetF r =>
    apply observe_inj
    rw [interp_state_eq_corec, observe_corec, observe_Ret]
    simp only [interp_state.step, ht]
    rfl
  | TauF t' =>
    apply observe_inj
    rw [interp_state_eq_corec, observe_corec, observe_Tau]
    simp only [interp_state.step, ht]
    rfl
  | VisF e k =>
    dsimp only
    rw [← corec_interp_state_step_inr]
    apply observe_inj
    rw [interp_state_eq_corec, observe_corec, observe_corec]
    simp only [interp_state.step, ht]

@[simp] theorem interp_state_ret {S R : Type} (h : E ~> stateT S (itree F)) (r : R) (s : S) :
    interp_state h (Ret r : itree E R) s = Ret (s, r) := by
  rw [unfold_interp_state, observe_Ret]

@[simp] theorem interp_state_tau {S R : Type} (h : E ~> stateT S (itree F)) (t : itree E R)
    (s : S) : interp_state h (Tau t) s = Tau (interp_state h t s) := by
  rw [unfold_interp_state, observe_Tau]

@[simp] theorem interp_state_vis {S R : Type} (h : E ~> stateT S (itree F)) {X : Type}
    (e : E X) (k : X → itree E R) (s : S) :
    interp_state h (Vis e k) s =
      ITree.bind (h e s) (fun sx => Tau (interp_state h (k sx.2) sx.1)) := by
  rw [unfold_interp_state, observe_Vis]

/-- Rocq: `interp_state_trigger_eqit`. -/
theorem interp_state_trigger_eqit {G : Type → Type} [G -< E] {S R : Type}
    (h : E ~> stateT S (itree F)) (e : G R) (s : S) :
    interp_state h (trigger e : itree E R) s =
      ITree.bind (h (subevent e) s) (fun x => Tau (Ret x)) := by
  simp only [unfold_trigger, interp_state_vis, interp_state_ret]

/-- `interp_state h` is the only function that satisfies the equation `unfold_interp_state`. -/
theorem interp_state_unique {S R : Type} (h : E ~> stateT S (itree F))
    (g : itree E R → S → itree F (S × R))
    (hg : ∀ t s, g t s = match observe t with
      | .RetF r => Ret (s, r)
      | .TauF t => Tau (g t s)
      | .VisF e k => ITree.bind (h e s) (fun sx => Tau (g (k sx.2) sx.1)))
    (t : itree E R) (s : S) : g t s = interp_state h t s := by
  let sim : itree F (S × R) → itree F (S × R) → Prop := fun a b =>
    (∃ t s, a = g t s ∧ b = interp_state h t s) ∨
    (∃ (X : Type) (u : itree F (S × X)) (k : X → itree E R),
      a = ITree.bind u (fun sx => Tau (g (k sx.2) sx.1)) ∧
      b = ITree.bind u (fun sx => Tau (interp_state h (k sx.2) sx.1)))
  have hbind : ∀ (X : Type) (u : itree F (S × X)) (k : X → itree E R),
      eqF sim (observe (ITree.bind u (fun sx => Tau (g (k sx.2) sx.1))))
        (observe (ITree.bind u (fun sx => Tau (interp_state h (k sx.2) sx.1)))) := by
    intro X u k
    rw [unfold_bind, unfold_bind]
    cases observe u with
    | RetF sx =>
      dsimp only; rw [observe_Tau, observe_Tau]
      exact .tau (.inl ⟨k sx.2, sx.1, rfl, rfl⟩)
    | TauF u' => exact .tau (.inr ⟨X, u', k, rfl, rfl⟩)
    | VisF e g' => exact .vis e (fun y => .inr ⟨X, g' y, k, rfl, rfl⟩)
  refine coinduct sim ?_ (.inl ⟨t, s, rfl, rfl⟩)
  rintro a b (⟨t, s, ha, hb⟩ | ⟨X, u, k, ha, hb⟩)
  · rw [ha, hb, hg t s, unfold_interp_state h t s]
    cases observe t with
    | RetF r => dsimp only; rw [observe_Ret]; exact .ret (s, r)
    | TauF t' =>
      dsimp only; rw [observe_Tau, observe_Tau]; exact .tau (.inl ⟨t', s, rfl, rfl⟩)
    | VisF e k => exact hbind _ (h e s) k
  · rw [ha, hb]
    exact hbind X u k

/-! ### `interp_mrec` and `mrec` -/

/-- Unfolding of `interp_mrec` (Rocq: `unfold_interp_mrec`, with `_interp_mrec`). -/
theorem unfold_interp_mrec {D : Type → Type} {R : Type} (ctx : D ~> itree (D +' E))
    (t : itree (D +' E) R) :
    interp_mrec ctx t = match observe t with
      | .RetF r => Ret r
      | .TauF t => Tau (interp_mrec ctx t)
      | .VisF (.inl1 d) k => Tau (interp_mrec ctx (ITree.bind (ctx d) k))
      | .VisF (.inr1 e) k => Vis e (fun x => Tau (interp_mrec ctx (k x))) := by
  apply observe_inj
  unfold interp_mrec
  rw [observe_corec]
  cases observe t with
  | RetF r => rfl
  | TauF t => rfl
  | VisF e k =>
    cases e with
    | inl1 d => rfl
    | inr1 e =>
      dsimp only
      rw [observe_Vis, itreeF.map_VisF]
      congr 1
      funext x
      apply observe_inj
      rw [observe_corec, observe_Tau, observe_go]
      rfl

@[simp] theorem interp_mrec_ret {D : Type → Type} {R : Type} (ctx : D ~> itree (D +' E))
    (r : R) : interp_mrec ctx (Ret r : itree (D +' E) R) = Ret r := by
  rw [unfold_interp_mrec, observe_Ret]

@[simp] theorem interp_mrec_tau {D : Type → Type} {R : Type} (ctx : D ~> itree (D +' E))
    (t : itree (D +' E) R) : interp_mrec ctx (Tau t) = Tau (interp_mrec ctx t) := by
  rw [unfold_interp_mrec, observe_Tau]

@[simp] theorem interp_mrec_vis_inl {D : Type → Type} {R : Type} (ctx : D ~> itree (D +' E))
    {X : Type} (d : D X) (k : X → itree (D +' E) R) :
    interp_mrec ctx (Vis (.inl1 d) k) = Tau (interp_mrec ctx (ITree.bind (ctx d) k)) := by
  rw [unfold_interp_mrec, observe_Vis]

@[simp] theorem interp_mrec_vis_inr {D : Type → Type} {R : Type} (ctx : D ~> itree (D +' E))
    {X : Type} (e : E X) (k : X → itree (D +' E) R) :
    interp_mrec ctx (Vis (.inr1 e) k) = Vis e (fun x => Tau (interp_mrec ctx (k x))) := by
  rw [unfold_interp_mrec, observe_Vis]

/-- Rocq: `mrec ctx d` is `interp_mrec ctx (ctx d)` by definition. -/
theorem unfold_mrec {D : Type → Type} (ctx : D ~> itree (D +' E)) {T : Type} (d : D T) :
    mrec ctx d = interp_mrec ctx (ctx d) := rfl

/-- `interp_mrec ctx` is the only function that satisfies the equation `unfold_interp_mrec`. -/
theorem interp_mrec_unique {D : Type → Type} {R : Type} (ctx : D ~> itree (D +' E))
    (g : itree (D +' E) R → itree E R)
    (hg : ∀ t, g t = match observe t with
      | .RetF r => Ret r
      | .TauF t => Tau (g t)
      | .VisF (.inl1 d) k => Tau (g (ITree.bind (ctx d) k))
      | .VisF (.inr1 e) k => Vis e (fun x => Tau (g (k x))))
    (t : itree (D +' E) R) : g t = interp_mrec ctx t := by
  -- `Tau (g t)` is `g (Tau t)`, so the subtrees `Tau (g (k x))` are again images of `g`.
  have gtau : ∀ t, Tau (g t) = g (Tau t) := fun t => by rw [hg (Tau t), observe_Tau]
  have itau : ∀ t : itree (D +' E) R, Tau (interp_mrec ctx t) = interp_mrec ctx (Tau t) :=
    fun t => by rw [unfold_interp_mrec ctx (Tau t), observe_Tau]
  refine coinduct (fun a b => ∃ t, a = g t ∧ b = interp_mrec ctx t) ?_ ⟨t, rfl, rfl⟩
  rintro a b ⟨t, ha, hb⟩
  rw [ha, hb, hg t, unfold_interp_mrec ctx t]
  cases observe t with
  | RetF r => dsimp only; rw [observe_Ret]; exact .ret r
  | TauF t' => dsimp only; rw [observe_Tau, observe_Tau]; exact .tau ⟨t', rfl, rfl⟩
  | VisF e k =>
    cases e with
    | inl1 d =>
      dsimp only; rw [observe_Tau, observe_Tau]
      exact .tau ⟨ITree.bind (ctx d) k, rfl, rfl⟩
    | inr1 e =>
      dsimp only; rw [observe_Vis, observe_Vis]
      exact .vis e (fun x => ⟨Tau (k x), gtau (k x), itau (k x)⟩)

end interp

end ITree
