import FVM.Core.Effects.Walk.Registry
import FVM.Core.Effects.Adequacy
import FVM.Core.Effects.TickRead

/-!
# The closure kit of the walker, on `SemM` (docs: effects layer, "FVM.Core.Effects.Walk")

The properties a semantics proves of each of its definitions, with the rules that close them under
the monad's structure, registered for `semwalk` (`FVM.Core.Effects.Walk.Registry`; docs: effects
layer, "The closure kit"). A language proves a property of its definitions bottom-up, one lemma per
definition, each by unfolding the definition and walking its body, and registers each lemma
(`@[semwalk]`) for the definitions that use it.

* **Closed properties** (`Closed Φ`, `FVM.Core.Effects.Monad`): a property of computations, for
  every result type, that holds of `pure` and is closed under `bind`. The other structural rules
  follow: `map`, `discard`, `List.mapM`, `for … in` over a list or an array, `List.foldlM`
  (`Closed.map`, …).
* **Combinators.** The product `Both Φ Ψ` (one walk proves both properties) and the guard
  `Guard C Φ` (the property under a hypothesis `C`, which the walk introduces at the leaves) of
  closed properties are closed. Their structural rules are registered; at a leaf the walk splits
  the product (`Both.intro`) and introduces the guard (`Guard.intro`), as last resorts, so that
  the body of a definition is decomposed once for all the components.
* **No divergence** (`SemM.NoDiv`, what the machine's adequacy asks of each primitive, and the way
  to prove it on `SemM`; docs: effects layer, "Primitives that never diverge at every oracle"):
  `pure`, `throw`, `emit`, the state (`get`, `set`, `modify`), the oracle (`choose`), `tryCatch`,
  `liftExcept`, and the structural rules.
* **No outcome of a kind** (`SemM.NoThrowAt Over`): no run at the oracles ends in an outcome
  satisfying `Over` (no overflow, say), with its half on `Except ε` (`ExNoThrow Over`) for the
  computations a language lifts with `liftExcept`. A `throw` is a leaf when its outcome is not of
  the kind (`¬ Over e`, a side goal for the walker's discharger); a handler catches every outcome of
  the computation it guards.
* **The state primitives' runs** (`SemM.run_get`, `run_set`, `run_modify`, `run_liftExcept`).
-/

namespace FVM

namespace SemM

variable {ε σ E α β γ : Type}

/-! ## The runs of the state primitives -/

theorem run_get (o : Orc) (s : σ) :
    (get : SemM ε σ E σ).run o s = .ret [] (.ok s, s) := rfl

theorem run_set (t : σ) (o : Orc) (s : σ) :
    (set t : SemM ε σ E PUnit).run o s = .ret [] (.ok ⟨⟩, t) := rfl

theorem run_modify (f : σ → σ) (o : Orc) (s : σ) :
    (modify f : SemM ε σ E PUnit).run o s = .ret [] (.ok ⟨⟩, f s) := rfl

/-- Lifting an `Except ε` result: the value, or the outcome thrown, in the state it started in. -/
theorem run_liftExcept (x : Except ε α) (o : Orc) (s : σ) :
    (liftExcept x : SemM ε σ E α).run o s = .ret [] (x, s) := by
  cases x <;> rfl

/-! ## The product and the guard -/

/-- **The product of two properties**: one walk proves both. -/
def Both (Φ Ψ : (α : Type) → SemM ε σ E α → Prop) (α : Type) (x : SemM ε σ E α) : Prop :=
  Φ α x ∧ Ψ α x

/-- **A property under a hypothesis**: it holds whenever `C` does. -/
def Guard (C : Prop) (Φ : (α : Type) → SemM ε σ E α → Prop) (α : Type) (x : SemM ε σ E α) :
    Prop :=
  C → Φ α x

section Combinators

variable {Φ Ψ : (α : Type) → SemM ε σ E α → Prop} {C : Prop}

instance Both.closed [Closed Φ] [Closed Ψ] : Closed (Both Φ Ψ) where
  pure a := ⟨Closed.pure a, Closed.pure a⟩
  bind hx hf := ⟨Closed.bind hx.1 fun a => (hf a).1, Closed.bind hx.2 fun a => (hf a).2⟩

instance Guard.closed [Closed Φ] : Closed (Guard C Φ) where
  pure a _ := Closed.pure a
  bind hx hf hC := Closed.bind (hx hC) fun a => hf a hC

/-- The product from its components: the walk's last resort at a leaf. -/
theorem Both.intro {x : SemM ε σ E α} (h₁ : Φ α x) (h₂ : Ψ α x) : Both Φ Ψ α x := ⟨h₁, h₂⟩

theorem Both.left {x : SemM ε σ E α} (h : Both Φ Ψ α x) : Φ α x := h.1
theorem Both.right {x : SemM ε σ E α} (h : Both Φ Ψ α x) : Ψ α x := h.2

/-- The guard by introducing its hypothesis: the walk's last resort at a leaf. -/
theorem Guard.intro {x : SemM ε σ E α} (h : C → Φ α x) : Guard C Φ α x := h

theorem Guard.elim {x : SemM ε σ E α} (h : Guard C Φ α x) (hC : C) : Φ α x := h hC

variable [Closed Φ] [Closed Ψ] {x : SemM ε σ E α}

theorem both_bind {f : α → SemM ε σ E β} (hx : Both Φ Ψ α x) (hf : ∀ a, Both Φ Ψ β (f a)) :
    Both Φ Ψ β (x >>= f) := Closed.bind hx hf
theorem both_map (g : α → β) (hx : Both Φ Ψ α x) : Both Φ Ψ β (g <$> x) := Closed.map g hx
theorem both_discard (hx : Both Φ Ψ α x) : Both Φ Ψ PUnit (Functor.discard x) :=
  Closed.discard hx
theorem both_mapM {f : α → SemM ε σ E β} (hf : ∀ a, Both Φ Ψ β (f a)) (l : List α) :
    Both Φ Ψ (List β) (l.mapM f) := Closed.mapM hf l
theorem both_forIn {f : α → γ → SemM ε σ E (ForInStep γ)}
    (hf : ∀ a b, Both Φ Ψ (ForInStep γ) (f a b)) (l : List α) (b : γ) :
    Both Φ Ψ γ (forIn l b f) := Closed.forIn hf l b
theorem both_forIn_array {f : α → γ → SemM ε σ E (ForInStep γ)}
    (hf : ∀ a b, Both Φ Ψ (ForInStep γ) (f a b)) (l : Array α) (b : γ) :
    Both Φ Ψ γ (forIn l b f) := Closed.forIn_array hf l b
theorem both_foldlM {f : γ → α → SemM ε σ E γ} (hf : ∀ b a, Both Φ Ψ γ (f b a)) (l : List α)
    (b : γ) : Both Φ Ψ γ (l.foldlM f b) := Closed.foldlM hf l b

theorem guard_bind {f : α → SemM ε σ E β} (hx : Guard C Φ α x) (hf : ∀ a, Guard C Φ β (f a)) :
    Guard C Φ β (x >>= f) := Closed.bind hx hf
theorem guard_map (g : α → β) (hx : Guard C Φ α x) : Guard C Φ β (g <$> x) := Closed.map g hx
theorem guard_discard (hx : Guard C Φ α x) : Guard C Φ PUnit (Functor.discard x) :=
  Closed.discard hx
theorem guard_mapM {f : α → SemM ε σ E β} (hf : ∀ a, Guard C Φ β (f a)) (l : List α) :
    Guard C Φ (List β) (l.mapM f) := Closed.mapM hf l
theorem guard_forIn {f : α → γ → SemM ε σ E (ForInStep γ)}
    (hf : ∀ a b, Guard C Φ (ForInStep γ) (f a b)) (l : List α) (b : γ) :
    Guard C Φ γ (forIn l b f) := Closed.forIn hf l b
theorem guard_foldlM {f : γ → α → SemM ε σ E γ} (hf : ∀ b a, Guard C Φ γ (f b a)) (l : List α)
    (b : γ) : Guard C Φ γ (l.foldlM f b) := Closed.foldlM hf l b

end Combinators

attribute [semwalk] both_bind both_map both_discard both_mapM both_forIn both_forIn_array
  both_foldlM guard_bind guard_map guard_discard guard_mapM guard_forIn guard_foldlM
attribute [semwalk low] Both.intro Guard.intro

/-! ## No divergence -/

section NoDiv

variable {o : Orc}

instance noDiv_closed (o : Orc) : Closed (ε := ε) (σ := σ) (E := E) (fun _ x => NoDiv x o) where
  pure a := noDiv_pure a o
  bind hx hf := noDiv_bind hx hf

theorem noDiv_throwThe (e : ε) : NoDiv (throwThe ε e : SemM ε σ E α) o := noDiv_throw e o
theorem noDiv_get : NoDiv (get : SemM ε σ E σ) o := fun _ => ⟨_, _, rfl⟩
theorem noDiv_set (s : σ) : NoDiv (set s : SemM ε σ E PUnit) o := fun _ => ⟨_, _, rfl⟩
theorem noDiv_modify (f : σ → σ) : NoDiv (modify f : SemM ε σ E PUnit) o := fun _ => ⟨_, _, rfl⟩
/-- Reading an oracle is one `pure` in the base (`choose_run`). -/
theorem noDiv_choose [HasTicks σ] (k : ChoiceKind) : NoDiv (choose k : SemM ε σ E Nat) o :=
  fun _ => ⟨_, _, rfl⟩
theorem noDiv_liftExcept (x : Except ε α) : NoDiv (liftExcept x : SemM ε σ E α) o := by
  cases x
  · exact noDiv_throw _ o
  · exact noDiv_pure _ o

/-- A handler runs from the state its computation's outcome left. -/
theorem noDiv_tryCatch {x : SemM ε σ E α} {h : ε → SemM ε σ E α} (hx : NoDiv x o)
    (hh : ∀ e, NoDiv (h e) o) : NoDiv (tryCatch x h) o := fun s => by
  rw [run_tryCatch]
  obtain ⟨l, ⟨r, s₁⟩, hr⟩ := hx s
  rw [hr, T.ret_bind]
  cases r with
  | ok a => exact ⟨_, _, rfl⟩
  | error e =>
    obtain ⟨l₂, y, hy⟩ := hh e s₁
    refine ⟨l ++ l₂, y, ?_⟩
    show T.prepend l ((h e).run o s₁) = _
    rw [hy]; rfl

variable {x : SemM ε σ E α}

theorem noDiv_discard (hx : NoDiv x o) : NoDiv (Functor.discard x) o :=
  Closed.discard (Φ := fun _ x => NoDiv x o) hx
theorem noDiv_mapM {f : α → SemM ε σ E β} (hf : ∀ a, NoDiv (f a) o) (l : List α) :
    NoDiv (l.mapM f) o := Closed.mapM (Φ := fun _ x => NoDiv x o) hf l
theorem noDiv_forIn {f : α → γ → SemM ε σ E (ForInStep γ)} (hf : ∀ a b, NoDiv (f a b) o)
    (l : List α) (b : γ) : NoDiv (forIn l b f) o := Closed.forIn (Φ := fun _ x => NoDiv x o) hf l b
theorem noDiv_forIn_array {f : α → γ → SemM ε σ E (ForInStep γ)} (hf : ∀ a b, NoDiv (f a b) o)
    (l : Array α) (b : γ) : NoDiv (forIn l b f) o :=
  Closed.forIn_array (Φ := fun _ x => NoDiv x o) hf l b
theorem noDiv_foldlM {f : γ → α → SemM ε σ E γ} (hf : ∀ b a, NoDiv (f b a) o) (l : List α)
    (b : γ) : NoDiv (l.foldlM f b) o := Closed.foldlM (Φ := fun _ x => NoDiv x o) hf l b

end NoDiv

attribute [semwalk] noDiv_pure noDiv_throw noDiv_throwThe noDiv_emit noDiv_bind noDiv_map
  noDiv_get noDiv_set noDiv_modify noDiv_choose noDiv_liftExcept noDiv_tryCatch noDiv_discard
  noDiv_mapM noDiv_forIn noDiv_forIn_array noDiv_foldlM

/-! ## No outcome of a kind -/

/-- **No run of `x` at the oracles `o` ends in an outcome satisfying `Over`**, from any state. -/
def NoThrowAt (Over : ε → Prop) (x : SemM ε σ E α) (o : Orc) : Prop :=
  ∀ s l e s', x.run o s = .ret l (.error e, s') → ¬ Over e

/-- **The `Except ε` result `x` is not an outcome satisfying `Over`.** -/
def ExNoThrow (Over : ε → Prop) (x : Except ε α) : Prop :=
  ∀ e, x = .error e → ¬ Over e

section NoThrow

variable {Over : ε → Prop} {o : Orc}

theorem noThrowAt_pure (a : α) : NoThrowAt Over (pure a : SemM ε σ E α) o :=
  fun _ _ _ _ h => by cases h
theorem noThrowAt_throw {e : ε} (he : ¬ Over e) : NoThrowAt Over (throw e : SemM ε σ E α) o :=
  fun _ _ _ _ h => by cases h; exact he
theorem noThrowAt_throwThe {e : ε} (he : ¬ Over e) :
    NoThrowAt Over (throwThe ε e : SemM ε σ E α) o := noThrowAt_throw he
theorem noThrowAt_emit (ev : E) : NoThrowAt Over (emit ev : SemM ε σ E Unit) o :=
  fun _ _ _ _ h => by cases h
theorem noThrowAt_get : NoThrowAt Over (get : SemM ε σ E σ) o := fun _ _ _ _ h => by cases h
theorem noThrowAt_set (t : σ) : NoThrowAt Over (set t : SemM ε σ E PUnit) o :=
  fun _ _ _ _ h => by cases h
theorem noThrowAt_modify (f : σ → σ) : NoThrowAt Over (modify f : SemM ε σ E PUnit) o :=
  fun _ _ _ _ h => by cases h
theorem noThrowAt_choose [HasTicks σ] (k : ChoiceKind) :
    NoThrowAt Over (choose k : SemM ε σ E Nat) o := fun _ _ _ _ h => by cases h

theorem noThrowAt_bind {x : SemM ε σ E α} {f : α → SemM ε σ E β} (hx : NoThrowAt Over x o)
    (hf : ∀ a, NoThrowAt Over (f a) o) : NoThrowAt Over (x >>= f) o := by
  intro s l e s' h
  rw [run_bind] at h
  cases hxr : x.run o s with
  | div t => rw [hxr] at h; cases h
  | ret l₁ p =>
    obtain ⟨r, s₁⟩ := p
    rw [hxr, T.ret_bind] at h
    obtain ⟨l₂, h₂, -⟩ := T.prepend_eq_ret h
    cases r with
    | error e' => cases h₂; exact hx s _ _ _ hxr
    | ok a => exact hf a s₁ _ _ _ h₂

instance noThrowAt_closed (Over : ε → Prop) (o : Orc) :
    Closed (σ := σ) (E := E) (fun _ x => NoThrowAt Over x o) where
  pure a := noThrowAt_pure a
  bind hx hf := noThrowAt_bind hx hf

/-- A handler catches every outcome of the computation it guards: only the handler's own outcomes
count. -/
theorem noThrowAt_tryCatch {x : SemM ε σ E α} {h : ε → SemM ε σ E α}
    (hh : ∀ e, NoThrowAt Over (h e) o) : NoThrowAt Over (tryCatch x h) o := by
  intro s l e s' hr
  rw [run_tryCatch] at hr
  cases hxr : x.run o s with
  | div t => rw [hxr] at hr; cases hr
  | ret l₁ p =>
    obtain ⟨r, s₁⟩ := p
    rw [hxr, T.ret_bind] at hr
    obtain ⟨l₂, h₂, -⟩ := T.prepend_eq_ret hr
    cases r with
    | ok a => cases h₂
    | error e' => exact hh e' s₁ _ _ _ h₂

/-- Lifting an `Except ε` result raises no outcome of the kind if the result is not one. -/
theorem noThrowAt_liftExcept {x : Except ε α} (h : ExNoThrow Over x) :
    NoThrowAt Over (liftExcept x : SemM ε σ E α) o := by
  intro s l e s' hr
  rw [run_liftExcept] at hr
  cases hr
  exact h e rfl

variable {x : SemM ε σ E α}

theorem noThrowAt_map (g : α → β) (hx : NoThrowAt Over x o) : NoThrowAt Over (g <$> x) o :=
  Closed.map (Φ := fun _ x => NoThrowAt Over x o) g hx
theorem noThrowAt_discard (hx : NoThrowAt Over x o) : NoThrowAt Over (Functor.discard x) o :=
  Closed.discard (Φ := fun _ x => NoThrowAt Over x o) hx
theorem noThrowAt_mapM {f : α → SemM ε σ E β} (hf : ∀ a, NoThrowAt Over (f a) o) (l : List α) :
    NoThrowAt Over (l.mapM f) o := Closed.mapM (Φ := fun _ x => NoThrowAt Over x o) hf l
theorem noThrowAt_forIn {f : α → γ → SemM ε σ E (ForInStep γ)}
    (hf : ∀ a b, NoThrowAt Over (f a b) o) (l : List α) (b : γ) :
    NoThrowAt Over (forIn l b f) o := Closed.forIn (Φ := fun _ x => NoThrowAt Over x o) hf l b
theorem noThrowAt_forIn_array {f : α → γ → SemM ε σ E (ForInStep γ)}
    (hf : ∀ a b, NoThrowAt Over (f a b) o) (l : Array α) (b : γ) :
    NoThrowAt Over (forIn l b f) o :=
  Closed.forIn_array (Φ := fun _ x => NoThrowAt Over x o) hf l b
theorem noThrowAt_foldlM {f : γ → α → SemM ε σ E γ} (hf : ∀ b a, NoThrowAt Over (f b a) o)
    (l : List α) (b : γ) : NoThrowAt Over (l.foldlM f b) o :=
  Closed.foldlM (Φ := fun _ x => NoThrowAt Over x o) hf l b

/-! ### The `Except ε` half -/

theorem exNoThrow_ok (a : α) : ExNoThrow Over (.ok a : Except ε α) := fun _ h => by cases h
theorem exNoThrow_pure (a : α) : ExNoThrow Over (pure a : Except ε α) := fun _ h => by cases h
theorem exNoThrow_error {e : ε} (he : ¬ Over e) : ExNoThrow Over (.error e : Except ε α) :=
  fun _ h => by cases h; exact he
theorem exNoThrow_throw {e : ε} (he : ¬ Over e) : ExNoThrow Over (throw e : Except ε α) :=
  exNoThrow_error he

theorem exNoThrow_bind {x : Except ε α} {f : α → Except ε β} (hx : ExNoThrow Over x)
    (hf : ∀ a, ExNoThrow Over (f a)) : ExNoThrow Over (x >>= f) := by
  cases x with
  | error e => intro e' h; cases h; exact hx e rfl
  | ok a => exact hf a

theorem exNoThrow_map (g : α → β) {x : Except ε α} (hx : ExNoThrow Over x) :
    ExNoThrow Over (g <$> x) := by
  cases x with
  | error e => intro e' h; cases h; exact hx e rfl
  | ok a => intro e' h; cases h

theorem exNoThrow_exceptMap (g : α → β) {x : Except ε α} (hx : ExNoThrow Over x) :
    ExNoThrow Over (x.map g) := by
  cases x with
  | error e => intro e' h; cases h; exact hx e rfl
  | ok a => intro e' h; cases h

/-- Renaming the outcome: none of the kind if the renaming creates none. -/
theorem exNoThrow_mapError {x : Except ε α} {g : ε → ε} (hx : ExNoThrow Over x)
    (hg : ∀ e, ¬ Over e → ¬ Over (g e)) : ExNoThrow Over (x.mapError g) := by
  cases x with
  | ok a => intro e' h; cases h
  | error e => intro e' h; cases h; exact hg e (hx e rfl)

/-- `discard x` (`do discard <| …`) is a `map`. -/
theorem exNoThrow_discard {x : Except ε α} (hx : ExNoThrow Over x) :
    ExNoThrow Over (Functor.discard x) := by
  show ExNoThrow Over (Functor.mapConst () x)
  rw [LawfulFunctor.map_const]; exact exNoThrow_map _ hx

theorem exNoThrow_foldlM {f : γ → α → Except ε γ} (hf : ∀ b a, ExNoThrow Over (f b a)) :
    ∀ (l : List α) (b : γ), ExNoThrow Over (l.foldlM f b)
  | [], _ => exNoThrow_pure _
  | a :: l, b => by
    rw [List.foldlM_cons]
    exact exNoThrow_bind (hf b a) fun c => exNoThrow_foldlM hf l c

theorem exNoThrow_mapM {f : α → Except ε β} (hf : ∀ a, ExNoThrow Over (f a)) :
    ∀ l : List α, ExNoThrow Over (l.mapM f)
  | [] => exNoThrow_pure _
  | a :: l => by
    rw [List.mapM_cons]
    exact exNoThrow_bind (hf a) fun _ =>
      exNoThrow_bind (exNoThrow_mapM hf l) fun _ => exNoThrow_pure _

theorem exNoThrow_forIn {f : α → γ → Except ε (ForInStep γ)} (hf : ∀ a b, ExNoThrow Over (f a b)) :
    ∀ (l : List α) (b : γ), ExNoThrow Over (forIn l b f)
  | [], _ => exNoThrow_pure _
  | a :: l, b => by
    rw [List.forIn_cons]
    refine exNoThrow_bind (hf a b) fun r => ?_
    cases r with
    | done c => exact exNoThrow_pure _
    | yield c => exact exNoThrow_forIn hf l c

end NoThrow

attribute [semwalk] noThrowAt_pure noThrowAt_throw noThrowAt_throwThe noThrowAt_emit
  noThrowAt_get noThrowAt_set noThrowAt_modify noThrowAt_choose noThrowAt_bind noThrowAt_tryCatch
  noThrowAt_liftExcept
  noThrowAt_map noThrowAt_discard noThrowAt_mapM noThrowAt_forIn noThrowAt_forIn_array
  noThrowAt_foldlM exNoThrow_ok exNoThrow_pure exNoThrow_error exNoThrow_throw exNoThrow_bind
  exNoThrow_map exNoThrow_exceptMap exNoThrow_discard exNoThrow_foldlM exNoThrow_mapM
  exNoThrow_forIn

end SemM

end FVM
