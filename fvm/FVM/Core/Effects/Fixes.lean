import FVM.Core.Effects.Walk

/-!
# Computations that keep a part of the state (docs: effects layer, "FVM.Core.Effects.Fixes")

`Fixes f x`: every run of `x` that ends, with a value or an outcome, ends in a state on which `f`
takes the value it took on the start state, whatever the oracles; `x` *keeps* `f`. It is the
walker's judgement of what a computation leaves unchanged (docs: effects layer, "Keeping part of
the state"): closed under the monad's structure (`Fixes.bind`, the loops, `Fixes.tryCatch'`), it
holds of `modify g` when `g` keeps `f` (a side goal the walker's discharger closes, `rfl` on the
setters of the other fields), and a computation that keeps `f` keeps every function of `f`
(`Fixes.comp`). Its rules are registered for `semwalk` (`FVM.Core.Effects.Walk`), so a language
proves what each of its definitions keeps by one walk.

`FixesFrom f v x`: every run of `x` from a state on which `f` is `v` ends in one on which `f` is
`v`; it lets a `get` name the state it read (`FixesFrom.get_bind`) and a `set` write one on which
`f` is `v`.

`SemM.Preserves P x`: every run of `x` from a state that satisfies `P` ends in one that satisfies
`P`. Provisional. `FixesFrom f v` is, by definition, the invariant `f s = v`
(`FixesFrom.preserves`). An invariant that the three primitives of a frame semantics keep is kept by
every machine step (`SemM.Preserves.mstep`), so it holds at every configuration that a run of the
machine's event step reaches (`SemM.Preserves.star`), and in the state where the run halts
(`SemM.Preserves.halts`) (docs: effects layer, "Keeping an invariant").
-/

namespace FVM


/-- **`x` keeps `f` of the state**: every run that ends, with a value or an outcome, ends in a
state on which `f` takes the value it took on the start state, whatever the oracles. Irreducible, so
that the
tactics of this module see it whole. -/
@[irreducible] def Fixes {ε σ E α β : Type} (f : σ → β) (x : SemM ε σ E α) : Prop :=
  ∀ o s l r s', x.run o s = .ret l (r, s') → f s' = f s

namespace Fixes

variable {ε σ E α β γ : Type} {f : σ → γ}

/-- Using `Fixes`: a run that ends keeps `f`. -/
theorem run {x : SemM ε σ E α} (h : Fixes f x) {o : Orc} {s s' : σ} {l : List E}
    {r : Except ε α} (hr : x.run o s = .ret l (r, s')) : f s' = f s := by
  unfold Fixes at h; exact h o s l r s' hr

/-- Proving `Fixes` run by run. -/
theorem of_run {x : SemM ε σ E α}
    (h : ∀ o s l r s', x.run o s = .ret l (r, s') → f s' = f s) : Fixes f x := by
  unfold Fixes; exact h

theorem pure' (a : α) : Fixes f (pure a : SemM ε σ E α) :=
  of_run fun o s l r s' h => by
    simp only [SemM.run_pure, T.ret.injEq, Prod.mk.injEq] at h
    rw [← h.2.2]

theorem throw' (e : ε) : Fixes f (throw e : SemM ε σ E α) :=
  of_run fun o s l r s' h => by
    simp only [SemM.run_throw, T.ret.injEq, Prod.mk.injEq] at h
    rw [← h.2.2]

theorem bind {x : SemM ε σ E α} {g : α → SemM ε σ E β} (hx : Fixes f x)
    (hg : ∀ a, Fixes f (g a)) : Fixes f (x >>= g) :=
  of_run fun o s l r s' h => by
    rw [SemM.run_bind] at h
    cases hr : x.run o s with
    | div d => rw [hr] at h; cases h
    | ret l₁ p =>
      obtain ⟨r₁, s₁⟩ := p
      rw [hr] at h
      cases r₁ with
      | error e =>
        simp only [T.ret_bind, T.pure_eq, T.prepend_ret, T.ret.injEq, Prod.mk.injEq] at h
        rw [← h.2.2]; exact hx.run hr
      | ok a =>
        simp only [T.ret_bind] at h
        obtain ⟨l₂, h₂, -⟩ := T.prepend_eq_ret h
        rw [(hg a).run h₂, hx.run hr]

theorem map {x : SemM ε σ E α} {g : α → β} (hx : Fixes f x) : Fixes f (g <$> x) := by
  rw [map_eq_pure_bind]; exact hx.bind fun _ => pure' _

theorem seq_right {x : SemM ε σ E α} {y : SemM ε σ E β} (hx : Fixes f x) (hy : Fixes f y) :
    Fixes f (x *> y) := by
  rw [seqRight_eq_bind]; exact hx.bind fun _ => hy

theorem discard {x : SemM ε σ E α} (hx : Fixes f x) : Fixes f (Functor.discard x) := by
  unfold Functor.discard; rw [map_const]; exact hx.map

theorem get' : Fixes f (get : SemM ε σ E σ) :=
  of_run fun o s l r s' h => by
    have : (get : SemM ε σ E σ).run o s = .ret [] (.ok s, s) := rfl
    rw [this] at h
    simp only [T.ret.injEq, Prod.mk.injEq] at h
    rw [← h.2.2]

/-- A state update that keeps `f`. -/
theorem modify' {g : σ → σ} (hg : ∀ s, f (g s) = f s) : Fixes f (modify g : SemM ε σ E Unit) :=
  of_run fun o s l r s' h => by
    have : (modify g : SemM ε σ E Unit).run o s = .ret [] (.ok (), g s) := rfl
    rw [this] at h
    simp only [T.ret.injEq, Prod.mk.injEq] at h
    rw [← h.2.2, hg]

theorem ite' {c : Prop} [Decidable c] {x y : SemM ε σ E α} (hx : c → Fixes f x)
    (hy : ¬ c → Fixes f y) : Fixes f (if c then x else y) := by
  by_cases h : c
  · simp only [h, ↓reduceIte]; exact hx h
  · simp only [h, ↓reduceIte]; exact hy h

theorem dite' {c : Prop} [Decidable c] {x : c → SemM ε σ E α} {y : ¬ c → SemM ε σ E α}
    (hx : ∀ h, Fixes f (x h)) (hy : ∀ h, Fixes f (y h)) :
    Fixes f (if h : c then x h else y h) := by
  by_cases h : c
  · simp only [h, ↓reduceDIte]; exact hx h
  · simp only [h, ↓reduceDIte]; exact hy h

/-- A handler's run starts from the state its computation's error left. -/
theorem tryCatch' {x : SemM ε σ E α} {h : ε → SemM ε σ E α} (hx : Fixes f x)
    (hh : ∀ e, Fixes f (h e)) : Fixes f (tryCatch x h) :=
  of_run fun o s l r s' hr => by
    rw [SemM.run_tryCatch] at hr
    cases hx' : x.run o s with
    | div d => rw [hx'] at hr; cases hr
    | ret l₁ p =>
      obtain ⟨r₁, s₁⟩ := p
      rw [hx'] at hr
      cases r₁ with
      | ok a =>
        simp only [T.ret_bind, T.prepend_ret, T.ret.injEq, Prod.mk.injEq] at hr
        rw [← hr.2.2]; exact hx.run hx'
      | error e =>
        simp only [T.ret_bind] at hr
        obtain ⟨l₂, h₂, -⟩ := T.prepend_eq_ret hr
        rw [(hh e).run h₂, hx.run hx']

/-- A computation that keeps `f` keeps every function of `f`. -/
theorem comp {δ : Type} {x : SemM ε σ E α} (h : Fixes f x) (g : γ → δ) : Fixes (g ∘ f) x :=
  of_run fun _ _ _ _ _ hr => by simp only [Function.comp, h.run hr]

/-- `Fixes f` is a closed property. -/
instance closed (f : σ → γ) : SemM.Closed (ε := ε) (E := E) (fun _ x => Fixes f x) where
  pure a := pure' a
  bind hx hf := hx.bind hf

theorem forIn_list {δ : Type} {xs : List δ} {b : β} {g : δ → β → SemM ε σ E (ForInStep β)}
    (hg : ∀ x b, Fixes f (g x b)) : Fixes f (forIn xs b g) :=
  SemM.Closed.forIn (Φ := fun _ x => Fixes f x) hg xs b

theorem mapM_list {δ : Type} {g : δ → SemM ε σ E β} (hg : ∀ x, Fixes f (g x)) :
    ∀ {xs : List δ}, Fixes f (xs.mapM g) :=
  @fun xs => SemM.Closed.mapM (Φ := fun _ x => Fixes f x) hg xs

theorem foldlM_list {δ : Type} {g : β → δ → SemM ε σ E β} (hg : ∀ b x, Fixes f (g b x)) :
    ∀ {xs : List δ} {b : β}, Fixes f (xs.foldlM g b) :=
  @fun xs b => SemM.Closed.foldlM (Φ := fun _ x => Fixes f x) hg xs b

end Fixes

/-! ### Keeping `f` from a known start

A computation that reads the state with `get` and later sets a state built from it keeps `f` when
`f` is known at the start: `FixesFrom f v x`, every run of `x` from a state on which `f` is `v` ends
in one on which `f` is `v`, lets a `get` name the state it read. -/

/-- **Every run of `x` from a state on which `f` is `v` ends in one on which `f` is `v`.** -/
def FixesFrom {ε σ E α β : Type} (f : σ → β) (v : β) (x : SemM ε σ E α) : Prop :=
  ∀ o s l r s', f s = v → x.run o s = .ret l (r, s') → f s' = v

namespace FixesFrom

variable {ε σ E α β γ : Type} {f : σ → γ} {v : γ}

theorem of_fixes {x : SemM ε σ E α} (h : Fixes f x) : FixesFrom f v x :=
  fun _ _ _ _ _ hv hr => (h.run hr).trans hv

theorem to_fixes {x : SemM ε σ E α} (h : ∀ v, FixesFrom f v x) : Fixes f x :=
  Fixes.of_run fun o s l r s' hr => h (f s) o s l r s' rfl hr

theorem bind {x : SemM ε σ E α} {g : α → SemM ε σ E β} (hx : FixesFrom f v x)
    (hg : ∀ a, FixesFrom f v (g a)) : FixesFrom f v (x >>= g) := by
  intro o s l r s' hv h
  rw [SemM.run_bind] at h
  cases hr : x.run o s with
  | div d => rw [hr] at h; cases h
  | ret l₁ p =>
    obtain ⟨r₁, s₁⟩ := p
    rw [hr] at h
    cases r₁ with
    | error e =>
      simp only [T.ret_bind, T.pure_eq, T.prepend_ret, T.ret.injEq, Prod.mk.injEq] at h
      rw [← h.2.2]; exact hx o s l₁ _ s₁ hv hr
    | ok a =>
      simp only [T.ret_bind] at h
      obtain ⟨l₂, h₂, -⟩ := T.prepend_eq_ret h
      exact hg a o s₁ l₂ r s' (hx o s l₁ _ s₁ hv hr) h₂

/-- A `get` names the state it reads, on which `f` is `v`. -/
theorem get_bind {g : σ → SemM ε σ E α} (hg : ∀ s, f s = v → FixesFrom f v (g s)) :
    FixesFrom f v (get >>= g) := by
  intro o s l r s' hv h
  rw [SemM.run_bind] at h
  have : (get : SemM ε σ E σ).run o s = .ret [] (.ok s, s) := rfl
  rw [this] at h
  simp only [T.ret_bind, T.prepend_nil] at h
  exact hg s hv o s l r s' hv h

/-- Setting a state on which `f` is `v`. -/
theorem set' {t : σ} (ht : f t = v) : FixesFrom f v (set t : SemM ε σ E PUnit) := by
  intro o s l r s' _ h
  have : (set t : SemM ε σ E PUnit).run o s = .ret [] (.ok ⟨⟩, t) := rfl
  rw [this] at h
  simp only [T.ret.injEq, Prod.mk.injEq] at h
  rw [← h.2.2, ht]

end FixesFrom

namespace Fixes

variable {ε σ E α β γ : Type} {f : σ → γ}

theorem set' {t : σ} (ht : ∀ s, f t = f s) : Fixes f (set t : SemM ε σ E PUnit) :=
  of_run fun o s l r s' h => by
    rw [SemM.run_set] at h
    simp only [T.ret.injEq, Prod.mk.injEq] at h
    rw [← h.2.2, ht]

theorem throwThe' (e : ε) : Fixes f (throwThe ε e : SemM ε σ E α) := throw' e

theorem emit' (e : E) : Fixes f (SemM.emit e : SemM ε σ E Unit) :=
  of_run fun o s l r s' h => by
    rw [SemM.run_emit] at h
    simp only [T.ret.injEq, Prod.mk.injEq] at h
    rw [← h.2.2]

/-- An oracle choice moves its counter: it keeps every `f` that bumping that counter does not
change. -/
theorem choose' [HasTicks σ] {k : ChoiceKind} (hk : ∀ s, f (HasTicks.bump s k) = f s) :
    Fixes f (choose k : SemM ε σ E Nat) :=
  of_run fun o s l r s' h => by
    have : SemM.run (choose k : SemM ε σ E Nat) o s =
        .ret [] (.ok (o.get k (HasTicks.tick s k)), HasTicks.bump s k) := rfl
    rw [this] at h
    simp only [T.ret.injEq, Prod.mk.injEq] at h
    rw [← h.2.2, hk]

theorem liftExcept' (x : Except ε α) : Fixes f (liftExcept x : SemM ε σ E α) :=
  of_run fun o s l r s' h => by
    rw [SemM.run_liftExcept] at h
    simp only [T.ret.injEq, Prod.mk.injEq] at h
    rw [← h.2.2]

theorem forIn_array {δ : Type} {g : δ → β → SemM ε σ E (ForInStep β)}
    (hg : ∀ x b, Fixes f (g x b)) (xs : Array δ) (b : β) : Fixes f (forIn xs b g) :=
  SemM.Closed.forIn_array (Φ := fun _ x => Fixes f x) hg xs b

end Fixes

attribute [semwalk] Fixes.pure' Fixes.throw' Fixes.throwThe' Fixes.bind Fixes.map Fixes.seq_right
  Fixes.discard Fixes.get' Fixes.set' Fixes.modify' Fixes.emit' Fixes.choose' Fixes.liftExcept'
  Fixes.tryCatch' Fixes.forIn_list Fixes.forIn_array Fixes.mapM_list Fixes.foldlM_list

/-! ### Keeping an invariant

`SemM.Preserves P x`: every run of `x` from a state that satisfies `P` ends, with a value or an
outcome, in a state that satisfies `P`. Provisional. `FixesFrom f v` is, by definition, the
invariant `f s = v` (`FixesFrom.preserves`), and `Fixes f` keeps every property of `f`
(`SemM.Preserves.of_fixes`). Kept by the three primitives of a frame semantics, `P` is kept by every
machine step (`SemM.Preserves.mstep`), so it holds at every configuration that a run of the
machine's event step reaches (`SemM.Preserves.star`), and in the state where the run halts
(`SemM.Preserves.halts`) (docs: effects layer, "Keeping an invariant"). -/

/-- **`x` keeps the invariant `P`**: every run of `x` from a state that satisfies `P` ends, with a
value or an outcome, in a state that satisfies `P`, whatever the oracles; a run that diverges ends
in no state. Provisional. -/
def SemM.Preserves {ε σ E α : Type} (P : σ → Prop) (x : SemM ε σ E α) : Prop :=
  ∀ o s l r s', P s → x.run o s = .ret l (r, s') → P s'

namespace SemM.Preserves

variable {ε σ E α β : Type} {P : σ → Prop}

/-- Provisional: `pure` keeps every invariant. -/
theorem pure' (a : α) : Preserves P (pure a : SemM ε σ E α) := fun _ _ _ _ _ hs h => by
  simp only [SemM.run_pure, T.ret.injEq, Prod.mk.injEq] at h
  rw [← h.2.2]; exact hs

/-- Provisional: a `throw` keeps every invariant: the outcome ends in the start state. -/
theorem throw' (e : ε) : Preserves P (throw e : SemM ε σ E α) := fun _ _ _ _ _ hs h => by
  simp only [SemM.run_throw, T.ret.injEq, Prod.mk.injEq] at h
  rw [← h.2.2]; exact hs

/-- Provisional: a `bind` keeps what both its parts keep. -/
theorem bind {x : SemM ε σ E α} {g : α → SemM ε σ E β} (hx : Preserves P x)
    (hg : ∀ a, Preserves P (g a)) : Preserves P (x >>= g) := by
  intro o s l r s' hs h
  rw [SemM.run_bind] at h
  cases hr : x.run o s with
  | div d => rw [hr] at h; cases h
  | ret l₁ p =>
    obtain ⟨r₁, s₁⟩ := p
    rw [hr] at h
    cases r₁ with
    | error e =>
      simp only [T.ret_bind, T.pure_eq, T.prepend_ret, T.ret.injEq, Prod.mk.injEq] at h
      rw [← h.2.2]; exact hx o s l₁ _ s₁ hs hr
    | ok a =>
      simp only [T.ret_bind] at h
      obtain ⟨l₂, h₂, -⟩ := T.prepend_eq_ret h
      exact hg a o s₁ l₂ r s' (hx o s l₁ _ s₁ hs hr) h₂

/-- Provisional: `Preserves P` is a closed property. -/
instance closed (P : σ → Prop) : SemM.Closed (ε := ε) (E := E) (fun _ x => Preserves P x) where
  pure a := pure' a
  bind hx hg := hx.bind hg

/-- Provisional: a map keeps what its computation keeps. -/
theorem map (g : α → β) {x : SemM ε σ E α} (hx : Preserves P x) : Preserves P (g <$> x) :=
  SemM.Closed.map (Φ := fun _ x => Preserves P x) g hx

/-- Provisional: a `get` keeps every invariant. -/
theorem get' : Preserves P (get : SemM ε σ E σ) := fun o s l r s' hs h => by
  have : (get : SemM ε σ E σ).run o s = .ret [] (.ok s, s) := rfl
  rw [this] at h
  simp only [T.ret.injEq, Prod.mk.injEq] at h
  rw [← h.2.2]; exact hs

/-- Provisional: a `get` names the state it reads, which satisfies `P`. -/
theorem get_bind {g : σ → SemM ε σ E α} (hg : ∀ s, P s → Preserves P (g s)) :
    Preserves P (get >>= g) := by
  intro o s l r s' hs h
  rw [SemM.run_bind] at h
  have : (get : SemM ε σ E σ).run o s = .ret [] (.ok s, s) := rfl
  rw [this] at h
  simp only [T.ret_bind, T.prepend_nil] at h
  exact hg s hs o s l r s' hs h

/-- Provisional: setting a state that satisfies `P`. -/
theorem set' {t : σ} (ht : P t) : Preserves P (set t : SemM ε σ E PUnit) :=
  fun o s l r s' _ h => by
    rw [SemM.run_set] at h
    simp only [T.ret.injEq, Prod.mk.injEq] at h
    rw [← h.2.2]; exact ht

/-- Provisional: a state update that keeps `P`. -/
theorem modify' {g : σ → σ} (hg : ∀ s, P s → P (g s)) : Preserves P (modify g : SemM ε σ E Unit) :=
  fun o s l r s' hs h => by
    have : (modify g : SemM ε σ E Unit).run o s = .ret [] (.ok (), g s) := rfl
    rw [this] at h
    simp only [T.ret.injEq, Prod.mk.injEq] at h
    rw [← h.2.2]; exact hg s hs

/-- **A computation that keeps `f` keeps every property of `f`.** Provisional. -/
theorem of_fixes {γ : Type} {f : σ → γ} {x : SemM ε σ E α} (h : Fixes f x) (Q : γ → Prop) :
    Preserves (fun s => Q (f s)) x := fun _ _ _ _ _ hs hr => by
  show Q (f _); rw [h.run hr]; exact hs

end SemM.Preserves

/-- **`FixesFrom f v` is the invariant `f s = v`**, by definition, so the converse is the same proof
term. Provisional. The theorem stays as the entry point for dot notation (`h.preserves`), which
lifts a `FixesFrom` fact to the machine through `SemM.Preserves.mstep`. -/
theorem FixesFrom.preserves {ε σ E α γ : Type} {f : σ → γ} {v : γ} {x : SemM ε σ E α}
    (h : FixesFrom f v x) : SemM.Preserves (fun s => f s = v) x := h

/-! ### An invariant along the machine -/

namespace SemM.Preserves

variable {ε σ E C Fr R : Type} {P : σ → Prop} {F : FrameSem (SemM ε σ E) C Fr R}

/-- **An invariant kept by the three primitives is kept by every machine step** (`FVM.mstep_of`).
Provisional. -/
theorem mstep (hinit : ∀ c, Preserves P (F.init c)) (hfstep : ∀ fr, Preserves P (F.fstep fr))
    (hresume : ∀ fr r, Preserves P (F.resume fr r)) (ms : MState C Fr R) :
    Preserves P (mstep F ms) :=
  mstep_of F (fun _ x => Preserves P x) map pure' hinit hfstep hresume ms

/-- The machine's event step at fixed oracles is the event step read off the runs of `mstep`: a
run that ends gives its events and routed result, and one that diverges a silent step to the same
configuration. -/
private theorem machineStep_cases {o : Orc} {x : MState C Fr R × σ} {es : List E}
    {y : (MState C Fr R × σ) ⊕ (Except ε R × σ)} (h : SemM.machineStep F o x = (es, y)) :
    (∃ l r s', (FVM.mstep F x.1).run o x.2 = .ret l (r, s') ∧ y = route (r, s')) ∨ y = .inl x := by
  rw [SemM.machineStep_at, SemT.machineStep, ← SemM.cstep_mstep_at, toTStep] at h
  simp only [SemM.cstep] at h
  cases hr : (FVM.mstep F x.1).run o x.2 with
  | ret l p =>
    rw [hr, T.map_ret] at h
    exact .inl ⟨l, p.1, p.2, rfl, (Prod.mk.injEq _ _ _ _ ▸ h).2.symm⟩
  | div d =>
    rw [hr] at h
    exact .inr (Prod.mk.injEq _ _ _ _ ▸ h).2.symm

/-- **A machine step that continues keeps an invariant that every machine step keeps**, also the
silent step that reads a diverging primitive. Provisional. -/
theorem machineStep (hm : ∀ ms, Preserves P (FVM.mstep F ms)) {o : Orc}
    {x y : MState C Fr R × σ} {es : List E} (h : SemM.machineStep F o x = (es, .inl y))
    (hx : P x.2) : P y.2 := by
  rcases machineStep_cases h with ⟨l, r, s', hr, hy⟩ | hy
  · have hs := hm x.1 o x.2 l r s' hx hr
    rcases r with e | ms' | r <;> simp only [route, Sum.inl.injEq, reduceCtorEq] at hy
    rw [hy]; exact hs
  · rw [Sum.inl.injEq] at hy; rw [hy]; exact hx

/-- **A machine step that ends keeps an invariant that every machine step keeps**: the state it ends
in, with a result or an outcome, satisfies it. Provisional. -/
theorem machineStep_end (hm : ∀ ms, Preserves P (FVM.mstep F ms)) {o : Orc}
    {x : MState C Fr R × σ} {es : List E} {r : Except ε R × σ}
    (h : SemM.machineStep F o x = (es, .inr r)) (hx : P x.2) : P r.2 := by
  rcases machineStep_cases h with ⟨l, r', s', hr, hy⟩ | hy
  · have hs := hm x.1 o x.2 l r' s' hx hr
    rcases r' with e | ms' | r' <;> simp only [route, Sum.inr.injEq, reduceCtorEq] at hy
    all_goals rw [hy]; exact hs
  · cases hy

/-- **Every configuration that a run of the machine reaches** from one that satisfies the invariant
satisfies it. Provisional. -/
theorem star (hm : ∀ ms, Preserves P (FVM.mstep F ms)) {o : Orc} {x y : MState C Fr R × σ}
    {t : List E} (h : TStep.Star (SemM.machineStep F o) x t y) (hx : P x.2) : P y.2 :=
  h.inv (Inv := fun z => P z.2) (fun _ _ _ hz hs => machineStep hm hs hz) hx

/-- **A run of the machine that halts** from a configuration that satisfies the invariant halts in a
state that satisfies it. Provisional. -/
theorem halts (hm : ∀ ms, Preserves P (FVM.mstep F ms)) {o : Orc} {x : MState C Fr R × σ}
    {t : List E} {r : Except ε R × σ} (h : TStep.Halts (SemM.machineStep F o) x t r)
    (hx : P x.2) : P r.2 := by
  induction h with
  | ret x es r hs => exact machineStep_end hm hs hx
  | next x x' es t r hs _ ih => exact ih (machineStep hm hs hx)

end SemM.Preserves

end FVM
