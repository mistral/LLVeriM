import FVM.Core.Effects.Monad

/-!
# Reading the oracles at the counters

A computation of `SemM` over a state with counters (`HasTicks`) **reads its oracles at its
counters** from a state (`TickReadAt`) when a run that halts moves no counter back and, at an
oracle that agrees with its own from the counters it starts with up to those it ends with, is the
same run. `choose` reads at the counter and bumps it; `pure`, `throw`, `get`, a `set` or `modify`
that moves no counter back, `bind`, `map`, `tryCatch` and `for` loops over a list keep the property
(`TickReadAt.bind`, `TickReadAt.tryCatch`, `TickRead.forIn`), as do `mapM`, `foldlM`, `for` loops
over an array or a range, an event and a lifted `Except` (`TickRead.mapM`, `TickRead.foldlM`,
`TickRead.forIn_array`, `TickRead.forIn_range`, `SemM.emit_tickRead`, `TickRead.liftExcept`). The
rules for the loops follow from `pure` and `bind`, since `TickRead` is a closed property
(`TickRead.closed`, `SemM.Closed`). A computation that reads its oracle itself (`read`) at a
position no counter covers has not.
-/


namespace FVM

/-- The run of a `tryCatch`: the computation's, then the handler's from the state of its error. -/
theorem SemM.run_tryCatch {ε σ E α : Type} (x : SemM ε σ E α) (h : ε → SemM ε σ E α) (o : Orc)
    (s : σ) :
    (tryCatch x h).run o s = (x.run o s >>= fun p => match p with
      | (.ok a, s') => .ret [] (.ok a, s')
      | (.error e, s') => (h e).run o s') := by
  show (x o s >>= _) = _
  congr 1; funext p; obtain ⟨r, s'⟩ := p; cases r <;> rfl

section TickRead
variable {ε σ E α β : Type} [HasTicks σ]

/-- **From state `s`, computation `x` reads its oracles only at its counters**: a run from `s`
that halts moves no counter back, and at an oracle that agrees with its own from the counters
of `s` up to those it ends with, it is the same run. -/
def TickReadAt (x : SemM ε σ E α) (s : σ) : Prop :=
  ∀ o l r s₁, x.run o s = .ret l (r, s₁) →
    (∀ kd, (HasTicks.ticks s).get kd ≤ (HasTicks.ticks s₁).get kd) ∧
    ∀ o', (∀ kd n, (HasTicks.ticks s).get kd ≤ n → n < (HasTicks.ticks s₁).get kd →
      o.get kd n = o'.get kd n) → x.run o' s = .ret l (r, s₁)

/-- **Computation `x` reads its oracles only at its counters**, from every state. Reducible, so
that a lemma about `TickRead x` applies to a `TickReadAt x s` goal, such as those that
`TickReadAt.bind` and `TickReadAt.tryCatch` leave for the continuation and the handler. -/
@[reducible] def TickRead (x : SemM ε σ E α) : Prop := ∀ s, TickReadAt x s

namespace TickReadAt

/-- A computation whose run reads no oracle and moves no counter back. -/
theorem of_run {x : SemM ε σ E α} {s : σ}
    (h : ∀ o o', x.run o s = x.run o' s)
    (hm : ∀ o l r s₁, x.run o s = .ret l (r, s₁) →
      ∀ kd, (HasTicks.ticks s).get kd ≤ (HasTicks.ticks s₁).get kd) : TickReadAt x s :=
  fun o l r s₁ hr => ⟨hm o l r s₁ hr, fun o' _ => (h o' o).trans hr⟩

theorem pure (a : α) (s : σ) : TickReadAt (pure a : SemM ε σ E α) s :=
  of_run (fun _ _ => rfl) fun _ _ _ _ h => by cases h; exact fun _ => Nat.le_refl _

theorem throw (e : ε) (s : σ) : TickReadAt (throw e : SemM ε σ E α) s :=
  of_run (fun _ _ => rfl) fun _ _ _ _ h => by cases h; exact fun _ => Nat.le_refl _

theorem get (s : σ) : TickReadAt (MonadState.get : SemM ε σ E σ) s :=
  of_run (fun _ _ => rfl) fun _ _ _ _ h => by cases h; exact fun _ => Nat.le_refl _

/-- Writing a state whose counters are not below the current ones. -/
theorem set {s s' : σ} (h : ∀ kd, (HasTicks.ticks s).get kd ≤ (HasTicks.ticks s').get kd) :
    TickReadAt (MonadState.set s' : SemM ε σ E PUnit) s :=
  of_run (fun _ _ => rfl) fun _ _ _ _ hr => by cases hr; exact h

theorem modify {f : σ → σ} {s : σ}
    (h : ∀ kd, (HasTicks.ticks s).get kd ≤ (HasTicks.ticks (f s)).get kd) :
    TickReadAt (modify f : SemM ε σ E PUnit) s :=
  of_run (fun _ _ => rfl) fun _ _ _ _ hr => by cases hr; exact h

/-- **A choice reads its oracle at its counter and bumps it.** -/
theorem choose (k : ChoiceKind) (s : σ) : TickReadAt (FVM.choose k : SemM ε σ E Nat) s := by
  intro o l r s₁ h
  cases h
  refine ⟨fun kd => ?_, fun o' ho => ?_⟩
  · simp only [HasTicks.ticks_bump, Ticks.get_bump]
    split <;> omega
  · have := ho k (HasTicks.tick s k) (Nat.le_refl _) (by simp [HasTicks.tick, Ticks.get_bump])
    show ((FVM.choose k : SemM ε σ E Nat) o').run s = _
    rw [choose_run, ← this]
    rfl

theorem bind {x : SemM ε σ E α} {f : α → SemM ε σ E β} {s : σ} (hx : TickReadAt x s)
    (hf : ∀ o l a s₁, x.run o s = .ret l (.ok a, s₁) → TickReadAt (f a) s₁) :
    TickReadAt (x >>= f) s := by
  intro o l r s₂ h
  rw [SemM.run_bind] at h
  cases hxr : x.run o s with
  | div d => rw [hxr] at h; cases h
  | ret l₁ p =>
    obtain ⟨r₁, s₁⟩ := p
    rw [hxr] at h
    obtain ⟨hm₁, hw₁⟩ := hx o l₁ r₁ s₁ hxr
    cases r₁ with
    | error e =>
      simp only [T.ret_bind] at h
      cases h
      refine ⟨hm₁, fun o' ho => ?_⟩
      rw [SemM.run_bind, hw₁ o' ho]
      rfl
    | ok a =>
      simp only [T.ret_bind] at h
      obtain ⟨l₂, h₂, rfl⟩ := T.prepend_eq_ret h
      obtain ⟨hm₂, hw₂⟩ := hf o l₁ a s₁ hxr o l₂ r s₂ h₂
      refine ⟨fun kd => Nat.le_trans (hm₁ kd) (hm₂ kd), fun o' ho => ?_⟩
      rw [SemM.run_bind, hw₁ o' (fun kd n h1 h2 => ho kd n h1 (Nat.lt_of_lt_of_le h2 (hm₂ kd)))]
      simp only [T.ret_bind]
      rw [hw₂ o' (fun kd n h1 h2 => ho kd n (Nat.le_trans (hm₁ kd) h1) h2)]
      rfl

theorem map {x : SemM ε σ E α} {f : α → β} {s : σ} (hx : TickReadAt x s) :
    TickReadAt (f <$> x) s := by
  rw [map_eq_pure_bind]
  exact hx.bind fun _ _ _ _ _ => pure _ _

/-- Reading the state, then going on from it. -/
theorem get_bind {f : σ → SemM ε σ E β} {s : σ} (hf : TickReadAt (f s) s) :
    TickReadAt (MonadState.get >>= f) s :=
  (get s).bind fun _ _ _ _ h => by cases h; exact hf

theorem tryCatch {x : SemM ε σ E α} {h : ε → SemM ε σ E α} {s : σ} (hx : TickReadAt x s)
    (hh : ∀ o l e s₁, x.run o s = .ret l (.error e, s₁) → TickReadAt (h e) s₁) :
    TickReadAt (tryCatch x h) s := by
  intro o l r s₂ hr
  rw [SemM.run_tryCatch] at hr
  cases hxr : x.run o s with
  | div d => rw [hxr] at hr; cases hr
  | ret l₁ p =>
    obtain ⟨r₁, s₁⟩ := p
    rw [hxr] at hr
    obtain ⟨hm₁, hw₁⟩ := hx o l₁ r₁ s₁ hxr
    cases r₁ with
    | ok a =>
      simp only [T.ret_bind, T.prepend_ret] at hr
      cases hr
      refine ⟨by simpa using hm₁, fun o' ho => ?_⟩
      rw [SemM.run_tryCatch, hw₁ o' (by simpa using ho)]
      rfl
    | error e =>
      simp only [T.ret_bind] at hr
      obtain ⟨l₂, h₂, rfl⟩ := T.prepend_eq_ret hr
      obtain ⟨hm₂, hw₂⟩ := hh o l₁ e s₁ hxr o l₂ r s₂ h₂
      refine ⟨fun kd => Nat.le_trans (hm₁ kd) (hm₂ kd), fun o' ho => ?_⟩
      rw [SemM.run_tryCatch, hw₁ o' (fun kd n h1 h2 => ho kd n h1 (Nat.lt_of_lt_of_le h2 (hm₂ kd)))]
      simp only [T.ret_bind]
      rw [hw₂ o' (fun kd n h1 h2 => ho kd n (Nat.le_trans (hm₁ kd) h1) h2)]
      rfl

end TickReadAt

theorem TickRead.bind {x : SemM ε σ E α} {f : α → SemM ε σ E β} (hx : TickRead x)
    (hf : ∀ a, TickRead (f a)) : TickRead (x >>= f) :=
  fun s => (hx s).bind fun _ _ a s₁ _ => hf a s₁

theorem TickRead.map {x : SemM ε σ E α} {f : α → β} (hx : TickRead x) : TickRead (f <$> x) :=
  fun s => (hx s).map

theorem TickRead.pure (a : α) : TickRead (pure a : SemM ε σ E α) := TickReadAt.pure a

theorem TickRead.throw (e : ε) : TickRead (throw e : SemM ε σ E α) := TickReadAt.throw e

/-- **Reading at the counters is a closed property**: it holds of `pure` and is closed under
`bind`, so the rules for the loops follow (`SemM.Closed`). -/
instance TickRead.closed : SemM.Closed (ε := ε) (σ := σ) (E := E) (fun _ x => TickRead x) where
  pure a := TickRead.pure a
  bind hx hf := TickRead.bind hx hf

/-- **A loop whose body reads at the counters does.** -/
theorem TickRead.forIn {γ : Type} {l : List α} {f : α → γ → SemM ε σ E (ForInStep γ)}
    (hf : ∀ a b, TickRead (f a b)) : ∀ b, TickRead (forIn l b f) :=
  SemM.Closed.forIn (Φ := fun _ x => TickRead x) hf l

theorem TickRead.mapM {f : α → SemM ε σ E β} (hf : ∀ a, TickRead (f a)) :
    ∀ l : List α, TickRead (l.mapM f) :=
  SemM.Closed.mapM (Φ := fun _ x => TickRead x) hf

theorem TickRead.foldlM {f : β → α → SemM ε σ E β} (hf : ∀ b a, TickRead (f b a)) :
    ∀ (l : List α) (b : β), TickRead (l.foldlM f b) :=
  SemM.Closed.foldlM (Φ := fun _ x => TickRead x) hf

theorem TickRead.forIn_array {γ : Type} {xs : Array α} {f : α → γ → SemM ε σ E (ForInStep γ)}
    (hf : ∀ a b, TickRead (f a b)) (b : γ) : TickRead (ForIn.forIn xs b f) :=
  SemM.Closed.forIn_array (Φ := fun _ x => TickRead x) hf xs b

theorem TickRead.forIn_range {γ : Type} {r : Std.Legacy.Range}
    {f : Nat → γ → SemM ε σ E (ForInStep γ)} (hf : ∀ a b, TickRead (f a b)) (b : γ) :
    TickRead (ForIn.forIn r b f) := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']; exact TickRead.forIn hf b

theorem _root_.Functor.discard_tickRead {x : SemM ε σ E α} (hx : TickRead x) :
    TickRead (Functor.discard x) := by
  intro s; show TickReadAt (Functor.mapConst _ x) s
  rw [LawfulFunctor.map_const]; exact (hx s).map

theorem _root_.Functor.mapRev_tickRead {x : SemM ε σ E α} {f : α → β} (hx : TickRead x) :
    TickRead (x <&> f) := fun s => (hx s).map

theorem SemM.emit_tickRead (e : E) : TickRead (SemM.emit e : SemM ε σ E Unit) :=
  fun _ => TickReadAt.of_run (fun _ _ => rfl) fun _ _ _ _ h => by
    cases h; exact fun _ => Nat.le_refl _

/-- Lifting an `Except ε` result reads no oracle. -/
theorem TickRead.liftExcept (x : Except ε α) : TickRead (liftExcept x : SemM ε σ E α) := by
  intro s; cases x
  · exact TickReadAt.throw _ _
  · exact TickReadAt.pure _ _

end TickRead

end FVM
