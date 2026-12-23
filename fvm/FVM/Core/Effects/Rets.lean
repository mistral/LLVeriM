import FVM.Core.Effects.Monad

/-!
# What a computation returns

`Rets P x`: every value a halting run of `x` returns satisfies `P`, at every oracle and state
(`Rets.pure`, `Rets.throw`, `Rets.bind_of`, `Rets.bind`, `Rets.map`), so that a property of what a
computation returns is proved piece by piece, one rule per construct of the computation. With
`Rets.bind_of`, the continuation may use what the first part returned.
-/

namespace FVM

section Rets
variable {ε σ E α β : Type}

/-- **Every value a halting run of `x` returns satisfies `P`**, at every oracle and state. -/
def Rets (P : α → Prop) (x : SemM ε σ E α) : Prop :=
  ∀ o s l a s₁, x.run o s = .ret l (.ok a, s₁) → P a

theorem Rets.pure {P : α → Prop} {a : α} (h : P a) : Rets P (pure a : SemM ε σ E α) :=
  fun _ _ _ _ _ hr => by cases hr; exact h

theorem Rets.throw {P : α → Prop} (e : ε) : Rets P (throw e : SemM ε σ E α) :=
  fun _ _ _ _ _ hr => by cases hr

theorem Rets.bind_of {P : β → Prop} {Q : α → Prop} {x : SemM ε σ E α} {f : α → SemM ε σ E β}
    (hx : Rets Q x) (hf : ∀ a, Q a → Rets P (f a)) : Rets P (x >>= f) := by
  intro o s l b s₂ h
  rw [SemM.run_bind] at h
  cases hxr : x.run o s with
  | div d => rw [hxr] at h; cases h
  | ret l₁ p =>
    obtain ⟨r₁, s₁⟩ := p
    rw [hxr] at h
    cases r₁ with
    | error e => simp only [T.ret_bind] at h; cases h
    | ok a =>
      simp only [T.ret_bind] at h
      obtain ⟨l₂, h₂, -⟩ := T.prepend_eq_ret h
      exact hf a (hx o s l₁ a s₁ hxr) o s₁ l₂ b s₂ h₂

theorem Rets.bind {P : β → Prop} {x : SemM ε σ E α} {f : α → SemM ε σ E β}
    (hf : ∀ a, Rets P (f a)) : Rets P (x >>= f) :=
  Rets.bind_of (Q := fun _ => True) (fun _ _ _ _ _ _ => trivial) fun a _ => hf a

theorem Rets.map {P : β → Prop} {x : SemM ε σ E α} {f : α → β} (hf : ∀ a, P (f a)) :
    Rets P (f <$> x) := by
  rw [map_eq_pure_bind]
  exact Rets.bind fun a => Rets.pure (hf a)

end Rets

end FVM
