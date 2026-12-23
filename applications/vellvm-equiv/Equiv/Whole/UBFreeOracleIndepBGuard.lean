import Equiv.Whole.UBFreeOracleIndepBStep

/-!
# Oracle independence (B): renaming simulation under a state invariant

A plain `RS Eq` fails for the leaves that read block
addresses (`copyOverlapUB`, `resolveByte` on fragments, `reused` on dead blocks). They are blind only
under an invariant of the
states on both sides (all blocks placed and disjoint, no dead blocks, ...). `RSI I Rv x y` is `RS`
with `I` assumed of both start states and concluded of both end states, and UB outcomes related
whatever their message (`OutRel`). `Pres I x` says that
halting runs of `x` keep `I`; `RSI.of_RS` lifts an `RS` whose two sides keep `I`. The closure rules
(`bind`, `pure`, `throw`, `map`, `iter`) and the machine lifting (`FrameRSI`, `RSI.runM`) are those
of `RS`, and `RSI.toRS` drops the invariant once the start states satisfy it.
-/

namespace Equiv.Whole.UBFreeOracleIndepB
open LLVM2Lean FVM LLVM2Lean.IR FVM.SemM Lean.Order
set_option autoImplicit false

/-- Outcomes equal, or both UB (with any message): a copy whose source leaves its block meets
`copyOverlapUB` at one layout and the source's read check at another. -/
def OutRel (e e' : Outcome) : Prop := e = e' ∨ ∃ w w', e = .ub w ∧ e' = .ub w'

theorem OutRel.refl (e : Outcome) : OutRel e e := .inl rfl

/-- `ResRel` with outcomes related by `OutRel`. -/
def ResRelU {α β : Type} (Rv : α → β → Prop) : Except Outcome α → Except Outcome β → Prop
  | .ok a, .ok b => Rv a b
  | .error e, .error e' => OutRel e e'
  | _, _ => False

theorem ResRelU.of_ResRel {α β : Type} {Rv : α → β → Prop} :
    ∀ {r : Except Outcome α} {r' : Except Outcome β}, ResRel Rv r r' → ResRelU Rv r r'
  | .ok _, .ok _, h => h
  | .error _, .error _, h => .inl h
  | .ok _, .error _, h => h.elim
  | .error _, .ok _, h => h.elim

/-- **Renaming simulation under the invariant `I`** (assumed of both start states, kept by both
end states). -/
def RSI {α β : Type} (I : St → Prop) (Rv : α → β → Prop) (x : M α) (y : M β) : Prop :=
  ∀ (o o' : Orc) (s s' : St) (l : List Event) (r : Except Outcome α) (t : St),
    o.env = o'.env → I s → I s' → StRen s s' → x.run o s = .ret l (r, t) →
      r = .error .oom ∨ (∃ l' t', y.run o' s' = .ret l' (.error .oom, t')) ∨
      ∃ r' t', y.run o' s' = .ret l (r', t') ∧ ResRelU Rv r r' ∧ StRen t t' ∧ I t ∧ I t'

/-- Halting runs of `x` keep `I`. -/
def Pres {α : Type} (I : St → Prop) (x : M α) : Prop :=
  ∀ (o : Orc) (s : St) (l : List Event) (r : Except Outcome α) (t : St),
    I s → x.run o s = .ret l (r, t) → I t

theorem RSI.of_RS {α β : Type} {I : St → Prop} {Rv : α → β → Prop} {x : M α} {y : M β}
    (h : RS Rv x y) (hx : Pres I x) (hy : Pres I y) : RSI I Rv x y := by
  intro o o' s s' l r t he hI hI' hs hr
  rcases h o o' s s' l r t hs hr with h1 | h1 | ⟨r', t', hy', hR, ht⟩
  · exact .inl h1
  · exact .inr (.inl h1)
  · exact .inr (.inr ⟨r', t', hy', .of_ResRel hR, ht, hx o s l r t hI hr, hy o' s' l r' t' hI' hy'⟩)

theorem RSI.toRS {α β : Type} {I : St → Prop} {Rv : α → β → Prop} {x : M α} {y : M β}
    (h : RSI I Rv x y) (o o' : Orc) (s s' : St) (l : List Event) (r : Except Outcome α) (t : St)
    (he : o.env = o'.env) (hI : I s) (hI' : I s') (hs : StRen s s') (hr : x.run o s = .ret l (r, t)) :
    r = .error .oom ∨ (∃ l' t', y.run o' s' = .ret l' (.error .oom, t')) ∨
      ∃ r' t', y.run o' s' = .ret l (r', t') ∧ ResRelU Rv r r' ∧ StRen t t' := by
  rcases h o o' s s' l r t he hI hI' hs hr with h1 | h1 | ⟨r', t', hy, hR, ht, -, -⟩
  · exact .inl h1
  · exact .inr (.inl h1)
  · exact .inr (.inr ⟨r', t', hy, hR, ht⟩)

theorem RSI.mono {α β : Type} {I : St → Prop} {Rv Rw : α → β → Prop} {x : M α} {y : M β}
    (h : RSI I Rv x y) (hw : ∀ a b, Rv a b → Rw a b) : RSI I Rw x y := by
  intro o o' s s' l r t he hI hI' hs hr
  rcases h o o' s s' l r t he hI hI' hs hr with h1 | h1 | ⟨r', t', hy, hR, ht, h3, h4⟩
  · exact .inl h1
  · exact .inr (.inl h1)
  · refine .inr (.inr ⟨r', t', hy, ?_, ht, h3, h4⟩)
    cases r <;> cases r' <;> simp only [ResRelU] at hR ⊢ <;>
      first | exact hR | exact hR.elim | exact hw _ _ hR

theorem RSI.bind {α β γ δ : Type} {I : St → Prop} {Rv : α → β → Prop} {Rw : γ → δ → Prop}
    {x : M α} {y : M β} {f : α → M γ} {g : β → M δ} (hx : RSI I Rv x y)
    (hf : ∀ a b, Rv a b → RSI I Rw (f a) (g b)) : RSI I Rw (x >>= f) (y >>= g) := by
  intro o o' s s' l r t he hI hI' hs h
  cases hxr : x.run o s with
  | div d => rw [run_bind_div hxr] at h; cases h
  | ret l1 p =>
    obtain ⟨r1, t1⟩ := p
    rcases hx o o' s s' l1 r1 t1 he hI hI' hs hxr with hoom | ⟨l', t', hy⟩ |
      ⟨r', t', hy, hR, ht, hJ, hJ'⟩
    · subst hoom; rw [run_bind_error hxr] at h; cases h; exact .inl rfl
    · exact .inr (.inl ⟨l', t', run_bind_error hy⟩)
    · cases r1 with
      | error e =>
        cases r' with
        | ok _ => exact hR.elim
        | error e' =>
          rw [run_bind_error hxr] at h; cases h
          exact .inr (.inr ⟨_, _, run_bind_error hy, hR, ht, hJ, hJ'⟩)
      | ok a =>
        cases r' with
        | error _ => exact hR.elim
        | ok b =>
          rw [run_bind_ok hxr] at h
          obtain ⟨l2, h2, rfl⟩ := T.prepend_eq_ret h
          rcases hf a b hR o o' t1 t' l2 r t he hJ hJ' ht h2 with hoom | ⟨l'', t'', hg⟩ |
            ⟨r'', t'', hg, hR', ht', hK, hK'⟩
          · exact .inl hoom
          · exact .inr (.inl ⟨_, _, by rw [run_bind_ok hy, hg]; rfl⟩)
          · exact .inr (.inr ⟨r'', t'', by rw [run_bind_ok hy, hg]; rfl, hR', ht', hK, hK'⟩)

theorem RSI.pure {α β : Type} {I : St → Prop} {Rv : α → β → Prop} {a : α} {b : β} (h : Rv a b) :
    RSI I Rv (Pure.pure a : M α) (Pure.pure b) := by
  intro o o' s s' l r t he hI hI' hs hx
  rw [run_pure] at hx; cases hx
  exact .inr (.inr ⟨_, _, run_pure _ _ _, h, hs, hI, hI'⟩)

theorem RSI.throw {α β : Type} {I : St → Prop} {Rv : α → β → Prop} (e : Outcome) :
    RSI I Rv (throw e : M α) (throw e : M β) := by
  intro o o' s s' l r t he hI hI' hs hx
  rw [run_throw] at hx; cases hx
  exact .inr (.inr ⟨_, _, run_throw _ _ _, OutRel.refl _, hs, hI, hI'⟩)

theorem RSI.map {α β γ δ : Type} {I : St → Prop} {Rv : α → β → Prop} {Rw : γ → δ → Prop}
    {x : M α} {y : M β} {f : α → γ} {g : β → δ} (hx : RSI I Rv x y)
    (hfg : ∀ a b, Rv a b → Rw (f a) (g b)) : RSI I Rw (f <$> x) (g <$> y) := by
  rw [← bind_pure_comp, ← bind_pure_comp]
  exact RSI.bind hx fun a b h => RSI.pure (hfg a b h)

/-- Case split on a decidable proposition the two sides agree on. -/
theorem RSI.ite {α β : Type} {I : St → Prop} {Rv : α → β → Prop} {c : Prop} [Decidable c]
    {x x' : M α} {y y' : M β} (h1 : c → RSI I Rv x y) (h2 : ¬c → RSI I Rv x' y') :
    RSI I Rv (if c then x else x') (if c then y else y') := by
  split
  · exact h1 ‹c›
  · exact h2 ‹¬c›

/-- **Loop lifting** under the invariant. -/
theorem RSI.iter {I : St → Prop} {S S' R R' : Type} {RL : S → S' → Prop} {Rv : R → R' → Prop}
    {stepS : S → M (S ⊕ R)} {stepT : S' → M (S' ⊕ R')}
    (hstep : ∀ a b, RL a b → RSI I (SumRel RL Rv) (stepS a) (stepT b)) :
    ∀ a b, RL a b → RSI I Rv (FVM.iter stepS a) (FVM.iter stepT b) := by
  suffices H : ∀ a (o : Orc) (s : St) (l : List Event) (p : Except Outcome R × St),
      (FVM.iter stepS a).run o s = .ret l p → ∀ b o' s', RL a b → o.env = o'.env → I s → I s' →
        StRen s s' →
        p.1 = .error .oom ∨ (∃ l' t', (FVM.iter stepT b).run o' s' = .ret l' (.error .oom, t')) ∨
        ∃ r' t', (FVM.iter stepT b).run o' s' = .ret l (r', t') ∧ ResRelU Rv p.1 r' ∧
          StRen p.2 t' ∧ I p.2 ∧ I t' by
    intro a b hab o o' s s' l r t he hI hI' hs h
    exact H a o s l (r, t) h b o' s' hab he hI hI' hs
  refine iter_induct_kont (m := M) stepS (fun G => ∀ a (o : Orc) (s : St) (l : List Event)
      (p : Except Outcome R × St), (G a).run o s = .ret l p → ∀ b o' s', RL a b → o.env = o'.env →
        I s → I s' → StRen s s' →
        p.1 = .error .oom ∨ (∃ l' t', (FVM.iter stepT b).run o' s' = .ret l' (.error .oom, t')) ∨
        ∃ r' t', (FVM.iter stepT b).run o' s' = .ret l (r', t') ∧ ResRelU Rv p.1 r' ∧
          StRen p.2 t' ∧ I p.2 ∧ I t') ?_ ?_
  · exact admissible_pi _ fun a => admissible_pi _ fun o => admissible_pi _ fun s =>
      admissible_pi _ fun l => admissible_pi _ fun p => adm_ret_imp a o s l p _
  · intro X ih a o s l p hG b o' s' hab he hI hI' hs
    have hG : (stepS a >>= kont X).run o s = .ret l p := hG
    obtain ⟨r, t⟩ := p
    cases hxr : (stepS a).run o s with
    | div d => rw [run_bind_div hxr] at hG; cases hG
    | ret l1 q =>
      obtain ⟨r1, t1⟩ := q
      rcases hstep a b hab o o' s s' l1 r1 t1 he hI hI' hs hxr with hoom | ⟨l', t', hy⟩ |
        ⟨r', t', hy, hR, ht, hJ, hJ'⟩
      · subst hoom; rw [run_bind_error hxr] at hG; cases hG; exact .inl rfl
      · exact .inr (.inl ⟨l', t', run_iter_error hy⟩)
      · cases r1 with
        | error e =>
          cases r' with
          | ok _ => exact hR.elim
          | error e' =>
            rw [run_bind_error hxr] at hG; cases hG
            exact .inr (.inr ⟨_, _, run_iter_error hy, hR, ht, hJ, hJ'⟩)
        | ok v =>
          cases r' with
          | error _ => exact hR.elim
          | ok w =>
            cases v with
            | inl a' =>
              cases w with
              | inr _ => exact hR.elim
              | inl b' =>
                rw [run_kont_inl hxr] at hG
                obtain ⟨l2, h2, rfl⟩ := T.prepend_eq_ret hG
                rcases ih a' o t1 l2 (r, t) h2 b' o' t' hR he hJ hJ' ht with hoom | ⟨l'', t'', hg⟩ |
                  ⟨r'', t'', hg, hR', ht', hK, hK'⟩
                · exact .inl hoom
                · exact .inr (.inl ⟨_, _, by rw [run_iter_inl hy, hg]; rfl⟩)
                · exact .inr (.inr ⟨r'', t'', by rw [run_iter_inl hy, hg]; rfl, hR', ht', hK, hK'⟩)
            | inr rv =>
              cases w with
              | inl _ => exact hR.elim
              | inr rw' =>
                rw [run_kont_inr hxr] at hG; cases hG
                exact .inr (.inr ⟨_, _, run_iter_inr hy, hR, ht, hJ, hJ'⟩)

section Machine
variable {C Fr R C' Fr' R' : Type}

/-- One-step `RSI` of the frame semantics' three operations. -/
structure FrameRSI (I : St → Prop) (F : FrameSem M C Fr R) (F' : FrameSem M C' Fr' R')
    (RC : C → C' → Prop) (RF : Fr → Fr' → Prop) (RR : R → R' → Prop) : Prop where
  init : ∀ c c', RC c c' → RSI I RF (F.init c) (F'.init c')
  fstep : ∀ fr fr', RF fr fr' →
    RSI I (SumRel RF (SumRel RR fun p q => RC p.1 q.1 ∧ RF p.2 q.2)) (F.fstep fr) (F'.fstep fr')
  resume : ∀ fr fr' r r', RF fr fr' → RR r r' →
    RSI I (SumRel RF RR) (F.resume fr r) (F'.resume fr' r')

theorem RSI.mstep {I : St → Prop} {F : FrameSem M C Fr R} {F' : FrameSem M C' Fr' R'}
    {RC : C → C' → Prop} {RF : Fr → Fr' → Prop} {RR : R → R' → Prop}
    (h : FrameRSI I F F' RC RF RR) :
    ∀ a b, MRel RC RF RR a b →
      RSI I (SumRel (MRel RC RF RR) RR) (FVM.mstep F a) (FVM.mstep F' b)
  | .call c st, .call c' st', ⟨hc, hst⟩ =>
    RSI.map (h.init c c' hc) fun _ _ hf => ⟨hf, hst⟩
  | .exec fr st, .exec fr' st', ⟨hf, hst⟩ =>
    RSI.map (h.fstep fr fr' hf) fun x y hxy => by
      rcases x with a | r | ⟨c, su⟩ <;> rcases y with b | r' | ⟨c', su'⟩ <;>
        simp only [SumRel] at hxy <;> first | exact hxy.elim | skip
      · exact ⟨hxy, hst⟩
      · exact ⟨hxy, hst⟩
      · exact ⟨hxy.1, .cons hxy.2 hst⟩
  | .ret r [], .ret r' [], ⟨hr, _⟩ => RSI.pure hr
  | .ret r (su :: st), .ret r' (su' :: st'), ⟨hr, .cons hsu hst⟩ =>
    RSI.map (h.resume su su' r r' hsu hr) fun x y hxy => by
      rcases x with a | q <;> rcases y with b | q' <;>
        simp only [SumRel] at hxy <;> first | exact hxy.elim | skip
      · exact ⟨hxy, hst⟩
      · exact ⟨hxy, hst⟩
  | .call _ _, .exec _ _, h' | .call _ _, .ret _ _, h' | .exec _ _, .call _ _, h'
  | .exec _ _, .ret _ _, h' | .ret _ _, .call _ _, h' | .ret _ _, .exec _ _, h' => h'.elim
  | .ret _ [], .ret _ (_ :: _), ⟨_, h'⟩ => by cases h'
  | .ret _ (_ :: _), .ret _ [], ⟨_, h'⟩ => by cases h'

/-- **Machine lifting** under the invariant. -/
theorem RSI.runM {I : St → Prop} {F : FrameSem M C Fr R} {F' : FrameSem M C' Fr' R'}
    {RC : C → C' → Prop} {RF : Fr → Fr' → Prop} {RR : R → R' → Prop}
    (h : FrameRSI I F F' RC RF RR) :
    ∀ a b, MRel RC RF RR a b → RSI I RR (FVM.runM F a) (FVM.runM F' b) :=
  RSI.iter (RSI.mstep h)

end Machine

end Equiv.Whole.UBFreeOracleIndepB
