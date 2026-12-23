import Equiv.Whole.UBFreeOracleIndepBInits

/-!
# Oracle independence (B): lifting `RS` through loops and the machine

`RS.iter` lifts a renaming simulation of loop bodies to
the loops (`iter`), by fixpoint induction on the left loop: `RS` only constrains left runs that
halt, so no divergence case arises. `RS.map` and `RS.runM` follow.
-/

namespace Equiv.Whole.UBFreeOracleIndepB
open LLVM2Lean FVM LLVM2Lean.IR FVM.SemM Lean.Order
set_option autoImplicit false

theorem RS.map {α β γ δ : Type} {Rv : α → β → Prop} {Rw : γ → δ → Prop} {x : M α} {y : M β}
    {f : α → γ} {g : β → δ} (hx : RS Rv x y) (hfg : ∀ a b, Rv a b → Rw (f a) (g b)) :
    RS Rw (f <$> x) (g <$> y) := by
  rw [← bind_pure_comp, ← bind_pure_comp]
  exact RS.bind hx fun a b h => RS.pure (hfg a b h)

/-- **Loop lifting.** Related loop bodies (continue with `RL`-related states or exit with
`Rv`-related results) give related loops. -/
theorem RS.iter {S S' R R' : Type} {RL : S → S' → Prop} {Rv : R → R' → Prop}
    {stepS : S → M (S ⊕ R)} {stepT : S' → M (S' ⊕ R')}
    (hstep : ∀ a b, RL a b → RS (SumRel RL Rv) (stepS a) (stepT b)) :
    ∀ a b, RL a b → RS Rv (FVM.iter stepS a) (FVM.iter stepT b) := by
  suffices H : ∀ a (o : Orc) (s : St) (l : List Event) (p : Except Outcome R × St),
      (FVM.iter stepS a).run o s = .ret l p → ∀ b o' s', RL a b → StRen s s' →
        p.1 = .error .oom ∨ (∃ l' t', (FVM.iter stepT b).run o' s' = .ret l' (.error .oom, t')) ∨
        ∃ r' t', (FVM.iter stepT b).run o' s' = .ret l (r', t') ∧ ResRel Rv p.1 r' ∧
          StRen p.2 t' by
    intro a b hab o o' s s' l r t hs h
    exact H a o s l (r, t) h b o' s' hab hs
  refine iter_induct_kont (m := M) stepS (fun G => ∀ a (o : Orc) (s : St) (l : List Event)
      (p : Except Outcome R × St), (G a).run o s = .ret l p → ∀ b o' s', RL a b → StRen s s' →
        p.1 = .error .oom ∨ (∃ l' t', (FVM.iter stepT b).run o' s' = .ret l' (.error .oom, t')) ∨
        ∃ r' t', (FVM.iter stepT b).run o' s' = .ret l (r', t') ∧ ResRel Rv p.1 r' ∧
          StRen p.2 t') ?_ ?_
  · exact admissible_pi _ fun a => admissible_pi _ fun o => admissible_pi _ fun s =>
      admissible_pi _ fun l => admissible_pi _ fun p => adm_ret_imp a o s l p _
  · intro X ih a o s l p hG b o' s' hab hs
    have hG : (stepS a >>= kont X).run o s = .ret l p := hG
    obtain ⟨r, t⟩ := p
    cases hxr : (stepS a).run o s with
    | div d => rw [run_bind_div hxr] at hG; cases hG
    | ret l1 q =>
      obtain ⟨r1, t1⟩ := q
      rcases hstep a b hab o o' s s' l1 r1 t1 hs hxr with hoom | ⟨l', t', hy⟩ |
        ⟨r', t', hy, hR, ht⟩
      · subst hoom; rw [run_bind_error hxr] at hG; cases hG; exact .inl rfl
      · exact .inr (.inl ⟨l', t', run_iter_error hy⟩)
      · cases r1 with
        | error e =>
          cases r' with
          | ok _ => exact hR.elim
          | error e' =>
            cases hR
            rw [run_bind_error hxr] at hG; cases hG
            exact .inr (.inr ⟨_, _, run_iter_error hy, rfl, ht⟩)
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
                rcases ih a' o t1 l2 (r, t) h2 b' o' t' hR ht with hoom | ⟨l'', t'', hg⟩ |
                  ⟨r'', t'', hg, hR', ht'⟩
                · exact .inl hoom
                · exact .inr (.inl ⟨_, _, by rw [run_iter_inl hy, hg]; rfl⟩)
                · exact .inr (.inr ⟨r'', t'', by rw [run_iter_inl hy, hg]; rfl, hR', ht'⟩)
            | inr rv =>
              cases w with
              | inl _ => exact hR.elim
              | inr rw' =>
                rw [run_kont_inr hxr] at hG; cases hG
                exact .inr (.inr ⟨_, _, run_iter_inr hy, hR, ht⟩)

section Machine
variable {C Fr R C' Fr' R' : Type}

/-- Two lists related pointwise. -/
inductive LRel {A B : Type} (Q : A → B → Prop) : List A → List B → Prop
  | nil : LRel Q [] []
  | cons {a b as bs} : Q a b → LRel Q as bs → LRel Q (a :: as) (b :: bs)

/-- Machine states related componentwise: calls by `RC`, frames by `RF` (stacks pointwise), results
by `RR`. -/
def MRel (RC : C → C' → Prop) (RF : Fr → Fr' → Prop) (RR : R → R' → Prop) :
    MState C Fr R → MState C' Fr' R' → Prop
  | .call c st, .call c' st' => RC c c' ∧ LRel RF st st'
  | .exec fr st, .exec fr' st' => RF fr fr' ∧ LRel RF st st'
  | .ret r st, .ret r' st' => RR r r' ∧ LRel RF st st'
  | _, _ => False

/-- One-step `RS` of the frame semantics' three operations under `RC`/`RF`/`RR`. -/
structure FrameRS (F : FrameSem M C Fr R) (F' : FrameSem M C' Fr' R') (RC : C → C' → Prop)
    (RF : Fr → Fr' → Prop) (RR : R → R' → Prop) : Prop where
  init : ∀ c c', RC c c' → RS RF (F.init c) (F'.init c')
  fstep : ∀ fr fr', RF fr fr' →
    RS (SumRel RF (SumRel RR fun p q => RC p.1 q.1 ∧ RF p.2 q.2)) (F.fstep fr) (F'.fstep fr')
  resume : ∀ fr fr' r r', RF fr fr' → RR r r' → RS (SumRel RF RR) (F.resume fr r) (F'.resume fr' r')

theorem RS.mstep {F : FrameSem M C Fr R} {F' : FrameSem M C' Fr' R'} {RC : C → C' → Prop}
    {RF : Fr → Fr' → Prop} {RR : R → R' → Prop} (h : FrameRS F F' RC RF RR) :
    ∀ a b, MRel RC RF RR a b → RS (SumRel (MRel RC RF RR) RR) (FVM.mstep F a) (FVM.mstep F' b)
  | .call c st, .call c' st', ⟨hc, hst⟩ =>
    RS.map (h.init c c' hc) fun _ _ hf => ⟨hf, hst⟩
  | .exec fr st, .exec fr' st', ⟨hf, hst⟩ =>
    RS.map (h.fstep fr fr' hf) fun x y hxy => by
      rcases x with a | r | ⟨c, su⟩ <;> rcases y with b | r' | ⟨c', su'⟩ <;>
        simp only [SumRel] at hxy <;> first | exact hxy.elim | skip
      · exact ⟨hxy, hst⟩
      · exact ⟨hxy, hst⟩
      · exact ⟨hxy.1, .cons hxy.2 hst⟩
  | .ret r [], .ret r' [], ⟨hr, _⟩ => RS.pure hr
  | .ret r (su :: st), .ret r' (su' :: st'), ⟨hr, .cons hsu hst⟩ =>
    RS.map (h.resume su su' r r' hsu hr) fun x y hxy => by
      rcases x with a | q <;> rcases y with b | q' <;>
        simp only [SumRel] at hxy <;> first | exact hxy.elim | skip
      · exact ⟨hxy, hst⟩
      · exact ⟨hxy, hst⟩
  | .call _ _, .exec _ _, h' | .call _ _, .ret _ _, h' | .exec _ _, .call _ _, h'
  | .exec _ _, .ret _ _, h' | .ret _ _, .call _ _, h' | .ret _ _, .exec _ _, h' => h'.elim
  | .ret _ [], .ret _ (_ :: _), ⟨_, h'⟩ => by cases h'
  | .ret _ (_ :: _), .ret _ [], ⟨_, h'⟩ => by cases h'

/-- **Machine lifting.** -/
theorem RS.runM {F : FrameSem M C Fr R} {F' : FrameSem M C' Fr' R'} {RC : C → C' → Prop}
    {RF : Fr → Fr' → Prop} {RR : R → R' → Prop} (h : FrameRS F F' RC RF RR) :
    ∀ a b, MRel RC RF RR a b → RS RR (FVM.runM F a) (FVM.runM F' b) :=
  RS.iter (RS.mstep h)

end Machine

end Equiv.Whole.UBFreeOracleIndepB
