import FVM.Core.Order
import FVM.Core.Iter

/-!
# Iteration laws (docs: iteration layer, "FVM.Core.Iteration.Laws")

Equations between `iter` programs, generic in the monad. Each is proved from the prefixed-point
rule (`iter_le_of_prefixed`) and fixpoint induction; the laws that compose a fixpoint with a
continuation also need `BindAdm` (bind admissible in its first argument).

**Credits.** The laws and their names (unfolding, naturality, dinaturality, which is the rolling
rule, and the codiagonal law) are the `Iter*` laws of Interaction Trees (Xia et al., 2020).
Uniformity, which Interaction Trees leave open, is a law of complete Elgot monads (Goncharov et al.,
2017; Simpson and Plotkin, 2000). The laws go back to Bloom and Ésik (1993), and the name of the
rolling rule to the fixed-point calculus (Mathematics of Program Construction Group, 1995). Lockstep
simulation follows the `eutt_iter_gen` of Interaction Trees, and sequencing the `denote_ocfg_app` of
Vellvm. The sources prove theirs up to `eutt`, an equivalence that ignores silent steps; these hold
with `=` (docs: credits, "The base and iteration layers").
-/

open Lean.Order

namespace FVM

section Laws
variable {m : Type → Type} [Monad m] [LawfulMonad m] [∀ α, CCPO (m α)] [MonoBind m]
variable {S R : Type}

omit [LawfulMonad m] in
/-- One unfolding of a loop is monotone in the loop continuation. -/
theorem kont_bind_mono (step : S → m (S ⊕ R)) {X Y : S → m R} (h : ∀ s, X s ⊑ Y s) (s : S) :
    (step s >>= kont X) ⊑ (step s >>= kont Y) :=
  MonoBind.bind_mono_right fun x => by
    cases x
    · exact h _
    · exact PartialOrder.rel_refl

omit [LawfulMonad m] in
/-- Two loops on one state space are equal when each run is a prefixed point of the other
loop's body: the cross simulation (docs: iteration layer, "FVM.Core.Iteration.Laws"). -/
theorem iter_eq_of_cross {step₁ step₂ : S → m (S ⊕ R)}
    (h₁ : ∀ s, (step₁ s >>= kont (iter step₂)) ⊑ iter step₂ s)
    (h₂ : ∀ s, (step₂ s >>= kont (iter step₁)) ⊑ iter step₁ s) : iter step₁ = iter step₂ :=
  PartialOrder.rel_antisymm (iter_le_of_prefixed h₁) (iter_le_of_prefixed h₂)

/-- Uniformity: a map of states that carries `step₁` onto `step₂` carries runs onto runs
(docs: iteration layer, "FVM.Core.Iteration.Laws"). A law of complete Elgot monads
(docs: credits, "The base and iteration layers"). -/
theorem iter_uniform {S₁ S₂ : Type} (φ : S₁ → S₂) (step₁ : S₁ → m (S₁ ⊕ R))
    (step₂ : S₂ → m (S₂ ⊕ R)) (hφ : ∀ s, step₂ (φ s) = Sum.map φ id <$> step₁ s) :
    (fun s => iter step₂ (φ s)) = iter step₁ := by
  have key : ∀ (G : S₂ → m R) s,
      (step₂ (φ s) >>= kont G) = (step₁ s >>= kont fun s' => G (φ s')) := by
    intro G s
    simp only [hφ, bind_map_left]
    congr 1; funext x; cases x <;> rfl
  apply PartialOrder.rel_antisymm
  · apply iter.fixpoint_induct step₂ (fun G => ∀ s, G (φ s) ⊑ iter step₁ s)
    · exact admissible_pi _ fun s => adm_at (φ s) (fun _ hc h' => csup_le hc h')
    · intro G ih s
      show (step₂ (φ s) >>= kont G) ⊑ _
      rw [key, iter_unfold step₁ s]
      exact kont_bind_mono step₁ ih s
  · apply iter_le_of_prefixed
    intro s
    show (step₁ s >>= kont fun s' => iter step₂ (φ s')) ⊑ iter step₂ (φ s)
    rw [iter_unfold step₂ (φ s), key]
    exact PartialOrder.rel_refl

/-- Uniformity in bind form: a loop on a bigger state space, started in the image of an embedding
`g` that commutes with the steps, is the loop on the smaller one. -/
theorem iter_embed {S S' : Type} (g : S' → S) (step : S → m (S ⊕ R)) (step' : S' → m (S' ⊕ R))
    (h : ∀ x, step (g x) = (step' x >>= fun y => pure (Sum.map g id y))) :
    ∀ x, iter step (g x) = iter step' x :=
  congrFun (iter_uniform g step' step fun x => by rw [h x, map_eq_pure_bind])

/-- Path compression: `comp N step` runs `step` and keeps going while the successor satisfies `N`
(the states that are not cut points), so one step of it is a whole path from one cut point to the
next. -/
def comp {m : Type → Type} [Monad m] [∀ α, CCPO (m α)] [MonoBind m] {S R : Type}
    (N : S → Bool) (step : S → m (S ⊕ R)) (s : S) : m (S ⊕ R) := do
  match ← step s with
  | .inl s' => if N s' then comp N step s' else pure (.inl s')
  | .inr r  => pure (.inr r)
partial_fixpoint

/-- Path compression is sound: compressing the paths between cut points does not change the loop
(docs: iteration layer, "FVM.Core.Iteration.Laws"). -/
theorem iter_comp [BindAdm m] (N : S → Bool) (step : S → m (S ⊕ R)) :
    iter (comp N step) = iter step := by
  -- `iter (comp N step)` is a fixpoint of the body of `iter step`: no continuity needed.
  have hfix : ∀ s, (step s >>= kont (iter (comp N step))) = iter (comp N step) s := by
    intro s
    rw [iter_unfold (comp N step) s, comp.eq_1, bind_assoc]
    congr 1; funext x
    rcases x with s' | r
    · cases hN : N s'
      · simp only [hN, Bool.false_eq_true, ite_false, pure_bind]
      · simp only [hN, ite_true, kont_inl]
        rw [iter_unfold (comp N step) s']
    · simp only [pure_bind, kont_inr]
  -- `comp N step s >>= kont (iter step) ⊑ iter step s`, by fixpoint induction on `comp`.
  have hcomp : ∀ s, (comp N step s >>= kont (iter step)) ⊑ iter step s := by
    apply comp.fixpoint_induct N step (fun C => ∀ s, (C s >>= kont (iter step)) ⊑ iter step s)
    · exact admissible_pi _ fun s => adm_at s (BindAdm.adm _ _)
    · intro C ih s
      rw [bind_assoc, iter_unfold step s]
      apply MonoBind.bind_mono_right
      rintro (s' | r)
      · cases hN : N s'
        · simp only [hN, Bool.false_eq_true, ite_false, pure_bind]; exact PartialOrder.rel_refl
        · simp only [hN, ite_true, kont_inl]; exact ih s'
      · simp only [pure_bind]; exact PartialOrder.rel_refl
  apply PartialOrder.rel_antisymm
  · exact iter_le_of_prefixed hcomp
  · exact iter_le_of_prefixed fun s => PartialOrder.rel_of_eq (hfix s)

/-! ### Nesting: the codiagonal law and grouping by an arbitrary classifier -/

/-- Merge the two "continue" summands of a nested loop into one. -/
def flat2 {A B : Type} : A ⊕ (A ⊕ B) → A ⊕ B
  | .inl a => .inl a
  | .inr (.inl a) => .inl a
  | .inr (.inr b) => .inr b

/-- The codiagonal law: a loop around a loop equals the flat loop that treats both "continue"
exits alike (docs: iteration layer, "FVM.Core.Iteration.Laws"). After the `IterCodiagonal` law of
Interaction Trees (docs: credits, "The base and iteration layers"). -/
theorem iter_codiagonal [BindAdm m] {A B : Type} (f : A → m (A ⊕ (A ⊕ B))) :
    iter (iter f) = iter (fun a => flat2 <$> f a) := by
  apply PartialOrder.rel_antisymm
  · -- The outer loop by the prefixed-point rule; the inner one by fixpoint induction with an
    -- admissible motive.
    apply iter_le_of_prefixed
    intro a
    revert a
    apply iter.fixpoint_induct f (fun Y => ∀ a, (Y a >>= kont (iter fun a => flat2 <$> f a))
        ⊑ iter (fun a => flat2 <$> f a) a)
    · exact admissible_pi _ fun a => adm_at a (BindAdm.adm _ _)
    · intro Y ih a
      rw [iter_unfold (fun a => flat2 <$> f a) a]
      simp only [bind_assoc, bind_map_left]
      apply MonoBind.bind_mono_right
      rintro (a'' | a' | b)
      · exact ih a''
      · simp only [pure_bind, flat2]; exact PartialOrder.rel_refl
      · simp only [pure_bind, flat2]; exact PartialOrder.rel_refl
  · -- `iter (iter f)` is a fixpoint of the flattened body.
    apply iter_le_of_prefixed
    intro a
    apply PartialOrder.rel_of_eq
    rw [iter_unfold (iter f) a, iter_unfold f a]
    simp only [bind_assoc, bind_map_left]
    congr 1; funext x
    rcases x with a'' | a' | b
    · simp only [flat2, kont_inl]; rw [iter_unfold (iter f) a'']
    · simp only [pure_bind, flat2, kont_inl, kont_inr]
    · simp only [pure_bind, flat2, kont_inr]

/-- Tag successors for a nested loop: `c s' = true` stays in the inner loop, otherwise the inner
loop exits to the outer one. -/
def tagBy {S R : Type} (c : S → Bool) : S ⊕ R → S ⊕ (S ⊕ R)
  | .inl s => if c s then .inl s else .inr (.inl s)
  | .inr r => .inr (.inr r)

@[simp] theorem flat2_tagBy {S R : Type} (c : S → Bool) (x : S ⊕ R) : flat2 (tagBy c x) = x := by
  rcases x with s | r
  · simp only [tagBy]; split <;> rfl
  · rfl

/-- Nested loops equal the flat loop, for every grouping of the states
(docs: iteration layer, "FVM.Core.Iteration.Laws"): an analysis that finds the loop nest matters for
useful invariants, never for soundness. -/
theorem iter_nest [BindAdm m] (c : S → Bool) (step : S → m (S ⊕ R)) :
    iter (iter (fun s => tagBy c <$> step s)) = iter step := by
  rw [iter_codiagonal]
  congr 1; funext s
  rw [← comp_map]
  have : (flat2 ∘ tagBy (R := R) c) = id := funext (flat2_tagBy c)
  rw [this, id_map]

/-! ### The rolling rule and naturality -/

/-- The rolling rule: a loop through `f` then `g` equals `f` followed by the loop through `g` then
`f` (docs: iteration layer, "FVM.Core.Iteration.Laws"). No continuity needed. After the
`IterDinatural` law of Interaction Trees (docs: credits, "The base and iteration layers"). -/
theorem iter_dinatural {A B C : Type} (f : A → m (B ⊕ C)) (g : B → m (A ⊕ C)) (a : A) :
    iter (fun a => f a >>= fun x => match x with | .inl b => g b | .inr c => pure (.inr c)) a
      = (f a >>= kont (iter fun b => g b >>= fun y => match y with
              | .inl a => f a | .inr c => pure (.inr c))) := by
  let F := fun a => f a >>= fun x => match x with | .inl b => g b | .inr c => pure (.inr c)
  let G := fun b => g b >>= fun y => match y with | .inl a => f a | .inr c => pure (.inr c)
  let RHS : A → m C := fun a => f a >>= kont (iter G)
  let X : B → m C := fun b => g b >>= kont (iter F)
  have hF : ∀ a, iter F a = (f a >>= kont X) := by
    intro a; rw [iter_unfold]; simp only [F, X, bind_assoc]
    congr 1; funext x; cases x <;> simp
  have hG : ∀ b, iter G b = (g b >>= kont RHS) := by
    intro b; rw [iter_unfold]; simp only [G, RHS, bind_assoc]
    congr 1; funext x; cases x <;> simp
  show iter F a = RHS a
  apply PartialOrder.rel_antisymm
  · revert a
    apply iter_le_of_prefixed; intro a
    simp only [F, bind_assoc, RHS]
    apply MonoBind.bind_mono_right; rintro (b | c)
    · rw [kont_inl, hG]
      apply MonoBind.bind_mono_right; rintro (a' | c) <;> exact PartialOrder.rel_refl
    · simp only [pure_bind]; exact PartialOrder.rel_refl
  · have hX : iter G ⊑ X := by
      apply iter_le_of_prefixed; intro b
      simp only [G, bind_assoc, X]
      apply MonoBind.bind_mono_right; rintro (a' | c)
      · rw [kont_inl, hF]
        apply MonoBind.bind_mono_right; rintro (b' | c) <;> exact PartialOrder.rel_refl
      · simp only [pure_bind]; exact PartialOrder.rel_refl
    simp only [RHS]; rw [hF]
    apply MonoBind.bind_mono_right; rintro (b | c)
    · exact hX b
    · exact PartialOrder.rel_refl

/-- Naturality: a continuation after the loop moves inside, on its exit edge
(docs: iteration layer, "FVM.Core.Iteration.Laws"). After the `IterNatural` law of Interaction Trees
(docs: credits, "The base and iteration layers"). -/
theorem iter_natural [BindAdm m] {A B C : Type} (f : A → m (A ⊕ B)) (k : B → m C) :
    (fun a => iter f a >>= k)
      = iter (fun a => f a >>= fun x => match x with
          | .inl a' => pure (.inl a') | .inr b => Sum.inr <$> k b) := by
  let F := fun a => f a >>= fun x => match x with
    | .inl a' => (pure (.inl a') : m (A ⊕ C)) | .inr b => Sum.inr <$> k b
  show _ = iter F
  apply PartialOrder.rel_antisymm
  · intro a; revert a
    apply iter.fixpoint_induct f (fun Y => ∀ a, (Y a >>= k) ⊑ iter F a)
    · exact admissible_pi _ fun a => adm_at a (BindAdm.adm _ _)
    · intro Y ih a
      rw [iter_unfold F a]
      simp only [F, bind_assoc]
      apply MonoBind.bind_mono_right; rintro (a' | b)
      · simp only [pure_bind, kont_inl]; exact ih a'
      · simp only [pure_bind, bind_map_left, kont_inr]; exact PartialOrder.rel_of_eq (by simp)
  · apply iter_le_of_prefixed; intro a
    show (F a >>= kont fun a => iter f a >>= k) ⊑ iter f a >>= k
    rw [iter_unfold f a]
    simp only [F, bind_assoc]
    apply MonoBind.bind_mono_right; rintro (a' | b)
    · simp only [pure_bind, kont_inl]; exact PartialOrder.rel_refl
    · simp only [pure_bind, bind_map_left, kont_inr]; exact PartialOrder.rel_of_eq (by simp)

/-! ### Lockstep simulation -/

/-- Half of the lockstep simulation: related starts give `⊑` runs. -/
theorem iter_sim_le {S₁ S₂ : Type} (Rl : S₁ → S₂ → Prop)
    (step₁ : S₁ → m (S₁ ⊕ R)) (step₂ : S₂ → m (S₂ ⊕ R))
    (cpl : ∀ s₁ s₂, Rl s₁ s₂ → ∃ c : m ({p : S₁ × S₂ // Rl p.1 p.2} ⊕ R),
      step₁ s₁ = Sum.map (·.1.1) id <$> c ∧ step₂ s₂ = Sum.map (·.1.2) id <$> c) :
    ∀ s₁ s₂, Rl s₁ s₂ → iter step₁ s₁ ⊑ iter step₂ s₂ := by
  apply iter.fixpoint_induct step₁ (fun X => ∀ s₁ s₂, Rl s₁ s₂ → X s₁ ⊑ iter step₂ s₂)
  · exact admissible_pi _ fun s₁ => admissible_pi _ fun s₂ => admissible_pi _ fun _ =>
      adm_at s₁ (fun _ hc h' => csup_le hc h')
  · intro X ih s₁ s₂ hr
    obtain ⟨c, h₁, h₂⟩ := cpl s₁ s₂ hr
    rw [iter_unfold step₂ s₂]
    simp only [h₁, h₂, bind_map_left]
    apply MonoBind.bind_mono_right
    rintro (⟨⟨a, b⟩, hab⟩ | r)
    · exact ih a b hab
    · exact PartialOrder.rel_refl

/-- Lockstep simulation: if related states take coupled steps, related states have equal runs
(docs: iteration layer, "FVM.Core.Iteration.Laws"). After the `eutt_iter_gen` of Interaction Trees
(docs: credits, "The base and iteration layers"). -/
theorem iter_sim {S₁ S₂ : Type} (Rl : S₁ → S₂ → Prop)
    (step₁ : S₁ → m (S₁ ⊕ R)) (step₂ : S₂ → m (S₂ ⊕ R))
    (cpl : ∀ s₁ s₂, Rl s₁ s₂ → ∃ c : m ({p : S₁ × S₂ // Rl p.1 p.2} ⊕ R),
      step₁ s₁ = Sum.map (·.1.1) id <$> c ∧ step₂ s₂ = Sum.map (·.1.2) id <$> c)
    (s₁ : S₁) (s₂ : S₂) (hr : Rl s₁ s₂) : iter step₁ s₁ = iter step₂ s₂ := by
  apply PartialOrder.rel_antisymm (iter_sim_le Rl step₁ step₂ cpl s₁ s₂ hr)
  refine iter_sim_le (fun b a => Rl a b) step₂ step₁ (fun b a h => ?_) s₂ s₁ hr
  obtain ⟨c, h₁, h₂⟩ := cpl a b h
  refine ⟨(Sum.map (fun p => ⟨(p.1.2, p.1.1), p.2⟩) id) <$> c, ?_, ?_⟩
  · rw [h₂, Functor.map_map]; congr 1; funext x; rcases x with ⟨⟨_, _⟩, _⟩ | _ <;> rfl
  · rw [h₁, Functor.map_map]; congr 1; funext x; rcases x with ⟨⟨_, _⟩, _⟩ | _ <;> rfl

/-! ### Sequencing -/

/-- A control-flow graph on `S₁ ⊕ S₂` whose second part never jumps back into the first. -/
def seqStep {S₁ S₂ : Type} (step₁ : S₁ → m ((S₁ ⊕ S₂) ⊕ R)) (step₂ : S₂ → m (S₂ ⊕ R)) :
    S₁ ⊕ S₂ → m ((S₁ ⊕ S₂) ⊕ R)
  | .inl a => step₁ a
  | .inr b => Sum.map Sum.inr id <$> step₂ b

/-- Part 1 alone: its exits to part 2 become results. -/
def part1 {S₁ S₂ : Type} (step₁ : S₁ → m ((S₁ ⊕ S₂) ⊕ R)) : S₁ → m (S₁ ⊕ (S₂ ⊕ R)) :=
  fun a => step₁ a >>= fun x => match x with
    | .inl (.inl a') => pure (.inl a')
    | .inl (.inr b) => pure (.inr (.inl b))
    | .inr r => pure (.inr (.inr r))

/-- Sequencing: with no jump back, the control-flow graph runs part 1 until it exits to part 2,
then part 2 (docs: iteration layer, "FVM.Core.Iteration.Laws"). After the `denote_ocfg_app` of
Vellvm (docs: credits, "The base and iteration layers"). -/
theorem iter_seq [BindAdm m] {S₁ S₂ : Type} (step₁ : S₁ → m ((S₁ ⊕ S₂) ⊕ R))
    (step₂ : S₂ → m (S₂ ⊕ R)) (a : S₁) :
    iter (seqStep step₁ step₂) (.inl a)
      = (iter (part1 step₁) a >>= kont (iter step₂)) := by
  -- part 2 is closed: uniformity along `Sum.inr`
  have h₂ : ∀ b, iter (seqStep step₁ step₂) (.inr b) = iter step₂ b := fun b =>
    congrFun (iter_uniform Sum.inr step₂ (seqStep step₁ step₂) fun _ => rfl) b
  let RHS : S₁ ⊕ S₂ → m R := fun
    | .inl a => iter (part1 step₁) a >>= kont (iter step₂)
    | .inr b => iter step₂ b
  show iter (seqStep step₁ step₂) (.inl a) = RHS (.inl a)
  revert a
  suffices h : iter (seqStep step₁ step₂) = RHS from fun a => congrFun h (.inl a)
  apply PartialOrder.rel_antisymm
  · -- RHS is a prefixed point of the combined body
    apply iter_le_of_prefixed
    rintro (a | b)
    · apply PartialOrder.rel_of_eq
      show (step₁ a >>= kont RHS) = iter (part1 step₁) a >>= kont (iter step₂)
      rw [iter_unfold (part1 step₁) a]
      simp only [part1, bind_assoc]
      congr 1; funext x; rcases x with (a' | b) | r <;> simp [RHS]
    · apply PartialOrder.rel_of_eq
      show (Sum.map Sum.inr id <$> step₂ b >>= kont RHS) = iter step₂ b
      rw [iter_unfold step₂ b, bind_map_left]
      congr 1; funext x; rcases x with b' | r <;> rfl
  · rintro (a | b)
    · revert a
      apply iter.fixpoint_induct (part1 step₁)
        (fun Y => ∀ a, (Y a >>= kont (iter step₂)) ⊑ iter (seqStep step₁ step₂) (.inl a))
      · exact admissible_pi _ fun a => adm_at a (BindAdm.adm _ _)
      · intro Y ih a
        rw [iter_unfold (seqStep step₁ step₂) (.inl a)]
        simp only [seqStep, part1, bind_assoc]
        apply MonoBind.bind_mono_right
        rintro ((a' | b) | r)
        · simp only [pure_bind]; exact ih a'
        · simp only [pure_bind, kont_inl]; exact PartialOrder.rel_of_eq (h₂ b).symm
        · simp only [pure_bind, kont_inr]; exact PartialOrder.rel_refl
    · exact PartialOrder.rel_of_eq (h₂ b).symm

end Laws

end FVM
