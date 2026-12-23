import FVM.Core.Choice.Refine
import FVM.Core.Machine.Frame

/-!
# Congruence of refinement

Refinement (`FVM/Core/Choice/Refine.lean`) is closed under the three ways the semantics composes
(docs: choice layer, "Congruence"):

* `refines_bind`: sequencing (docs: choice layer, "Refinement through bind");
* `refines_iter`: loops, in lockstep, one iteration of each at a time (docs: choice layer,
  "Refinement through loops");
* `refines_callBig`: calls and (mutual) recursion, through the machine (machine = big step;
  docs: choice layer, "Refinement through calls").

The one side condition is on the **source**: `Reloc` (`FVM/Core/Choice/Refine.lean`), which the
basic commands meet and which `bind`, `iter` and calls preserve (`reloc_callBig`) (docs: choice
layer, "The side condition on the source"). `RefinedBy` itself is not admissible in general: the
loop case builds the source internal oracle from the target's run (`loopOracle`), then uses fixpoint
induction on ∀-statements about fixed oracles. The environment oracle is fixed throughout. When
both loops diverge, their trace streams are equal, which the loop case proves by two of its
fixpoint inductions (`src_le`, `tgt_le` in `refines_iter`), each bounding one stream by the other.

**Credits.** Congruence, for a relocatable source, through bind, loops and calls, the last two in
lockstep, follows Vellvm's `ruttc_bind`, `ruttc_iter` and `ruttc_interp_mrec` lemmas, after the
heterogeneous relations of Interaction Trees; here the source's choices form an explicit oracle
built from the target's run, so fixpoint induction proves statements with only universal quantifiers
(docs: credits, "The choice layer"). Refinement through calls follows from the machine, with no
fixpoint argument of its own, which is FVM's own (docs: credits, "Original to FVM").
-/

open Lean.Order

namespace FVM

namespace SemM

variable {ε σ E α β γ δ : Type} {U : ε → Prop}

/-! ## The class of outcomes through bind -/

theorem isUB.exists_error {r : Res ε σ E α} (h : isUB U r) :
    ∃ l e s, r = .ret l (.error e, s) ∧ U e := by
  rcases r with ⟨l, ⟨e | a, s⟩⟩ | d <;> simp only [isUB] at h
  exact ⟨l, e, s, rfl, h⟩

/-- A run that reaches the class reaches it under every continuation. -/
theorem isUB_bind {x : SemM ε σ E α} {f : α → SemM ε σ E β} {o : Orc} {s : σ}
    (h : isUB U (x.run o s)) : isUB U ((x >>= f).run o s) := by
  obtain ⟨l, e, s₁, he, hu⟩ := h.exists_error
  rw [run_bind_error he]; exact hu

/-- Pure values related by `Rv` from related states refine. -/
theorem refines_pure {Rv : α → β → Prop} {Rs : σ → σ → Prop} {a : α} {b : β} (h : Rv a b) :
    RefinedBy U Rv Rs (pure a : SemM ε σ E α) (pure b) :=
  fun _ _ _ hs i => ⟨i, .inr ⟨rfl, h, hs⟩⟩

section Bind

variable [HasTicks σ]
open HasTicks

/-! ## Bind -/

/-- Splice two internal oracles: `i₁` before index `t`, `i₂` from `t` on. -/
def splice (i₁ i₂ : Oracle) (t : Nat) : Oracle := fun j => if j < t then i₁ j else i₂ j

/-- A bind under a splice at the source's internal counter after the first part: the first part
reads only its segment, the continuation only its future. -/
theorem bind_splice {x : SemM ε σ E α} {f : α → SemM ε σ E β} (hx : Reloc x)
    (hf : ∀ a, Reloc (f a)) {i₁ i₂ env : Oracle} {s s₁ : σ} {l : List E} {a : α}
    (h : x.run ⟨i₁, env⟩ s = .ret l (.ok a, s₁)) :
    (x >>= f).run ⟨splice i₁ i₂ (tick s₁ .int), env⟩ s = T.prepend l ((f a).run ⟨i₂, env⟩ s₁) := by
  rw [run_bind_ok (hx.local h (fun j _ hj => by simp [splice, hj])),
    (hf a).same (i' := splice i₁ i₂ (tick s₁ .int)) (i := i₂)
      (fun j hj => by simp [splice, Nat.not_lt.mpr hj])]

/-- **Bind congruence.** Side conditions on the source only: the first computation and the
continuation are relocatable. The source oracle is the first part's witness spliced, at the
source's internal counter, with the continuation's. -/
theorem refines_bind {Rv : α → β → Prop} {Rw : γ → δ → Prop} {Rs : σ → σ → Prop}
    {src : SemM ε σ E α} {tgt : SemM ε σ E β} {f : α → SemM ε σ E γ} {g : β → SemM ε σ E δ}
    (hs : Reloc src) (hf : ∀ a, Reloc (f a))
    (h₁ : RefinedBy U Rv Rs src tgt) (h₂ : ∀ a b, Rv a b → RefinedBy U Rw Rs (f a) (g b)) :
    RefinedBy U Rw Rs (src >>= f) (tgt >>= g) := by
  intro env ss st hst i
  obtain ⟨i₁, h | h⟩ := h₁ env ss st hst i
  · exact ⟨i₁, .inl (isUB_bind h)⟩
  rcases hx : src.run ⟨i₁, env⟩ ss with ⟨l, ⟨e₁ | a, ss₁⟩⟩ | d <;>
    rcases hy : tgt.run ⟨i, env⟩ st with ⟨l', ⟨e₂ | b, st₁⟩⟩ | d' <;>
    rw [hx, hy] at h <;> simp only [Match] at h
  · obtain ⟨rfl, rfl, hs₁⟩ := h
    exact ⟨i₁, .inr (by rw [run_bind_error hx, run_bind_error hy]; exact ⟨rfl, rfl, hs₁⟩)⟩
  · obtain ⟨rfl, hab, hs₁⟩ := h
    obtain ⟨i₂, h'⟩ := h₂ a b hab env ss₁ st₁ hs₁ i
    exact ⟨splice i₁ i₂ (tick ss₁ .int), by
      rw [bind_splice hs hf hx, run_bind_ok hy]; exact h'.prepend l⟩
  · subst h
    exact ⟨i₁, .inr (by rw [run_bind_div hx, run_bind_div hy]; exact rfl)⟩

/-- Map congruence: a special case of bind. -/
theorem refines_map {Rv : α → β → Prop} {Rw : γ → δ → Prop} {Rs : σ → σ → Prop}
    {src : SemM ε σ E α} {tgt : SemM ε σ E β} {f : α → γ} {g : β → δ} (hs : Reloc src)
    (h : RefinedBy U Rv Rs src tgt) (hfg : ∀ a b, Rv a b → Rw (f a) (g b)) :
    RefinedBy U Rw Rs (f <$> src) (g <$> tgt) := by
  rw [← bind_pure_comp, ← bind_pure_comp]
  exact refines_bind hs (fun _ => reloc_pure _) h fun a b hab => refines_pure (hfg a b hab)

end Bind

/-! ## Loops -/

/-- Lift relations on loop states and results to the values a loop step returns (`S ⊕ R`):
continue with related loop states, or exit with related results. It is `Sum.LiftRel` of core,
written by cases so that `simp only [SumRel]` reduces it. -/
def SumRel {S S' R R' : Type} (RL : S → S' → Prop) (Rv : R → R' → Prop) : S ⊕ R → S' ⊕ R' → Prop
  | .inl a, .inl b => RL a b
  | .inl _, .inr _ => False
  | .inr _, .inl _ => False
  | .inr r, .inr r' => Rv r r'

section IterRun

variable {S R : Type} {x : SemM ε σ E (S ⊕ R)} {X : S → SemM ε σ E R} {o : Orc} {s s₁ : σ}
  {l : List E}

theorem run_kont_inl {a : S} (h : x.run o s = .ret l (.ok (.inl a), s₁)) :
    (x >>= kont X).run o s = T.prepend l ((X a).run o s₁) :=
  run_bind_ok h

theorem run_kont_inr {r : R} (h : x.run o s = .ret l (.ok (.inr r), s₁)) :
    (x >>= kont X).run o s = .ret l (.ok r, s₁) := by
  rw [run_bind_ok h]; simp

variable {step : S → SemM ε σ E (S ⊕ R)} {s₀ : S}

theorem run_iter_error {e : ε} (h : (step s₀).run o s = .ret l (.error e, s₁)) :
    (iter step s₀).run o s = .ret l (.error e, s₁) := by
  rw [iter_unfold step s₀]; exact run_bind_error h

theorem run_iter_inl {a : S} (h : (step s₀).run o s = .ret l (.ok (.inl a), s₁)) :
    (iter step s₀).run o s = T.prepend l ((iter step a).run o s₁) := by
  rw [iter_unfold step s₀]; exact run_kont_inl h

theorem run_iter_inr {r : R} (h : (step s₀).run o s = .ret l (.ok (.inr r), s₁)) :
    (iter step s₀).run o s = .ret l (.ok r, s₁) := by
  rw [iter_unfold step s₀]; exact run_kont_inr h

theorem run_iter_div {d : Str E} (h : (step s₀).run o s = .div d) :
    (iter step s₀).run o s = .div d := by
  rw [iter_unfold step s₀]; exact run_bind_div h

end IterRun

/-- The five shapes of a pair of loop-step runs related by `Admits` with `SumRel`. -/
theorem Admits.sum_cases {S S' R R' : Type} {RL : S → S' → Prop} {Rv : R → R' → Prop}
    {Rs : σ → σ → Prop} {x : Res ε σ E (S ⊕ R)} {y : Res ε σ E (S' ⊕ R')}
    (h : Admits U (SumRel RL Rv) Rs x y) :
    isUB U x ∨
    (∃ l e s s', x = .ret l (.error e, s) ∧ y = .ret l (.error e, s') ∧ Rs s s') ∨
    (∃ l a b s s', x = .ret l (.ok (.inl a), s) ∧ y = .ret l (.ok (.inl b), s') ∧ RL a b ∧
      Rs s s') ∨
    (∃ l r r' s s', x = .ret l (.ok (.inr r), s) ∧ y = .ret l (.ok (.inr r'), s') ∧ Rv r r' ∧
      Rs s s') ∨
    (∃ d, x = .div d ∧ y = .div d) := by
  rcases h with h | h
  · exact .inl h
  right
  rcases x with ⟨l, ⟨e | (a | r), s⟩⟩ | d <;> rcases y with ⟨l', ⟨e' | (b | r'), s'⟩⟩ | d' <;>
    simp only [Match, SumRel, false_and, and_false] at h
  · obtain ⟨rfl, rfl, hs⟩ := h; exact .inl ⟨_, _, _, _, rfl, rfl, hs⟩
  · obtain ⟨rfl, hab, hs⟩ := h; exact .inr (.inl ⟨_, _, _, _, _, rfl, rfl, hab, hs⟩)
  · obtain ⟨rfl, hr, hs⟩ := h; exact .inr (.inr (.inl ⟨_, _, _, _, _, rfl, rfl, hr, hs⟩))
  · subst h; exact .inr (.inr (.inr ⟨_, rfl, rfl⟩))

/-- "This run ends with `l`, `p` ⇒ `Q`" is admissible in the function. -/
theorem adm_ret_imp {S : Type} (x : S) (o : Orc) (s : σ) (l : List E) (p : Except ε α × σ)
    (Q : Prop) : admissible (fun G : S → SemM ε σ E α => (G x).run o s = .ret l p → Q) :=
  adm_at x (adm_run (Q := fun y => y = .ret l p → Q) (T.adm_of_div _ fun _ h => by cases h) o s)

/-- "The trace of this run is below `D`" is admissible in the function. -/
theorem adm_events_le {S : Type} (x : S) (o : Orc) (s : σ) (D : Str E) :
    admissible (fun G : S → SemM ε σ E α => ((G x).run o s).events ⊑ D) :=
  adm_at x (adm_run (Q := fun y => y.events ⊑ D)
    (T.adm_of_adm_div _ fun _ hc h => csup_le hc h) o s)

section LockStep

variable [HasTicks σ]
open HasTicks

namespace LockStep

/-- Two loops in lockstep: source and target loop states, source and target states. -/
structure Pair (S S' σ : Type) where
  /-- The source loop state. -/
  a : S
  /-- The target loop state. -/
  b : S'
  /-- The source state. -/
  ss : σ
  /-- The target state. -/
  st : σ

variable {S S' R R' : Type} (stepS : S → SemM ε σ E (S ⊕ R)) (stepT : S' → SemM ε σ E (S' ⊕ R'))
  (P : Pair S S' σ → Oracle) (i env : Oracle)

/-- Both bodies continue: the source under its chosen internal oracle `P c`, the target under
`i`; the environment oracle `env` is shared. -/
def nxt (c : Pair S S' σ) : Option (Pair S S' σ) :=
  match (stepS c.a).run ⟨P c, env⟩ c.ss, (stepT c.b).run ⟨i, env⟩ c.st with
  | .ret _ (.ok (.inl a'), ss'), .ret _ (.ok (.inl b'), st') => some ⟨a', b', ss', st'⟩
  | _, _ => none

/-- The lockstep run of the two loops; the source picks its body oracle adaptively. -/
def seqC (c0 : Pair S S' σ) : Nat → Option (Pair S S' σ)
  | 0 => some c0
  | k + 1 => (seqC c0 k).bind (nxt stepS stepT P i env)

/-- Segment `k` of the source internal oracle, the indices that the source consumes in iteration
`k`: from the source counter at iteration `k` to the one at iteration `k + 1` (open-ended if the
lockstep run stops at `k`). -/
def Seg (c0 : Pair S S' σ) (k : Nat) (c : Pair S S' σ) (j : Nat) : Prop :=
  seqC stepS stepT P i env c0 k = some c ∧ tick c.ss .int ≤ j ∧
    ∀ c', seqC stepS stepT P i env c0 (k + 1) = some c' → j < tick c'.ss .int

open Classical in
/-- The source internal oracle of the whole loop: on segment `k` (`Seg`, the indices that the
source consumes in iteration `k`), the body oracle chosen at iteration `k`. -/
noncomputable def loopOracle (c0 : Pair S S' σ) : Oracle := fun j =>
  if h : ∃ k c, Seg stepS stepT P i env c0 k c j then
    P (Classical.choose (Classical.choose_spec h)) j
  else 0

variable {stepS stepT P i env}

omit [HasTicks σ] in
theorem nxt_some {c c' : Pair S S' σ} (h : nxt stepS stepT P i env c = some c') :
    (∃ l, (stepS c.a).run ⟨P c, env⟩ c.ss = .ret l (.ok (.inl c'.a), c'.ss)) ∧
      ∃ l', (stepT c.b).run ⟨i, env⟩ c.st = .ret l' (.ok (.inl c'.b), c'.st) := by
  unfold nxt at h
  split at h
  · cases h; exact ⟨⟨_, by assumption⟩, ⟨_, by assumption⟩⟩
  · cases h

omit [HasTicks σ] in
theorem nxt_of {c : Pair S S' σ} {l l' : List E} {a' : S} {b' : S'} {ss' st' : σ}
    (h₁ : (stepS c.a).run ⟨P c, env⟩ c.ss = .ret l (.ok (.inl a'), ss'))
    (h₂ : (stepT c.b).run ⟨i, env⟩ c.st = .ret l' (.ok (.inl b'), st')) :
    nxt stepS stepT P i env c = some ⟨a', b', ss', st'⟩ := by
  unfold nxt; rw [h₁, h₂]

omit [HasTicks σ] in
theorem seqC_succ {c0 : Pair S S' σ} {k : Nat} {c' : Pair S S' σ}
    (h : seqC stepS stepT P i env c0 (k + 1) = some c') :
    ∃ c, seqC stepS stepT P i env c0 k = some c ∧ nxt stepS stepT P i env c = some c' := by
  simp only [seqC] at h
  cases hk : seqC stepS stepT P i env c0 k with
  | none => rw [hk] at h; cases h
  | some c => rw [hk] at h; exact ⟨c, rfl, h⟩

omit [HasTicks σ] in
theorem seqC_succ_of {c0 : Pair S S' σ} {k : Nat} {c c' : Pair S S' σ}
    (hk : seqC stepS stepT P i env c0 k = some c) (hn : nxt stepS stepT P i env c = some c') :
    seqC stepS stepT P i env c0 (k + 1) = some c' := by
  simp only [seqC, hk]; exact hn

omit [HasTicks σ] in
theorem seqC_prefix {c0 : Pair S S' σ} {j k : Nat} (hkj : k ≤ j) {cj : Pair S S' σ}
    (hj : seqC stepS stepT P i env c0 j = some cj) :
    ∃ c, seqC stepS stepT P i env c0 k = some c := by
  induction j generalizing cj with
  | zero => cases Nat.le_zero.mp hkj; exact ⟨cj, hj⟩
  | succ j ih =>
    rcases Nat.lt_or_eq_of_le hkj with hlt | rfl
    · obtain ⟨c, hc, _⟩ := seqC_succ hj
      exact ih (Nat.le_of_lt_succ hlt) hc
    · exact ⟨cj, hj⟩

theorem seqC_tick_mono (hstepS : ∀ a, Reloc (stepS a)) {c0 : Pair S S' σ} :
    ∀ {k j : Nat} {ck cj : Pair S S' σ}, k ≤ j → seqC stepS stepT P i env c0 k = some ck →
      seqC stepS stepT P i env c0 j = some cj → tick ck.ss .int ≤ tick cj.ss .int := by
  intro k j
  induction j with
  | zero =>
    intro ck cj hkj hk hj
    cases Nat.le_zero.mp hkj; rw [hk] at hj; cases hj; exact Nat.le_refl _
  | succ j ih =>
    intro ck cj hkj hk hj
    rcases Nat.lt_or_eq_of_le hkj with hlt | rfl
    · obtain ⟨c, hc, hn⟩ := seqC_succ hj
      have := ih (Nat.le_of_lt_succ hlt) hk hc
      obtain ⟨⟨_, h1⟩, _⟩ := nxt_some hn
      exact Nat.le_trans this ((hstepS c.a).mono h1)
    · rw [hk] at hj; cases hj; exact Nat.le_refl _

theorem seg_unique (hstepS : ∀ a, Reloc (stepS a)) {c0 : Pair S S' σ} {k k' : Nat}
    {c d : Pair S S' σ}
    {j : Nat} (h₁ : Seg stepS stepT P i env c0 k c j) (h₂ : Seg stepS stepT P i env c0 k' d j) :
    k = k' ∧ c = d := by
  have key : ∀ {k k' c d}, k < k' → Seg stepS stepT P i env c0 k c j →
      Seg stepS stepT P i env c0 k' d j → False := by
    intro k k' c d hlt h₁ h₂
    obtain ⟨c', hc'⟩ := seqC_prefix (Nat.succ_le_of_lt hlt) h₂.1
    have := seqC_tick_mono hstepS (Nat.succ_le_of_lt hlt) hc' h₂.1
    have := h₁.2.2 c' hc'
    have := h₂.2.1
    omega
  rcases Nat.lt_trichotomy k k' with hlt | rfl | hlt
  · exact (key hlt h₁ h₂).elim
  · refine ⟨rfl, ?_⟩
    have := h₁.1.symm.trans h₂.1; cases this; rfl
  · exact (key hlt h₂ h₁).elim

theorem loopOracle_eq (hstepS : ∀ a, Reloc (stepS a)) {c0 : Pair S S' σ} {k : Nat}
    {c : Pair S S' σ} {j : Nat} (h : Seg stepS stepT P i env c0 k c j) :
    loopOracle stepS stepT P i env c0 j = P c j := by
  have hex : ∃ k c, Seg stepS stepT P i env c0 k c j := ⟨k, c, h⟩
  simp only [loopOracle, dite_eq_left hex]
  rw [(seg_unique hstepS h (Classical.choose_spec (Classical.choose_spec hex))).2]

/-- On the lockstep run, the source body under the loop oracle runs as under `P c`. -/
theorem body_loopOracle (hstepS : ∀ a, Reloc (stepS a)) {c0 : Pair S S' σ} {k : Nat}
    {c : Pair S S' σ} (hk : seqC stepS stepT P i env c0 k = some c) :
    (stepS c.a).run ⟨loopOracle stepS stepT P i env c0, env⟩ c.ss =
      (stepS c.a).run ⟨P c, env⟩ c.ss := by
  cases hn : seqC stepS stepT P i env c0 (k + 1) with
  | some c' =>
    obtain ⟨c'', hc'', hnx⟩ := seqC_succ hn
    rw [hk] at hc''; cases hc''
    obtain ⟨⟨_, h1⟩, _⟩ := nxt_some hnx
    rw [(hstepS c.a).local (i' := loopOracle stepS stepT P i env c0) h1 (fun j hj hj' =>
      loopOracle_eq hstepS ⟨hk, hj, fun d hd => by rw [hn] at hd; cases hd; exact hj'⟩), h1]
  | none =>
    exact (hstepS c.a).same (i' := loopOracle stepS stepT P i env c0) (i := P c) (fun j hj =>
      loopOracle_eq hstepS ⟨hk, hj, fun d hd => by rw [hn] at hd; cases hd⟩)

end LockStep

open LockStep in
/-- **Loop congruence**, in lockstep, one iteration of each loop at a time. If, from loop states
related by `RL`, the target's body refines the source's (`SumRel`: continue with related loop
states, or exit with related results), and the source body is relocatable, then from loop states
related by `RL` the target loop refines the source loop.

The source internal oracle is built adaptively from the target's run (`loopOracle`): the body
oracle chosen at iteration `k` is spliced in at the source's internal counter there. The proof
makes four fixpoint inductions on ∀-statements about these fixed oracles (`RefinedBy` is not
admissible in general); they are steps of the proof (its `have`s), not declarations: one for a
target that halts (`tgt_term`: the source matches or reaches the class), one for a target that never
ends while the source halts (`src_ub`: the source reaches the class), and two that bound each trace
stream by the other when both diverge (`src_le`, `tgt_le`). -/
theorem refines_iter {S S' R R' : Type} {RL : S → S' → Prop} {Rv : R → R' → Prop}
    {Rs : σ → σ → Prop} {stepS : S → SemM ε σ E (S ⊕ R)} {stepT : S' → SemM ε σ E (S' ⊕ R')}
    (hstepS : ∀ a, Reloc (stepS a))
    (hstep : ∀ a b, RL a b → RefinedBy U (SumRel RL Rv) Rs (stepS a) (stepT b)) :
    ∀ a b, RL a b → RefinedBy U Rv Rs (iter stepS a) (iter stepT b) := by
  intro a b hab env ss st hst i
  classical
  obtain ⟨P, hP⟩ : ∃ P : Pair S S' σ → Oracle, ∀ c, RL c.a c.b ∧ Rs c.ss c.st →
      Admits U (SumRel RL Rv) Rs ((stepS c.a).run ⟨P c, env⟩ c.ss)
        ((stepT c.b).run ⟨i, env⟩ c.st) := by
    refine ⟨fun c => if h : RL c.a c.b ∧ Rs c.ss c.st then
      Classical.choose (hstep c.a c.b h.1 env c.ss c.st h.2 i) else fun _ => 0, fun c hc => ?_⟩
    simp only [dite_eq_left hc]
    exact Classical.choose_spec (hstep c.a c.b hc.1 env c.ss c.st hc.2 i)
  obtain ⟨o', ho'⟩ : ∃ o', o' = loopOracle stepS stepT P i env ⟨a, b, ss, st⟩ := ⟨_, rfl⟩
  have hrel : ∀ k c, seqC stepS stepT P i env ⟨a, b, ss, st⟩ k = some c →
      RL c.a c.b ∧ Rs c.ss c.st := by
    intro k; induction k with
    | zero => intro c h; cases h; exact ⟨hab, hst⟩
    | succ k ih =>
      intro c' h
      obtain ⟨c, hc, hn⟩ := seqC_succ h
      obtain ⟨⟨l₁, h1⟩, ⟨l₂, h2⟩⟩ := nxt_some hn
      have := hP c (ih c hc)
      rw [h1, h2] at this
      rcases this with hu | hm
      · simp [isUB] at hu
      · simp only [Match, SumRel] at hm; exact ⟨hm.2.1, hm.2.2⟩
  -- the source loop body under `o'` runs as under its chosen oracle, along the lockstep run
  have hbody : ∀ k c, seqC stepS stepT P i env ⟨a, b, ss, st⟩ k = some c →
      (stepS c.a).run ⟨o', env⟩ c.ss = (stepS c.a).run ⟨P c, env⟩ c.ss := by
    intro k c hk; rw [ho']; exact body_loopOracle hstepS hk
  -- (1) the target halts: the source matches it or reaches the class
  have tgt_term : ∀ k c l p, (iter stepT c.b).run ⟨i, env⟩ c.st = .ret l p →
      seqC stepS stepT P i env ⟨a, b, ss, st⟩ k = some c →
      Admits U Rv Rs ((iter stepS c.a).run ⟨o', env⟩ c.ss) (.ret l p) := by
    refine iter_induct_kont (m := SemM ε σ E) stepT (fun G => ∀ k c l p,
        (G c.b).run ⟨i, env⟩ c.st = .ret l p → seqC stepS stepT P i env ⟨a, b, ss, st⟩ k = some c →
        Admits U Rv Rs ((iter stepS c.a).run ⟨o', env⟩ c.ss) (.ret l p)) ?_ ?_
    · exact admissible_pi _ fun k => admissible_pi _ fun c => admissible_pi _ fun l =>
        admissible_pi _ fun p => adm_ret_imp c.b ⟨i, env⟩ c.st l p _
    · intro G ih k c l p hG hk
      have hG : (stepT c.b >>= kont G).run ⟨i, env⟩ c.st = .ret l p := hG
      rcases (hP c (hrel k c hk)).sum_cases with hu | ⟨l₁, e, s₁, t₁, hx, hy, hs⟩ |
        ⟨l₁, a', b', s₁, t₁, hx, hy, -, -⟩ | ⟨l₁, r, r', s₁, t₁, hx, hy, hr, hs⟩ | ⟨d, hx, hy⟩
      · obtain ⟨l₁, e, s₁, hx, he⟩ := hu.exists_error
        exact .inl (by rw [run_iter_error ((hbody k c hk).trans hx)]; exact he)
      · rw [run_bind_error hy] at hG; cases hG
        exact .inr (by rw [run_iter_error ((hbody k c hk).trans hx)]; exact ⟨rfl, rfl, hs⟩)
      · rw [run_kont_inl hy] at hG
        obtain ⟨l₂, hG', rfl⟩ := T.prepend_eq_ret hG
        have := ih (k + 1) ⟨a', b', s₁, t₁⟩ l₂ p hG' (seqC_succ_of hk (nxt_of hx hy))
        rw [run_iter_inl ((hbody k c hk).trans hx)]
        exact this.prepend l₁
      · rw [run_kont_inr hy] at hG; cases hG
        exact .inr (by rw [run_iter_inr ((hbody k c hk).trans hx)]; exact ⟨rfl, hr, hs⟩)
      · rw [run_bind_div hy] at hG; cases hG
  -- (2) the target diverges and the source halts: the source reaches the class
  have src_ub : ∀ k c l p, (iter stepS c.a).run ⟨o', env⟩ c.ss = .ret l p →
      seqC stepS stepT P i env ⟨a, b, ss, st⟩ k = some c →
      (∃ d, (iter stepT c.b).run ⟨i, env⟩ c.st = .div d) → isUB U (.ret l p : Res ε σ E R) := by
    refine iter_induct_kont (m := SemM ε σ E) stepS (fun F => ∀ k c l p,
        (F c.a).run ⟨o', env⟩ c.ss = .ret l p → seqC stepS stepT P i env ⟨a, b, ss, st⟩ k = some c →
        (∃ d, (iter stepT c.b).run ⟨i, env⟩ c.st = .div d) →
        isUB U (.ret l p : Res ε σ E R)) ?_ ?_
    · exact admissible_pi _ fun k => admissible_pi _ fun c => admissible_pi _ fun l =>
        admissible_pi _ fun p => adm_ret_imp c.a ⟨o', env⟩ c.ss l p _
    · intro F ih k c l p hF hk ⟨D, hD⟩
      have hF : (stepS c.a >>= kont F).run ⟨o', env⟩ c.ss = .ret l p := hF
      rcases (hP c (hrel k c hk)).sum_cases with hu | ⟨l₁, e, s₁, t₁, hx, hy, hs⟩ |
        ⟨l₁, a', b', s₁, t₁, hx, hy, -, -⟩ | ⟨l₁, r, r', s₁, t₁, hx, hy, hr, hs⟩ | ⟨d, hx, hy⟩
      · obtain ⟨l₁, e, s₁, hx, he⟩ := hu.exists_error
        rw [run_bind_error ((hbody k c hk).trans hx)] at hF; cases hF; exact he
      · rw [run_iter_error hy] at hD; cases hD
      · rw [run_kont_inl ((hbody k c hk).trans hx)] at hF
        obtain ⟨l₂, hF', rfl⟩ := T.prepend_eq_ret hF
        rw [run_iter_inl hy] at hD
        obtain ⟨D', hD', _⟩ := T.prepend_eq_div hD
        exact (isUB_prepend l₁ _).mpr
          (ih (k + 1) ⟨a', b', s₁, t₁⟩ l₂ p hF' (seqC_succ_of hk (nxt_of hx hy)) ⟨D', hD'⟩)
      · rw [run_iter_inr hy] at hD; cases hD
      · rw [run_bind_div ((hbody k c hk).trans hx)] at hF; cases hF
  -- (3) the source diverges: its trace is below the target's
  have src_le : ∀ k c, seqC stepS stepT P i env ⟨a, b, ss, st⟩ k = some c →
      (∃ d, (iter stepS c.a).run ⟨o', env⟩ c.ss = .div d) →
      ((iter stepS c.a).run ⟨o', env⟩ c.ss).events ⊑
        ((iter stepT c.b).run ⟨i, env⟩ c.st).events := by
    refine iter_induct_kont (m := SemM ε σ E) stepS (fun F => ∀ k c,
        seqC stepS stepT P i env ⟨a, b, ss, st⟩ k = some c →
        (∃ d, (iter stepS c.a).run ⟨o', env⟩ c.ss = .div d) →
        ((F c.a).run ⟨o', env⟩ c.ss).events ⊑ ((iter stepT c.b).run ⟨i, env⟩ c.st).events) ?_ ?_
    · exact admissible_pi _ fun k => admissible_pi _ fun c => admissible_pi _ fun _ =>
        admissible_pi _ fun _ => adm_events_le c.a ⟨o', env⟩ c.ss _
    · intro F ih k c hk ⟨d, hd⟩
      show ((stepS c.a >>= kont F).run ⟨o', env⟩ c.ss).events ⊑ _
      rcases (hP c (hrel k c hk)).sum_cases with hu | ⟨l₁, e, s₁, t₁, hx, hy, hs⟩ |
        ⟨l₁, a', b', s₁, t₁, hx, hy, -, -⟩ | ⟨l₁, r, r', s₁, t₁, hx, hy, hr, hs⟩ | ⟨d', hx, hy⟩
      · obtain ⟨l₁, e, s₁, hx, he⟩ := hu.exists_error
        rw [run_iter_error ((hbody k c hk).trans hx)] at hd; cases hd
      · rw [run_iter_error ((hbody k c hk).trans hx)] at hd; cases hd
      · rw [run_iter_inl ((hbody k c hk).trans hx)] at hd
        obtain ⟨d₁, hd₁, _⟩ := T.prepend_eq_div hd
        rw [run_kont_inl ((hbody k c hk).trans hx), run_iter_inl hy, T.events_prepend,
          T.events_prepend]
        exact Str.prepend_mono l₁
          (ih (k + 1) ⟨a', b', s₁, t₁⟩ (seqC_succ_of hk (nxt_of hx hy)) ⟨d₁, hd₁⟩)
      · rw [run_iter_inr ((hbody k c hk).trans hx)] at hd; cases hd
      · rw [run_bind_div ((hbody k c hk).trans hx), run_iter_div hy]
        exact PartialOrder.rel_refl
  -- (4) the source diverges: the target's trace is below the source's
  have tgt_le : ∀ k c, seqC stepS stepT P i env ⟨a, b, ss, st⟩ k = some c →
      (∃ d, (iter stepS c.a).run ⟨o', env⟩ c.ss = .div d) →
      ((iter stepT c.b).run ⟨i, env⟩ c.st).events ⊑
        ((iter stepS c.a).run ⟨o', env⟩ c.ss).events := by
    refine iter_induct_kont (m := SemM ε σ E) stepT (fun G => ∀ k c,
        seqC stepS stepT P i env ⟨a, b, ss, st⟩ k = some c →
        (∃ d, (iter stepS c.a).run ⟨o', env⟩ c.ss = .div d) →
        ((G c.b).run ⟨i, env⟩ c.st).events ⊑ ((iter stepS c.a).run ⟨o', env⟩ c.ss).events) ?_ ?_
    · exact admissible_pi _ fun k => admissible_pi _ fun c => admissible_pi _ fun _ =>
        admissible_pi _ fun _ => adm_events_le c.b ⟨i, env⟩ c.st _
    · intro G ih k c hk ⟨d, hd⟩
      show ((stepT c.b >>= kont G).run ⟨i, env⟩ c.st).events ⊑ _
      rcases (hP c (hrel k c hk)).sum_cases with hu | ⟨l₁, e, s₁, t₁, hx, hy, hs⟩ |
        ⟨l₁, a', b', s₁, t₁, hx, hy, -, -⟩ | ⟨l₁, r, r', s₁, t₁, hx, hy, hr, hs⟩ | ⟨d', hx, hy⟩
      · obtain ⟨l₁, e, s₁, hx, he⟩ := hu.exists_error
        rw [run_iter_error ((hbody k c hk).trans hx)] at hd; cases hd
      · rw [run_iter_error ((hbody k c hk).trans hx)] at hd; cases hd
      · rw [run_iter_inl ((hbody k c hk).trans hx)] at hd
        obtain ⟨d₁, hd₁, _⟩ := T.prepend_eq_div hd
        rw [run_kont_inl hy, run_iter_inl ((hbody k c hk).trans hx), T.events_prepend,
          T.events_prepend]
        exact Str.prepend_mono l₁
          (ih (k + 1) ⟨a', b', s₁, t₁⟩ (seqC_succ_of hk (nxt_of hx hy)) ⟨d₁, hd₁⟩)
      · rw [run_iter_inr ((hbody k c hk).trans hx)] at hd; cases hd
      · rw [run_bind_div hy, run_iter_div ((hbody k c hk).trans hx)]
        exact PartialOrder.rel_refl
  refine ⟨o', ?_⟩
  cases ht : (iter stepT b).run ⟨i, env⟩ st with
  | ret l p => exact tgt_term 0 ⟨a, b, ss, st⟩ l p ht rfl
  | div D =>
    cases hs : (iter stepS a).run ⟨o', env⟩ ss with
    | ret l p => exact .inl (src_ub 0 ⟨a, b, ss, st⟩ l p hs rfl ⟨D, ht⟩)
    | div d =>
      have h1 :
          ((iter stepS a).run ⟨o', env⟩ ss).events ⊑ ((iter stepT b).run ⟨i, env⟩ st).events :=
        src_le 0 ⟨a, b, ss, st⟩ rfl ⟨d, hs⟩
      have h2 :
          ((iter stepT b).run ⟨i, env⟩ st).events ⊑ ((iter stepS a).run ⟨o', env⟩ ss).events :=
        tgt_le 0 ⟨a, b, ss, st⟩ rfl ⟨d, hs⟩
      rw [hs, ht] at h1 h2
      exact .inr (PartialOrder.rel_antisymm h1 h2)

end LockStep

/-! ## Calls and recursion -/

/-- Pointwise relation on stacks of suspended frames. -/
inductive ListRel {A B : Type} (Rl : A → B → Prop) : List A → List B → Prop
  /-- Two empty stacks. -/
  | nil : ListRel Rl [] []
  /-- Related heads on related stacks. -/
  | cons {a b l l'} : Rl a b → ListRel Rl l l' → ListRel Rl (a :: l) (b :: l')

section Module

variable {C Fr R C' Fr' R' : Type} (RC : C → C' → Prop) (RF : Fr → Fr' → Prop)
  (Rv : R → R' → Prop)

/-- Relation on the values a frame's step returns: both continue with related frames, both return
related results, or both request related calls with related suspended frames. -/
def FrameStepRel : Fr ⊕ (R ⊕ (C × Fr)) → Fr' ⊕ (R' ⊕ (C' × Fr')) → Prop
  | .inl f, .inl f' => RF f f'
  | .inr (.inl r), .inr (.inl r') => Rv r r'
  | .inr (.inr (c, f)), .inr (.inr (c', f')) => RC c c' ∧ RF f f'
  | _, _ => False

/-- Relation on machine configurations: related heads, pointwise related stacks. -/
def MStateRel : MState C Fr R → MState C' Fr' R' → Prop
  | .call c st, .call c' st' => RC c c' ∧ ListRel RF st st'
  | .exec f st, .exec f' st' => RF f f' ∧ ListRel RF st st'
  | .ret r st, .ret r' st' => Rv r r' ∧ ListRel RF st st'
  | _, _ => False

variable [HasTicks σ]

/-- **Frame-wise refinement**: `init`, a frame's step `fstep` (its control decisions related by
`FrameStepRel`), and `resume` refine for related arguments, and the source's three primitives are
relocatable. -/
structure FrameRefinedBy (U : ε → Prop) (Rs : σ → σ → Prop) (Fs : FrameSem (SemM ε σ E) C Fr R)
    (Ft : FrameSem (SemM ε σ E) C' Fr' R') : Prop where
  /-- `init` refines, for related calls. -/
  init : ∀ c c', RC c c' → RefinedBy U RF Rs (Fs.init c) (Ft.init c')
  /-- `fstep` refines, for related frames. -/
  fstep : ∀ f f', RF f f' → RefinedBy U (FrameStepRel RC RF Rv) Rs (Fs.fstep f) (Ft.fstep f')
  /-- `resume` refines, for related frames and related returned values. -/
  resume : ∀ f f' r r', RF f f' → Rv r r' →
    RefinedBy U (SumRel RF Rv) Rs (Fs.resume f r) (Ft.resume f' r')
  /-- The source's `init` is relocatable. -/
  reloc_init : ∀ c, Reloc (Fs.init c)
  /-- The source's `fstep` is relocatable. -/
  reloc_fstep : ∀ f, Reloc (Fs.fstep f)
  /-- The source's `resume` is relocatable. -/
  reloc_resume : ∀ f r, Reloc (Fs.resume f r)

variable {RC RF Rv} {Rs : σ → σ → Prop}

theorem reloc_mstep {Fs : FrameSem (SemM ε σ E) C Fr R} {Ft : FrameSem (SemM ε σ E) C' Fr' R'}
    (h : FrameRefinedBy RC RF Rv U Rs Fs Ft) (s : MState C Fr R) : Reloc (mstep Fs s) := by
  match s with
  | .call c st => exact reloc_map _ (h.reloc_init c)
  | .exec f st => exact reloc_map _ (h.reloc_fstep f)
  | .ret r [] => exact reloc_pure _
  | .ret r (susp :: st) => exact reloc_map _ (h.reloc_resume susp r)

theorem refines_mstep {Fs : FrameSem (SemM ε σ E) C Fr R}
    {Ft : FrameSem (SemM ε σ E) C' Fr' R'} (h : FrameRefinedBy RC RF Rv U Rs Fs Ft) :
    ∀ s s', MStateRel RC RF Rv s s' →
      RefinedBy U (SumRel (MStateRel RC RF Rv) Rv) Rs (mstep Fs s) (mstep Ft s') := by
  intro s s' hs
  match s, s', hs with
  | .call c st, .call c' st', ⟨hc, hst⟩ =>
    exact refines_map (h.reloc_init c) (h.init c c' hc) fun f f' hf =>
      show MStateRel RC RF Rv (.exec f st) (.exec f' st') from ⟨hf, hst⟩
  | .exec f st, .exec f' st', ⟨hf, hst⟩ =>
    refine refines_map (h.reloc_fstep f) (h.fstep f f' hf) fun x y hxy => ?_
    rcases x with g | r | ⟨c, g⟩ <;> rcases y with g' | r' | ⟨c', g'⟩ <;>
      simp only [FrameStepRel] at hxy
    · exact show MStateRel RC RF Rv (.exec g st) (.exec g' st') from ⟨hxy, hst⟩
    · exact show MStateRel RC RF Rv (.ret r st) (.ret r' st') from ⟨hxy, hst⟩
    · exact show MStateRel RC RF Rv (.call c (g :: st)) (.call c' (g' :: st')) from
        ⟨hxy.1, .cons hxy.2 hst⟩
  | .ret r [], .ret r' [], ⟨hr, _⟩ => exact refines_pure hr
  | .ret r (susp :: st), .ret r' (susp' :: st'), ⟨hr, .cons hsusp hst⟩ =>
    refine refines_map (h.reloc_resume susp r) (h.resume susp susp' r r' hsusp hr)
      fun x y hxy => ?_
    rcases x with g | q <;> rcases y with g' | q' <;> simp only [SumRel] at hxy
    · exact show MStateRel RC RF Rv (.exec g st) (.exec g' st') from ⟨hxy, hst⟩
    · exact show MStateRel RC RF Rv (.ret q st) (.ret q' st') from ⟨hxy, hst⟩

/-- **Refinement through calls**: frame-wise refinement (`init`, `fstep`, `resume`; source side
relocatable) gives refinement of every call, through any depth of (mutual) recursion. Proof:
machine = big step (`runM_call_nil`) and loop congruence on the machine; no new fixpoint argument.
The two machines go in lockstep: the steps of their frames, their calls and their returns
correspond one for one, so a target that inlines or adds a call is not covered. -/
theorem refines_callBig {Fs : FrameSem (SemM ε σ E) C Fr R}
    {Ft : FrameSem (SemM ε σ E) C' Fr' R'} (h : FrameRefinedBy RC RF Rv U Rs Fs Ft) (c : C)
    (c' : C') (hc : RC c c') : RefinedBy U Rv Rs (callBig Fs c) (callBig Ft c') := by
  rw [← runM_call_nil, ← runM_call_nil]
  exact refines_iter (reloc_mstep h) (refines_mstep h) _ _
    (show MStateRel RC RF Rv (.call c []) (.call c' []) from ⟨hc, .nil⟩)

/-- Every call of a frame semantics with relocatable primitives is relocatable. -/
theorem reloc_callBig {Fs : FrameSem (SemM ε σ E) C Fr R}
    (hi : ∀ c, Reloc (Fs.init c)) (hf : ∀ f, Reloc (Fs.fstep f))
    (hr : ∀ f r, Reloc (Fs.resume f r)) (c : C) : Reloc (callBig Fs c) := by
  rw [← runM_call_nil]
  refine reloc_iter (fun s => ?_) _
  match s with
  | .call c st => exact reloc_map _ (hi c)
  | .exec f st => exact reloc_map _ (hf f)
  | .ret r [] => exact reloc_pure _
  | .ret r (susp :: st) => exact reloc_map _ (hr susp r)

end Module

end SemM

end FVM
