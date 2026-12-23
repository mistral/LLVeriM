import FVM.Core.Trace.StepActivation

/-!
# Safe step sequences (docs: trace layer, "Safe step sequences")

Provisional: a tool that may change in a minor release, without a deprecated alias.

The step sequence of an event step from a state is *safe* for a property of states `G` when every
state that it reaches meets `G` (`TStep.Always G x`): every state of every finite prefix, also of a
run that never ends. A step is a function of its state, so a property of the step from a state,
such as the result it halts with, is a property of that state too: `G y` may say that the step from
`y` halts with no bad result, and the ends are covered (`always_end_iff`).

* **The invariant rule** (`Always.of_inv`, `always_iff_inv`): a property that holds at `x`, is kept
  by every step that continues and implies `G` proves safety. The rule is exact: the states that the
  run reaches are such a property.
* **Along the run** (`Always.star`, `Always.mono`, `always_and`, `not_always_of_star`): a safe step
  sequence is safe from every state it reaches; a state that it reaches and that breaks `G` refutes
  safety.
* **The search** (`findReach`): the run for `fuel` steps that continue at most, stopped at the first
  state that a Boolean test `p` picks or at a step that halts. Each verdict is sound alone:
  `hit t y` is a prefix of the run, reaching `y` after the events `t`, and `p` picks `y`
  (`findReach_hit`), so it refutes safety for every `G` that the states `p` picks break
  (`not_always_of_findReach`);
  `clear r` says that the run halts with `r` (`halts_of_findReach_clear`) and that `p` picks no
  state that it reaches, so it proves safety for `p y = false` (`always_of_findReach`); `unknown`
  says nothing. More fuel keeps a verdict other than `unknown` (`findReach_mono`), and the search is
  exact: it hits with some fuel exactly when the run reaches a state that `p` picks, finding one at
  or before it (`findReach_hit_iff`), and it is clear with `r` exactly when the run halts with `r`
  and reaches no such state (`findReach_clear_iff`).

No definition or theorem here mentions the trace base `T`.

**Credits.** The invariant rule is Floyd's rule for invariance, as the measure rule of
`FVM.Core.Trace.StepTermination` is his rule for termination (docs: credits, "The trace layer").
-/

namespace FVM

namespace TStep

variable {E S R : Type} (st : TStep E S R)

/-! ## The judgement -/

/-- **The step sequence from `x` is safe for `G`**: every state that it reaches, after any finite
number of steps, meets `G`. The step is a function, so `x` has one step sequence; `G` may read the
step from a state, and so speak of how the run ends there. -/
def Always (G : S → Prop) (x : S) : Prop := ∀ t y, Star st x t y → G y

variable {st} {G G' : S → Prop} {x : S}

/-- **The invariant rule**: a property `Inv` of the states that holds at `x`, is kept by every step
that continues and implies `G` proves that the step sequence from `x` is safe for `G`. -/
theorem Always.of_inv (Inv : S → Prop) (h₀ : Inv x)
    (hstep : ∀ y y' es, Inv y → st y = (es, .inl y') → Inv y') (hG : ∀ y, Inv y → G y) :
    Always st G x :=
  fun _ _ hs => hG _ (Star.inv hstep hs h₀)

/-- **The invariant rule is exact**: the step sequence from `x` is safe for `G` exactly when some
property of the states holds at `x`, is kept by every step that continues and implies `G`, such as
being reached from `x`. -/
theorem always_iff_inv :
    Always st G x ↔ ∃ Inv : S → Prop, Inv x ∧
      (∀ y y' es, Inv y → st y = (es, .inl y') → Inv y') ∧ ∀ y, Inv y → G y := by
  refine ⟨fun h => ⟨fun y => ∃ t, Star st x t y, ⟨[], .refl x⟩, ?_, fun y ⟨t, hs⟩ => h t y hs⟩,
    fun ⟨Inv, h₀, hstep, hG⟩ => Always.of_inv Inv h₀ hstep hG⟩
  exact fun _ _ _ ⟨t, hs⟩ hst => ⟨_, hs.trans (Star.single hst)⟩

/-! ## Along the run -/

/-- A safe step sequence is safe from every state that it reaches. -/
theorem Always.star (h : Always st G x) {t : List E} {y : S} (hs : Star st x t y) :
    Always st G y :=
  fun _ _ hs' => h _ _ (hs.trans hs')

/-- Safety for a property gives safety for every weaker one. -/
theorem Always.mono (hG : ∀ y, G y → G' y) (h : Always st G x) : Always st G' x :=
  fun t y hs => hG y (h t y hs)

/-- Safety for two properties is safety for both at once. -/
theorem always_and : Always st (fun y => G y ∧ G' y) x ↔ Always st G x ∧ Always st G' x :=
  ⟨fun h => ⟨h.mono fun _ h => h.1, h.mono fun _ h => h.2⟩,
    fun ⟨h, h'⟩ t y hs => ⟨h t y hs, h' t y hs⟩⟩

/-- **Safety for the ends is a claim about every halt**: the step from each reached state halts,
if it does, with a result that `B` picks exactly when every step sequence from `x` that halts
halts with such a result. -/
theorem always_end_iff {B : R → Prop} :
    Always st (fun y => ∀ es r, st y = (es, .inr r) → B r) x ↔ ∀ t r, Halts st x t r → B r := by
  refine ⟨fun h t r hh => ?_, fun h t y hs es r hst => h _ r (halts_of_star hs hst)⟩
  induction hh with
  | ret y es r hst => exact h [] y (.refl y) es r hst
  | next y y' es t r hst _ ih => exact ih (h.star (Star.single hst))

/-- **A reached state that breaks `G` refutes safety for `G`.** -/
theorem not_always_of_star {t : List E} {y : S} (hs : Star st x t y) (hG : ¬ G y) :
    ¬ Always st G x :=
  fun h => hG (h t y hs)

/-! ## The search -/

/-- **The verdict of a search for a state**, by `findReach`. -/
inductive ReachVerdict (E S R : Type) where
  /-- the run reaches `y` after the events `t`, and the test picks `y` -/
  | hit (t : List E) (y : S)
  /-- the run halts with `r`, and the test picks no state that it reaches -/
  | clear (r : R)
  /-- neither, within the fuel -/
  | unknown
  deriving Repr

/-- A verdict after the events `es`: a hit's events start with them. -/
def ReachVerdict.prepend {E S R : Type} (es : List E) : ReachVerdict E S R → ReachVerdict E S R
  | .hit t y => .hit (es ++ t) y
  | v => v

variable (st) in
/-- **The search for a state with fuel**: the run from `x` for `fuel` steps that continue at most,
stopped at the first state that `p` picks (`hit`, with the events before it) or at a step that halts
(`clear`, with its result). Each state is tested before its step is taken, so the step from a state
that `p` picks is never taken; the step of the last state is taken to see whether it halts. -/
def findReach (p : S → Bool) : Nat → S → ReachVerdict E S R
  | fuel, x =>
    if p x then .hit [] x
    else
      match st x with
      | (_, .inr r) => .clear r
      | (es, .inl x') =>
        match fuel with
        | 0 => .unknown
        | n + 1 => (findReach p n x').prepend es

variable {p : S → Bool}

private theorem findReach_of_p {fuel : Nat} (hp : p x = true) :
    findReach st p fuel x = .hit [] x := by
  rw [findReach]; simp [hp]

private theorem findReach_of_inr {fuel : Nat} {es : List E} {r : R} (hp : p x = false)
    (hs : st x = (es, .inr r)) : findReach st p fuel x = .clear r := by
  rw [findReach]; simp [hp, hs]

private theorem findReach_zero {es : List E} {x' : S} (hp : p x = false)
    (hs : st x = (es, .inl x')) : findReach st p 0 x = .unknown := by
  rw [findReach]; simp [hp, hs]

private theorem findReach_succ {n : Nat} {es : List E} {x' : S} (hp : p x = false)
    (hs : st x = (es, .inl x')) : findReach st p (n + 1) x = (findReach st p n x').prepend es := by
  rw [findReach]; simp [hp, hs]

/-- **A verdict `hit t y` is a prefix of the run**: the step sequence from `x` reaches `y` after
the events `t`, and `p` picks `y`. -/
theorem findReach_hit {fuel : Nat} {t : List E} {y : S} (h : findReach st p fuel x = .hit t y) :
    Star st x t y ∧ p y = true := by
  induction fuel generalizing x t with
  | zero | succ n ih =>
    cases hp : p x
    · rcases hs : st x with ⟨es, x' | r⟩
      · first
          | rw [findReach_zero hp hs] at h; cases h
          | rw [findReach_succ hp hs] at h
            cases hf : findReach st p n x' <;> rw [hf] at h <;> cases h
            obtain ⟨hs', hp'⟩ := ih hf
            exact ⟨.next _ _ _ _ _ hs hs', hp'⟩
      · rw [findReach_of_inr hp hs] at h; cases h
    · rw [findReach_of_p hp] at h; cases h; exact ⟨.refl _, hp⟩

/-- **A verdict `clear r` is the run's end, and the run is safe**: the step sequence from `x` halts
with `r`, and reaches no state that `p` picks. -/
theorem findReach_clear {fuel : Nat} {r : R} (h : findReach st p fuel x = .clear r) :
    (∃ t, Halts st x t r) ∧ Always st (fun y => p y = false) x := by
  induction fuel generalizing x with
  | zero | succ n ih =>
    cases hp : p x
    · rcases hs : st x with ⟨es, x' | r'⟩
      · first
          | rw [findReach_zero hp hs] at h; cases h
          | rw [findReach_succ hp hs] at h
            have hf : findReach st p n x' = .clear r := by
              cases hf : findReach st p n x' <;> rw [hf] at h <;> first | exact h | cases h
            obtain ⟨⟨t, hh⟩, ha⟩ := ih hf
            refine ⟨⟨es ++ t, .next _ _ _ _ _ hs hh⟩, fun t' y hs' => ?_⟩
            cases hs' with
            | refl => exact hp
            | next _ _ _ _ _ hst hs'' => rw [hs] at hst; cases hst; exact ha _ _ hs''
      · rw [findReach_of_inr hp hs] at h
        cases h
        refine ⟨⟨es, .ret _ _ _ hs⟩, fun t' y hs' => ?_⟩
        cases hs' with
        | refl => exact hp
        | next _ _ _ _ _ hst _ => rw [hs] at hst; cases hst
    · rw [findReach_of_p hp] at h; cases h

/-- **A verdict `clear r` is the run's end**: the step sequence from `x` halts with `r`. -/
theorem halts_of_findReach_clear {fuel : Nat} {r : R} (h : findReach st p fuel x = .clear r) :
    ∃ t, Halts st x t r :=
  (findReach_clear h).1

/-- **A verdict `clear` proves safety**: the step sequence from `x` reaches no state that `p`
picks. -/
theorem always_of_findReach {fuel : Nat} {r : R} (h : findReach st p fuel x = .clear r) :
    Always st (fun y => p y = false) x :=
  (findReach_clear h).2

private theorem findReach_succ_of_ne : ∀ (n : Nat) (x : S), findReach st p n x ≠ .unknown →
    findReach st p (n + 1) x = findReach st p n x := by
  intro n
  induction n with
  | zero | succ n ih =>
    intro x h
    cases hp : p x
    · rcases hs : st x with ⟨es, x' | r⟩
      · first
          | exact absurd (findReach_zero hp hs) h
          | rw [findReach_succ hp hs] at h
            have h' : findReach st p n x' ≠ .unknown := by
              intro hu; rw [hu] at h; exact h rfl
            rw [findReach_succ hp hs, findReach_succ hp hs, ih x' h']
      · rw [findReach_of_inr hp hs, findReach_of_inr hp hs]
    · rw [findReach_of_p hp, findReach_of_p hp]

/-- **More fuel keeps a verdict** other than `unknown`. -/
theorem findReach_mono {n m : Nat} (h : findReach st p n x ≠ .unknown) (hm : n ≤ m) :
    findReach st p m x = findReach st p n x := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  induction k with
  | zero => rfl
  | succ k ih =>
    have ih' := ih (Nat.le_add_right n k)
    rw [← Nat.add_assoc, findReach_succ_of_ne (n + k) x (by rw [ih']; exact h), ih']

/-- **A verdict `hit` refutes safety** for every `G` that the states `p` picks break. -/
theorem not_always_of_findReach {fuel : Nat} {t : List E} {y : S}
    (h : findReach st p fuel x = .hit t y) (hG : ∀ y, G y → p y = false) : ¬ Always st G x := by
  obtain ⟨hs, hp⟩ := findReach_hit h
  exact not_always_of_star hs fun hy => by rw [hG y hy] at hp; cases hp

private theorem findReach_of_star {t : List E} {y : S} (hs : Star st x t y) (hp : p y = true) :
    ∃ fuel t' z, findReach st p fuel x = .hit t' z := by
  induction hs with
  | refl y => exact ⟨0, [], y, findReach_of_p hp⟩
  | next x x' y es t hst _ ih =>
    obtain ⟨n, t', z, hf⟩ := ih hp
    by_cases hx : p x = true
    · exact ⟨0, [], x, findReach_of_p hx⟩
    · exact ⟨n + 1, es ++ t', z, by
        rw [findReach_succ (by simpa using hx) hst, hf]; rfl⟩

private theorem findReach_of_halts {t : List E} {r : R} (hh : Halts st x t r)
    (ha : Always st (fun y => p y = false) x) : ∃ fuel, findReach st p fuel x = .clear r := by
  induction hh with
  | ret y es r hs => exact ⟨0, findReach_of_inr (ha [] y (.refl y)) hs⟩
  | next y y' es t r hs _ ih =>
    obtain ⟨n, hn⟩ := ih (ha.star (Star.single hs))
    exact ⟨n + 1, by rw [findReach_succ (ha [] y (.refl y)) hs, hn]; rfl⟩

/-- **The search hits exactly when the run reaches a state that `p` picks**: with enough fuel, it
finds such a state, at or before the given one. -/
theorem findReach_hit_iff :
    (∃ fuel t y, findReach st p fuel x = .hit t y) ↔ ∃ t y, Star st x t y ∧ p y = true :=
  ⟨fun ⟨_, t, y, h⟩ => ⟨t, y, findReach_hit h⟩, fun ⟨_, _, hs, hp⟩ => findReach_of_star hs hp⟩

/-- **The search is clear with `r` exactly when the run halts with `r` and is safe**: with enough
fuel, a run that halts and reaches no state that `p` picks gets `clear` with its end. -/
theorem findReach_clear_iff {r : R} :
    (∃ fuel, findReach st p fuel x = .clear r) ↔
      (∃ t, Halts st x t r) ∧ Always st (fun y => p y = false) x :=
  ⟨fun ⟨_, h⟩ => findReach_clear h, fun ⟨⟨_, hh⟩, ha⟩ => findReach_of_halts hh ha⟩

end TStep

end FVM
