import FVM.Core.Trace.StepActivation

/-!
# Terminating step sequences (docs: trace layer, "Terminating step sequences")

The step sequence of an event step from a state *terminates* when it halts with a result that a
language does not count as bad (`TStep.Terminates bad x`). The step is a function, so a state has
one step sequence and the claim is about it.

* **Termination and divergence** (`terminates_iff`): a step sequence terminates exactly when it
  does not diverge, silently or with events, and halts with no bad result. So termination rules
  out a silent divergence of the run (`Terminates.not_reachesSilentDiv`) and of every activation
  (`Terminates.not_actSilentDiv`), and an activation that owes a return and does not return
  (`Terminates.not_actNoReturn`).
* **Along the run** (`Terminates.of_star`, `Terminates.of_step`, `Terminates.step`,
  `Terminates.star`, `terminates_of_ret`): a step sequence that terminates terminates from every
  state it reaches, and a state whose step sequence reaches such a state, or leaves with a result
  that is not bad, terminates.
* **The measure rule** (`terminates_of_measure_wf`, `terminates_of_measure`): an invariant kept by
  every step that continues, and a measure that decreases on each of them in a well-founded order,
  prove termination from every state of the invariant, when no step leaves it with a bad result.
  The state of an event step is the whole configuration, so the measure may read all of it.
* **The check** (`check`): run at most `fuel` steps (`haltsWithin`); if the run has not halted,
  search the states it went through for one that recurs (`findLasso`, with `[DecidableEq S]`). Each
  verdict is sound alone: `halts r` is the run's result (`check_halts`), so it proves termination
  when `r` is not bad and refutes it when it is; `lasso lead n` says that the state reached after
  `lead` steps comes back after `n > 0` more, events allowed, so the run diverges (`check_lasso`)
  and does not terminate; `unknown` says nothing. A lasso is checked again by running it
  (`lassoOK`), so the search needs no proof.

No definition or theorem here mentions the trace base `T`.

**Credits.** The measure rule is Floyd's rule for termination: a function into a well-founded set
that decreases at every step. A lasso, a finite stem followed by a cycle, as the witness that a run
never ends, follows Gupta, Henzinger, Majumdar, Rybalchenko and Xu (2008) (docs: credits, "The
trace layer").
-/

namespace FVM

namespace TStep

variable {E S R : Type} (st : TStep E S R)

/-- **The step sequence terminates from `x`**: it halts, with a result that `bad` does not pick.
The step is a function, so `x` has one step sequence. -/
def Terminates (bad : R → Prop) (x : S) : Prop := ∃ t r, Halts st x t r ∧ ¬ bad r

variable {st} {bad : R → Prop}

/-! ## Along the run -/

/-- Two step sequences that halt from one state halt with the same result. -/
theorem Halts.result_eq {x : S} {t t' : List E} {r r' : R} (h : Halts st x t r)
    (h' : Halts st x t' r') : r = r' := by
  induction h' generalizing t with
  | ret x es r' hs => exact Halts.eq_of_step h hs
  | next x x' es t'' r' hs _ ih =>
    obtain ⟨u, hu⟩ := Halts.of_star (Star.single hs) h
    exact ih hu

/-- **Every halt of a terminating step sequence has a result that is not bad.** -/
theorem Terminates.not_bad {x : S} {t : List E} {r : R} (h : Terminates st bad x)
    (hh : Halts st x t r) : ¬ bad r := by
  obtain ⟨t', r', hh', hr'⟩ := h
  exact Halts.result_eq hh' hh ▸ hr'

/-- A step sequence that terminates terminates from every state it reaches. -/
theorem Terminates.of_star {x y : S} {t : List E} (h : Terminates st bad x)
    (hs : Star st x t y) : Terminates st bad y := by
  obtain ⟨u, r, hh, hr⟩ := h
  obtain ⟨u', hu'⟩ := Halts.of_star hs hh
  exact ⟨u', r, hu', hr⟩

/-- A step sequence that terminates terminates after its first step. -/
theorem Terminates.of_step {x x' : S} {es : List E} (h : Terminates st bad x)
    (hs : st x = (es, .inl x')) : Terminates st bad x' :=
  h.of_star (Star.single hs)

/-- A state whose step continues to a state from which the step sequence terminates
terminates. -/
theorem Terminates.step {x x' : S} {es : List E} (hs : st x = (es, .inl x'))
    (h : Terminates st bad x') : Terminates st bad x := by
  obtain ⟨t, r, hh, hr⟩ := h
  exact ⟨es ++ t, r, .next x x' es t r hs hh, hr⟩

/-- A state whose step leaves with a result that is not bad terminates. -/
theorem terminates_of_ret {x : S} {es : List E} {r : R} (hs : st x = (es, .inr r))
    (hr : ¬ bad r) : Terminates st bad x :=
  ⟨es, r, .ret x es r hs, hr⟩

/-- A state from which a finite step sequence reaches a terminating state terminates. -/
theorem Terminates.star {x y : S} {t : List E} (hs : Star st x t y) (h : Terminates st bad y) :
    Terminates st bad x := by
  induction hs with
  | refl => exact h
  | next x x' x'' es t hst _ ih => exact Terminates.step hst (ih h)

/-- Termination with more results counted bad gives termination with fewer. -/
theorem Terminates.mono {bad' : R → Prop} {x : S} (hb : ∀ r, bad' r → bad r)
    (h : Terminates st bad x) : Terminates st bad' x := by
  obtain ⟨t, r, hh, hr⟩ := h
  exact ⟨t, r, hh, fun h' => hr (hb r h')⟩

/-! ## Termination and divergence -/

/-- A step sequence that terminates does not diverge. -/
theorem Terminates.not_diverges {x : S} (h : Terminates st bad x) : ¬ Diverges st x := by
  obtain ⟨t, r, hh, -⟩ := h
  exact not_diverges_of_halts st hh

/-- **Termination is the absence of divergence and of a bad halt**: a step sequence terminates iff
it does not diverge, silently or with events, and every halt of it has a result that is not
bad. -/
theorem terminates_iff {x : S} :
    Terminates st bad x ↔ ¬ Diverges st x ∧ ∀ t r, Halts st x t r → ¬ bad r := by
  refine ⟨fun h => ⟨h.not_diverges, fun t r hh => h.not_bad hh⟩, fun ⟨hd, hb⟩ => ?_⟩
  refine Classical.byContradiction fun hn => hd (diverges_of_not_halts st ?_)
  rintro ⟨t, r, hh⟩
  exact hn ⟨t, r, hh, hb t r hh⟩

/-- A step sequence that is silent forever diverges. -/
theorem SilentForever.diverges {x : S} (h : SilentForever st x) : Diverges st x :=
  Diverges.coinduct st (SilentForever st) (fun _ hs => by
    cases hs with
    | next _ s' hst h' => exact ⟨s', [], hst, h'⟩) x h

/-- A step sequence that terminates reaches no silent divergence. -/
theorem Terminates.not_reachesSilentDiv {x : S} (h : Terminates st bad x) :
    ¬ ReachesSilentDiv st x :=
  fun ⟨_, _, hs, hsil⟩ => (h.of_star hs).not_diverges hsil.diverges

/-- **No activation of a terminating step sequence diverges silently**, whatever the requirements
and the reading of the excuse. -/
theorem Terminates.not_actSilentDiv {x : S} (dep : S → Nat) {owes exempt : Nat → S → Prop}
    {rd : Excuse} (h : Terminates st bad x) : ¬ ActSilentDiv st dep owes exempt rd x :=
  fun ha => h.not_reachesSilentDiv ha.reachesSilentDiv

/-- **Every activation of a terminating step sequence that owes a return returns**, when the ends
that do not count as a return are bad for termination too. -/
theorem Terminates.not_actNoReturn {x : S} (dep : S → Nat) {owesReturn : Nat → S → Prop}
    (h : Terminates st bad x) : ¬ ActNoReturn st dep owesReturn bad x := by
  obtain ⟨t, r, hh, hr⟩ := h
  exact not_actNoReturn_of_halts (dep := dep) hh hr

/-! ## The measure rule -/

/-- **The measure rule for termination**: an invariant `Inv` kept by every step that continues,
on which a measure `μ` into a type with a well-founded relation `rel` decreases, and no step from
`Inv` that leaves with a bad result: the step sequence terminates from every state of `Inv`.
After Floyd. -/
theorem terminates_of_measure_wf {W : Type} {rel : W → W → Prop} (hwf : WellFounded rel)
    (Inv : S → Prop) (μ : S → W)
    (hnext : ∀ x x' es, Inv x → st x = (es, .inl x') → Inv x' ∧ rel (μ x') (μ x))
    (hret : ∀ x es r, Inv x → st x = (es, .inr r) → ¬ bad r) :
    ∀ x, Inv x → Terminates st bad x := by
  suffices key : ∀ w x, μ x = w → Inv x → Terminates st bad x from fun x => key _ x rfl
  intro w
  induction w using hwf.induction with
  | _ w ih =>
    intro x hw hx
    match hs : st x with
    | (es, .inr r) => exact terminates_of_ret hs (hret x es r hx hs)
    | (es, .inl x') =>
      obtain ⟨hx', hlt⟩ := hnext x x' es hx hs
      exact Terminates.step hs (ih _ (hw ▸ hlt) x' rfl hx')

/-- **The measure rule for termination, with a `Nat` measure**: `terminates_of_measure_wf` at the
order of `Nat`. -/
theorem terminates_of_measure (Inv : S → Prop) (μ : S → Nat)
    (hnext : ∀ x x' es, Inv x → st x = (es, .inl x') → Inv x' ∧ μ x' < μ x)
    (hret : ∀ x es r, Inv x → st x = (es, .inr r) → ¬ bad r) :
    ∀ x, Inv x → Terminates st bad x :=
  terminates_of_measure_wf Nat.lt_wfRel.wf Inv μ hnext hret

/-! ## The check -/

variable (st)

/-- **The step sequence from `x` for at most `n` steps**: its events and result when it halts
within them, `none` otherwise. -/
def haltsWithin : Nat → S → Option (List E × R)
  | 0, _ => none
  | n + 1, x =>
    match st x with
    | (es, .inr r) => some (es, r)
    | (es, .inl x') => (haltsWithin n x').map fun p => (es ++ p.1, p.2)

/-- The state after `n` steps from `x`, every one of which continues; `none` if one leaves. -/
def after : Nat → S → Option S
  | 0, x => some x
  | n + 1, x =>
    match st x with
    | (_, .inl x') => after n x'
    | (_, .inr _) => none

variable {st} in
theorem halts_of_haltsWithin : ∀ {n : Nat} {x : S} {t : List E} {r : R},
    haltsWithin st n x = some (t, r) → Halts st x t r
  | 0, _, _, _, h => by cases h
  | n + 1, x, t, r, h => by
    simp only [haltsWithin] at h
    rcases hs : st x with ⟨es, x' | r'⟩ <;> simp only [hs] at h
    · cases hw : haltsWithin st n x' with
      | none => rw [hw] at h; cases h
      | some p =>
        obtain ⟨t', r''⟩ := p
        rw [hw] at h
        obtain ⟨rfl, rfl⟩ : es ++ t' = t ∧ r'' = r := by simpa using h
        exact .next x x' es t' r'' hs (halts_of_haltsWithin hw)
    · obtain ⟨rfl, rfl⟩ : es = t ∧ r' = r := by simpa using h
      exact .ret x es r' hs

variable {st} in
theorem star_of_after : ∀ {n : Nat} {x y : S}, after st n x = some y → ∃ t, Star st x t y
  | 0, x, y, h => by cases h; exact ⟨[], .refl x⟩
  | n + 1, x, y, h => by
    simp only [after] at h
    rcases hs : st x with ⟨es, x' | r⟩ <;> simp only [hs] at h
    · obtain ⟨t, ht⟩ := star_of_after h
      exact ⟨es ++ t, .next x x' y es t hs ht⟩
    · cases h

/-- The states that the first `n` steps from `x` start from, in order, stopping after a step that
leaves. -/
def states : Nat → S → List S
  | 0, _ => []
  | n + 1, x =>
    x :: match st x with
      | (_, .inl x') => states n x'
      | (_, .inr _) => []

/-- What the check finds. -/
inductive Verdict (R : Type) where
  /-- the step sequence halts within the fuel, with the result `r` -/
  | halts (r : R)
  /-- the state reached after `lead` steps comes back after `n > 0` more: the step sequence
  diverges -/
  | lasso (lead n : Nat)
  /-- neither was found within the fuel -/
  | unknown
  deriving Repr

variable [DecidableEq S]

/-- **The re-check of a lasso**: `lead` steps from `x` reach a state `y`, and `n > 0` more steps
bring the run back to `y`. -/
def lassoOK (x : S) (lead n : Nat) : Bool :=
  match after st lead x with
  | some y => 0 < n && after st n y == some y
  | none => false

/-- The first state of a list that occurs earlier in it: `some (j, k)` when the state at index `k`
is the one at index `j < k`, for the least such `k`. -/
def firstRepeat (xs : List S) : Option (Nat × Nat) := go [] xs
where
  /-- `seen` holds the states before the rest `xs`, in order. -/
  go (seen : List S) : List S → Option (Nat × Nat)
    | [] => none
    | y :: ys =>
      match seen.findIdx? (· == y) with
      | some j => some (j, seen.length)
      | none => go (seen ++ [y]) ys

/-- **A search for a lasso** among the states that the first `fuel` steps from `x` start from:
the first state that recurs, then the re-check `lassoOK`. -/
def findLasso (fuel : Nat) (x : S) : Option (Nat × Nat) :=
  (firstRepeat (states st fuel x)).bind fun (j, k) =>
    if lassoOK st x j (k - j) then some (j, k - j) else none

/-- **The check of termination with fuel**: the run for at most `fuel` steps (`haltsWithin`), then
a search for a lasso among the states it went through (`findLasso`). -/
def check (fuel : Nat) (x : S) : Verdict R :=
  match haltsWithin st fuel x with
  | some (_, r) => .halts r
  | none =>
    match findLasso st fuel x with
    | some (lead, n) => .lasso lead n
    | none => .unknown

variable {st}

/-- **A lasso is a divergence**: if `lead` steps from `x` reach `y` and `n > 0` more steps bring
the run back to `y`, the step sequence from `x` diverges. -/
theorem diverges_of_lassoOK {x : S} {lead n : Nat} (h : lassoOK st x lead n = true) :
    Diverges st x := by
  unfold lassoOK at h
  split at h
  · rename_i y hy
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    obtain ⟨hn, hcyc⟩ := h
    refine Diverges.coinduct st (fun z => ∃ m, after st m z = some y) ?_ x ⟨lead, hy⟩
    rintro z ⟨m, hz⟩
    cases m with
    | zero =>
      simp only [after, Option.some.injEq] at hz
      subst hz
      obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
      simp only [after] at hcyc
      split at hcyc
      · rename_i es z' hs
        exact ⟨z', es, hs, n', hcyc⟩
      · cases hcyc
    | succ m =>
      simp only [after] at hz
      split at hz
      · rename_i es z' hs
        exact ⟨z', es, hs, m, hz⟩
      · cases hz
  · cases h

theorem lassoOK_of_findLasso {fuel : Nat} {x : S} {lead n : Nat}
    (h : findLasso st fuel x = some (lead, n)) : lassoOK st x lead n = true := by
  unfold findLasso at h
  simp only [Option.bind_eq_some_iff] at h
  obtain ⟨⟨j, k⟩, -, h⟩ := h
  split at h
  · cases h; assumption
  · cases h

/-- **A verdict `halts r` is the run's result**: the step sequence halts with `r`. -/
theorem check_halts {fuel : Nat} {x : S} {r : R} (h : check st fuel x = .halts r) :
    ∃ t, Halts st x t r := by
  unfold check at h
  split at h
  · rename_i t r' hw
    cases h
    exact ⟨t, halts_of_haltsWithin hw⟩
  · split at h <;> cases h

/-- **A verdict `lasso` is a divergence**: the step sequence diverges. -/
theorem check_lasso {fuel : Nat} {x : S} {lead n : Nat} (h : check st fuel x = .lasso lead n) :
    Diverges st x := by
  unfold check at h
  split at h
  · cases h
  · split at h
    · rename_i lead' n' hf
      cases h
      exact diverges_of_lassoOK (lassoOK_of_findLasso hf)
    · cases h

/-- **A check that halts with a result that is not bad proves termination.** -/
theorem terminates_of_check {fuel : Nat} {x : S} {r : R} (h : check st fuel x = .halts r)
    (hr : ¬ bad r) : Terminates st bad x := by
  obtain ⟨t, hh⟩ := check_halts h
  exact ⟨t, r, hh, hr⟩

/-- **A check that halts with a bad result refutes termination.** -/
theorem not_terminates_of_check_bad {fuel : Nat} {x : S} {r : R} (h : check st fuel x = .halts r)
    (hr : bad r) : ¬ Terminates st bad x := by
  obtain ⟨t, hh⟩ := check_halts h
  exact fun ht => ht.not_bad hh hr

/-- **A check that finds a lasso refutes termination.** -/
theorem not_terminates_of_check_lasso {fuel : Nat} {x : S} {lead n : Nat}
    (h : check st fuel x = .lasso lead n) : ¬ Terminates st bad x :=
  fun ht => ht.not_diverges (check_lasso h)

end TStep

end FVM
