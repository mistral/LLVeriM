import FVM.Core.Trace.Step

/-!
# Activations that owe progress or a return, on an event step with depths

Generic over an event step `st : TStep E S R` and a *depth* `dep : S → Nat`, the number of frames
of a state (docs: trace layer, "Depths and requirements"). On the machine, `st` is
`SemT.machineStep`, and one step pushes at most one frame (`UpByOne`, proved by
`SemT.machineStep_upByOne` in `FVM.Core.Trace.Adequacy`). In this module, *the run from `x`* is the
step sequence of `st` from `x`. The *activation at depth `k`* of a state `x` is live when
`k ≤ dep x`: running, suspended under callees, or about to be set up by a call. The activation at
depth 0 stands for the whole run, live at every state. The depth *falls under* `k` when a step
lands at a depth less than `k`: the activation at depth `k` returns.

A language says which activations owe progress (`owes k x`), which owe a return
(`owesReturn k x`), and which are *exempt* (`exempt k x`), so that one that never returns may
excuse its caller (`Excused`). An exempt activation should owe none: FVM reads what an activation
owes from `owes` alone. These are the language's *requirements* (attributes of a function's
declaration may set them, for instance). An activation makes *progress* when, within finitely many
steps, the run emits an event, the depth falls under the activation's, or the run ends
(`MakesProgress`). Progress rules out that the activation is silent forever above its depth
(`MakesProgress.not_silentAbove`).

**Silent divergence of an activation** (docs: trace layer, "Silent divergence of an activation").
* `SilentAbove k x`, *silent forever above* depth `k`: from `x` no step emits an event and the
  depth never falls under `k`, so the activation at depth `k` never returns. Steps of callees
  count, so a callee's events are its caller's progress.
* `DivAbove k x`: the same with events allowed (an activation that never returns).
* `Excused k x`: the activation at depth `k` is **excused** (docs: trace layer, "Excuses"): from
  `x` the run reaches a state in which an exempt activation, at a depth `d` that the reading of the
  excuse (`rd : Excuse`, `Excuse.Covers`) covers, never returns. Under the `direct` reading
  `d = k + 1`, the activation's direct callee; under the `transitive` reading any deeper one. The
  callee may already be running at `x`.
* `ActSilentDivAt k x₀`: the run from `x₀` reaches a state `x` in which the activation at depth
  `k` is live and owes progress, from which it never returns and no event is emitted, and which is
  not excused. That state may be any state of the activation, also one where it is suspended under
  a callee: events that the activation or its callees emitted before the silent part do not count
  as its progress; only the steps from that state on do.
* `ActSilentDiv x₀ := ∃ k, ActSilentDivAt k x₀`: some activation diverges silently. It is stated
  on the step sequence, since the run's value records no depths, and it implies silent divergence
  of the run (`ActSilentDiv.reachesSilentDiv`).

**Activations that owe a return** (docs: trace layer, "Activations that owe a return").
`NoReturn bad k x`: the activation at depth `k` does not return from `x`: the depth never falls
under `k` (events allowed, no excuse), or the run ends with a result that `bad` picks while the
activation is still live. The depth falling under `k`, by one pop or several, is a return, and so
is the end of the run with a result that `bad` does not pick: `bad` decides which results count as
a return. `ActNoReturn` says that the run reaches a state where a live activation owes a return and
does not return from it. `Returns` is the inductive form (`returns_iff`), and a return rules out
that the activation is silent forever above its depth at any of its states, so it needs no excuse
(`Returns.not_silentAbove_of_starAbove`). A proof that every activation that owes a return returns
rules out `ActNoReturn` (`not_actNoReturn_of_returns`).

**The per-activation rule** (`activation_ok`; docs: trace layer, "The per-activation rule"): from
an invariant and one measure on the activation's own steps, whose values may be ordered by any
well-founded relation (a lexicographic one with a component per loop, for instance), it proves
`FrameOK` at every state of the activation, its callees' included: if the activation is silent
forever above its depth there, it is excused. Each call site proves one premise, for a callee that
never returns and is silent after finitely many events, in one of three ways: the callee is never
silent forever above its depth (`callee_not_silentAbove`), which its progress gives, or the rule
for the callee when no activation is exempt (`not_silentAbove_of_frameOK_no_exempt`); the callee
is exempt (`callee_exempt`); or, under the transitive reading only, the callee is excused
(`callee_frameOK_transitive`). The premises are bundled in `ActivationPremises`, and the rule needs
`UpByOne`. `not_actSilentDiv_iff` glues per-activation results into `¬ ActSilentDiv`.

**Finding a silent cycle** (`detect`, sound and incomplete; docs: trace layer, "Finding a silent
cycle"): a state that recurs after silent steps in which the depth never falls under its own is a
silent divergence of its activation if that activation owes progress, under both readings
(`actSilentDiv_of_cycle`): every callee called inside the cycle returns, so nothing excuses it.
`detect` is a cycle search (`brent`) followed by a re-check, and `detect_sound` needs only the
re-check.

Everything here is stated on the step sequence, without the trace base `T`. What a silent
divergence of an activation implies for the run's value in `T`, a `div` of the events emitted
before the silent part (`run_eq_of_silentAbove`, `ActSilentDiv.run_div`), is in
`FVM.Core.Trace.Activation`.

**Credits.** The requirements follow two function attributes of LLVM, which require a function to
make progress and to return (LLVM's language reference, and its pull request 90510, which
clarifies the exemption), after C++'s forward-progress rule ([intro.progress]). The cycle search
is Brent's (1980) (docs: credits, "The trace layer"). Silent divergence of an activation as a
property of the step sequence, with the per-activation rule and the two readings of the excuse, is
FVM's own (docs: credits, "Original to FVM").
-/

namespace FVM

/-- **The reading of the excuse**: which deeper exempt activations that never return excuse an
activation that owes progress (docs: trace layer, "Excuses"). `direct`: only its direct callee,
so fewer activations are excused; `transitive`: any deeper exempt activation. -/
inductive Excuse where
  /-- Only the direct callee, one deeper (`d = k + 1`), can excuse. -/
  | direct
  /-- Any deeper activation can excuse (`k + 1 ≤ d`). -/
  | transitive
  deriving DecidableEq, Repr

namespace Excuse

/-- Whether an exempt activation at depth `d` excuses the activation at depth `k`. -/
def Covers : Excuse → Nat → Nat → Prop
  | .direct, k, d => d = k + 1
  | .transitive, k, d => k + 1 ≤ d

@[simp] theorem covers_direct (k d : Nat) : Covers .direct k d ↔ d = k + 1 := Iff.rfl
@[simp] theorem covers_transitive (k d : Nat) : Covers .transitive k d ↔ k + 1 ≤ d := Iff.rfl

/-- Under every reading, only strictly deeper activations excuse. -/
theorem Covers.lt {rd : Excuse} {k d : Nat} (h : rd.Covers k d) : k < d := by
  cases rd <;> simp at h <;> omega

/-- Under the direct reading, fewer callees excuse than under the transitive one. -/
theorem Covers.to_transitive {rd : Excuse} {k d : Nat} (h : rd.Covers k d) :
    Excuse.transitive.Covers k d := by
  cases rd <;> simp at h ⊢ <;> omega

/-- Both readings excuse the direct callee. -/
theorem covers_succ (rd : Excuse) (k : Nat) : rd.Covers k (k + 1) := by
  cases rd <;> simp

end Excuse

namespace TStep

variable {E S R : Type} (st : TStep E S R) (dep : S → Nat)

/-! ## Definitions -/

/-- **Silent forever above depth `k`**: every step from the state emits nothing, continues, and
lands at depth `≥ k`. The activation at depth `k` never returns and no event is emitted. -/
coinductive SilentAbove (k : Nat) : S → Prop where
  | next (s s' : S) : st s = ([], .inl s') → k ≤ dep s' → SilentAbove k s' → SilentAbove k s

/-- An infinite run, events allowed, in which the depth never falls under `k`. -/
coinductive DivAbove (k : Nat) : S → Prop where
  | next (s s' : S) (es : List E) : st s = (es, .inl s') → k ≤ dep s' → DivAbove k s' →
      DivAbove k s

/-- A finite run whose states after the first are all at depth `≥ k`: a stretch of the activation
at depth `k` (or of a callee above it). Built by `snoc`, so a run can be extended step by step. -/
inductive StarAbove (k : Nat) : S → List E → S → Prop where
  /-- No step: the empty stretch. -/
  | refl (x : S) : StarAbove k x [] x
  /-- A stretch extended by one step that continues at depth `≥ k`. -/
  | snoc (x y z : S) (t es : List E) : StarAbove k x t y → st y = (es, .inl z) → k ≤ dep z →
      StarAbove k x (t ++ es) z

/-- **The activation at depth `k` is excused** at `x`: the run from `x` reaches a state `y` in which
an exempt activation (`exempt d y`), at a depth `d` that the reading `rd` covers, never returns. -/
def Excused (exempt : Nat → S → Prop) (rd : Excuse) (k : Nat) (x : S) : Prop :=
  ∃ t y d, Star st x t y ∧ rd.Covers k d ∧ d ≤ dep y ∧ exempt d y ∧ DivAbove st dep d y

/-- **Silent divergence of the activation at depth `k`**: the run from `x₀` reaches a state `x` in
which the activation is live (`k ≤ dep x`; it may be suspended under a callee) and owes progress
(`owes k x`), from which it never returns and no event is emitted, and which is not excused. -/
def ActSilentDivAt (owes exempt : Nat → S → Prop) (rd : Excuse) (k : Nat) (x₀ : S) : Prop :=
  ∃ t x, Star st x₀ t x ∧ k ≤ dep x ∧ owes k x ∧ SilentAbove st dep k x ∧
    ¬ Excused st dep exempt rd k x

/-- **Silent divergence of an activation**: some activation diverges silently (`actSilentDiv_iff`
unfolds it). -/
def ActSilentDiv (owes exempt : Nat → S → Prop) (rd : Excuse) (x₀ : S) : Prop :=
  ∃ k, ActSilentDivAt st dep owes exempt rd k x₀

/-- What the per-activation rule proves at `x`: if the activation at depth `k` is silent forever
above its depth from `x`, it is excused. -/
def FrameOK (exempt : Nat → S → Prop) (rd : Excuse) (k : Nat) (x : S) : Prop :=
  SilentAbove st dep k x → Excused st dep exempt rd k x

/-- **The activation at depth `k` does not return from `x`**: the depth never falls under `k`
(events allowed, no excuse), or the run ends with a result that `bad` picks while the activation is
live. The depth falling under `k`, by one pop or several, is a return. -/
def NoReturn (bad : R → Prop) (k : Nat) (x : S) : Prop :=
  DivAbove st dep k x ∨ ∃ t y es r, StarAbove st dep k x t y ∧ st y = (es, .inr r) ∧ bad r

/-- **An activation that owes a return does not return**: the run reaches a state in which the
activation at some depth `k` is live and owes a return (`owesReturn k x`), and from which it does
not return. -/
def ActNoReturn (owesReturn : Nat → S → Prop) (bad : R → Prop) (x₀ : S) : Prop :=
  ∃ k t x, Star st x₀ t x ∧ k ≤ dep x ∧ owesReturn k x ∧ NoReturn st dep bad k x

/-- **The activation at depth `k` returns from `x`**, the inductive form of `¬ NoReturn`
(`returns_iff`): within finitely many steps, events allowed, the depth falls under `k`, or the run
ends with a result that `bad` does not pick. -/
inductive Returns (bad : R → Prop) (k : Nat) : S → Prop where
  /-- After the step, the depth falls under `k`. -/
  | pop (x x' : S) (es : List E) : st x = (es, .inl x') → dep x' < k → Returns bad k x
  /-- The step ends the run with a result that `bad` does not pick. -/
  | stop (x : S) (es : List E) (r : R) : st x = (es, .inr r) → ¬ bad r → Returns bad k x
  /-- The step stays at depth `≥ k`, and the activation returns from the new state. -/
  | next (x x' : S) (es : List E) : st x = (es, .inl x') → k ≤ dep x' → Returns bad k x' →
      Returns bad k x

/-- One step pushes at most one frame (it may pop several). -/
def UpByOne : Prop := ∀ x x' es, st x = (es, .inl x') → dep x' ≤ dep x + 1

/-! ## Basic facts -/

variable {st dep}

/-- Silent forever above a depth is silent forever (`SilentForever`). -/
theorem SilentAbove.silentForever {k : Nat} {x : S} (h : SilentAbove st dep k x) :
    SilentForever st x :=
  SilentForever.coinduct st (SilentAbove st dep k) (fun x h => by
    cases h with
    | next x x' hs _ h' => exact ⟨x', hs, h'⟩) x h

/-- Silent forever above `k` is an infinite run above `k`, events allowed. -/
theorem SilentAbove.divAbove {k : Nat} {x : S} (h : SilentAbove st dep k x) :
    DivAbove st dep k x :=
  DivAbove.coinduct st dep k (SilentAbove st dep k) (fun x h => by
    cases h with
    | next x x' hs hk h' => exact ⟨x', [], hs, hk, h'⟩) x h

/-- `SilentAbove` is antitone in the depth `k`. -/
theorem SilentAbove.mono {k k' : Nat} (hk : k' ≤ k) {x : S} (h : SilentAbove st dep k x) :
    SilentAbove st dep k' x :=
  SilentAbove.coinduct st dep k' (SilentAbove st dep k) (fun x h => by
    cases h with
    | next x x' hs hk' h' => exact ⟨x', hs, Nat.le_trans hk hk', h'⟩) x h

/-- The step from a state that is silent forever above `k`. -/
theorem SilentAbove.step {k : Nat} {x : S} (h : SilentAbove st dep k x) :
    ∃ x', st x = ([], .inl x') ∧ k ≤ dep x' ∧ SilentAbove st dep k x' := by
  cases h with
  | next _ x' hs hk h' => exact ⟨x', hs, hk, h'⟩

/-- The step of a run above `k`. -/
theorem DivAbove.step {k : Nat} {x : S} (h : DivAbove st dep k x) :
    ∃ x' es, st x = (es, .inl x') ∧ k ≤ dep x' ∧ DivAbove st dep k x' := by
  cases h with
  | next _ x' es hs hk h' => exact ⟨x', es, hs, hk, h'⟩

/-- The run is a function of the state: a step from `x` is *the* step from `x`. -/
theorem DivAbove.of_step {k : Nat} {x x' : S} {es : List E} (h : DivAbove st dep k x)
    (hs : st x = (es, .inl x')) : k ≤ dep x' ∧ DivAbove st dep k x' := by
  obtain ⟨x'', es', hs', hk, h'⟩ := h.step
  rw [hs] at hs'; cases hs'; exact ⟨hk, h'⟩

/-- An infinite run does not halt. -/
theorem DivAbove.not_halts {k : Nat} {x : S} {t : List E} {r : R} (h : DivAbove st dep k x) :
    ¬ Halts st x t r := fun hh => by
  induction hh with
  | ret s es r hs => obtain ⟨x', es', hs', -⟩ := h.step; rw [hs] at hs'; cases hs'
  | next s s' es t r hs _ ih => exact ih (h.of_step hs).2

/-- Invariants transfer along finite runs. -/
theorem Star.inv {Inv : S → Prop} (h : ∀ x x' es, Inv x → st x = (es, .inl x') → Inv x')
    {x y : S} {t : List E} (hs : Star st x t y) (hx : Inv x) : Inv y := by
  induction hs with
  | refl => exact hx
  | next s s' s'' es t hst _ ih => exact ih (h s s' es hx hst)

/-- The run is a function of the state: a silent step from `x` is *the* step from `x`. -/
theorem SilentAbove.of_step {k : Nat} {x x' : S} {es : List E} (h : SilentAbove st dep k x)
    (hs : st x = (es, .inl x')) : es = [] ∧ k ≤ dep x' ∧ SilentAbove st dep k x' := by
  obtain ⟨x'', hs', hk, h'⟩ := h.step
  rw [hs] at hs'; cases hs'; exact ⟨rfl, hk, h'⟩

/-- Silent forever above `k` stays so along any finite prefix. -/
theorem SilentAbove.star {k : Nat} {x y : S} {t : List E} (h : SilentAbove st dep k x)
    (hs : Star st x t y) : t = [] ∧ SilentAbove st dep k y := by
  induction hs with
  | refl => exact ⟨rfl, h⟩
  | next s s' s'' es t hst _ ih =>
    obtain ⟨rfl, -, h'⟩ := h.of_step hst
    obtain ⟨rfl, h''⟩ := ih h'
    exact ⟨rfl, h''⟩

/-- A halting run halts from every state it reaches, with the same result. -/
theorem Halts.of_star {x y : S} {t u : List E} {r : R} (hs : Star st x t y) (h : Halts st x u r) :
    ∃ u', Halts st y u' r := by
  induction hs generalizing u with
  | refl => exact ⟨u, h⟩
  | next s s' s'' es t hst _ ih =>
    cases h with
    | ret _ _ _ hs' => rw [hst] at hs'; cases hs'
    | next _ s₁ _ _ _ hs' h' => rw [hst] at hs'; cases hs'; exact ih h'

/-- The result of a halting run is the result of the step that ends it. -/
theorem Halts.eq_of_step {y : S} {u es : List E} {r r' : R} (h : Halts st y u r)
    (hs : st y = (es, .inr r')) : r = r' := by
  cases h with
  | ret _ _ _ hs' => rw [hs] at hs'; cases hs'; rfl
  | next _ _ _ _ _ hs' _ => rw [hs] at hs'; cases hs'

/-! ### Stretches above a depth -/

theorem StarAbove.star {k : Nat} {x z : S} {t : List E} (h : StarAbove st dep k x t z) :
    Star st x t z := by
  induction h with
  | refl => exact .refl _
  | snoc y z t es _ hs _ ih => exact ih.trans (Star.single hs)

/-- Invariants transfer along a stretch above `k`. -/
theorem StarAbove.inv {k : Nat} {Inv : S → Prop}
    (h : ∀ x x' es, Inv x → st x = (es, .inl x') → k ≤ dep x' → Inv x') {x x' : S}
    {t : List E} (hs : StarAbove st dep k x t x') (hx : Inv x) : Inv x' := by
  induction hs with
  | refl => exact hx
  | snoc y z t es _ hs hk ih => exact h y z es ih hs hk

/-- A stretch above `k` from a state at depth `≥ k` stays at depth `≥ k`. -/
theorem StarAbove.le_dep {k : Nat} {x z : S} {t : List E} (h : StarAbove st dep k x t z)
    (hx : k ≤ dep x) : k ≤ dep z := by
  cases h with
  | refl => exact hx
  | snoc _ _ _ _ _ _ hk => exact hk

theorem StarAbove.trans {k : Nat} {x y z : S} {t t' : List E} (h : StarAbove st dep k x t y)
    (h' : StarAbove st dep k y t' z) : StarAbove st dep k x (t ++ t') z := by
  induction h' with
  | refl => simpa using h
  | snoc y' z' t' es _ hs hk ih => rw [← List.append_assoc]; exact .snoc _ _ _ _ _ ih hs hk

/-- A stretch above `k` is one above any lower depth. -/
theorem StarAbove.mono {k k' : Nat} (hk : k' ≤ k) {x z : S} {t : List E}
    (h : StarAbove st dep k x t z) : StarAbove st dep k' x t z := by
  induction h with
  | refl => exact .refl _
  | snoc y z t es _ hs hk' ih => exact .snoc _ _ _ _ _ ih hs (Nat.le_trans hk hk')

/-- Extending a stretch at its start. -/
theorem StarAbove.cons {k : Nat} {x x' z : S} {es t : List E} (hs : st x = (es, .inl x'))
    (hk : k ≤ dep x') (h : StarAbove st dep k x' t z) : StarAbove st dep k x (es ++ t) z := by
  have h₁ : StarAbove st dep k x es x' := by simpa using StarAbove.snoc x x x' [] es (.refl x) hs hk
  exact h₁.trans h

/-- The first step of a stretch. -/
theorem StarAbove.head {k : Nat} {x z : S} {t : List E} (h : StarAbove st dep k x t z) :
    (z = x ∧ t = []) ∨ ∃ x' es t', st x = (es, .inl x') ∧ k ≤ dep x' ∧
      StarAbove st dep k x' t' z ∧ t = es ++ t' := by
  induction h with
  | refl => exact .inl ⟨rfl, rfl⟩
  | snoc y z t es _ hs hk ih =>
    rcases ih with ⟨rfl, rfl⟩ | ⟨x', es₀, t₀, hs₀, hk₀, h₀, rfl⟩
    · exact .inr ⟨z, es, [], hs, hk, .refl z, by simp⟩
    · exact .inr ⟨x', es₀, t₀ ++ es, hs₀, hk₀, .snoc _ _ _ _ _ h₀ hs hk, by simp⟩

/-- A finite run along which an invariant keeps the depth `≥ k` is a stretch above `k`. -/
theorem Star.starAbove {k : Nat} {Inv : S → Prop}
    (hinv : ∀ x x' es, Inv x → st x = (es, .inl x') → Inv x') (hdep : ∀ x, Inv x → k ≤ dep x)
    {x z : S} {t : List E} (hs : Star st x t z) (hx : Inv x) : StarAbove st dep k x t z := by
  induction hs with
  | refl => exact .refl _
  | next s s' s'' es t hst _ ih =>
    have hs' := hinv s s' es hx hst
    exact StarAbove.cons hst (hdep s' hs') (ih hs')

/-! ## Silent divergence of an activation -/

/-- Excused at a reached state is excused at the start: the excuse stays in reach going back. -/
theorem Excused.of_star {exempt : Nat → S → Prop} {rd : Excuse} {k : Nat} {x x' : S}
    {t : List E} (hs : Star st x t x') (hb : Excused st dep exempt rd k x') :
    Excused st dep exempt rd k x := by
  obtain ⟨t', y, d, hy, h1⟩ := hb
  exact ⟨t ++ t', y, d, hs.trans hy, h1⟩

/-- Excused under any reading is excused under the transitive reading. -/
theorem Excused.to_transitive {exempt : Nat → S → Prop} {rd : Excuse} {k : Nat} {x : S}
    (h : Excused st dep exempt rd k x) : Excused st dep exempt .transitive k x := by
  obtain ⟨t, y, d, h1, h2, h3⟩ := h
  exact ⟨t, y, d, h1, h2.to_transitive, h3⟩

/-- The more activations are exempt, the more are excused. -/
theorem Excused.mono_exempt {exempt exempt' : Nat → S → Prop} {rd : Excuse} {k : Nat} {x : S}
    (he : ∀ d y, exempt d y → exempt' d y) (h : Excused st dep exempt rd k x) :
    Excused st dep exempt' rd k x := by
  obtain ⟨t, y, d, hs, hc, hd, hn, hdiv⟩ := h
  exact ⟨t, y, d, hs, hc, hd, he d y hn, hdiv⟩

/-- `ActSilentDiv`, unfolded. -/
theorem actSilentDiv_iff {owes exempt : Nat → S → Prop} {rd : Excuse} {x₀ : S} :
    ActSilentDiv st dep owes exempt rd x₀ ↔ ∃ t x k, Star st x₀ t x ∧ k ≤ dep x ∧ owes k x ∧
      SilentAbove st dep k x ∧ ¬ Excused st dep exempt rd k x :=
  ⟨fun ⟨k, t, x, h⟩ => ⟨t, x, k, h⟩, fun ⟨t, x, k, h⟩ => ⟨k, t, x, h⟩⟩

/-- `ActSilentDiv`: some activation diverges silently. -/
theorem actSilentDiv_iff_at {owes exempt : Nat → S → Prop} {rd : Excuse} {x₀ : S} :
    ActSilentDiv st dep owes exempt rd x₀ ↔ ∃ k, ActSilentDivAt st dep owes exempt rd k x₀ := Iff.rfl

/-- **A silent divergence of an activation is a silent divergence of the run** (not conversely).
So every proof of `¬ ReachesSilentDiv` (the measure rule, a `wp` with divergence postcondition
`DivPost.total` or `DivPost.eventful`) rules out `ActSilentDiv`. -/
theorem ActSilentDiv.reachesSilentDiv {owes exempt : Nat → S → Prop} {rd : Excuse} {x₀ : S}
    (h : ActSilentDiv st dep owes exempt rd x₀) : ReachesSilentDiv st x₀ := by
  obtain ⟨_, t, x, hstar, -, -, hsil, -⟩ := h
  exact ⟨t, x, hstar, hsil.silentForever⟩

/-- When every activation owes progress and none is exempt, silent divergence of the activation at
depth 0, which stands for the whole run, is silent divergence of the run, under either reading of
the excuse. -/
theorem actSilentDivAt_zero_iff {rd : Excuse} {x₀ : S} :
    ActSilentDivAt st dep (fun _ _ => True) (fun _ _ => False) rd 0 x₀ ↔
      ReachesSilentDiv st x₀ := by
  constructor
  · intro ⟨t, x, hs, _, _, hsil, _⟩
    exact ⟨t, x, hs, hsil.silentForever⟩
  · intro ⟨t, x, hs, hsf⟩
    refine ⟨t, x, hs, Nat.zero_le _, trivial, ?_, ?_⟩
    · apply SilentAbove.coinduct st dep 0 (fun y => SilentForever st y) _ x hsf
      intro y hy
      cases hy with
      | next _ y' h h' => exact ⟨y', h, Nat.zero_le _, h'⟩
    · rintro ⟨_, _, _, _, _, _, hc, _⟩; exact hc

/-- **The transitive reading finds fewer silent divergences**: one under the transitive reading is
one under every reading, so a proof that there is none under the direct reading holds under
both. -/
theorem ActSilentDiv.of_transitive {owes exempt : Nat → S → Prop} {rd : Excuse} {x₀ : S}
    (h : ActSilentDiv st dep owes exempt .transitive x₀) :
    ActSilentDiv st dep owes exempt rd x₀ := by
  obtain ⟨k, t, x, h1, h2, h3, h4, h5⟩ := h
  exact ⟨k, t, x, h1, h2, h3, h4, fun hb => h5 hb.to_transitive⟩

/-- **No activation diverges silently iff `FrameOK` holds for every reachable live activation that
owes progress**: the glue between per-activation proofs and the whole run. -/
theorem not_actSilentDiv_iff {owes exempt : Nat → S → Prop} {rd : Excuse} {x₀ : S} :
    ¬ ActSilentDiv st dep owes exempt rd x₀ ↔
      ∀ t x k, Star st x₀ t x → k ≤ dep x → owes k x → FrameOK st dep exempt rd k x := by
  constructor
  · intro h t x k hs hk hm hsil
    exact Classical.byContradiction fun hb => h ⟨k, t, x, hs, hk, hm, hsil, hb⟩
  · rintro h ⟨k, t, x, hs, hk, hm, hsil, hb⟩
    exact hb (h t x k hs hk hm hsil)

/-- If no reachable live activation owes progress, none diverges silently. -/
theorem not_actSilentDiv_of_not_owes {owes exempt : Nat → S → Prop} {rd : Excuse} {x₀ : S}
    (h : ∀ t x k, Star st x₀ t x → k ≤ dep x → ¬ owes k x) :
    ¬ ActSilentDiv st dep owes exempt rd x₀ :=
  fun ⟨k, t, x, hs, hk, hm, _⟩ => h t x k hs hk hm

/-! ## Activations that owe a return -/

/-- `Returns` survives a step that stays in the activation (the step is deterministic). -/
theorem Returns.of_step {bad : R → Prop} {k : Nat} {x x' : S} {es : List E}
    (h : Returns st dep bad k x) (hs : st x = (es, .inl x')) (hk : k ≤ dep x') :
    Returns st dep bad k x' := by
  cases h with
  | pop _ y _ hs' hlt => rw [hs] at hs'; cases hs'; omega
  | stop _ _ _ hs' _ => rw [hs] at hs'; cases hs'
  | next _ y _ hs' _ h' => rw [hs] at hs'; cases hs'; exact h'

/-- `Returns` survives a stretch that stays in the activation. -/
theorem Returns.of_starAbove {bad : R → Prop} {k : Nat} {x u : S} {t : List E}
    (h : Returns st dep bad k x) (hs : StarAbove st dep k x t u) : Returns st dep bad k u := by
  induction hs with
  | refl => exact h
  | snoc y z t es _ hs hk ih => exact ih.of_step hs hk

/-- **An activation that returns does not fail to**: `Returns` rules out `NoReturn`. -/
theorem Returns.not_noReturn {bad : R → Prop} {k : Nat} {x : S} (h : Returns st dep bad k x) :
    ¬ NoReturn st dep bad k x := by
  induction h with
  | pop x x' es hs hlt =>
    rintro (hd | ⟨t, y, es', r, hy, hs', -⟩)
    · obtain ⟨hk, -⟩ := hd.of_step hs; omega
    · rcases hy.head with ⟨rfl, -⟩ | ⟨x'', es'', t', hs'', hk, -⟩
      · rw [hs] at hs'; cases hs'
      · rw [hs] at hs''; cases hs''; omega
  | stop x es r hs hnb =>
    rintro (hd | ⟨t, y, es', r', hy, hs', hb⟩)
    · obtain ⟨x', es', hs', -⟩ := hd.step; rw [hs] at hs'; cases hs'
    · rcases hy.head with ⟨rfl, -⟩ | ⟨x'', es'', t', hs'', -⟩
      · rw [hs] at hs'; cases hs'; exact hnb hb
      · rw [hs] at hs''; cases hs''
  | next x x' es hs hk _ ih =>
    rintro (hd | ⟨t, y, es', r, hy, hs', hb⟩)
    · exact ih (.inl (hd.of_step hs).2)
    · rcases hy.head with ⟨rfl, -⟩ | ⟨x'', es'', t', hs'', -, hy', -⟩
      · rw [hs] at hs'; cases hs'
      · rw [hs] at hs''; cases hs''; exact ih (.inr ⟨t', y, es', r, hy', hs', hb⟩)

/-- **`Returns` is the negation of `NoReturn`** (classical): an activation that does not fail to
return returns within finitely many steps. -/
theorem returns_iff {bad : R → Prop} {k : Nat} {x : S} :
    Returns st dep bad k x ↔ ¬ NoReturn st dep bad k x := by
  refine ⟨Returns.not_noReturn, fun hn => Classical.byContradiction fun hr => hn ?_⟩
  by_cases hh : ∃ t y es r, StarAbove st dep k x t y ∧ st y = (es, .inr r) ∧ bad r
  · exact .inr hh
  · refine .inl (DivAbove.coinduct st dep k
      (fun y => (∃ t, StarAbove st dep k x t y) ∧ ¬ Returns st dep bad k y) ?_ x
      ⟨⟨[], .refl x⟩, hr⟩)
    rintro y ⟨⟨t, hy⟩, hry⟩
    match hs : st y with
    | (es, .inr r) =>
      by_cases hb : bad r
      · exact absurd ⟨t, y, es, r, hy, hs, hb⟩ hh
      · exact absurd (.stop y es r hs hb) hry
    | (es, .inl y') =>
      by_cases hk : k ≤ dep y'
      · exact ⟨y', es, rfl, hk, ⟨t ++ es, .snoc _ _ _ _ _ hy hs hk⟩,
          fun h' => hry (.next y y' es hs hk h')⟩
      · exact absurd (.pop y y' es hs (by omega)) hry

/-- **A return rules out silence forever, per activation**: if the activation returns, no state
inside it (its own or a callee's) is silent forever above its depth, so it needs no excuse. -/
theorem Returns.not_silentAbove_of_starAbove {bad : R → Prop} {k : Nat} {x : S}
    (h : Returns st dep bad k x) : ∀ t u, StarAbove st dep k x t u → ¬ SilentAbove st dep k u :=
  fun _ _ hs hsil => (h.of_starAbove hs).not_noReturn (.inl hsil.divAbove)

/-- If no reachable live activation owes a return, none fails to return. -/
theorem not_actNoReturn_of_not_owesReturn {owesReturn : Nat → S → Prop} {bad : R → Prop} {x₀ : S}
    (h : ∀ t x k, Star st x₀ t x → k ≤ dep x → ¬ owesReturn k x) :
    ¬ ActNoReturn st dep owesReturn bad x₀ :=
  fun ⟨k, t, x, hs, hk, hw, _⟩ => h t x k hs hk hw

/-- **The per-activation route**: if every reachable live activation that owes a return returns,
none fails to return. -/
theorem not_actNoReturn_of_returns {owesReturn : Nat → S → Prop} {bad : R → Prop} {x₀ : S}
    (h : ∀ t x k, Star st x₀ t x → k ≤ dep x → owesReturn k x → Returns st dep bad k x) :
    ¬ ActNoReturn st dep owesReturn bad x₀ :=
  fun ⟨k, t, x, hs, hk, hw, hn⟩ => (h t x k hs hk hw).not_noReturn hn

/-- **The total-correctness route**: if the run halts with a result that `bad` does not pick, no
activation fails to return (ending with such a result is a return of every live activation). -/
theorem not_actNoReturn_of_halts {owesReturn : Nat → S → Prop} {bad : R → Prop} {x₀ : S}
    {t : List E} {r : R} (hh : Halts st x₀ t r) (hr : ¬ bad r) :
    ¬ ActNoReturn st dep owesReturn bad x₀ := by
  rintro ⟨k, t', x, hs, -, -, hd | ⟨t₁, y, es, r', hy, hs', hb⟩⟩
  · obtain ⟨u, hu⟩ := Halts.of_star hs hh
    exact hd.not_halts hu
  · obtain ⟨u, hu⟩ := Halts.of_star (hs.trans hy.star) hh
    exact hr (Halts.eq_of_step hu hs' ▸ hb)

/-! ## Two event steps that agree

Two event steps that agree on a set of states closed under their step (`AgreeOn`,
`FVM.Core.Trace.Step`) take the same steps from it, so every predicate of this module transfers
from a state of the set: silent divergence of an activation (`AgreeOn.actSilentDiv`) and an
activation that does not return (`AgreeOn.actNoReturn`). A bounded machine that agrees with the
unbounded one on the states the latter reaches has the same violations from its start. -/

section AgreeOn

variable {st₁ st₂ : TStep E S R} {P : S → Prop}

/-- Silent forever above `k` from a state of `P`, for `st₁`, is so for `st₂`. -/
theorem AgreeOn.silentAbove (h : AgreeOn st₁ st₂ P) {k : Nat} {x : S}
    (hs : SilentAbove st₁ dep k x) (hx : P x) : SilentAbove st₂ dep k x := by
  refine SilentAbove.coinduct st₂ dep k (fun x => P x ∧ SilentAbove st₁ dep k x) ?_ x
    ⟨hx, hs⟩
  rintro x ⟨hx, hs⟩
  obtain ⟨x', hst, hk, hs'⟩ := hs.step
  obtain ⟨hst', hx'⟩ := h.next hx hst
  exact ⟨x', hst', hk, hx', hs'⟩

/-- An infinite run above `k` from a state of `P`, for `st₁`, is one for `st₂`. -/
theorem AgreeOn.divAbove (h : AgreeOn st₁ st₂ P) {k : Nat} {x : S}
    (hs : DivAbove st₁ dep k x) (hx : P x) : DivAbove st₂ dep k x := by
  refine DivAbove.coinduct st₂ dep k (fun x => P x ∧ DivAbove st₁ dep k x) ?_ x ⟨hx, hs⟩
  rintro x ⟨hx, hs⟩
  obtain ⟨x', es, hst, hk, hs'⟩ := hs.step
  obtain ⟨hst', hx'⟩ := h.next hx hst
  exact ⟨x', es, hst', hk, hx', hs'⟩

/-- A stretch above `k` from a state of `P`, for `st₁`, is one for `st₂`, and ends in `P`. -/
theorem AgreeOn.starAbove (h : AgreeOn st₁ st₂ P) {k : Nat} {x y : S} {t : List E}
    (hs : StarAbove st₁ dep k x t y) (hx : P x) : StarAbove st₂ dep k x t y ∧ P y := by
  induction hs with
  | refl => exact ⟨.refl _, hx⟩
  | snoc y z t es _ hst hk ih =>
    obtain ⟨hs', hy⟩ := ih
    obtain ⟨hst', hz⟩ := h.next hy hst
    exact ⟨.snoc _ _ _ _ _ hs' hst' hk, hz⟩

/-- An excuse from a state of `P`, for `st₁`, is one for `st₂`. -/
theorem AgreeOn.excused (h : AgreeOn st₁ st₂ P) {exempt : Nat → S → Prop} {rd : Excuse}
    {k : Nat} {x : S} (hb : Excused st₁ dep exempt rd k x) (hx : P x) :
    Excused st₂ dep exempt rd k x := by
  obtain ⟨t, y, d, hs, hc, hd, hn, hdiv⟩ := hb
  obtain ⟨hs', hy⟩ := h.star hs hx
  exact ⟨t, y, d, hs', hc, hd, hn, h.divAbove hdiv hy⟩

/-- Silent divergence of the activation at depth `k` from a state of `P`, for `st₁`, is one for
`st₂`: its excuses, read backwards (`AgreeOn.symm`), are `st₁`'s. -/
theorem AgreeOn.actSilentDivAt (h : AgreeOn st₁ st₂ P) {owes exempt : Nat → S → Prop}
    {rd : Excuse} {k : Nat} {x₀ : S} (hv : ActSilentDivAt st₁ dep owes exempt rd k x₀)
    (hx : P x₀) : ActSilentDivAt st₂ dep owes exempt rd k x₀ := by
  obtain ⟨t, x, hs, hk, ho, hsil, hnb⟩ := hv
  obtain ⟨hs', hxP⟩ := h.star hs hx
  exact ⟨t, x, hs', hk, ho, h.silentAbove hsil hxP, fun hb => hnb (h.symm.excused hb hxP)⟩

/-- **Silent divergence of an activation transfers** from a state of `P`. -/
theorem AgreeOn.actSilentDiv (h : AgreeOn st₁ st₂ P) {owes exempt : Nat → S → Prop}
    {rd : Excuse} {x₀ : S} (hv : ActSilentDiv st₁ dep owes exempt rd x₀) (hx : P x₀) :
    ActSilentDiv st₂ dep owes exempt rd x₀ :=
  let ⟨k, hk⟩ := hv; ⟨k, h.actSilentDivAt hk hx⟩

/-- The activation at depth `k` does not return from a state of `P`, for `st₁`: nor for `st₂`. -/
theorem AgreeOn.noReturn (h : AgreeOn st₁ st₂ P) {bad : R → Prop} {k : Nat} {x : S}
    (hn : NoReturn st₁ dep bad k x) (hx : P x) : NoReturn st₂ dep bad k x := by
  rcases hn with hd | ⟨t, y, es, r, hs, hst, hr⟩
  · exact .inl (h.divAbove hd hx)
  · obtain ⟨hs', hy⟩ := h.starAbove hs hx
    exact .inr ⟨t, y, es, r, hs', (h y hy).1 ▸ hst, hr⟩

/-- **An activation that does not return transfers** from a state of `P`. -/
theorem AgreeOn.actNoReturn (h : AgreeOn st₁ st₂ P) {owesReturn : Nat → S → Prop}
    {bad : R → Prop} {x₀ : S} (hv : ActNoReturn st₁ dep owesReturn bad x₀) (hx : P x₀) :
    ActNoReturn st₂ dep owesReturn bad x₀ := by
  obtain ⟨k, t, x, hs, hk, ho, hn⟩ := hv
  obtain ⟨hs', hxP⟩ := h.star hs hx
  exact ⟨k, t, x, hs', hk, ho, h.noReturn hn hxP⟩

end AgreeOn

/-! ## The per-activation rule -/

variable (st dep)

/-- **Progress of the activation at depth `k`**, inductively: within finitely many silent steps
that stay at depth `≥ k`, the run emits an event, the depth falls under `k`, or the run ends. -/
inductive MakesProgress (k : Nat) : S → Prop where
  /-- The step emits an event. -/
  | ev (x : S) (es : List E) (r : S ⊕ R) : st x = (es, r) → es ≠ [] → MakesProgress k x
  /-- The silent step ends the run. -/
  | stop (x : S) (r : R) : st x = ([], .inr r) → MakesProgress k x
  /-- After the silent step, the depth falls under `k`. -/
  | pop (x x' : S) : st x = ([], .inl x') → dep x' < k → MakesProgress k x
  /-- The silent step stays at depth `≥ k`, and the activation makes progress from the new
  state. -/
  | silent (x x' : S) : st x = ([], .inl x') → k ≤ dep x' → MakesProgress k x' → MakesProgress k x

/-- **The premises of the per-activation rule** (`activation_ok`) for the activation at depth `k`,
with an invariant `Inv` of its own states (depth `k`) and a measure `μ : S → α` ordered by `r`:
* `inv`, `invCall`: own steps and call + return segments keep `Inv`, events allowed;
* `dec`, `decCall`: *silent* own steps and silent call + return segments decrease `μ`;
* `call`: when the callee of a call never returns and is silent after finitely many events (`t`),
  the activation is excused at the state `z` where the silent part starts. The callee is never
  silent forever above its depth (`callee_not_silentAbove`), or it is exempt (`callee_exempt`), or,
  under the transitive reading only, it is excused (`callee_frameOK_transitive`). -/
structure ActivationPremises {α : Type} (r : α → α → Prop) (exempt : Nat → S → Prop)
    (rd : Excuse) (k : Nat) (Inv : S → Prop) (μ : S → α) : Prop where
  /-- Own steps keep `Inv`. -/
  inv : ∀ x x' es, Inv x → dep x = k → st x = (es, .inl x') → dep x' = k → Inv x'
  /-- Silent own steps decrease `μ`. -/
  dec : ∀ x x', Inv x → dep x = k → st x = ([], .inl x') → dep x' = k → r (μ x') (μ x)
  /-- When the callee of a call is silent forever without returning, the activation is excused
  where the silent part starts. -/
  call : ∀ x y es t z, Inv x → dep x = k → st x = (es, .inl y) → dep y = k + 1 →
    StarAbove st dep (k + 1) y t z → SilentAbove st dep (k + 1) z → Excused st dep exempt rd k z
  /-- Call + return segments keep `Inv`. -/
  invCall : ∀ x y es t z es' z', Inv x → dep x = k → st x = (es, .inl y) → dep y = k + 1 →
    StarAbove st dep (k + 1) y t z → st z = (es', .inl z') → dep z' = k → Inv z'
  /-- Silent call + return segments decrease `μ`. -/
  decCall : ∀ x y z z', Inv x → dep x = k → st x = ([], .inl y) → dep y = k + 1 →
    StarAbove st dep (k + 1) y [] z → st z = ([], .inl z') → dep z' = k → r (μ z') (μ x)

variable {st dep}

/-- Progress rules out that the activation is silent forever above its depth. -/
theorem MakesProgress.not_silentAbove {k : Nat} {x : S} (h : MakesProgress st dep k x) :
    ¬ SilentAbove st dep k x := by
  induction h with
  | ev x es r hs hne =>
    intro hsil; obtain ⟨x', hs', -⟩ := hsil.step; rw [hs] at hs'; cases hs'; exact hne rfl
  | stop x r hs =>
    intro hsil; obtain ⟨x', hs', -⟩ := hsil.step; rw [hs] at hs'; cases hs'
  | pop x x' hs hlt =>
    intro hsil; obtain ⟨x'', hs', hk, -⟩ := hsil.step; rw [hs] at hs'; cases hs'; omega
  | silent x x' hs _ _ ih =>
    intro hsil; obtain ⟨x'', hs', -, hsil'⟩ := hsil.step; rw [hs] at hs'; cases hs'; exact ih hsil'

/-- The converse: an activation that never makes progress from `x` is silent forever above its
depth. Its next step emits nothing, does not end the run and does not fall under `k`, and the same
holds from the state it reaches. This is why the definitions state the lack of progress as
`SilentAbove`. -/
theorem silentAbove_of_not_makesProgress {k : Nat} :
    ∀ x, ¬ MakesProgress st dep k x → SilentAbove st dep k x := by
  intro x hx
  apply SilentAbove.coinduct st dep k (fun y => ¬ MakesProgress st dep k y) _ x hx
  intro y hy
  match h : st y with
  | (e :: es, r) => exact absurd (MakesProgress.ev y (e :: es) r h (by simp)) hy
  | ([], .inr r) => exact absurd (MakesProgress.stop y r h) hy
  | ([], .inl y') =>
    by_cases hk : k ≤ dep y'
    · exact ⟨y', rfl, hk, fun hp => hy (MakesProgress.silent y y' h hk hp)⟩
    · exact absurd (MakesProgress.pop y y' h (by omega)) hy

/-- **A run either stays above `k + 1` or comes back to depth `k` silently** (classical: the run
comes back to depth `k` or it does not): from `y`, silent forever above `k`, the run stays above
`k + 1` forever (the callee never returns), or comes back to depth `k` after a silent stretch above
`k + 1`. -/
theorem stay_or_exit {k : Nat} {y : S} (h : SilentAbove st dep k y) :
    SilentAbove st dep (k + 1) y ∨ ∃ z z', StarAbove st dep (k + 1) y [] z ∧
      st z = ([], .inl z') ∧ dep z' = k ∧ SilentAbove st dep k z' := by
  by_cases hno : ∃ z z', StarAbove st dep (k + 1) y [] z ∧
      st z = ([], .inl z') ∧ dep z' = k ∧ SilentAbove st dep k z'
  · exact .inr hno
  · left
    refine SilentAbove.coinduct st dep (k + 1)
      (fun u => SilentAbove st dep k u ∧ StarAbove st dep (k + 1) y [] u) ?_ y ⟨h, .refl y⟩
    rintro u ⟨hu, hst⟩
    obtain ⟨u', hs, hk, hu'⟩ := hu.step
    by_cases hd : k + 1 ≤ dep u'
    · exact ⟨u', hs, hd, hu', by simpa using StarAbove.snoc y u u' [] [] hst hs hd⟩
    · exact absurd ⟨u, u', hst, hs, by omega, hu'⟩ hno

/-- **Composition, measure half.** For the activation at depth `k`, given `UpByOne`: silent own
steps keep `Inv` and decrease `μ`; where a silent call's callee never returns, the activation is
excused where the silent part starts (`hcall`); a silent call + return segment keeps `Inv` and
decreases `μ`. Then `FrameOK` holds at every own state of the activation that satisfies `Inv`,
under either reading of the excuse. -/
theorem frameOK_compose {α : Type} {r : α → α → Prop} (wf : WellFounded r)
    {exempt : Nat → S → Prop} {rd : Excuse} (k : Nat) (Inv : S → Prop) (μ : S → α)
    (hup : UpByOne st dep)
    (hown : ∀ x x', Inv x → dep x = k → st x = ([], .inl x') → dep x' = k →
      Inv x' ∧ r (μ x') (μ x))
    (hcall : ∀ x y, Inv x → dep x = k → st x = ([], .inl y) → dep y = k + 1 →
      SilentAbove st dep (k + 1) y → Excused st dep exempt rd k y)
    (hret : ∀ x y z z', Inv x → dep x = k → st x = ([], .inl y) → dep y = k + 1 →
      StarAbove st dep (k + 1) y [] z → st z = ([], .inl z') → dep z' = k →
      Inv z' ∧ r (μ z') (μ x)) :
    ∀ x, Inv x → dep x = k → FrameOK st dep exempt rd k x := by
  have main : ∀ a x, μ x = a → Inv x → dep x = k → FrameOK st dep exempt rd k x := by
    intro a
    induction a using wf.induction with
    | _ a ih =>
      intro x hμ hI hk hsil
      obtain ⟨x', hs, hk', hsil'⟩ := hsil.step
      have hle := hup x x' [] hs
      by_cases hd : dep x' = k
      · obtain ⟨hI', hlt⟩ := hown x x' hI hk hs hd
        exact Excused.of_star (Star.single hs) (ih (μ x') (hμ ▸ hlt) x' rfl hI' hd hsil')
      · have hd' : dep x' = k + 1 := by omega
        rcases stay_or_exit hsil' with hst | ⟨z, z', hz, hs', hdz, hsil''⟩
        · exact Excused.of_star (Star.single hs) (hcall x x' hI hk hs hd' hst)
        · obtain ⟨hI', hlt⟩ := hret x x' z z' hI hk hs hd' hz hs' hdz
          have hb := ih (μ z') (hμ ▸ hlt) z' rfl hI' hdz hsil''
          exact Excused.of_star ((Star.single hs).trans (hz.star.trans (Star.single hs'))) hb
  exact fun x => main _ x rfl

/-- **A stretch of the activation ends in an own state or inside a callee**: given `UpByOne` and
preservation of `Inv` by own steps and by call + return segments (events allowed in both), every
state reached
within the activation is an own state (depth `k`) satisfying `Inv`, or lies above a call made from
such a state. -/
theorem own_or_callee (k : Nat) (Inv : S → Prop) (hup : UpByOne st dep)
    (hinv : ∀ x x' es, Inv x → dep x = k → st x = (es, .inl x') → dep x' = k → Inv x')
    (hinvCall : ∀ x y es t z es' z', Inv x → dep x = k → st x = (es, .inl y) →
      dep y = k + 1 → StarAbove st dep (k + 1) y t z → st z = (es', .inl z') →
      dep z' = k → Inv z')
    {x₀ : S} (h₀ : Inv x₀) (hk₀ : dep x₀ = k) {t : List E} {u : S}
    (h : StarAbove st dep k x₀ t u) : (dep u = k ∧ Inv u) ∨
      (k + 1 ≤ dep u ∧ ∃ x y es t', Inv x ∧ dep x = k ∧ st x = (es, .inl y) ∧
        dep y = k + 1 ∧ StarAbove st dep (k + 1) y t' u) := by
  induction h with
  | refl => exact .inl ⟨hk₀, h₀⟩
  | snoc y z t es _ hs hkz ih =>
    have hle := hup y z es hs
    rcases ih with ⟨hdy, hIy⟩ | ⟨hdy, x, y0, es0, t0, hIx, hdx, hsx, hdy0, hst⟩
    · by_cases hdz : dep z = k
      · exact .inl ⟨hdz, hinv y z es hIy hdy hs hdz⟩
      · exact .inr ⟨by omega, y, z, es, [], hIy, hdy, hs, by omega, .refl z⟩
    · by_cases hdz : k + 1 ≤ dep z
      · exact .inr ⟨hdz, x, y0, es0, t0 ++ es, hIx, hdx, hsx, hdy0, .snoc _ _ _ _ _ hst hs hdz⟩
      · exact .inl ⟨by omega, hinvCall x y0 es0 t0 y es z hIx hdx hsx hdy0 hst hs (by omega)⟩

/-- **Composition, invariant half**: `Inv` holds at every own state (depth `k`) reachable within
the activation. -/
theorem own_inv (k : Nat) (Inv : S → Prop) (hup : UpByOne st dep)
    (hinv : ∀ x x' es, Inv x → dep x = k → st x = (es, .inl x') → dep x' = k → Inv x')
    (hinvCall : ∀ x y es t z es' z', Inv x → dep x = k → st x = (es, .inl y) →
      dep y = k + 1 → StarAbove st dep (k + 1) y t z → st z = (es', .inl z') →
      dep z' = k → Inv z')
    {x₀ : S} (h₀ : Inv x₀) (hk₀ : dep x₀ = k) :
    ∀ {t u}, StarAbove st dep k x₀ t u → dep u = k → Inv u := fun h hu => by
  rcases own_or_callee k Inv hup hinv hinvCall h₀ hk₀ h with ⟨_, hI⟩ | ⟨hd, _⟩
  · exact hI
  · omega

/-- **The per-activation rule**: given `UpByOne` and its premises (`ActivationPremises`), `FrameOK`
holds at every state reached within the activation at depth `k` from an own state that meets `Inv`,
its own or a callee's above it. A callee state is
covered by the premise `call` when the callee never returns, and otherwise by the own state the
callee returns to. -/
theorem activation_ok {α : Type} {r : α → α → Prop} (wf : WellFounded r)
    {exempt : Nat → S → Prop} {rd : Excuse} {k : Nat} {Inv : S → Prop} {μ : S → α}
    (hup : UpByOne st dep) (hc : ActivationPremises st dep r exempt rd k Inv μ)
    {x₀ : S} (h₀ : Inv x₀) (hk₀ : dep x₀ = k) :
    ∀ t u, StarAbove st dep k x₀ t u → FrameOK st dep exempt rd k u := by
  have hown : ∀ z, Inv z → dep z = k → FrameOK st dep exempt rd k z :=
    frameOK_compose wf k Inv μ hup
      (fun x x' hI hk hs hd => ⟨hc.inv x x' [] hI hk hs hd, hc.dec x x' hI hk hs hd⟩)
      (fun x y hI hk hs hd hsil => hc.call x y [] [] y hI hk hs hd (.refl y) hsil)
      (fun x y z z' hI hk hs hd hz hs' hdz =>
        ⟨hc.invCall x y [] [] z [] z' hI hk hs hd hz hs' hdz,
          hc.decCall x y z z' hI hk hs hd hz hs' hdz⟩)
  intro t u hu hsil
  rcases own_or_callee k Inv hup hc.inv hc.invCall h₀ hk₀ hu with
    ⟨hd, hI⟩ | ⟨-, x, y, es, t', hI, hk, hs, hdy, hst⟩
  · exact hown u hI hd hsil
  · rcases stay_or_exit hsil with hst' | ⟨z, z', hz, hs', hdz, hsil'⟩
    · exact hc.call x y es t' u hI hk hs hdy hst hst'
    · have hI' : Inv z' := hc.invCall x y es _ z [] z' hI hk hs hdy (hst.trans hz) hs' hdz
      exact Excused.of_star (hz.star.trans (Star.single hs')) (hown z' hI' hdz hsil')

/-- `activation_ok` with a `Nat` measure. -/
theorem activation_ok_nat {exempt : Nat → S → Prop} {rd : Excuse} {k : Nat} {Inv : S → Prop}
    {μ : S → Nat} (hup : UpByOne st dep) (hc : ActivationPremises st dep (· < ·) exempt rd k Inv μ)
    {x₀ : S} (h₀ : Inv x₀) (hk₀ : dep x₀ = k) :
    ∀ t u, StarAbove st dep k x₀ t u → FrameOK st dep exempt rd k u :=
  activation_ok Nat.lt_wfRel.wf hup hc h₀ hk₀

/-! ### The premise of a call -/

/-- **An exempt callee** (both readings): the direct callee, at depth `k + 1` in the state `z`
where the silent part starts, is exempt and never returns, so it excuses the caller. -/
theorem callee_exempt {exempt : Nat → S → Prop} {rd : Excuse} {k : Nat} {z : S}
    (hc : exempt (k + 1) z) (hd : k + 1 ≤ dep z) (hs : SilentAbove st dep (k + 1) z) :
    Excused st dep exempt rd k z :=
  ⟨[], z, k + 1, .refl z, rd.covers_succ k, hd, hc, hs.divAbove⟩

/-- **The callee is never silent forever above its depth** (both readings), so the case does not
arise. The callee's progress gives this (`MakesProgress.not_silentAbove`), and so does the rule for
the callee when no activation is exempt (`not_silentAbove_of_frameOK_no_exempt`). -/
theorem callee_not_silentAbove {exempt : Nat → S → Prop} {rd : Excuse} {k : Nat} {z : S}
    (hp : ¬ SilentAbove st dep (k + 1) z) (hs : SilentAbove st dep (k + 1) z) :
    Excused st dep exempt rd k z := absurd hs hp

/-- **An excused callee** (transitive reading only): what excuses the callee at depth `k + 1` also
excuses its caller at depth `k`, so the callee's own `FrameOK` gives the premise. -/
theorem callee_frameOK_transitive {exempt : Nat → S → Prop} {k : Nat} {z : S}
    (hok : FrameOK st dep exempt .transitive (k + 1) z)
    (hs : SilentAbove st dep (k + 1) z) : Excused st dep exempt .transitive k z := by
  obtain ⟨t, y, d, hy, hd, h⟩ := hok hs
  exact ⟨t, y, d, hy, by simp at hd ⊢; omega, h⟩

/-- With no exempt activation, `FrameOK` says that the activation is not silent forever above its
depth: the premise of `callee_not_silentAbove` is proved by the same `activation_ok`. -/
theorem not_silentAbove_of_frameOK_no_exempt {rd : Excuse} {k : Nat} {x : S}
    (h : FrameOK st dep (fun _ _ => False) rd k x) : ¬ SilentAbove st dep k x := fun hs => by
  obtain ⟨_, _, _, _, _, _, hc, _⟩ := h hs
  exact hc

/-! ## Finding a silent cycle -/

variable (st dep)

/-! ### Silent iteration above a depth -/

/-- One silent step, if the step emits nothing and continues. -/
def silentNext (s : S) : Option S :=
  match st s with
  | ([], .inl s') => some s'
  | _ => none

/-- **`n` silent steps from `s`, each landing at depth `≥ k`**; `none` if a step emits, ends the
run, or lands at a depth under `k`. Executable. -/
def silentAbove? (k : Nat) : Nat → S → Option S
  | 0, s => some s
  | n + 1, s => (silentNext st s).bind fun s' => if k ≤ dep s' then silentAbove? k n s' else none

variable {st dep}

theorem silentNext_eq_some {s s' : S} : silentNext st s = some s' ↔ st s = ([], .inl s') := by
  unfold silentNext
  match st s with
  | ([], .inl _) => simp
  | ([], .inr _) => simp
  | (_ :: _, _) => simp

@[simp] theorem silentAbove?_zero (k : Nat) (s : S) : silentAbove? st dep k 0 s = some s := rfl

theorem silentAbove?_succ {k n : Nat} {s w : S} :
    silentAbove? st dep k (n + 1) s = some w ↔
      ∃ s', st s = ([], .inl s') ∧ k ≤ dep s' ∧ silentAbove? st dep k n s' = some w := by
  simp only [silentAbove?, Option.bind_eq_some_iff, silentNext_eq_some]
  constructor
  · rintro ⟨s', hs, h⟩
    split at h
    · exact ⟨s', hs, by assumption, h⟩
    · cases h
  · rintro ⟨s', hs, hk, h⟩
    exact ⟨s', hs, by simp [hk, h]⟩

/-- Silent iteration composes. -/
theorem silentAbove?_add {k : Nat} (a b : Nat) (s : S) :
    silentAbove? st dep k (a + b) s = (silentAbove? st dep k a s).bind (silentAbove? st dep k b) := by
  induction a generalizing s with
  | zero => simp
  | succ a ih =>
    rw [Nat.add_right_comm, silentAbove?, silentAbove?, Option.bind_assoc]
    congr 1; funext s'
    split <;> simp [ih]

/-- Silent iteration is a silent finite run. -/
theorem star_of_silentAbove? {k : Nat} : ∀ {n : Nat} {s w : S},
    silentAbove? st dep k n s = some w → Star st s [] w
  | 0, s, w, h => by cases h; exact .refl s
  | n + 1, s, w, h => by
    obtain ⟨s', hs, -, h'⟩ := silentAbove?_succ.mp h
    simpa using Star.next s s' w [] [] hs (star_of_silentAbove? h')

/-! ### Cycles -/

/-- **A silent lasso above `k` makes `x` silent forever above `k`**: `i` silent steps from `x` reach
`y`, which recurs after `n > 0` more, every state landing at depth `≥ k`. -/
theorem silentAbove_of_lasso {k i n : Nat} {x y : S} (h₁ : silentAbove? st dep k i x = some y)
    (hn : 0 < n) (h₂ : silentAbove? st dep k n y = some y) : SilentAbove st dep k x := by
  refine SilentAbove.coinduct st dep k (fun z => ∃ m, silentAbove? st dep k m z = some y) ?_ x
    ⟨i, h₁⟩
  rintro z ⟨m, hz⟩
  cases m with
  | zero =>
    simp only [silentAbove?_zero, Option.some.injEq] at hz; subst hz
    obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    obtain ⟨z', hs, hk, h'⟩ := silentAbove?_succ.mp h₂
    exact ⟨z', hs, hk, n, h'⟩
  | succ m =>
    obtain ⟨z', hs, hk, h'⟩ := silentAbove?_succ.mp hz
    exact ⟨z', hs, hk, m, h'⟩

/-- **A silent cycle above `k` through `y` makes `y` silent forever above `k`.** -/
theorem silentAbove_of_cycle {k n : Nat} {y : S} (hn : 0 < n)
    (h : silentAbove? st dep k n y = some y) : SilentAbove st dep k y :=
  silentAbove_of_lasso (i := 0) rfl hn h

/-- **A silent cycle is silent forever**, depths ignored (depth `0`). -/
theorem silentForever_of_cycle {n : Nat} {y : S} (hn : 0 < n)
    (h : silentAbove? st dep 0 n y = some y) : SilentForever st y :=
  (silentAbove_of_cycle hn h).silentForever

/-- Since the step is deterministic, from a state that gets back silently above `k` to `y`, a state
that recurs, every reachable state is reached silently and gets back to `y` too. -/
theorem Star.recurs_of_cycle {k n : Nat} {y : S} (hn : 0 < n)
    (hcyc : silentAbove? st dep k n y = some y) :
    ∀ {s t z}, (∃ m, 0 < m ∧ silentAbove? st dep k m s = some y) → Star st s t z →
      t = [] ∧ ∃ m, 0 < m ∧ silentAbove? st dep k m z = some y := by
  intro s t z hs hstar
  induction hstar with
  | refl s => exact ⟨rfl, hs⟩
  | next s s' s'' es t hst _ ih =>
    obtain ⟨m, hm, hsm⟩ := hs
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    obtain ⟨s₁, hs₁, -, h₁⟩ := silentAbove?_succ.mp hsm
    rw [hst] at hs₁; cases hs₁
    have : ∃ m, 0 < m ∧ silentAbove? st dep k m s' = some y := by
      cases m with
      | zero => cases h₁; exact ⟨n, hn, hcyc⟩
      | succ m => exact ⟨m + 1, by omega, h₁⟩
    obtain ⟨rfl, h⟩ := ih this
    exact ⟨rfl, h⟩

/-- A run in which the depth never falls under `k'` cannot reach, by a nonempty silent stretch, a
state at a depth under `k'`. -/
theorem DivAbove.le_of_silentAbove? {k k' : Nat} : ∀ {m : Nat} {z w : S},
    DivAbove st dep k' z → silentAbove? st dep k m z = some w → 0 < m → k' ≤ dep w
  | 0, _, _, _, _, hm => absurd hm (Nat.lt_irrefl 0)
  | m + 1, z, w, hd, h, _ => by
    obtain ⟨z', hs, -, h'⟩ := silentAbove?_succ.mp h
    obtain ⟨z'', es, hs', hk, hd'⟩ := hd.step
    rw [hs] at hs'; cases hs'
    cases m with
    | zero => cases h'; exact hk
    | succ m => exact DivAbove.le_of_silentAbove? hd' h' (by omega)

/-- **Nothing excuses an activation that comes back to its depth**: on a silent cycle through `y`
above `y`'s depth, every callee called inside the cycle returns, so no callee that never returns
excuses the activation, under both readings of the excuse. -/
theorem not_excused_of_cycle {exempt : Nat → S → Prop} {rd : Excuse} {n : Nat} {y : S}
    (hn : 0 < n) (hcyc : silentAbove? st dep (dep y) n y = some y) :
    ¬ Excused st dep exempt rd (dep y) y := by
  rintro ⟨t', z, d, hz, hcov, -, -, hdiv⟩
  obtain ⟨-, m, hm, hzy⟩ := Star.recurs_of_cycle hn hcyc ⟨n, hn, hcyc⟩ hz
  have h₁ := hdiv.le_of_silentAbove? hzy hm
  have h₂ := hcov.lt
  omega

/-- **A silent cycle in an activation that owes progress is a silent divergence of it**, under
both readings of the excuse: a reachable state `y` of an activation that owes progress, which
recurs after `n > 0` silent steps in which the depth never falls under its own. Every callee
called inside the cycle returns (the cycle comes back to `y`'s depth), so nothing excuses the
activation (`not_excused_of_cycle`). -/
theorem actSilentDiv_of_cycle {owes exempt : Nat → S → Prop} {rd : Excuse} {x₀ y : S}
    {t : List E} {n : Nat} (hreach : Star st x₀ t y) (howes : owes (dep y) y) (hn : 0 < n)
    (hcyc : silentAbove? st dep (dep y) n y = some y) :
    ActSilentDiv st dep owes exempt rd x₀ :=
  ⟨dep y, t, y, hreach, Nat.le_refl _, howes, silentAbove_of_cycle hn hcyc,
    not_excused_of_cycle hn hcyc⟩

/-! ### The executable search -/

variable (st dep) [DecidableEq S]

/-- A cycle search over silent steps, by powers of two (`go fuel power lam tort i hare`: `hare` is
`lam` silent steps after `tort`, which is `i` silent steps after the start): `some (i, lam)` when
`tort` recurs after `lam ≥ 1` steps. Gives up after `fuel` steps or at a step that is not
silent. -/
def brent (x : S) (fuel : Nat) : Option (Nat × Nat) :=
  (silentNext st x).bind (go fuel 1 1 x 0)
where
  go : Nat → Nat → Nat → S → Nat → S → Option (Nat × Nat)
    | 0, _, _, _, _, _ => none
    | fuel + 1, power, lam, tort, i, hare =>
      if tort = hare then some (i, lam) else
      let (power, lam, tort, i) :=
        if power = lam then (power * 2, 0, hare, i + lam) else (power, lam, tort, i)
      (silentNext st hare).bind (go fuel power (lam + 1) tort i)

/-- The states from which the first `n` steps from `s` start, the start included, stopping at the
first step that is not silent. -/
def silentStates : Nat → S → List S
  | 0, _ => []
  | n + 1, s => s :: ((silentNext st s).map (silentStates n)).getD []

/-- **The re-check**: `lead` silent steps from `x` reach a state `y` whose activation at its own
depth owes progress and which recurs after `n > 0` silent steps above that depth. -/
def cycleOK (owes : Nat → S → Bool) (x : S) (lead n : Nat) : Bool :=
  match silentAbove? st dep 0 lead x with
  | some y => 0 < n && owes (dep y) y && silentAbove? st dep (dep y) n y == some y
  | none => false

/-- **The search**: `brent` from `x`; on the cycle found, the first state at the cycle's
shallowest depth whose activation owes progress; then the re-check. `some (lead, n)` is a
certificate (`detect_sound`). -/
def detect (owes : Nat → S → Bool) (x : S) (fuel : Nat) : Option (Nat × Nat) :=
  (brent st x fuel).bind fun (i, n) =>
    let cyc := silentStates st n ((silentAbove? st dep 0 i x).getD x)
    let d := (cyc.map dep).foldl min (cyc.headD x |> dep)
    let j := cyc.findIdx fun s => dep s == d && owes (dep s) s
    if cycleOK st dep owes x (i + j) n then some (i + j, n) else none

variable {st dep}

/-- The re-check is all the soundness needs. -/
theorem cycleOK_sound {owes : Nat → S → Bool} {x : S} {lead n : Nat}
    (h : cycleOK st dep owes x lead n = true) :
    ∃ y, Star st x [] y ∧ owes (dep y) y = true ∧ 0 < n ∧
      silentAbove? st dep (dep y) n y = some y := by
  unfold cycleOK at h
  split at h
  · rename_i y hy
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    exact ⟨y, star_of_silentAbove? hy, h.1.2, h.1.1, h.2⟩
  · cases h

theorem detect_cycleOK {owes : Nat → S → Bool} {x : S} {fuel lead n : Nat}
    (h : detect st dep owes x fuel = some (lead, n)) : cycleOK st dep owes x lead n = true := by
  unfold detect at h
  simp only [Option.bind_eq_some_iff] at h
  obtain ⟨⟨i, n'⟩, -, h⟩ := h
  split at h
  · cases h; assumption
  · cases h

/-- **Soundness of `detect`**: a hit is a silent divergence of an activation, from any state that
reaches the start, under both readings of the excuse. -/
theorem detect_sound {owes : Nat → S → Bool} {exempt : Nat → S → Prop} {rd : Excuse}
    {x₀ x : S} {t : List E} {fuel : Nat} {w : Nat × Nat} (hreach : Star st x₀ t x)
    (h : detect st dep owes x fuel = some w) :
    ActSilentDiv st dep (owes · · = true) exempt rd x₀ := by
  obtain ⟨y, hy, howes, hn, hcyc⟩ := cycleOK_sound (detect_cycleOK h)
  exact actSilentDiv_of_cycle (hreach.trans hy) howes hn hcyc

end TStep

end FVM
