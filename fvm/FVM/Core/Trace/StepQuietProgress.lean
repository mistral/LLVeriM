import FVM.Core.Trace.StepActivation

/-!
# Steps that count as progress though they emit nothing

Progress of an activation (`MakesProgress`, `FVM.Core.Trace.StepActivation`) is an event, a
return or the end of the run: an activation that runs forever without emitting lacks it, whatever
its steps do. A language may count some steps that emit nothing as progress too, such as an access
through which another thread may synchronise with this one: `prog s` says that the step from the
state `s` is one (docs: trace layer, "Silent divergence of an activation").

* `QuietAbove prog k x`, *quiet forever above* depth `k`: from `x` the run is silent forever above
  `k` (`SilentAbove`), and no state it reaches takes a step of `prog`. The step is a function, so
  the states it reaches are those of the silent run.
* `ActQuietDivAt`, `ActQuietDiv`: the silent divergence of an activation (`ActSilentDivAt`,
  `ActSilentDiv`) with `QuietAbove` in place of `SilentAbove`, the *quiet divergence* of an
  activation. With no step of `prog` it is the silent divergence (`actQuietDiv_bot_iff`).
* **Every quiet divergence is a silent divergence** (`ActQuietDiv.actSilentDiv`), so each proof
  that excludes the silent divergence of activations (the per-activation rule, or a proof that the
  run never diverges silently, such as the measure rule) excludes it too.
* **Readings.** The more steps count, the fewer quiet divergences (`ActQuietDiv.anti`). Where a
  language's definition leaves open which steps count, the quiet divergences that every reading
  finds are those of a reading that counts the steps of all the others. One under the transitive
  reading of the excuse is one under both (`ActQuietDiv.of_transitive`).
* **Requirements on a region of an activation**, such as one of its loops: `stay k x y` says that
  the requirement owed at `x` by the activation at depth `k` still binds at `y`, the *region* of
  the requirement. `QuietIn prog stay k x` is a quiet run that stays in the region, and
  `ActQuietDivInAt`, `ActQuietDivIn` the quiet divergence of an activation in the region of its
  requirement. With the whole activation as the region it is the quiet divergence
  (`actQuietDivIn_top_iff`), and it is always one (`ActQuietDivIn.actQuietDiv`). The wider the
  region and the fewer activations exempt, the more of them (`ActQuietDivIn.mono_stay`,
  `ActQuietDivIn.mono_exempt`). A quiet cycle that stays in the region is one
  (`actQuietDivIn_of_cycle`).
* **Finding a quiet cycle** (sound and incomplete, as `detect`): `quietStates prog n y` checks the
  `n` states of a silent cycle through `y` (`silentStates`), and `cycleQuiet` the cycle that
  `cycleOK` checks; a silent cycle that passes, in an activation that owes progress, is a quiet
  divergence under both readings (`actQuietDiv_of_cycle`, `actQuietDiv_of_cycleOK`).
* **Two event steps that agree** on a set of states closed under their steps (`AgreeOn`) have the
  same quiet runs and quiet divergences from a state of the set (`AgreeOn.quietAbove`,
  `AgreeOn.actQuietDiv`).

No definition or theorem here mentions the trace base `T`.

**Credits.** Steps that emit nothing and still count as progress follow C++'s forward-progress rule
([intro.progress]), which counts, besides I/O, volatile accesses and atomic and synchronisation
operations other than atomic modify-writes. Requirements on a region of an activation follow C's
rule for iteration statements (C11 §6.8.5, paragraph 6) and LLVM's loop metadata
`llvm.loop.mustprogress`, which require one loop to make progress (docs: credits, "The trace
layer").
-/

namespace FVM

namespace TStep

variable {E S R : Type} (st : TStep E S R) (dep : S → Nat)

/-! ## Definitions -/

/-- **Quiet forever above depth `k`**: from `x` the run is silent forever and never falls under `k`
(`SilentAbove`), and no state it reaches takes a step of `prog`, the steps that the language counts
as progress though they emit nothing. -/
def QuietAbove (prog : S → Prop) (k : Nat) (x : S) : Prop :=
  SilentAbove st dep k x ∧ ∀ t y, Star st x t y → ¬ prog y

/-- **Quiet divergence of the activation at depth `k`**: `ActSilentDivAt` with a quiet run
(`QuietAbove`) in place of a silent one. The run from `x₀` reaches a state where the activation is
live and owes progress, from which it is quiet forever above its depth, and which is not
excused. -/
def ActQuietDivAt (prog : S → Prop) (owes exempt : Nat → S → Prop) (rd : Excuse) (k : Nat)
    (x₀ : S) : Prop :=
  ∃ t x, Star st x₀ t x ∧ k ≤ dep x ∧ owes k x ∧ QuietAbove st dep prog k x ∧
    ¬ Excused st dep exempt rd k x

/-- **Quiet divergence of an activation**: some activation diverges quietly (`ActQuietDivAt`). -/
def ActQuietDiv (prog : S → Prop) (owes exempt : Nat → S → Prop) (rd : Excuse) (x₀ : S) : Prop :=
  ∃ k, ActQuietDivAt st dep prog owes exempt rd k x₀

/-- **Quiet forever above depth `k`, in the region of the requirement owed at `x`**: the run is
quiet forever above `k` (`QuietAbove`), and the requirement that the activation at depth `k` owes
at `x` still binds at every state it reaches (`stay k x y`). -/
def QuietIn (prog : S → Prop) (stay : Nat → S → S → Prop) (k : Nat) (x : S) : Prop :=
  QuietAbove st dep prog k x ∧ ∀ t y, Star st x t y → stay k x y

/-- **Quiet divergence of the activation at depth `k` in the region of its requirement**:
`ActQuietDivAt` with a quiet run that stays in the region (`QuietIn`). The run from `x₀` reaches a
state where the activation is live and owes progress, from which it is quiet forever above its
depth without leaving the region of that requirement, and which is not excused. -/
def ActQuietDivInAt (prog : S → Prop) (owes : Nat → S → Prop) (stay : Nat → S → S → Prop)
    (exempt : Nat → S → Prop) (rd : Excuse) (k : Nat) (x₀ : S) : Prop :=
  ∃ t x, Star st x₀ t x ∧ k ≤ dep x ∧ owes k x ∧ QuietIn st dep prog stay k x ∧
    ¬ Excused st dep exempt rd k x

/-- **Quiet divergence of an activation in the region of its requirement**: some activation
diverges quietly in it (`ActQuietDivInAt`). -/
def ActQuietDivIn (prog : S → Prop) (owes : Nat → S → Prop) (stay : Nat → S → S → Prop)
    (exempt : Nat → S → Prop) (rd : Excuse) (x₀ : S) : Prop :=
  ∃ k, ActQuietDivInAt st dep prog owes stay exempt rd k x₀

/-- Whether none of the states from which the first `n` silent steps from `y` start
(`silentStates`) takes a step of `prog`. Executable. -/
def quietStates (prog : S → Bool) (n : Nat) (y : S) : Bool :=
  (silentStates st n y).all fun s => !prog s

/-- **The quiet check of a silent cycle** that `cycleOK` checks: whether, from the state `y` that
`lead` silent steps from `x` reach, none of the next `n` silent steps is a step of `prog`.
Executable. -/
def cycleQuiet (prog : S → Bool) (x : S) (lead n : Nat) : Bool :=
  match silentAbove? st dep 0 lead x with
  | some y => quietStates st prog n y
  | none => false

variable {st dep}

/-! ## Quiet runs -/

section
variable {prog prog' : S → Prop} {k k' : Nat} {x y : S} {t : List E}

/-- A quiet run is silent. -/
theorem QuietAbove.silentAbove (h : QuietAbove st dep prog k x) : SilentAbove st dep k x := h.1

/-- The first step of a quiet run is not a step of `prog`. -/
theorem QuietAbove.here (h : QuietAbove st dep prog k x) : ¬ prog x := h.2 [] x (.refl x)

/-- With no step that counts as progress, a quiet run is a silent one. -/
theorem quietAbove_bot_iff : QuietAbove st dep (fun _ => False) k x ↔ SilentAbove st dep k x :=
  ⟨fun h => h.1, fun h => ⟨h, fun _ _ _ h => h⟩⟩

/-- **The more steps count, the fewer quiet runs.** -/
theorem QuietAbove.anti (hp : ∀ s, prog' s → prog s) (h : QuietAbove st dep prog k x) :
    QuietAbove st dep prog' k x :=
  ⟨h.1, fun t y hy hp' => h.2 t y hy (hp y hp')⟩

/-- `QuietAbove` is antitone in the depth `k`. -/
theorem QuietAbove.mono (hk : k' ≤ k) (h : QuietAbove st dep prog k x) :
    QuietAbove st dep prog k' x :=
  ⟨h.1.mono hk, h.2⟩

/-- A quiet run stays quiet along any finite prefix, which emits nothing. -/
theorem QuietAbove.star (h : QuietAbove st dep prog k x) (hs : Star st x t y) :
    t = [] ∧ QuietAbove st dep prog k y :=
  let ⟨ht, hy⟩ := h.1.star hs
  ⟨ht, hy, fun _ z hz => h.2 _ z (hs.trans hz)⟩

end

/-! ## Quiet divergence of an activation -/

section
variable {prog prog' : S → Prop} {owes exempt : Nat → S → Prop} {rd : Excuse} {k : Nat} {x₀ : S}

/-- `ActQuietDiv`: some activation diverges quietly. -/
theorem actQuietDiv_iff_at :
    ActQuietDiv st dep prog owes exempt rd x₀ ↔
      ∃ k, ActQuietDivAt st dep prog owes exempt rd k x₀ :=
  Iff.rfl

/-- A quiet divergence of the activation at depth `k` is a silent divergence of it. -/
theorem ActQuietDivAt.actSilentDivAt (h : ActQuietDivAt st dep prog owes exempt rd k x₀) :
    ActSilentDivAt st dep owes exempt rd k x₀ :=
  let ⟨t, x, hs, hk, ho, hq, hb⟩ := h
  ⟨t, x, hs, hk, ho, hq.1, hb⟩

/-- **Every quiet divergence is a silent divergence**: each proof that excludes silent divergence
of an activation excludes quiet divergence too. -/
theorem ActQuietDiv.actSilentDiv (h : ActQuietDiv st dep prog owes exempt rd x₀) :
    ActSilentDiv st dep owes exempt rd x₀ :=
  let ⟨k, hk⟩ := h
  ⟨k, hk.actSilentDivAt⟩

/-- With no step that counts as progress, quiet divergence is silent divergence. -/
theorem actQuietDiv_bot_iff :
    ActQuietDiv st dep (fun _ => False) owes exempt rd x₀ ↔ ActSilentDiv st dep owes exempt rd x₀ :=
  ⟨ActQuietDiv.actSilentDiv, fun ⟨k, t, x, hs, hk, ho, hsil, hb⟩ =>
    ⟨k, t, x, hs, hk, ho, quietAbove_bot_iff.mpr hsil, hb⟩⟩

/-- The more steps count, the fewer quiet divergences of the activation at depth `k`. -/
theorem ActQuietDivAt.anti (hp : ∀ s, prog' s → prog s)
    (h : ActQuietDivAt st dep prog owes exempt rd k x₀) :
    ActQuietDivAt st dep prog' owes exempt rd k x₀ :=
  let ⟨t, x, hs, hk, ho, hq, hb⟩ := h
  ⟨t, x, hs, hk, ho, hq.anti hp, hb⟩

/-- **The more steps count, the fewer quiet divergences.** Where readings disagree on which steps
count, the quiet divergences of a reading that counts the steps of all the others are those that
every reading finds. -/
theorem ActQuietDiv.anti (hp : ∀ s, prog' s → prog s)
    (h : ActQuietDiv st dep prog owes exempt rd x₀) : ActQuietDiv st dep prog' owes exempt rd x₀ :=
  let ⟨k, hk⟩ := h
  ⟨k, hk.anti hp⟩

/-- A quiet divergence under the transitive reading of the excuse is one under every reading. -/
theorem ActQuietDiv.of_transitive (h : ActQuietDiv st dep prog owes exempt .transitive x₀) :
    ActQuietDiv st dep prog owes exempt rd x₀ :=
  let ⟨k, t, x, hs, hk, ho, hq, hb⟩ := h
  ⟨k, t, x, hs, hk, ho, hq, fun hb' => hb hb'.to_transitive⟩

/-- If no reachable live activation owes progress, none diverges quietly. -/
theorem not_actQuietDiv_of_not_owes (h : ∀ t x k, Star st x₀ t x → k ≤ dep x → ¬ owes k x) :
    ¬ ActQuietDiv st dep prog owes exempt rd x₀ :=
  fun hv => not_actSilentDiv_of_not_owes h hv.actSilentDiv

end

/-! ## Requirements on a region of an activation -/

section
variable {prog prog' : S → Prop} {stay stay' : Nat → S → S → Prop} {k : Nat} {x : S}

/-- A quiet run in a region is a quiet run. -/
theorem QuietIn.quietAbove (h : QuietIn st dep prog stay k x) : QuietAbove st dep prog k x := h.1

/-- With the whole activation as the region, a quiet run in it is a quiet run. -/
theorem quietIn_top_iff :
    QuietIn st dep prog (fun _ _ _ => True) k x ↔ QuietAbove st dep prog k x :=
  ⟨fun h => h.1, fun h => ⟨h, fun _ _ _ => trivial⟩⟩

/-- The more steps count, the fewer quiet runs in a region. -/
theorem QuietIn.anti (hp : ∀ s, prog' s → prog s) (h : QuietIn st dep prog stay k x) :
    QuietIn st dep prog' stay k x :=
  ⟨h.1.anti hp, h.2⟩

/-- A quiet run in a region stays in every wider region. -/
theorem QuietIn.mono_stay (hs : ∀ k x y, stay k x y → stay' k x y)
    (h : QuietIn st dep prog stay k x) : QuietIn st dep prog stay' k x :=
  ⟨h.1, fun t y hy => hs k x y (h.2 t y hy)⟩

end

section
variable {prog prog' : S → Prop} {owes exempt exempt' : Nat → S → Prop}
  {stay stay' : Nat → S → S → Prop} {rd : Excuse} {k : Nat} {x₀ : S}

/-- A quiet divergence of the activation at depth `k` in a region is a quiet divergence of it. -/
theorem ActQuietDivInAt.actQuietDivAt
    (h : ActQuietDivInAt st dep prog owes stay exempt rd k x₀) :
    ActQuietDivAt st dep prog owes exempt rd k x₀ :=
  let ⟨t, x, hs, hk, ho, hq, hb⟩ := h
  ⟨t, x, hs, hk, ho, hq.1, hb⟩

/-- **A quiet divergence in a region is a quiet divergence**, whatever the region, so each proof
that excludes quiet or silent divergence of an activation excludes it too. -/
theorem ActQuietDivIn.actQuietDiv (h : ActQuietDivIn st dep prog owes stay exempt rd x₀) :
    ActQuietDiv st dep prog owes exempt rd x₀ :=
  let ⟨k, hk⟩ := h
  ⟨k, hk.actQuietDivAt⟩

/-- A quiet divergence in a region is a silent divergence. -/
theorem ActQuietDivIn.actSilentDiv (h : ActQuietDivIn st dep prog owes stay exempt rd x₀) :
    ActSilentDiv st dep owes exempt rd x₀ :=
  h.actQuietDiv.actSilentDiv

/-- **With the whole activation as the region, a quiet divergence in it is a quiet divergence**:
a requirement that binds the activation until it returns. -/
theorem actQuietDivIn_top_iff :
    ActQuietDivIn st dep prog owes (fun _ _ _ => True) exempt rd x₀ ↔
      ActQuietDiv st dep prog owes exempt rd x₀ :=
  ⟨ActQuietDivIn.actQuietDiv, fun ⟨k, t, x, hs, hk, ho, hq, hb⟩ =>
    ⟨k, t, x, hs, hk, ho, quietIn_top_iff.mpr hq, hb⟩⟩

/-- **The wider the region, the more quiet divergences in it**: a requirement that binds a wider
region asks more. -/
theorem ActQuietDivIn.mono_stay (hs : ∀ k x y, stay k x y → stay' k x y)
    (h : ActQuietDivIn st dep prog owes stay exempt rd x₀) :
    ActQuietDivIn st dep prog owes stay' exempt rd x₀ :=
  let ⟨k, t, x, h₁, h₂, h₃, hq, hb⟩ := h
  ⟨k, t, x, h₁, h₂, h₃, hq.mono_stay hs, hb⟩

/-- **The fewer activations are exempt, the more quiet divergences**: fewer callees excuse. -/
theorem ActQuietDivIn.mono_exempt (he : ∀ d y, exempt' d y → exempt d y)
    (h : ActQuietDivIn st dep prog owes stay exempt rd x₀) :
    ActQuietDivIn st dep prog owes stay exempt' rd x₀ :=
  let ⟨k, t, x, h₁, h₂, h₃, hq, hb⟩ := h
  ⟨k, t, x, h₁, h₂, h₃, hq, fun hb' => hb (hb'.mono_exempt he)⟩

/-- The more steps count, the fewer quiet divergences in a region. -/
theorem ActQuietDivIn.anti (hp : ∀ s, prog' s → prog s)
    (h : ActQuietDivIn st dep prog owes stay exempt rd x₀) :
    ActQuietDivIn st dep prog' owes stay exempt rd x₀ :=
  let ⟨k, t, x, h₁, h₂, h₃, hq, hb⟩ := h
  ⟨k, t, x, h₁, h₂, h₃, hq.anti hp, hb⟩

/-- A quiet divergence in a region under the transitive reading of the excuse is one under every
reading. -/
theorem ActQuietDivIn.of_transitive
    (h : ActQuietDivIn st dep prog owes stay exempt .transitive x₀) :
    ActQuietDivIn st dep prog owes stay exempt rd x₀ :=
  let ⟨k, t, x, h₁, h₂, h₃, hq, hb⟩ := h
  ⟨k, t, x, h₁, h₂, h₃, hq, fun hb' => hb hb'.to_transitive⟩

end

/-! ## Quiet cycles -/

/-- The state that a silent stretch above `k` of `j < n` steps from `y` reaches is among the first
`n` states from `y` (`silentStates`). -/
theorem mem_silentStates {k : Nat} : ∀ {j n : Nat} {y z : S},
    silentAbove? st dep k j y = some z → j < n → z ∈ silentStates st n y
  | 0, n + 1, y, z, h, _ => by
    simp only [silentAbove?_zero, Option.some.injEq] at h
    subst h
    simp [silentStates]
  | j + 1, n + 1, y, z, h, hj => by
    obtain ⟨y', hs, -, h'⟩ := silentAbove?_succ.mp h
    have hn : silentNext st y = some y' := silentNext_eq_some.mpr hs
    simp only [silentStates, hn, Option.map_some, Option.getD_some, List.mem_cons]
    exact .inr (mem_silentStates h' (by omega))

/-- **A silent cycle reaches only its own states**: from `y`, which recurs after `n > 0` silent
steps above `k`, every state the run reaches is one of the first `n`. -/
theorem cycle_reach {k n : Nat} {y : S} (hn : 0 < n) (hcyc : silentAbove? st dep k n y = some y) :
    ∀ {t z}, Star st y t z → ∃ j, j < n ∧ silentAbove? st dep k j y = some z := by
  have key : ∀ {s t z}, (∃ j, j < n ∧ silentAbove? st dep k j y = some s) →
      Star st s t z → ∃ j, j < n ∧ silentAbove? st dep k j y = some z := by
    intro s t z hs hstar
    induction hstar with
    | refl => exact hs
    | next s s' s'' es t hst _ ih =>
      apply ih
      obtain ⟨j, hj, hjs⟩ := hs
      have hrest : silentAbove? st dep k (n - j) s = some y := by
        have := silentAbove?_add (st := st) (dep := dep) (k := k) j (n - j) y
        rw [show j + (n - j) = n by omega, hjs, Option.bind_some] at this
        rw [← this, hcyc]
      obtain ⟨s₁, hs₁, hk₁, h₁⟩ :=
        silentAbove?_succ.mp (show silentAbove? st dep k ((n - j - 1) + 1) s = some y
          by rw [show n - j - 1 + 1 = n - j by omega]; exact hrest)
      rw [hst] at hs₁; cases hs₁
      by_cases hj' : j + 1 < n
      · refine ⟨j + 1, hj', ?_⟩
        rw [silentAbove?_add, hjs, Option.bind_some]
        exact silentAbove?_succ.mpr ⟨_, hst, hk₁, rfl⟩
      · rw [show n - j - 1 = 0 by omega] at h₁
        simp only [silentAbove?_zero, Option.some.injEq] at h₁
        refine ⟨0, hn, ?_⟩
        rw [silentAbove?_zero, h₁]
  intro t z hz
  exact key ⟨0, hn, rfl⟩ hz

/-- **A silent cycle none of whose states takes a step of `prog` is a quiet run.** -/
theorem quietAbove_of_cycle {prog : S → Bool} {k n : Nat} {y : S} (hn : 0 < n)
    (hcyc : silentAbove? st dep k n y = some y) (hq : quietStates st prog n y = true) :
    QuietAbove st dep (prog · = true) k y := by
  refine ⟨silentAbove_of_cycle hn hcyc, fun t z hz hp => ?_⟩
  obtain ⟨j, hj, hjz⟩ := cycle_reach hn hcyc hz
  have hm := mem_silentStates hjz hj
  unfold quietStates at hq
  have := List.all_eq_true.mp hq z hm
  simp [hp] at this

/-- **A quiet cycle in an activation that owes progress is a quiet divergence of it**, under both
readings of the excuse (as `actSilentDiv_of_cycle`): every callee called inside the cycle
returns, so nothing excuses the activation. -/
theorem actQuietDiv_of_cycle {prog : S → Bool} {owes exempt : Nat → S → Prop} {rd : Excuse}
    {x₀ y : S} {t : List E} {n : Nat} (hreach : Star st x₀ t y) (howes : owes (dep y) y)
    (hn : 0 < n) (hcyc : silentAbove? st dep (dep y) n y = some y)
    (hq : quietStates st prog n y = true) :
    ActQuietDiv st dep (prog · = true) owes exempt rd x₀ :=
  ⟨dep y, t, y, hreach, Nat.le_refl _, howes, quietAbove_of_cycle hn hcyc hq,
    not_excused_of_cycle hn hcyc⟩

/-- **A quiet cycle that stays in the region of the requirement is a quiet divergence in it**,
under both readings of the excuse (as `actQuietDiv_of_cycle`): the requirement owed at `y` still
binds at each of the `n` states of the cycle. -/
theorem actQuietDivIn_of_cycle {prog : S → Bool} {owes exempt : Nat → S → Prop}
    {stay : Nat → S → S → Prop} {rd : Excuse} {x₀ y : S} {t : List E} {n : Nat}
    (hreach : Star st x₀ t y) (howes : owes (dep y) y) (hn : 0 < n)
    (hcyc : silentAbove? st dep (dep y) n y = some y) (hq : quietStates st prog n y = true)
    (hstay : ∀ j z, j < n → silentAbove? st dep (dep y) j y = some z → stay (dep y) y z) :
    ActQuietDivIn st dep (prog · = true) owes stay exempt rd x₀ :=
  ⟨dep y, t, y, hreach, Nat.le_refl _, howes,
    ⟨quietAbove_of_cycle hn hcyc hq, fun _ z hz =>
      let ⟨j, hj, hjz⟩ := cycle_reach hn hcyc hz
      hstay j z hj hjz⟩,
    not_excused_of_cycle hn hcyc⟩

/-- **A cycle that passes the check and the quiet check is a quiet divergence**, from any state
that reaches the start, under both readings of the excuse. -/
theorem actQuietDiv_of_cycleOK [DecidableEq S] {prog : S → Bool} {owes : Nat → S → Bool}
    {exempt : Nat → S → Prop} {rd : Excuse} {x₀ x : S} {t : List E} {lead n : Nat}
    (hreach : Star st x₀ t x) (h : cycleOK st dep owes x lead n = true)
    (hq : cycleQuiet st dep prog x lead n = true) :
    ActQuietDiv st dep (prog · = true) (owes · · = true) exempt rd x₀ := by
  unfold cycleOK at h
  unfold cycleQuiet at hq
  split at h
  · rename_i y hy
    rw [hy] at hq
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    exact actQuietDiv_of_cycle (hreach.trans (star_of_silentAbove? hy)) h.1.2 h.1.1 h.2 hq
  · cases h

/-! ## Two event steps that agree -/

section AgreeOn

variable {st₁ st₂ : TStep E S R} {P : S → Prop} {prog : S → Prop}

/-- A quiet run above `k` from a state of `P`, for `st₁`, is one for `st₂`. -/
theorem AgreeOn.quietAbove (h : AgreeOn st₁ st₂ P) {k : Nat} {x : S}
    (hs : QuietAbove st₁ dep prog k x) (hx : P x) : QuietAbove st₂ dep prog k x :=
  ⟨h.silentAbove hs.1 hx, fun t y hy => hs.2 t y (h.symm.star hy hx).1⟩

/-- Quiet divergence of the activation at depth `k` from a state of `P`, for `st₁`, is one for
`st₂`. -/
theorem AgreeOn.actQuietDivAt (h : AgreeOn st₁ st₂ P) {owes exempt : Nat → S → Prop}
    {rd : Excuse} {k : Nat} {x₀ : S} (hv : ActQuietDivAt st₁ dep prog owes exempt rd k x₀)
    (hx : P x₀) : ActQuietDivAt st₂ dep prog owes exempt rd k x₀ := by
  obtain ⟨t, x, hs, hk, ho, hq, hnb⟩ := hv
  obtain ⟨hs', hxP⟩ := h.star hs hx
  exact ⟨t, x, hs', hk, ho, h.quietAbove hq hxP, fun hb => hnb (h.symm.excused hb hxP)⟩

/-- **Quiet divergence of an activation transfers** from a state of `P`. -/
theorem AgreeOn.actQuietDiv (h : AgreeOn st₁ st₂ P) {owes exempt : Nat → S → Prop}
    {rd : Excuse} {x₀ : S} (hv : ActQuietDiv st₁ dep prog owes exempt rd x₀) (hx : P x₀) :
    ActQuietDiv st₂ dep prog owes exempt rd x₀ :=
  let ⟨k, hk⟩ := hv; ⟨k, h.actQuietDivAt hk hx⟩

/-- A quiet run in a region above `k` from a state of `P`, for `st₁`, is one for `st₂`. -/
theorem AgreeOn.quietIn (h : AgreeOn st₁ st₂ P) {stay : Nat → S → S → Prop} {k : Nat} {x : S}
    (hs : QuietIn st₁ dep prog stay k x) (hx : P x) : QuietIn st₂ dep prog stay k x :=
  ⟨h.quietAbove hs.1 hx, fun t y hy => hs.2 t y (h.symm.star hy hx).1⟩

/-- **Quiet divergence of an activation in a region transfers** from a state of `P`. -/
theorem AgreeOn.actQuietDivIn (h : AgreeOn st₁ st₂ P) {owes exempt : Nat → S → Prop}
    {stay : Nat → S → S → Prop} {rd : Excuse} {x₀ : S}
    (hv : ActQuietDivIn st₁ dep prog owes stay exempt rd x₀) (hx : P x₀) :
    ActQuietDivIn st₂ dep prog owes stay exempt rd x₀ := by
  obtain ⟨k, t, x, hs, hk, ho, hq, hnb⟩ := hv
  obtain ⟨hs', hxP⟩ := h.star hs hx
  exact ⟨k, t, x, hs', hk, ho, h.quietIn hq hxP, fun hb => hnb (h.symm.excused hb hxP)⟩

end AgreeOn

end TStep

end FVM
