import FVM.Core.Trace.StepActivation
import LLVM2Lean.IR.Sem.Exec
import LLVM2Lean.IR.Syntax.Loop
import FVM.Core.Trace.Hist

/-!
# Loops that owe progress, read on the machine

(docs: termination and progress, "Loops that owe progress")

The per-loop reading of `llvm.loop.mustprogress`: LangRef, "this loop is required to terminate,
unwind, or interact with the environment in an observable way. This corresponds to the
`mustprogress` function attribute" (`LangRef c46feed:8785-8789`). The loops are the IR's
(`Module.mpLoop`, `IR/Syntax/Loop.lean`); the violation, `LoopMPViol`, is in
`IR/Progress/Violation.lean`, beside the function's.

* `loopAt m h k x`: the activation at depth `k` of `x` is a frame of a defined function whose
  block lies in the loop of header `h` that owes progress. A frame suspended in a call sits at the
  call's block, so the loop's activation stays in the loop while its callees run. `loopAtR rd`
  adds, under the reading with more UB (`.direct`), the loops whose loop identifier LLVM does not
  find (`openLoopAt`, `Module.openLoop`), whose obligation is open.
* `SilentIn st dep k P x`: from `x` the run is silent forever, never goes below depth `k`
  (`TStep.SilentAbove`), and every state it reaches satisfies `P`. A coinductive `SilentIn`,
  stated through `SilentAbove`: the step is deterministic, so the states reached are those of the
  silent run.
* The executable side of the detector: `silentWhile?` (silent steps that also check a predicate),
  `cycle_states` (a silent cycle reaches only its own states), `silentIn_of_cycle` and
  `not_blocked_of_cycle` (nothing excuses an activation that comes back to its depth).
* `noSilentIn_of_measure`, the measure rule for call-free loop bodies, and
  `blocked_of_silentIn_measure`, the rule for bodies that call, with the call obligation of
  `TStep.ActivationPremises`.

These pieces are generic over a step with depths. The Core has a per-region requirement of its own
(`TStep.QuietIn`, `TStep.ActQuietDivIn`, `FVM/Core/Trace/StepQuietProgress.lean`); `LoopMPViol`
is stated with `SilentIn`, from here.
-/

namespace LLVM2Lean.IR
open FVM

/-! ## The loop of an activation -/

/-- The frame at depth `d` (`1` is the bottom) of the stack `st` (innermost first). -/
def stackFrame (st : List CallFrame) (d : Nat) : Option CallFrame :=
  if 1 ≤ d ∧ d ≤ st.length then st[st.length - d]? else none

/-- The frame at depth `d` of a machine state, running or suspended; `none` at a call state's own
depth (the callee has no frame yet) and at a depth with no frame. -/
def frameAt (d : Nat) : MState CallTarget CallFrame Ret → Option CallFrame
  | .call _ st => stackFrame st d
  | .exec fr st => if d = st.length + 1 then some fr else stackFrame st d
  | .ret _ st => stackFrame st d

/-- **The activation at depth `k` of `x` is in the loop of header `h` that owes progress**
(`Module.inMpLoop`): a frame of a defined function whose block, running or the block of the call
it is suspended in, lies in that loop. -/
def loopAt (m : Module) (h : Label) (k : Nat) (x : MCfg) : Bool :=
  match frameAt k x.1 with
  | some (.fn fr) => m.inMpLoop fr.fn h fr.blk
  | _ => false

/-- The activation at depth `k` of `x` is in the loop of open header `h` (`Module.inOpenLoop`), as
`loopAt`. -/
def openLoopAt (m : Module) (h : Label) (k : Nat) (x : MCfg) : Bool :=
  match frameAt k x.1 with
  | some (.fn fr) => m.inOpenLoop fr.fn h fr.blk
  | _ => false

/-- **The activation at depth `k` of `x` is in the loop of header `h` that owes progress under
reading `rd`**: a loop that owes under every reading (`loopAt`), or, under `.direct`, the reading
with more UB, an open one (`openLoopAt`). -/
def loopAtR (rd : Excuse) (m : Module) (h : Label) (k : Nat) (x : MCfg) : Bool :=
  loopAt m h k x || (rd == .direct && openLoopAt m h k x)

@[simp] theorem loopAtR_transitive (m : Module) (h : Label) (k : Nat) (x : MCfg) :
    loopAtR .transitive m h k x = loopAt m h k x := by
  simp [loopAtR]

theorem loopAtR_of_loopAt {rd : Excuse} {m : Module} {h : Label} {k : Nat} {x : MCfg}
    (hx : loopAt m h k x = true) : loopAtR rd m h k x = true := by
  simp [loopAtR, hx]

/-- The activation at depth `k` of `x` is a frame of definition `f` whose block is in `body`: the
detector's form of `loopAt`, with the loop computed once. -/
def inLoopFrame (f : FnId) (body : List Label) (k : Nat) (x : MCfg) : Bool :=
  match frameAt k x.1 with
  | some (.fn fr) => fr.fn == f && body.contains fr.blk
  | _ => false

theorem loopAt_of_inLoopFrame {m : Module} {f : FnId} {h : Label} {k : Nat} {x : MCfg}
    (hx : inLoopFrame f (m.mpLoop f h) k x = true) : loopAt m h k x = true := by
  unfold inLoopFrame at hx
  unfold loopAt Module.inMpLoop
  cases hf : frameAt k x.1 with
  | none => rw [hf] at hx; cases hx
  | some fr =>
    rw [hf] at hx
    cases fr with
    | fn fr =>
      simp only [Bool.and_eq_true, beq_iff_eq] at hx
      simp only
      rw [hx.1]
      exact hx.2
    | env e => cases hx

/-- With no loop that owes progress, no activation is in one. -/
theorem loopAt_eq_false {m : Module} (hm : m.owesLoopProgress = false) (h : Label) (k : Nat)
    (x : MCfg) : loopAt m h k x = false := by
  unfold loopAt
  split
  · exact Module.inMpLoop_eq_false hm _ _ _
  · rfl

/-- With no loop that owes progress, no activation is in an open one. -/
theorem openLoopAt_eq_false {m : Module} (hm : m.owesLoopProgress = false) (h : Label) (k : Nat)
    (x : MCfg) : openLoopAt m h k x = false := by
  unfold openLoopAt
  split
  · exact Module.inOpenLoop_eq_false hm _ _ _
  · rfl

/-- With no loop that owes progress, no activation is in one under any reading. -/
theorem loopAtR_eq_false {rd : Excuse} {m : Module} (hm : m.owesLoopProgress = false)
    (h : Label) (k : Nat) (x : MCfg) : loopAtR rd m h k x = false := by
  simp [loopAtR, loopAt_eq_false hm, openLoopAt_eq_false hm]

/-- The loop of header `h` of definition `f` under reading `rq`, with the activation at depth `k`
of `x` in it: the detector's form of `loopAtR`, with the loops computed once. -/
def inLoopFrameR (rq : Excuse) (m : Module) (f : FnId) (h : Label) (k : Nat) (x : MCfg) : Bool :=
  inLoopFrame f (m.mpLoop f h) k x || (rq == .direct && inLoopFrame f (m.openLoop f h) k x)

theorem openLoopAt_of_inLoopFrame {m : Module} {f : FnId} {h : Label} {k : Nat} {x : MCfg}
    (hx : inLoopFrame f (m.openLoop f h) k x = true) : openLoopAt m h k x = true := by
  unfold inLoopFrame at hx
  unfold openLoopAt Module.inOpenLoop
  cases hf : frameAt k x.1 with
  | none => rw [hf] at hx; cases hx
  | some fr =>
    rw [hf] at hx
    cases fr with
    | fn fr =>
      simp only [Bool.and_eq_true, beq_iff_eq] at hx
      simp only
      rw [hx.1]
      exact hx.2
    | env e => cases hx

theorem loopAtR_of_inLoopFrameR {rq : Excuse} {m : Module} {f : FnId} {h : Label} {k : Nat}
    {x : MCfg} (hx : inLoopFrameR rq m f h k x = true) : loopAtR rq m h k x = true := by
  unfold inLoopFrameR at hx
  unfold loopAtR
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hx ⊢
  rcases hx with hx | ⟨hr, hx⟩
  · exact .inl (loopAt_of_inLoopFrame hx)
  · exact .inr ⟨hr, openLoopAt_of_inLoopFrame hx⟩

/-! ## Silent runs inside a region -/

section Generic

variable {E S R : Type} (st : TStep E S R) (dep : S → Nat)

/-- **Silent forever above depth `k`, inside `P`**: from `x` the run is silent forever and never
goes below `k` (`TStep.SilentAbove`), and every state it reaches satisfies `P`. -/
def SilentIn (k : Nat) (P : S → Prop) (x : S) : Prop :=
  TStep.SilentAbove st dep k x ∧ ∀ t y, TStep.Star st x t y → P y

/-- `n` silent steps from `s`, each landing at depth `≥ k`, `P` holding of each state before its
step (`TStep.silentAbove?` that also checks `P`); `none` if a step emits, ends or goes below `k`,
or `P` fails. Executable. -/
def silentWhile? (P : S → Bool) (k : Nat) : Nat → S → Option S
  | 0, s => some s
  | n + 1, s =>
    if P s then
      (TStep.silentNext st s).bind fun s' => if k ≤ dep s' then silentWhile? P k n s' else none
    else none

variable {st dep}

theorem SilentIn.silentAbove {k : Nat} {P : S → Prop} {x : S} (h : SilentIn st dep k P x) :
    TStep.SilentAbove st dep k x := h.1

theorem SilentIn.here {k : Nat} {P : S → Prop} {x : S} (h : SilentIn st dep k P x) : P x :=
  h.2 [] x (.refl x)

/-- A silent run inside `P` stays one along any finite prefix. -/
theorem SilentIn.star {k : Nat} {P : S → Prop} {x y : S} {t : List E}
    (h : SilentIn st dep k P x) (hs : TStep.Star st x t y) : t = [] ∧ SilentIn st dep k P y :=
  let ⟨ht, hy⟩ := h.1.star hs
  ⟨ht, hy, fun _ z hz => h.2 _ z (hs.trans hz)⟩

theorem SilentIn.mono {k : Nat} {P Q : S → Prop} (hPQ : ∀ x, P x → Q x) {x : S}
    (h : SilentIn st dep k P x) : SilentIn st dep k Q x :=
  ⟨h.1, fun t y hy => hPQ y (h.2 t y hy)⟩

/-- Two step sequences that agree on a closed set (`TStep.AgreeOn`) have the same silent runs
inside a region, from a state of the set. -/
theorem SilentIn.of_agreeOn {st₂ : TStep E S R} {Q : S → Prop} (hag : TStep.AgreeOn st st₂ Q)
    {k : Nat} {P : S → Prop} {x : S} (h : SilentIn st dep k P x) (hx : Q x) :
    SilentIn st₂ dep k P x :=
  ⟨hag.silentAbove h.1 hx, fun t y hy => h.2 t y (hag.symm.star hy hx).1⟩

/-- **The measure rule for call-free loop bodies**: on the states `Reach` (closed
under steps), a state inside `P` above `k` is at depth `k` (no callee runs inside the region), and
each silent step from such a state that stays inside `P` decreases `μ`. Then no reachable state
starts a silent run inside `P` above `k`. -/
theorem noSilentIn_of_measure {k : Nat} {P : S → Prop} (Reach : S → Prop) (μ : S → Nat)
    (hreach : ∀ x x' es, Reach x → st x = (es, .inl x') → Reach x')
    (hstay : ∀ x, Reach x → k ≤ dep x → P x → dep x = k)
    (hdec : ∀ x x', Reach x → dep x = k → P x → st x = ([], .inl x') → P x' → μ x' < μ x) :
    ∀ x, Reach x → k ≤ dep x → ¬ SilentIn st dep k P x := by
  have main : ∀ n x, μ x = n → Reach x → k ≤ dep x → ¬ SilentIn st dep k P x := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro x hμ hx hk hsil
      have hd := hstay x hx hk hsil.here
      obtain ⟨x', hs, hk', -⟩ := hsil.1.step
      obtain ⟨-, hsil'⟩ := hsil.star (TStep.Star.single hs)
      have hlt := hdec x x' hx hd hsil.here hs hsil'.here
      exact ih (μ x') (hμ ▸ hlt) x' rfl (hreach x x' [] hx hs) hk' hsil'
  exact fun x => main _ x rfl

/-- **The measure rule for loop bodies that call** (the call obligation of `TStep.ActivationPremises`, for a
region): on the states `Reach` (closed under steps), for the region `P` of the activation at depth
`k`,
* `hown`: a silent own step (depth `k` to depth `k`) that stays in `P` decreases `μ`;
* `hcall`: a callee that never comes back to depth `k` is excused, at every state above `k` in `P`
  from which the run stays silent above `k + 1`: the carve-out (`TStep.callee_exempt`, a callee that
  is not `mustprogress`), or the run is impossible (`TStep.callee_not_silentAbove`);
* `hret`: a silent call and return, from an own state in `P` back to depth `k` in `P`, decreases
  `μ`.
Then a reachable state above `k` that starts a silent run inside `P` is excused (`TStep.Excused`).
A call whose callee emits an event leaves `μ` free: the run is no longer silent. -/
theorem blocked_of_silentIn_measure (hup : TStep.UpByOne st dep) {exempt : Nat → S → Prop}
    {rd : Excuse} {k : Nat} {P : S → Prop} (Reach : S → Prop) (μ : S → Nat)
    (hreach : ∀ x x' es, Reach x → st x = (es, .inl x') → Reach x')
    (hown : ∀ x x', Reach x → dep x = k → P x → st x = ([], .inl x') → dep x' = k → P x' →
      μ x' < μ x)
    (hcall : ∀ x, Reach x → k + 1 ≤ dep x → P x → TStep.SilentAbove st dep (k + 1) x →
      TStep.Excused st dep exempt rd k x)
    (hret : ∀ x y z z', Reach x → dep x = k → P x → st x = ([], .inl y) → dep y = k + 1 → P y →
      TStep.StarAbove st dep (k + 1) y [] z → st z = ([], .inl z') → dep z' = k → P z' →
      μ z' < μ x) :
    ∀ x, Reach x → k ≤ dep x → SilentIn st dep k P x → TStep.Excused st dep exempt rd k x := by
  have reach_star : ∀ {x t y}, Reach x → TStep.Star st x t y → Reach y := by
    intro x t y hx hs
    induction hs with
    | refl => exact hx
    | next s s' s'' es t hs _ ih => exact ih (hreach s s' es hx hs)
  have own : ∀ n x, μ x = n → Reach x → dep x = k → SilentIn st dep k P x →
      TStep.Excused st dep exempt rd k x := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro x hμ hx hd hsil
      obtain ⟨x', hs, hk', -⟩ := hsil.1.step
      obtain ⟨-, hsil'⟩ := hsil.star (TStep.Star.single hs)
      have hx' := hreach x x' [] hx hs
      have hle := hup x x' [] hs
      by_cases hd' : dep x' = k
      · exact TStep.Excused.of_star (TStep.Star.single hs)
          (ih (μ x') (hμ ▸ hown x x' hx hd hsil.here hs hd' hsil'.here) x' rfl hx' hd' hsil')
      · have hd1 : dep x' = k + 1 := by omega
        rcases TStep.stay_or_exit hsil'.1 with hst | ⟨z, z', hz, hs', hdz, -⟩
        · exact TStep.Excused.of_star (TStep.Star.single hs)
            (hcall x' hx' (by omega) hsil'.here hst)
        · have hstar := (TStep.Star.single hs).trans (hz.star.trans (TStep.Star.single hs'))
          obtain ⟨-, hsilz⟩ := hsil.star hstar
          have hlt := hret x x' z z' hx hd hsil.here hs hd1 hsil'.here hz hs' hdz hsilz.here
          exact TStep.Excused.of_star hstar
            (ih (μ z') (hμ ▸ hlt) z' rfl (reach_star hx hstar) hdz hsilz)
  intro x hx hk hsil
  by_cases hd : dep x = k
  · exact own _ x rfl hx hd hsil
  · rcases TStep.stay_or_exit hsil.1 with hst | ⟨z, z', hz, hs', hdz, -⟩
    · exact hcall x hx (by omega) hsil.here hst
    · have hstar := hz.star.trans (TStep.Star.single hs')
      obtain ⟨-, hsilz⟩ := hsil.star hstar
      exact TStep.Excused.of_star hstar (own _ z' rfl (reach_star hx hstar) hdz hsilz)

/-! ## Silent cycles -/

/-- What `silentWhile?` checks: the silent steps of `silentAbove?`, and `P` of every state before
the last. -/
theorem silentWhile?_spec {P : S → Bool} {k : Nat} : ∀ {n : Nat} {s w : S},
    silentWhile? st dep P k n s = some w →
      TStep.silentAbove? st dep k n s = some w ∧
        ∀ j z, j < n → TStep.silentAbove? st dep k j s = some z → P z = true
  | 0, s, w, h => by
    simp only [silentWhile?, Option.some.injEq] at h
    subst h
    exact ⟨rfl, fun j z hj => absurd hj (Nat.not_lt_zero j)⟩
  | n + 1, s, w, h => by
    simp only [silentWhile?] at h
    split at h
    · rename_i hP
      simp only [Option.bind_eq_some_iff] at h
      obtain ⟨s', hs', h⟩ := h
      split at h
      · rename_i hk
        obtain ⟨ih₁, ih₂⟩ := silentWhile?_spec h
        have hst := TStep.silentNext_eq_some.mp hs'
        refine ⟨TStep.silentAbove?_succ.mpr ⟨s', hst, hk, ih₁⟩, fun j z hj hz => ?_⟩
        cases j with
        | zero =>
          simp only [TStep.silentAbove?_zero, Option.some.injEq] at hz
          subst hz; exact hP
        | succ j =>
          obtain ⟨s'', hst', -, hz⟩ := TStep.silentAbove?_succ.mp hz
          rw [hst] at hst'; cases hst'
          exact ih₂ j z (by omega) hz
      · cases h
    · cases h

/-- **A silent cycle reaches only its own states**: from `y`, which recurs after `n > 0` silent
steps above `k`, every reachable state is one of the first `n`. -/
theorem cycle_states {k n : Nat} {y : S} (hn : 0 < n)
    (hcyc : TStep.silentAbove? st dep k n y = some y) :
    ∀ {t z}, TStep.Star st y t z → ∃ j, j < n ∧ TStep.silentAbove? st dep k j y = some z := by
  have key : ∀ {s t z}, (∃ j, j < n ∧ TStep.silentAbove? st dep k j y = some s) →
      TStep.Star st s t z → ∃ j, j < n ∧ TStep.silentAbove? st dep k j y = some z := by
    intro s t z hs hstar
    induction hstar with
    | refl => exact hs
    | next s s' s'' es t hst _ ih =>
      apply ih
      obtain ⟨j, hj, hjs⟩ := hs
      have hrest : TStep.silentAbove? st dep k (n - j) s = some y := by
        have := TStep.silentAbove?_add (st := st) (dep := dep) (k := k) j (n - j) y
        rw [show j + (n - j) = n by omega, hjs, Option.bind_some] at this
        rw [← this, hcyc]
      obtain ⟨s₁, hs₁, hk₁, h₁⟩ :=
        TStep.silentAbove?_succ.mp (show TStep.silentAbove? st dep k ((n - j - 1) + 1) s = some y
          by rw [show n - j - 1 + 1 = n - j by omega]; exact hrest)
      rw [hst] at hs₁; cases hs₁
      by_cases hj' : j + 1 < n
      · refine ⟨j + 1, hj', ?_⟩
        rw [TStep.silentAbove?_add, hjs, Option.bind_some]
        exact TStep.silentAbove?_succ.mpr ⟨_, hst, hk₁, rfl⟩
      · rw [show n - j - 1 = 0 by omega] at h₁
        simp only [TStep.silentAbove?_zero, Option.some.injEq] at h₁
        refine ⟨0, hn, ?_⟩
        rw [TStep.silentAbove?_zero, h₁]
  intro t z hz
  exact key ⟨0, hn, rfl⟩ hz

/-- **A silent cycle checked by `silentWhile?` is a silent run inside `P`.** -/
theorem silentIn_of_cycle {P : S → Bool} {k n : Nat} {y : S} (hn : 0 < n)
    (h : silentWhile? st dep P k n y = some y) : SilentIn st dep k (P · = true) y := by
  obtain ⟨hcyc, hP⟩ := silentWhile?_spec h
  refine ⟨TStep.silentAbove_of_cycle hn hcyc, fun t z hz => ?_⟩
  obtain ⟨j, hj, hjz⟩ := cycle_states hn hcyc hz
  exact hP j z hj hjz

/-- **Nothing excuses an activation that comes back to its depth**: on a silent cycle through `y`
above `y`'s depth, every callee called inside the cycle returns, so no carve-out applies, under
both readings (as `TStep.actSilentDiv_of_cycle`). -/
theorem not_blocked_of_cycle {exempt : Nat → S → Prop} {rd : Excuse} {n : Nat} {y : S}
    (hn : 0 < n) (hcyc : TStep.silentAbove? st dep (dep y) n y = some y) :
    ¬ TStep.Excused st dep exempt rd (dep y) y := by
  rintro ⟨t', z, d, hz, hcov, -, -, hdiv⟩
  obtain ⟨-, m, hm, hzy⟩ := TStep.Star.recurs_of_cycle hn hcyc ⟨n, hn, hcyc⟩ hz
  have h₁ := hdiv.le_of_silentAbove? hzy hm
  have h₂ := hcov.lt
  omega

end Generic

end LLVM2Lean.IR
