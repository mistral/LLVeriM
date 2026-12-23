import FVM.Libraries.Concurrency.Pool.Terminates

/-!
# The fair measure rule

Provisional: a rule that proves fair termination (`PoolTerminatesFair`, `Pool.Terminates`) of a
program that does not terminate at every pool oracle, such as one with a spin wait: a thread that
keeps stepping until another thread's move lets it on (docs: pool,
"Termination of pool runs"). Holds:

1. **A run that does not terminate is an infinite run** (`exists_isRun_of_not_terminatesAt`): from
   a configuration of an invariant that every move of a thread that can move keeps, from which no
   move diverges and no stop or fault is bad, a run that does not terminate at an oracle is that
   oracle's infinite run of pool steps (`IsRun`, `Pool.Fair`), through configurations of the
   invariant. It is classical: the run either halts, with an end that is not bad, or goes on
   forever. A thread step that diverges is excluded by hypothesis, since it is no infinite run of
   pool steps.
2. **The fair measure rule** (`fairEnd_of_helper_wf`): an invariant `Inv` and a rank `ν` in a
   well-founded relation that no move raises; in every configuration of `Inv` where a thread can
   move, a **helper** `h` (`H k h`): a thread that can move, whose own moves lower `ν`, or keep it
   and lower the helper's distance `d k h`, keeping it a helper; and a move of another thread that
   keeps `ν` keeps `h` a helper without raising its distance. At an oracle whose infinite run, if
   any, is weakly fair to every thread (`FairRuns Criterion.all`), the run from a configuration of
   `Inv` terminates. On an infinite run `ν` settles, as it never rises in a well-founded relation;
   from then on the helper stays a helper, so it stays able to move, and weak fairness schedules it
   infinitely often, each time lowering its distance, which the other threads' moves never raise:
   no infinite run is fair. A fall of `ν` binds nothing, so the helper may change at every fall.
   `fairEnd_of_helper` is the rule at natural-number ranks, its instance at `<` on `Nat`.

This is the form of the source's rule (credits below): ranks in any well-founded relation, the
helper free to change whenever the rank falls. The source gives each helpful assertion a rank of
its own; here one rank `ν` serves every configuration and the helper is chosen in each, and the
distance `d` counts the helper's moves within one rank (`d := fun _ _ => 0` asks each of its moves
to lower `ν`, the source's shape; a lexicographic rank folds a distance into `ν`). The rule reads
weak fairness under the criterion that selects every thread; under another criterion (`started`,
`hsa`, `lobe`, `Pool.Fair`) a proof also needs the helper selected from some step on, and no rule
here states it (docs: pool, "Termination of pool runs").

A spin wait is the rule's case: `ν` counts what the threads have left to do; the spinning thread's
move that finds the flag unset keeps `ν` and the configuration, and the helper is the thread that
sets the flag, whose move lowers `ν`.

**Credits.** The rule is a well-founded rule for termination under justice (weak fairness): a
ranking that no step raises and that a helpful step, enabled until it is taken, lowers. Lehmann,
Pnueli and Stavi give methods of this kind for termination under impartiality, justice and fairness
(D. Lehmann, A. Pnueli and J. Stavi, "Impartiality, Justice and Fairness: The Ethics of Concurrent
Termination", ICALP 1981, LNCS 115; not read, known from its abstract and secondary accounts). The
form here follows rule WELL-J of Z. Manna and A. Pnueli, "Temporal Verification of Reactive
Systems: Progress", draft, 1996, chapter 1, "Response", §1.4 (docs: credits, "The pool").
-/

namespace FVM.Concurrency

open FVM FVM.Memory Lean.Order

variable {σ μ ε E C R M : Type} {p : Prog σ μ ε E C R M} {po : POrc}
  {bad : Out σ μ ε E C R → Prop}

/-! ## What a pool step does -/

/-- **A pool step that returns** stopped with no thread able to move, or moved the thread the
scheduler picked, one that can move: without a fault, on to the next step index or to the end when
no thread can move after it, or into its fault. -/
theorem poolStep_ret_cases {n : Nat} {k : Cfg σ μ E C R} {es : List (Ev E M)}
    {y : (Nat × Cfg σ μ E C R) ⊕ Out σ μ ε E C R} (h : poolStep p po (n, k) = .ret es y) :
    (k.readyList = [] ∧ y = .inr (.ok (), k)) ∨
      ∃ i, k.pick (po.sched n) = some i ∧ i ∈ k.readyList ∧
        ((∃ k', move p po k i = some (.ret es (.ok (), k')) ∧
            y = if k'.readyList.isEmpty then .inr (.ok (), k') else .inl (n + 1, k')) ∨
          ∃ f k', move p po k i = some (.ret es (.error f, k')) ∧
            y = .inr (.error (i, f), k')) := by
  simp only [poolStep] at h
  cases hp : k.pick (po.sched n) with
  | none =>
    rw [hp] at h
    dsimp only at h
    cases h
    exact .inl ⟨pick_eq_none.mp hp, rfl⟩
  | some i =>
    rw [hp] at h
    dsimp only at h
    have hi : i ∈ k.readyList := List.mem_of_getElem? hp
    refine .inr ⟨i, rfl, hi, ?_⟩
    cases hm : move p po k i with
    | none =>
      have := move_isSome p po k i
      rw [hm, pick_ready hp] at this
      cases this
    | some x =>
      rw [hm] at h; dsimp only at h
      cases x with
      | div s => cases h
      | ret l q =>
        rw [T.map_ret] at h
        cases h
        obtain ⟨res, k'⟩ := q
        cases res with
        | ok u => cases u; exact .inl ⟨k', rfl, rfl⟩
        | error f => exact .inr ⟨f, k', rfl, rfl⟩

/-- **A pool step that diverges** is the divergence of a move of a thread that can move. -/
theorem poolStep_div_cases {n : Nat} {k : Cfg σ μ E C R} {s : Str (Ev E M)}
    (h : poolStep p po (n, k) = .div s) :
    ∃ i, i ∈ k.readyList ∧ ∃ s', move p po k i = some (.div s') := by
  simp only [poolStep] at h
  cases hp : k.pick (po.sched n) with
  | none => rw [hp] at h; dsimp only at h; cases h
  | some i =>
    rw [hp] at h
    dsimp only at h
    refine ⟨i, List.mem_of_getElem? hp, ?_⟩
    cases hm : move p po k i with
    | none => rw [hm] at h; dsimp only at h; cases h
    | some x =>
      rw [hm] at h; dsimp only at h
      cases x with
      | div s' => exact ⟨s', rfl⟩
      | ret l q => rw [T.map_ret] at h; cases h

/-! ## A run that does not terminate is an infinite run -/

section Infinite

variable (Inv : Cfg σ μ E C R → Prop)
  (hstop : ∀ k, Inv k → k.readyList = [] → ¬ bad (.ok (), k))
  (hnext : ∀ k i l k', Inv k → i ∈ k.readyList → move p po k i = some (.ret l (.ok (), k')) →
    Inv k')
  (hfault : ∀ k i l f k', Inv k → i ∈ k.readyList →
    move p po k i = some (.ret l (.error f, k')) → ¬ bad (.error (i, f), k'))
  (hdiv : ∀ k i s, Inv k → i ∈ k.readyList → move p po k i ≠ some (.div s))

include hstop hnext hfault in
/-- A step of the run from a configuration of `Inv` that ends the run ends it with an end that is
not bad. -/
private theorem ret_not_bad {x : Nat × Cfg σ μ E C R} (hx : Inv x.2) {es : List (Ev E M)}
    {o : Out σ μ ε E C R} (h : toTStep (poolStep p po) x = (es, .inr o)) : ¬ bad o := by
  obtain ⟨n, k⟩ := x
  cases hp : poolStep p po (n, k) with
  | div s => simp [toTStep, hp] at h
  | ret l y =>
    have e : l = es ∧ y = .inr o := by simpa [toTStep, hp] using h
    obtain ⟨rfl, rfl⟩ := e
    rcases poolStep_ret_cases hp with ⟨hr, hy⟩ | ⟨i, -, hi, ⟨k', hm, hy⟩ | ⟨f, k', hm, hy⟩⟩
    · cases hy; exact hstop k hx hr
    · by_cases he : k'.readyList.isEmpty
      · simp only [he, ↓reduceIte] at hy
        cases hy
        exact hstop k' (hnext k i l k' hx hi hm) (List.isEmpty_iff.mp he)
      · simp only [he, Bool.false_eq_true, ↓reduceIte] at hy; cases hy
    · cases hy; exact hfault k i l f k' hx hi hm

include hnext hdiv in
/-- A step of the run from a configuration of `Inv` that goes on is a pool step that returns, to
the next step index and a configuration of `Inv`. -/
private theorem cont_step {x x' : Nat × Cfg σ μ E C R} (hx : Inv x.2) {es : List (Ev E M)}
    (h : toTStep (poolStep p po) x = (es, .inl x')) :
    poolStep p po x = .ret es (.inl x') ∧ x'.1 = x.1 + 1 ∧ Inv x'.2 := by
  obtain ⟨n, k⟩ := x
  cases hp : poolStep p po (n, k) with
  | div s =>
    obtain ⟨i, hi, s', hm⟩ := poolStep_div_cases hp
    exact absurd hm (hdiv k i s' hx hi)
  | ret l y =>
    have e : l = es ∧ y = .inl x' := by simpa [toTStep, hp] using h
    obtain ⟨rfl, rfl⟩ := e
    obtain ⟨m, k'⟩ := x'
    obtain ⟨rfl, i, hpk, hm⟩ := poolStep_inl hp
    exact ⟨rfl, rfl, hnext k i l k' hx (List.mem_of_getElem? hpk) hm⟩

/-- The states of a step sequence from `x`, the state each step goes on to, or the same state once
a step leaves. -/
private def stateAt (st : TStep (Ev E M) (Nat × Cfg σ μ E C R) (Out σ μ ε E C R))
    (x : Nat × Cfg σ μ E C R) : Nat → Nat × Cfg σ μ E C R
  | 0 => x
  | n + 1 =>
    match (st (stateAt st x n)).2 with
    | .inl x' => x'
    | .inr _ => stateAt st x n

include hstop hnext hfault hdiv in
/-- **A run from a configuration of `Inv` that does not terminate is an infinite run** through
configurations of `Inv`, when every move of a thread that can move from `Inv` that ends without a
fault stays in `Inv`, no stop and no fault from `Inv` is bad, and no move from `Inv` diverges. The
converse of `not_poolTerminatesAt_of_isRun`, classical: the run halts with an end that is not bad,
or never halts, and a run that never halts with no diverging step is the infinite run of its pool
steps. -/
theorem exists_isRun_of_not_terminatesAt {k : Cfg σ μ E C R} (hk : Inv k)
    (hnt : ¬ PoolTerminatesAt p po bad k) :
    ∃ r ls, r 0 = k ∧ IsRun p po r ls ∧ ∀ n, Inv (r n) := by
  have hhalt : ∀ x t o, TStep.Halts (toTStep (poolStep p po)) x t o → Inv x.2 → ¬ bad o := by
    intro x t o hh
    induction hh with
    | ret x es o hs => exact fun hx => ret_not_bad Inv hstop hnext hfault hx hs
    | next x x' es t o hs _ ih =>
      exact fun hx => ih (cont_step Inv hnext hdiv hx hs).2.2
  have hdv : TStep.Diverges (toTStep (poolStep p po)) (0, k) :=
    Classical.byContradiction fun hnd =>
      hnt (TStep.terminates_iff.mpr ⟨hnd, fun t o hh => hhalt _ t o hh hk⟩)
  let x := stateAt (toTStep (poolStep p po)) (0, k)
  have hx : ∀ n, TStep.Diverges (toTStep (poolStep p po)) (x n) ∧ Inv (x n).2 ∧ (x n).1 = n := by
    intro n
    induction n with
    | zero => exact ⟨hdv, hk, rfl⟩
    | succ n ih =>
      obtain ⟨hd, hi, hn⟩ := ih
      cases hd with
      | next _ x' es hs hd' =>
        have e : x (n + 1) = x' := by
          show (match (toTStep (poolStep p po) (x n)).2 with
            | .inl x' => x'
            | .inr _ => x n) = x'
          rw [hs]
        obtain ⟨-, h1, h2⟩ := cont_step Inv hnext hdiv hi hs
        rw [e]
        exact ⟨hd', h2, by rw [h1, hn]⟩
  refine ⟨fun n => (x n).2, fun n => (toTStep (poolStep p po) (x n)).1, rfl, fun n => ?_,
    fun n => (hx n).2.1⟩
  obtain ⟨hd, hi, hn⟩ := hx n
  cases hd with
  | next _ x' es hs _ =>
    have e : x (n + 1) = x' := by
      show (match (toTStep (poolStep p po) (x n)).2 with
        | .inl x' => x'
        | .inr _ => x n) = x'
      rw [hs]
    obtain ⟨h0, h1, -⟩ := cont_step Inv hnext hdiv hi hs
    have hxn : x n = (n, (x n).2) := Prod.ext hn rfl
    have hx' : x' = (n + 1, (x (n + 1)).2) := by rw [e]; exact Prod.ext (by rw [h1, hn]) rfl
    show poolStep p po (n, (x n).2) = .ret (toTStep (poolStep p po) (x n)).1 (.inl (n + 1, _))
    rw [← hxn, hs, ← hx']
    exact h0

end Infinite

/-! ## The fair measure rule -/

/-- A well-founded relation is irreflexive. -/
private theorem wf_irrefl {W : Type} {rel : W → W → Prop} (hwf : WellFounded rel) (a : W) :
    ¬ rel a a := by
  have key : ∀ x, Acc rel x → ¬ rel x x := by
    intro x hx
    induction hx with
    | intro x _ ih => exact fun hxx => ih x hxx hxx
  exact key a (hwf.apply a)

/-- A sequence that at each step stays or falls in a well-founded relation is constant from some
point on. -/
private theorem eventually_const {W : Type} {rel : W → W → Prop} (hwf : WellFounded rel)
    (f : Nat → W) (hf : ∀ n, f (n + 1) = f n ∨ rel (f (n + 1)) (f n)) :
    ∃ N, ∀ n, N ≤ n → f n = f N := by
  suffices key : ∀ v a, f a = v → ∃ N, ∀ n, N ≤ n → f n = f N from key _ 0 rfl
  intro v
  refine hwf.induction (C := fun v => ∀ a, f a = v → ∃ N, ∀ n, N ≤ n → f n = f N) v ?_
  intro v ih a ha
  -- from `a`, `f` stays at `f a` up to `a + j`, or has fallen below `f a` somewhere
  have hsplit : ∀ j, (∀ i, i ≤ j → f (a + i) = f a) ∨ ∃ m, rel (f m) (f a) := by
    intro j
    induction j with
    | zero => exact .inl fun i hi => by rw [Nat.le_zero.mp hi, Nat.add_zero]
    | succ j ihj =>
      rcases ihj with hall | hex
      · have hj := hall j (Nat.le_refl j)
        rcases hf (a + j) with heq | hlt
        · refine .inl fun i hi => ?_
          rcases Nat.lt_or_eq_of_le hi with hi | rfl
          · exact hall i (Nat.le_of_lt_succ hi)
          · rw [← Nat.add_assoc, heq, hj]
        · refine .inr ⟨a + j + 1, ?_⟩
          rw [← hj]; exact hlt
      · exact .inr hex
  -- `rel` need not be transitive: descend at the first fall, or stay forever
  by_cases hc : ∃ m, rel (f m) (f a)
  · obtain ⟨m, hm⟩ := hc
    exact ih (f m) (ha ▸ hm) m rfl
  · refine ⟨a, fun n hn => ?_⟩
    rcases hsplit (n - a) with hall | hex
    · have := hall (n - a) (Nat.le_refl _)
      rwa [Nat.add_sub_cancel' hn] at this
    · exact absurd hex hc

/-- **The fair measure rule**: an invariant `Inv` kept by every move of a thread that can move and
ends without a fault, and a rank `ν` in a well-founded relation `rel` that no such move raises (it
stays, or falls in `rel`); no stop and no fault from `Inv` is bad, and no move from `Inv` diverges;
in every configuration of `Inv` where a thread can move, a helper `h` (`H k h`), which can move
(`hready`): a move of `h` lowers `ν`, or keeps `h` a helper and lowers its distance `d k h`
(`hself`), and a move of another thread that keeps `ν` keeps `h` a helper without raising its
distance (`hother`). Then the run from a configuration of `Inv` terminates at every oracle whose
infinite run, if any, is weakly fair to every thread. A move that lowers `ν` binds nothing: the
helper of the next configuration may be another thread. The distance is the helper's own count
within one rank; `d := fun _ _ => 0` asks every move of the helper to lower `ν`, the shape of the
well-founded rule under justice that this rule states (module doc), and a lexicographic rank folds a
distance into `ν`. -/
theorem fairEnd_of_helper_wf {W : Type} {rel : W → W → Prop} (hwf : WellFounded rel)
    (Inv : Cfg σ μ E C R → Prop) (ν : Cfg σ μ E C R → W)
    (H : Cfg σ μ E C R → Tid → Prop) (d : Cfg σ μ E C R → Tid → Nat)
    (hstop : ∀ k, Inv k → k.readyList = [] → ¬ bad (.ok (), k))
    (hnext : ∀ k i l k', Inv k → i ∈ k.readyList → move p po k i = some (.ret l (.ok (), k')) →
      Inv k' ∧ (ν k' = ν k ∨ rel (ν k') (ν k)))
    (hfault : ∀ k i l f k', Inv k → i ∈ k.readyList →
      move p po k i = some (.ret l (.error f, k')) → ¬ bad (.error (i, f), k'))
    (hdiv : ∀ k i s, Inv k → i ∈ k.readyList → move p po k i ≠ some (.div s))
    (hhelp : ∀ k, Inv k → k.readyList ≠ [] → ∃ h, H k h)
    (hready : ∀ k h, Inv k → H k h → k.ready h = true)
    (hself : ∀ k h l k', Inv k → H k h → h ∈ k.readyList →
      move p po k h = some (.ret l (.ok (), k')) → rel (ν k') (ν k) ∨ (H k' h ∧ d k' h < d k h))
    (hother : ∀ k h i l k', Inv k → H k h → i ≠ h → i ∈ k.readyList →
      move p po k i = some (.ret l (.ok (), k')) → ν k' = ν k → H k' h ∧ d k' h ≤ d k h) :
    ∀ k, Inv k → FairRuns Criterion.all p po k → PoolTerminatesAt p po bad k := by
  intro k hk hf
  refine Classical.byContradiction fun hnt => ?_
  obtain ⟨r, ls, h0, hr, hinv⟩ := exists_isRun_of_not_terminatesAt Inv hstop
    (fun k i l k' hk hi hm => (hnext k i l k' hk hi hm).1) hfault hdiv hk hnt
  have hfair := hf r ls h0 hr
  -- each step of the run is an ok move of the thread the scheduler picks
  have hstep : ∀ n, ∃ i, IsRun.sched po r n = some i ∧ i ∈ (r n).readyList ∧
      move p po (r n) i = some (.ret (ls n) (.ok (), r (n + 1))) := by
    intro n
    obtain ⟨-, i, hp, hm⟩ := poolStep_inl (hr n)
    exact ⟨i, hp, List.mem_of_getElem? hp, hm⟩
  -- the rank settles at step `N`, as it never rises in a well-founded relation
  obtain ⟨N, hN⟩ := eventually_const hwf (fun n => ν (r n)) fun n =>
    let ⟨_, _, hi, hm⟩ := hstep n
    (hnext _ _ _ _ (hinv n) hi hm).2
  obtain ⟨i₀, -, hi₀, -⟩ := hstep N
  obtain ⟨h, hH⟩ := hhelp (r N) (hinv N) (List.ne_nil_of_mem hi₀)
  -- from `N` on, `h` stays a helper, its distance never rises, and falls when `h` moves
  have hkeep : ∀ n, N ≤ n → H (r n) h → H (r (n + 1)) h ∧ d (r (n + 1)) h ≤ d (r n) h ∧
      (IsRun.sched po r n = some h → d (r (n + 1)) h < d (r n) h) := by
    intro n hn hHn
    obtain ⟨i, hs, hi, hm⟩ := hstep n
    have hν : ν (r (n + 1)) = ν (r n) := by
      rw [hN n hn, hN (n + 1) (Nat.le_succ_of_le hn)]
    by_cases hih : i = h
    · subst hih
      rcases hself _ _ _ _ (hinv n) hHn hi hm with hlt | ⟨hH', hd⟩
      · rw [hν] at hlt; exact absurd hlt (wf_irrefl hwf _)
      · exact ⟨hH', Nat.le_of_lt hd, fun _ => hd⟩
    · obtain ⟨hH', hd⟩ := hother _ _ _ _ _ (hinv n) hHn hih hi hm hν
      exact ⟨hH', hd, fun hsh => absurd (Option.some.inj (hs.symm.trans hsh)) hih⟩
  have hHall : ∀ j, H (r (N + j)) h := by
    intro j
    induction j with
    | zero => exact hH
    | succ j ih => exact (hkeep (N + j) (Nat.le_add_right N j) ih).1
  have hHat : ∀ m, N ≤ m → H (r m) h := fun m hm => by
    have := hHall (m - N)
    rwa [Nat.add_sub_cancel' hm] at this
  -- weak fairness schedules the helper infinitely often
  have hinf : InfOften (fun m => IsRun.sched po r m = some h) :=
    hfair h ⟨N, fun m hm => ⟨hready _ _ (hinv m) (hHat m hm), trivial⟩⟩
  have hanti : ∀ a b, N ≤ a → a ≤ b → d (r b) h ≤ d (r a) h := by
    intro a b ha hab
    induction hab with
    | refl => exact Nat.le_refl _
    | step hle ih =>
      exact Nat.le_trans (hkeep _ (Nat.le_trans ha hle) (hHat _ (Nat.le_trans ha hle))).2.1 ih
  -- each time it is scheduled its distance falls, and it never rises: a contradiction
  have hdesc : ∀ j, ∃ n, N ≤ n ∧ d (r n) h + j ≤ d (r N) h := by
    intro j
    induction j with
    | zero => exact ⟨N, Nat.le_refl _, Nat.le_refl _⟩
    | succ j ih =>
      obtain ⟨n, hn, hdn⟩ := ih
      obtain ⟨m, hm, hsm⟩ := hinf n
      have h1 := hanti n m hn hm
      have h2 := (hkeep m (Nat.le_trans hn hm) (hHat m (Nat.le_trans hn hm))).2.2 hsm
      exact ⟨m + 1, Nat.le_succ_of_le (Nat.le_trans hn hm), by omega⟩
  obtain ⟨n, -, hn⟩ := hdesc (d (r N) h + 1)
  omega


/-- **The fair measure rule at natural-number ranks**: `fairEnd_of_helper_wf` at `<` on `Nat`. An
invariant `Inv` kept by every move of a thread that can move and ends without a fault, and a
measure `ν` that no such move raises; no stop and no fault from `Inv` is bad, and no move from `Inv`
diverges; in every configuration of `Inv` where a thread can move, a helper `h` (`H k h`), which can
move (`hready`): a move of `h` lowers `ν`, or keeps `h` a helper and lowers its distance `d k h`
(`hself`), and a move of another thread that keeps `ν` keeps `h` a helper without raising its
distance (`hother`). Then the run from a configuration of `Inv` terminates at every oracle whose
infinite run, if any, is weakly fair to every thread. -/
theorem fairEnd_of_helper (Inv : Cfg σ μ E C R → Prop) (ν : Cfg σ μ E C R → Nat)
    (H : Cfg σ μ E C R → Tid → Prop) (d : Cfg σ μ E C R → Tid → Nat)
    (hstop : ∀ k, Inv k → k.readyList = [] → ¬ bad (.ok (), k))
    (hnext : ∀ k i l k', Inv k → i ∈ k.readyList → move p po k i = some (.ret l (.ok (), k')) →
      Inv k' ∧ ν k' ≤ ν k)
    (hfault : ∀ k i l f k', Inv k → i ∈ k.readyList →
      move p po k i = some (.ret l (.error f, k')) → ¬ bad (.error (i, f), k'))
    (hdiv : ∀ k i s, Inv k → i ∈ k.readyList → move p po k i ≠ some (.div s))
    (hhelp : ∀ k, Inv k → k.readyList ≠ [] → ∃ h, H k h)
    (hready : ∀ k h, Inv k → H k h → k.ready h = true)
    (hself : ∀ k h l k', Inv k → H k h → h ∈ k.readyList →
      move p po k h = some (.ret l (.ok (), k')) → ν k' < ν k ∨ (H k' h ∧ d k' h < d k h))
    (hother : ∀ k h i l k', Inv k → H k h → i ≠ h → i ∈ k.readyList →
      move p po k i = some (.ret l (.ok (), k')) → ν k' = ν k → H k' h ∧ d k' h ≤ d k h) :
    ∀ k, Inv k → FairRuns Criterion.all p po k → PoolTerminatesAt p po bad k :=
  fairEnd_of_helper_wf (rel := (· < ·)) Nat.lt_wfRel.wf Inv ν H d hstop
    (fun k i l k' hk hi hm =>
      let ⟨h1, h2⟩ := hnext k i l k' hk hi hm
      ⟨h1, Nat.eq_or_lt_of_le h2⟩)
    hfault hdiv hhelp hready hself hother

end FVM.Concurrency
