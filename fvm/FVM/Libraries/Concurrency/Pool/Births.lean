import FVM.Libraries.Concurrency.Pool.Automaton
import FVM.Libraries.Concurrency.Pool.Run.Ids

/-!
# Births: the start a thread was given, read off its parent

The run lemma (`RunJ.accepts`) reads each thread's events on its own, from one of its starts: a
thread a move creates starts at some state the invariant holds of (`ThreadAuto.Follows.spawn`),
unrelated to its parent's reading. A fact that counts threads, such as "the code a thread starts
at runs on one thread", has no per-thread form, and the ids do not supply it: an id names the
parent and the count of its creations, not what the child runs, and a creation that fails creates
nothing, so the `n`-th creation of the code need not be the `n`-th child.

**Births** (`ThreadAuto.Births`) tie a child's start to its parent's reading: a parent's state may
have given a thread a tag (`give q t`), kept by every later step, and a start carries a tag
(`tag q₀`). The moves follow the invariant with births (`ThreadAuto.Births.Follows`) when, besides
the step and fault clauses of `ThreadAuto.Follows`, every thread a move creates starts at a state
whose tag the parent's state after the move gives it. **The run lemma with births**
(`RunJ.births`) then fixes one reading per thread (`W t`, from its start `(W t).1` to `(W t).2`):
every thread's events are read along it, each fault comes at a state `Ends` places it at, and
every thread the run creates that has events was given its start's tag by a parent `i`, whose
events hold the child's spawn, at the end of `i`'s own reading `W i`. The proof is the run lemma's
induction, with the readings held in one function so that the parent's and the child's are the
same ones (`ThreadAuto.Births.ReadsLog`).
-/

namespace FVM.Concurrency

open FVM FVM.Memory

/-- **Births over an automaton's states**: the tag a reading at state `q` has given thread `t`
(`give q t`), kept by every later step (`keep`), and the tag a reading started at `q₀` carries
(`tag q₀`). A parent's automaton records at a creation the tag it gives the child, and the child's
start carries it. -/
structure ThreadAuto.Births {α Q : Type} (A : ThreadAuto α Q) (κ : Type) where
  /-- the tag a reading at `q` has given thread `t`, if any -/
  give : Q → Tid → Option κ
  /-- the tag a reading started at `q₀` carries, if any -/
  tag : Q → Option κ
  /-- a tag given stays given -/
  keep : ∀ {q q' : Q} {a : α}, A.step q a q' → ∀ t c, give q t = some c → give q' t = some c

/-- **A tag given stays given along a reading.** -/
theorem ThreadAuto.Births.reads_keep {α Q κ : Type} {A : ThreadAuto α Q} (B : A.Births κ)
    {q q' : Q} {w : List α} (h : A.Reads q w q') {t : Tid} {c : κ}
    (hc : B.give q t = some c) : B.give q' t = some c := by
  induction h with
  | nil => exact hc
  | cons hs _ ih => exact ih (B.keep hs t c hc)

variable {σ μ ε E C R M Q κ : Type}

/-- **Thread `t`'s events in `L` are read along `w`**: from the start `w.1` of `t` to `w.2`. -/
def ThreadAuto.ReadsIn (A : ThreadAuto (PoolEv E M) Q) (L : List (Ev E M)) (t : Tid)
    (w : Q × Q) : Prop :=
  A.init t w.1 ∧ A.Reads w.1 (L.filterMap (selThr t)) w.2

/-- **An invariant the automaton follows, with births**: `ThreadAuto.Follows` with its `spawn`
clause tied to the step's reading.
* `step`: a move without a fault of thread `i` from an entry `Inv i` holds of at `q` emits events
  the automaton reads from `q` to some `q'`, leaves the thread at an entry `Inv i` holds of at
  `q'`, and starts each thread `t` it creates at an entry `Inv t` holds of at one of `t`'s starts
  `q₀`, whose tag the parent's state `q'` gives `t`;
* `fault`: as `ThreadAuto.Follows.fault`. -/
structure ThreadAuto.Births.Follows {A : ThreadAuto (PoolEv E M) Q} (B : A.Births κ)
    (J : Judge σ μ ε E C R M) (p : Prog σ μ ε E C R M) (po : POrc)
    (Inv : Tid → Thr σ μ E C R → Q → Prop) (Ends : Tid → Fault ε → Q → Prop) : Prop where
  /-- a move without a fault is read, keeps the invariant, and starts each thread it creates at
  the invariant, at a start whose tag the parent's new state gives it -/
  step : ∀ {k k' : Cfg σ μ E C R} {i : Tid} {th : Thr σ μ E C R} {q : Q} {l : List (Ev E M)},
    k.get i = some th → Inv i th.own q → MoveOk p po k i l k' →
    ∃ q', A.Reads q (l.map Prod.snd) q' ∧ (∀ th', k'.get i = some th' → Inv i th'.own q') ∧
      ∀ t u, k.get t = none → k'.get t = some u →
        ∃ q₀ c, A.init t q₀ ∧ Inv t u.own q₀ ∧ B.give q' t = some c ∧ B.tag q₀ = some c
  /-- a faulting move's judged events are read, to a state at which the thread may stop in its
  fault -/
  fault : ∀ {k k' : Cfg σ μ E C R} {i : Tid} {th : Thr σ μ E C R} {q : Q} {f : Fault ε}
    {l' l'' : List (Ev E M)}, k.get i = some th → Inv i th.own q →
    MoveFault p po k i l' f k' → J k i f l' l'' →
    ∃ q', A.Reads q (l''.map Prod.snd) q' ∧ Ends i f q'

/-- **Births forgotten**: an invariant followed with births is followed (`RunJ.accepts`,
`RunJ.ends_at` apply). -/
theorem ThreadAuto.Births.Follows.toFollows {A : ThreadAuto (PoolEv E M) Q} {B : A.Births κ}
    {J : Judge σ μ ε E C R M} {p : Prog σ μ ε E C R M} {po : POrc}
    {Inv : Tid → Thr σ μ E C R → Q → Prop} {Ends : Tid → Fault ε → Q → Prop}
    (h : B.Follows J p po Inv Ends) : A.Follows J p po Inv Ends where
  step hth hv hm := by
    obtain ⟨q', hr, hv', -⟩ := h.step hth hv hm
    exact ⟨q', hr, hv'⟩
  spawn hth hv hm ht hu := by
    obtain ⟨q', -, -, hb⟩ := h.step hth hv hm
    obtain ⟨q₀, -, hi, hv₀, -⟩ := hb _ _ ht hu
    exact ⟨q₀, hi, hv₀⟩
  fault := h.fault

/-- **Every thread's events in a log read, with births**, what the run lemma with births keeps
along a run from `k₀`, each thread's reading fixed by `W`: a thread that does not exist at `k` has
no event and is not silenced; one that exists has its events read along `W t`, to a state at which
its entry satisfies `Inv` unless it was silenced, and at which `Ends` holds of its fault if it was;
and one that exists but not in `k₀` was given the tag of its start `(W t).1` by an existing thread
`i`, whose events hold `t`'s spawn, at `i`'s state `(W i).2`. -/
def ThreadAuto.Births.ReadsLog {A : ThreadAuto (PoolEv E M) Q} (B : A.Births κ)
    (Inv : Tid → Thr σ μ E C R → Q → Prop) (Ends : Tid → Fault ε → Q → Prop)
    (k₀ k : Cfg σ μ E C R) (L : List (Ev E M)) (As : List (Tid × Fault ε)) (W : Tid → Q × Q) :
    Prop :=
  (∀ t, k.get t = none → L.filterMap (selThr t) = [] ∧ ∀ f, (t, f) ∉ As) ∧
    (∀ t u, k.get t = some u → A.ReadsIn L t (W t) ∧
      ((∀ f, (t, f) ∉ As) → Inv t u.own (W t).2) ∧ ∀ f, (t, f) ∈ As → Ends t f (W t).2) ∧
    ∀ t, k₀.get t = none → k.has t = true →
      ∃ i c kd, i ≠ t ∧ k.has i = true ∧ PoolEv.spawn t kd ∈ L.filterMap (selThr i) ∧
        B.give (W i).2 t = some c ∧ B.tag (W t).1 = some c

section Births

variable {A : ThreadAuto (PoolEv E M) Q} {B : A.Births κ} {J : Judge σ μ ε E C R M}
  {p : Prog σ μ ε E C R M} {po : POrc} {Inv : Tid → Thr σ μ E C R → Q → Prop}
  {Ends : Tid → Fault ε → Q → Prop} {k₀ : Cfg σ μ E C R}

/-- **The start keeps what the run lemma with births keeps**: each thread of `k₀` read from one of
its starts, no thread created yet. -/
theorem ThreadAuto.Births.ReadsLog.start [Nonempty Q]
    (hinit : ∀ t th, k₀.get t = some th → ∃ q₀, A.init t q₀ ∧ Inv t th.own q₀) :
    ∃ W, B.ReadsLog Inv Ends k₀ k₀ [] [] W := by
  have hc : ∀ t, ∃ q₀ : Q, ∀ th, k₀.get t = some th → A.init t q₀ ∧ Inv t th.own q₀ := by
    intro t
    cases ht : k₀.get t with
    | none => exact ⟨Classical.ofNonempty, fun _ h => nomatch h⟩
    | some th =>
      obtain ⟨q₀, hi, hv⟩ := hinit t th ht
      exact ⟨q₀, fun th' h => by cases h; exact ⟨hi, hv⟩⟩
  obtain ⟨g, hg⟩ := Classical.axiomOfChoice hc
  refine ⟨fun t => (g t, g t), fun t _ => ⟨rfl, fun _ h => nomatch h⟩, fun t u hu => ?_,
    fun t ht hk => ?_⟩
  · obtain ⟨hi, hv⟩ := hg t u hu
    exact ⟨⟨hi, .nil _⟩, fun _ => hv, fun _ h => nomatch h⟩
  · simp [Cfg.has, ht] at hk

/-- **A move without a fault keeps what the run lemma with births keeps**: the mover's reading
goes on to its new state, each thread the move creates is read from the start its births give,
tagged as the mover's new state gives it, and every other reading stays. -/
theorem ThreadAuto.Births.ReadsLog.step [Nonempty Q] (hF : B.Follows J p po Inv Ends)
    {L l : List (Ev E M)} {k k' : Cfg σ μ E C R} {As : List (Tid × Fault ε)} {i : Tid}
    {W : Tid → Q × Q} (hg : B.ReadsLog Inv Ends k₀ k L As W) (hni : ∀ g, (i, g) ∉ As)
    (hm : MoveOk p po k i l k') : ∃ W', B.ReadsLog Inv Ends k₀ k' (L ++ l) As W' := by
  obtain ⟨ihn, ihs, ihb⟩ := hg
  have hc := MoveOk.cases hm
  have htags := (move_tags hm).2.1
  obtain ⟨th, hth⟩ := Cfg.has_iff.mp hc.has
  obtain ⟨⟨hii, hri⟩, hvi, -⟩ := ihs i th hth
  obtain ⟨q', hr', hv', hnew⟩ := hF.step hth (hvi hni) hm
  have hch : ∀ t, ∃ q₀ : Q, ∀ u, k.get t = none → k'.get t = some u →
      A.init t q₀ ∧ Inv t u.own q₀ ∧ ∃ c, B.give q' t = some c ∧ B.tag q₀ = some c := by
    intro t
    by_cases hx : ∃ u, k.get t = none ∧ k'.get t = some u
    · obtain ⟨u, hk, hu⟩ := hx
      obtain ⟨q₀, c, hi, hv, hgc, htc⟩ := hnew t u hk hu
      refine ⟨q₀, fun u' _ hu' => ?_⟩
      rw [hu] at hu'; cases hu'
      exact ⟨hi, hv, c, hgc, htc⟩
    · exact ⟨Classical.ofNonempty, fun u hk hu => absurd ⟨u, hk, hu⟩ hx⟩
  obtain ⟨g, hgc⟩ := Classical.axiomOfChoice hch
  obtain ⟨W', hWi, hWn, hWo⟩ : ∃ W' : Tid → Q × Q, W' i = ((W i).1, q') ∧
      (∀ t, t ≠ i → k.get t = none → W' t = (g t, g t)) ∧
      (∀ t, t ≠ i → k.get t ≠ none → W' t = W t) :=
    ⟨fun t => if t = i then ((W i).1, q') else if k.get t = none then (g t, g t) else W t,
      ite_eq_left rfl, fun t hti hk => by simp [hti, hk], fun t hti hk => by simp [hti, hk]⟩
  refine ⟨W', fun t ht => ?_, fun t u hu => ?_, fun t ht0 hk' => ?_⟩
  · have hkt : k.get t = none := by
      cases hk : k.get t with
      | none => rfl
      | some u =>
        have := hc.has_mono (Cfg.has_of_get hk)
        rw [Cfg.has, ht] at this; cases this
    have hti : t ≠ i := by rintro rfl; rw [hth] at hkt; cases hkt
    obtain ⟨hn, hna⟩ := ihn t hkt
    refine ⟨?_, hna⟩
    rw [List.filterMap_append, hn, filterMap_sel_of_tags htags, ite_eq_right hti]; rfl
  · unfold ThreadAuto.ReadsIn
    rw [List.filterMap_append, filterMap_sel_of_tags htags]
    by_cases hti : t = i
    · subst hti
      rw [hWi, ite_eq_left rfl]
      exact ⟨⟨hii, hri.append hr'⟩, fun _ => hv' u hu, fun g hg => absurd hg (hni g)⟩
    · rw [ite_eq_right hti, List.append_nil]
      cases hk : k.get t with
      | none =>
        obtain ⟨hn, hna⟩ := ihn t hk
        obtain ⟨hi, hv, -⟩ := hgc t u hk hu
        rw [hWn t hti hk, hn]
        exact ⟨⟨hi, .nil _⟩, fun _ => hv, fun g hg => absurd hg (hna g)⟩
      | some u₀ =>
        obtain ⟨u', hu', hown⟩ := hc.other hti hk
        rw [hu] at hu'; cases hu'
        obtain ⟨hrd, hv, hend⟩ := ihs t u₀ hk
        rw [hWo t hti (by simp [hk])]
        exact ⟨hrd, fun hn => by rw [hown]; exact hv hn, hend⟩
  · obtain ⟨u, hu⟩ := Cfg.has_iff.mp hk'
    have hi' : k'.has i = true := hc.has_mono (Cfg.has_of_get hth)
    cases hk : k.get t with
    | none =>
      have hti : t ≠ i := by rintro rfl; rw [hth] at hk; cases hk
      obtain ⟨-, -, c, hgv, htg⟩ := hgc t u hk hu
      have hsp : ∃ kd, PoolEv.spawn t kd ∈ (L ++ l).filterMap (selThr i) := by
        rcases (hc.has_iff t).mp hk' with h0 | ⟨v, kd, hm'⟩
        · simp [Cfg.has, hk] at h0
        · have hv : v = i := htags _ hm'
          subst hv
          refine ⟨kd, ?_⟩
          rw [List.filterMap_append, filterMap_sel_of_tags htags, ite_eq_left rfl]
          exact List.mem_append_right _ (List.mem_map.mpr ⟨_, hm', rfl⟩)
      obtain ⟨kd, hsp⟩ := hsp
      exact ⟨i, c, kd, Ne.symm hti, hi', hsp, by rw [hWi]; exact hgv,
        by rw [hWn t hti hk]; exact htg⟩
    | some u₀ =>
      obtain ⟨j, c, kd, hjt, hj, hsp, hgv, htg⟩ := ihb t ht0 (Cfg.has_of_get hk)
      have hft : (W' t).1 = (W t).1 := by
        by_cases hti : t = i
        · subst hti; rw [hWi]
        · rw [hWo t hti (by simp [hk])]
      refine ⟨j, c, kd, hjt, hc.has_mono hj,
        by rw [List.filterMap_append]; exact List.mem_append_left _ hsp, ?_,
        by rw [hft]; exact htg⟩
      by_cases hji : j = i
      · subst hji; rw [hWi]; exact B.reads_keep hr' hgv
      · obtain ⟨v, hv⟩ := Cfg.has_iff.mp hj
        rw [hWo j hji (by simp [hv])]; exact hgv

/-- **A faulting move, judged, keeps what the run lemma with births keeps**, its thread silenced:
the faulting thread's reading goes on to a state `Ends` holds of, and the move creates nothing. -/
theorem ThreadAuto.Births.ReadsLog.fault (hJ : J.OfThread p po) (hF : B.Follows J p po Inv Ends)
    {L l' l'' : List (Ev E M)} {k k' : Cfg σ μ E C R} {As : List (Tid × Fault ε)} {i : Tid}
    {f : Fault ε} {W : Tid → Q × Q} (hg : B.ReadsLog Inv Ends k₀ k L As W)
    (hni : ∀ g, (i, g) ∉ As) (he : MoveFault p po k i l' f k') (hj : J k i f l' l'') :
    ∃ W', B.ReadsLog Inv Ends k₀ k' (L ++ l'') ((i, f) :: As) W' := by
  obtain ⟨ihn, ihs, ihb⟩ := hg
  have htags : ∀ e ∈ l'', e.1 = i := hJ _ _ _ _ _ _ he hj
  obtain ⟨th, hth⟩ := Cfg.has_iff.mp (move_tags he).1
  have hsame : ∀ t, t ≠ i → k'.get t = k.get t := by
    intro t hti
    rcases MoveFault.cfg he with rfl | ⟨th₀, l₁, s', hth₀, rfl⟩
    · rfl
    · exact Cfg.get_save p k hth₀ l₁ s' th₀.status t ▸ ite_eq_right hti
  have hhas : ∀ t, k'.has t = k.has t := by
    intro t
    by_cases hti : t = i
    · subst hti
      rcases MoveFault.cfg he with rfl | ⟨th₀, l₁, s', hth₀, rfl⟩
      · rfl
      · simp [Cfg.has, Cfg.get_save p k hth₀, hth₀]
    · simp [Cfg.has, hsame t hti]
  obtain ⟨⟨hii, hri⟩, hvi, -⟩ := ihs i th hth
  obtain ⟨q', hr', hend⟩ := hF.fault hth (hvi hni) he hj
  obtain ⟨W', hWi, hWo⟩ : ∃ W' : Tid → Q × Q, W' i = ((W i).1, q') ∧ ∀ t, t ≠ i → W' t = W t :=
    ⟨fun t => if t = i then ((W i).1, q') else W t, ite_eq_left rfl, fun t hti => ite_eq_right hti⟩
  refine ⟨W', fun t ht => ?_, fun t u hu => ?_, fun t ht0 hk' => ?_⟩
  · have hti : t ≠ i := by
      rintro rfl
      have := hhas t
      rw [Cfg.has, Cfg.has, ht, hth] at this; cases this
    obtain ⟨hn, hna⟩ := ihn t (hsame t hti ▸ ht)
    refine ⟨?_, fun g hg => ?_⟩
    · rw [List.filterMap_append, hn, filterMap_sel_of_tags htags, ite_eq_right hti]; rfl
    · rcases List.mem_cons.mp hg with hg | hg
      · exact hti (Prod.mk.inj hg).1
      · exact hna g hg
  · unfold ThreadAuto.ReadsIn
    rw [List.filterMap_append, filterMap_sel_of_tags htags]
    by_cases hti : t = i
    · subst hti
      rw [hWi, ite_eq_left rfl]
      refine ⟨⟨hii, hri.append hr'⟩, fun hn => absurd List.mem_cons_self (hn f), fun g hg => ?_⟩
      rcases List.mem_cons.mp hg with hg | hg
      · cases hg; exact hend
      · exact absurd hg (hni g)
    · rw [ite_eq_right hti, List.append_nil, hWo t hti]
      rw [hsame t hti] at hu
      obtain ⟨hrd, hv, hend'⟩ := ihs t u hu
      refine ⟨hrd, fun hn => hv fun g hg => hn g (List.mem_cons_of_mem _ hg), fun g hg => ?_⟩
      rcases List.mem_cons.mp hg with hg | hg
      · exact absurd (Prod.mk.inj hg).1 hti
      · exact hend' g hg
  · rw [hhas] at hk'
    obtain ⟨j, c, kd, hjt, hj', hsp, hgv, htg⟩ := ihb t ht0 hk'
    have hft : (W' t).1 = (W t).1 := by
      by_cases hti : t = i
      · subst hti; rw [hWi]
      · rw [hWo t hti]
    refine ⟨j, c, kd, hjt, by rw [hhas]; exact hj',
      by rw [List.filterMap_append]; exact List.mem_append_left _ hsp, ?_,
        by rw [hft]; exact htg⟩
    by_cases hji : j = i
    · subst hji; rw [hWi]; exact B.reads_keep hr' hgv
    · rw [hWo j hji]; exact hgv

/-- **Along a run with silenced threads, one reading per thread keeps what the run lemma with
births keeps** (`ThreadAuto.Births.ReadsLog`). -/
theorem ReachJ.readsLog_births [Nonempty Q] (hJ : J.OfThread p po) (hF : B.Follows J p po Inv Ends)
    (hinit : ∀ t th, k₀.get t = some th → ∃ q₀, A.init t q₀ ∧ Inv t th.own q₀)
    {L : List (Ev E M)} {k : Cfg σ μ E C R} {As : List (Tid × Fault ε)}
    (h : ReachJ J p po k₀ L k As) : ∃ W, B.ReadsLog Inv Ends k₀ k L As W := by
  induction h with
  | refl => exact ThreadAuto.Births.ReadsLog.start hinit
  | step _ hni hm ih =>
    obtain ⟨W, hW⟩ := ih
    exact hW.step hF hni hm
  | fault _ _ hni he hj ih =>
    obtain ⟨W, hW⟩ := ih
    exact hW.fault hJ hF hni he hj

/-- **The run lemma with births**: for a judge that judges a faulting move by events of its thread
only (`Judge.OfThread`) and an invariant the automaton follows with births
(`ThreadAuto.Births.Follows`) that holds of every thread of the start at one of its starts, every
log of a run with silenced threads (`RunJ`) has one reading per thread, `W t` from its start
`(W t).1` to `(W t).2`, such that:
* every thread's events are none or read along `W t`;
* each fault `f` of a thread `t` comes at a state `(W t).2` at which `Ends t f` holds;
* every thread `t` not in the start that has events, so created by the run, was given the tag of
  its start `(W t).1` by another thread `i`, whose events are read along `W i` and hold `t`'s
  spawn, at the end `(W i).2` of that reading.

The parent's events hold the spawn because a move that creates a thread emits its spawn event
(`StepCase.has_iff`), so an automaton that reads the spawn can record there the tag it gives.
`Nonempty Q` gives the threads with no event a reading. -/
theorem RunJ.births [Nonempty Q] (hJ : J.OfThread p po) (hF : B.Follows J p po Inv Ends)
    (hinit : ∀ t th, k₀.get t = some th → ∃ q₀, A.init t q₀ ∧ Inv t th.own q₀)
    {L : List (Ev E M)} {As : List (Tid × Fault ε)} (h : RunJ J p po k₀ L As) :
    ∃ W : Tid → Q × Q,
      (∀ t, L.filterMap (selThr t) = [] ∨ A.ReadsIn L t (W t)) ∧
      (∀ t f, (t, f) ∈ As → A.ReadsIn L t (W t) ∧ Ends t f (W t).2) ∧
      ∀ t, k₀.get t = none → L.filterMap (selThr t) ≠ [] →
        ∃ i c kd, i ≠ t ∧ A.ReadsIn L i (W i) ∧ PoolEv.spawn t kd ∈ L.filterMap (selThr i) ∧
          B.give (W i).2 t = some c ∧ B.tag (W t).1 = some c := by
  have hg : ∃ k W, B.ReadsLog Inv Ends k₀ k L As W := by
    cases h with
    | reach hr =>
      obtain ⟨W, hW⟩ := hr.readsLog_births hJ hF hinit
      exact ⟨_, W, hW⟩
    | ends hr hni he hj =>
      obtain ⟨W, hW⟩ := hr.readsLog_births hJ hF hinit
      obtain ⟨W', hW'⟩ := hW.fault hJ hF hni he hj
      exact ⟨_, W', hW'⟩
  obtain ⟨k, W, hn, hs, hb⟩ := hg
  refine ⟨W, fun t => ?_, fun t f hf => ?_, fun t ht0 hne => ?_⟩
  · cases hk : k.get t with
    | none => exact .inl (hn t hk).1
    | some u => exact .inr (hs t u hk).1
  · cases hk : k.get t with
    | none => exact absurd hf ((hn t hk).2 f)
    | some u =>
      obtain ⟨hrd, -, hend⟩ := hs t u hk
      exact ⟨hrd, hend f hf⟩
  · cases hk : k.get t with
    | none => exact absurd (hn t hk).1 hne
    | some u =>
      obtain ⟨i, c, kd, hit, hi, hsp, hgv, htg⟩ := hb t ht0 (Cfg.has_of_get hk)
      obtain ⟨v, hv⟩ := Cfg.has_iff.mp hi
      exact ⟨i, c, kd, hit, (hs i v hv).1, hsp, hgv, htg⟩

end Births

end FVM.Concurrency
