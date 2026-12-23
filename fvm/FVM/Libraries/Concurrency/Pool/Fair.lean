import FVM.Libraries.Concurrency.Pool.Run

/-!
# Fairness as a parameter, and stalled threads of a pool's infinite runs

Fairness is a parameter, a predicate on schedules, not part of the pool (docs: pool,
"Fairness"); a run without progress is blamed on a stalled thread, one that the scheduler keeps
running without progress, as distinct from a thread that the scheduler starves. Holds:

1. **Fairness.** A run's schedule is `sch : Nat → Option τ` (the thread that step `m` runs, `none`
   for no thread, for a type of threads `τ`: the pool's ids, or numbers) and its enabled threads
   `en : Nat → τ → Prop`. Fairness is a predicate on both, given by a **criterion** saying which
   threads must be fairly scheduled: `WeakFair C` (a thread eventually always enabled and selected
   is scheduled infinitely often), `StrongFair C` (the same for one enabled and selected infinitely
   often), stated with the trace layer's `EvAlways` and `InfOften` (`FVM.Core.Trace.Hist`).
   Criteria: `all` (every thread), `none` (no thread: every schedule is fair, `weakFair_none`),
   `started` (threads scheduled at least once), `hsa` (no enabled thread with a smaller id), `lobe`
   (some thread with an id at least as large has run a step). Results under one criterion transfer
   to stronger ones (`WeakFair.mono`, `StrongFair.toWeak`, `live_transfer`). **Safety does not
   depend on fairness** when fairness is machine-closed, every finite prefix extending to a fair
   schedule (`safety_indep`).
2. **The pool's infinite runs** (`IsRun`): configurations `r n` such that pool step `n` from `r n`
   goes on to `r (n + 1)`, emitting `ls n`. Its schedule is the thread the scheduler picks
   (`IsRun.sched`), its enabled threads the ready ones (`IsRun.en`): a thread blocked on a condition
   (`Wait.cond`) is enabled exactly when the condition holds of the memory, so a thread waiting for
   a lock that others take and release forever is enabled infinitely often without being eventually
   always enabled. Under a criterion that selects it, such as `all`, weak fairness may never
   schedule it, and strong fairness schedules it infinitely often. Neither gives it the lock: its
   wake-up (`Cfg.resume`) and the access that takes the lock are separate moves, and a schedule fair
   in both senses may wake it at every release and let another thread retake the lock before its
   retry, which then blocks it again. An infinite run is the pool's run, which then diverges
   (`IsRun.run_div`), with a stream that begins with every finite part of the run's events
   (`IsRun.run_div_events`).
3. **Stalled threads and pools** (`ThreadStalled`, `PoolStalled`), for a progress predicate on steps
   (an instance parameter; by default "the step emits an event", `stepEmits`): a thread with no
   progress from some point on while scheduled infinitely often, a pool with no progress from some
   point on. A stalled pool whose threads stay among finitely many, and that schedules some thread
   infinitely often, has a stalled thread (`exists_threadStalled`); for an infinite run under
   `stepEmits` both hold by themselves, since a spawn emits (`IsRun.exists_threadStalled_emits`). Both
   count pool steps: a thread that loops inside one atomic step makes the pool's run diverge with
   no further pool step (`Cfg.answerT`), which is no `IsRun`; its divergence is that step's,
   silent if the step emits nothing.

**Credits.** Weak fairness under a thread fairness criterion (their semi-fairness) and the criteria
`started` (their occupancy-bound execution), `hsa` and `lobe` follow T. Sorensen, H. Evrard and
A. F. Donaldson, "GPU Schedulers: How Fair Is Fair Enough?", CONCUR 2018; the docstrings give the
equation each definition follows. Weak and strong fairness are the justice and fairness of
D. Lehmann, A. Pnueli and J. Stavi, "Impartiality, Justice and Fairness: The Ethics of Concurrent
Termination", ICALP 1981. Machine closure (`MachineClosed`) follows M. Abadi and L. Lamport, "The
Existence of Refinement Mappings", TCS 82(2), 1991 (docs: credits, "The pool").
-/

namespace FVM.Concurrency

open FVM FVM.Memory Lean.Order

/-! ## Fairness -/

section Fairness

variable {τ : Type}

/-- Which threads (of type `τ`) must be fairly scheduled at step `m`, given the schedule and
enabled sets. -/
abbrev Criterion (τ : Type) := (Nat → Option τ) → (Nat → τ → Prop) → Nat → τ → Prop

/-- **Weak fairness under the criterion `C`** (Eq. (2) of Sorensen, Evrard and Donaldson, credited
in the module doc): a thread eventually always enabled and selected by `C` is scheduled infinitely
often. -/
def WeakFair (C : Criterion τ) (sch : Nat → Option τ) (en : Nat → τ → Prop) : Prop :=
  ∀ t, EvAlways (fun m => en m t ∧ C sch en m t) → InfOften (fun m => sch m = some t)

/-- **Strong fairness under the criterion `C`**: a thread enabled and selected by `C` infinitely
often is scheduled infinitely often. -/
def StrongFair (C : Criterion τ) (sch : Nat → Option τ) (en : Nat → τ → Prop) : Prop :=
  ∀ t, InfOften (fun m => en m t ∧ C sch en m t) → InfOften (fun m => sch m = some t)

namespace Criterion

/-- Every thread: fairness constrains the scheduling of every thread. -/
def all : Criterion τ := fun _ _ _ _ => True

/-- No thread: no fairness, every schedule is fair (`weakFair_none`). -/
def none : Criterion τ := fun _ _ _ _ => False

/-- Threads scheduled at least once (Sorensen, Evrard and Donaldson, Eq. (3)). It is strictly
stronger than a guarantee that covers a thread once it has made progress (a step the progress
predicate accepts), not once it has been scheduled; a faithful criterion for that guarantee reads
the progress predicate, which a `Criterion` does not see. A negative result under `started`
transfers to that guarantee; a positive one does not. -/
def started : Criterion τ := fun sch _ m t => ∃ k, k < m ∧ sch k = some t

/-- No enabled thread with a smaller id (Sorensen, Evrard and Donaldson, Eq. (4)), for an order on
the threads. -/
def hsa [LT τ] : Criterion τ := fun _ en m t => ∀ u, u < t → ¬ en m u

/-- Some thread with an id at least as large has run a step (Sorensen, Evrard and Donaldson,
Eq. (6)). -/
def lobe [LE τ] : Criterion τ := fun sch _ m t => ∃ u k, t ≤ u ∧ k < m ∧ sch k = some u

end Criterion

theorem StrongFair.toWeak {C : Criterion τ} {sch en} (h : StrongFair C sch en) :
    WeakFair C sch en :=
  fun t ht => h t ht.infOften

/-- A stronger criterion (more threads fairly scheduled) gives a stronger fairness. -/
theorem WeakFair.mono {C C' : Criterion τ} (hC : ∀ sch en m t, C sch en m t → C' sch en m t)
    {sch en} (h : WeakFair C' sch en) : WeakFair C sch en :=
  fun t ht => h t (ht.mono fun _ ⟨he, hc⟩ => ⟨he, hC _ _ _ _ hc⟩)

theorem StrongFair.mono {C C' : Criterion τ} (hC : ∀ sch en m t, C sch en m t → C' sch en m t)
    {sch en} (h : StrongFair C' sch en) : StrongFair C sch en :=
  fun t ht => h t (ht.mono fun _ ⟨he, hc⟩ => ⟨he, hC _ _ _ _ hc⟩)

/-- With no criterion, every schedule is fair: what holds for every fairness predicate. -/
theorem weakFair_none (sch : Nat → Option τ) (en : Nat → τ → Prop) :
    WeakFair Criterion.none sch en := fun _ ⟨n, hn⟩ => absurd (hn n (Nat.le_refl n)).2 id

theorem started_imp_lobe [LE τ] (hrefl : ∀ t : τ, t ≤ t) : ∀ sch en m t,
    Criterion.started (τ := τ) sch en m t → Criterion.lobe sch en m t :=
  fun _ _ _ t ⟨k, hk, hs⟩ => ⟨t, k, hrefl t, hk, hs⟩

/-- A property of every `C`-fair schedule holds for every `C'`-fair schedule when `C'` selects at
least the threads `C` selects. -/
theorem live_transfer {C C' : Criterion τ} (hC : ∀ sch en m t, C sch en m t → C' sch en m t)
    (Q : (Nat → Option τ) → (Nat → τ → Prop) → Prop)
    (h : ∀ sch en, WeakFair C sch en → Q sch en) : ∀ sch en, WeakFair C' sch en → Q sch en :=
  fun sch en h' => h sch en (WeakFair.mono hC h')

/-- Under weak fairness, a thread scheduled finitely often is disabled infinitely often: blocked,
not starved. -/
theorem WeakFair.disabled {sch : Nat → Option τ} {en : Nat → τ → Prop}
    (h : WeakFair Criterion.all sch en) {t : τ} (hfin : ¬ InfOften (fun m => sch m = some t)) :
    InfOften (fun m => ¬ en m t) := by
  intro n
  refine Classical.byContradiction fun hno => hfin (h t ⟨n, fun m hm => ⟨?_, trivial⟩⟩)
  exact Classical.byContradiction fun hen => hno ⟨m, hm, hen⟩

/-- Under strong fairness, it is eventually always disabled: blocked for good. -/
theorem StrongFair.disabled {sch : Nat → Option τ} {en : Nat → τ → Prop}
    (h : StrongFair Criterion.all sch en) {t : τ} (hfin : ¬ InfOften (fun m => sch m = some t)) :
    EvAlways (fun m => ¬ en m t) :=
  not_infOften.mp fun hinf => hfin (h t (hinf.mono fun _ he => ⟨he, trivial⟩))

end Fairness

/-- Every finite prefix of an admissible schedule extends to an admissible fair one. -/
def MachineClosed {S : Type} (Valid Fair : (Nat → S) → Prop) : Prop :=
  ∀ sch, Valid sch → ∀ n, ∃ sch', Valid sch' ∧ Fair sch' ∧ ∀ m, m < n → sch' m = sch m

/-- A property decided by a finite prefix of the schedule (a fault at a finite step, an event). -/
def PrefixDetermined {S : Type} (Bad : (Nat → S) → Nat → Prop) : Prop :=
  ∀ sch sch' n, (∀ m, m < n → sch' m = sch m) → Bad sch n → Bad sch' n

/-- **Safety is fairness-independent** under machine closure: a bad prefix is reachable under some
schedule iff under some fair schedule. -/
theorem safety_indep {S : Type} {Valid Fair : (Nat → S) → Prop} (hmc : MachineClosed Valid Fair)
    {Bad : (Nat → S) → Nat → Prop} (hb : PrefixDetermined Bad) :
    (∃ sch, Valid sch ∧ ∃ n, Bad sch n) ↔ (∃ sch, Valid sch ∧ Fair sch ∧ ∃ n, Bad sch n) := by
  constructor
  · rintro ⟨sch, hv, n, hbad⟩
    obtain ⟨sch', hv', hf, hagree⟩ := hmc sch hv n
    exact ⟨sch', hv', hf, n, hb sch sch' n hagree hbad⟩
  · rintro ⟨sch, hv, _, n, hbad⟩
    exact ⟨sch, hv, n, hbad⟩

/-! ## The pool's infinite runs -/

variable {σ μ ε E C R M : Type}

/-- **An infinite run of the pool**: pool step `n` from `r n` goes on to `r (n + 1)`, emitting
`ls n`. -/
def IsRun (p : Prog σ μ ε E C R M) (po : POrc) (r : Nat → Cfg σ μ E C R)
    (ls : Nat → List (Ev E M)) : Prop :=
  ∀ n, poolStep p po (n, r n) = .ret (ls n) (.inl (n + 1, r (n + 1)))

/-- The thread step `n` of a run runs: the scheduler's pick. -/
def IsRun.sched (po : POrc) (r : Nat → Cfg σ μ E C R) : Nat → Option Tid :=
  fun n => (r n).pick (po.sched n)

/-- The threads enabled at step `n` of a run: those that can move. -/
def IsRun.en (r : Nat → Cfg σ μ E C R) : Nat → Tid → Prop := fun n t => (r n).ready t

/-- An infinite run's steps are moves: every step's configuration is reached from the start. -/
theorem IsRun.reach {p : Prog σ μ ε E C R M} {po : POrc} {r : Nat → Cfg σ μ E C R}
    {ls : Nat → List (Ev E M)} (h : IsRun p po r ls) :
    ∀ n, Reach p po (r 0) (((List.range n).map ls).flatten) (r n)
  | 0 => .refl _
  | n + 1 => by
    have := poolStep_sound (h.reach n) (h n)
    simpa [StepResultSound, List.range_succ] using this

/-- **An infinite run is the pool's run, which diverges.** This says only that the run diverges;
`IsRun.run_div_events` relates its stream to the steps' events `ls`. -/
theorem IsRun.run_div {p : Prog σ μ ε E C R M} {po : POrc} {r : Nat → Cfg σ μ E C R}
    {ls : Nat → List (Ev E M)} (h : IsRun p po r ls) : ∃ s, run p po (r 0) = .div s := by
  suffices H : ∀ n l o, iter (poolStep p po) (n, r n) ≠ .ret l o by
    cases hr : run p po (r 0) with
    | div s => exact ⟨s, rfl⟩
    | ret l o => exact absurd hr (H 0 l o)
  apply iter.fixpoint_induct (poolStep p po) (fun X => ∀ n l o, X (n, r n) ≠ .ret l o)
  · exact admissible_pi _ fun n => admissible_pi _ fun l => admissible_pi _ fun o =>
      adm_at (n, r n) (T.adm_of_div (fun y : T (Ev E M) (Out σ μ ε E C R) => y ≠ .ret l o)
        fun _ h => by cases h)
  · intro X ih n l o hx
    replace hx : (poolStep p po (n, r n) >>= kont X) = .ret l o := hx
    rw [h n, T.ret_bind, kont_inl] at hx
    obtain ⟨l', hy, -⟩ := T.prepend_eq_ret hx
    exact ih (n + 1) l' o hy

/-- The bounded run along an infinite run: `n` steps reach `r n`, with the steps' events. -/
theorem IsRun.runN_eq {p : Prog σ μ ε E C R M} {po : POrc} {r : Nat → Cfg σ μ E C R}
    {ls : Nat → List (Ev E M)} (h : IsRun p po r ls) :
    ∀ n, runN p po n (0, r 0) = .ret (((List.range n).map ls).flatten) (.inl (n, r n))
  | 0 => rfl
  | n + 1 => by
    simp only [runN_succ, h.runN_eq n, T.ret_bind, h n, T.prepend_ret, List.range_succ,
      List.map_append, List.flatten_append, List.map_cons, List.map_nil, List.flatten_cons,
      List.flatten_nil, List.append_nil]

/-- **An infinite run's events begin the stream of the pool's diverging run**: the events of its
first `n` steps are a prefix of the stream, for every `n`. -/
theorem IsRun.run_div_events {p : Prog σ μ ε E C R M} {po : POrc} {r : Nat → Cfg σ μ E C R}
    {ls : Nat → List (Ev E M)} (h : IsRun p po r ls) :
    ∃ s, run p po (r 0) = .div s ∧ ∀ n, Str.ofList (((List.range n).map ls).flatten) ⊑ s := by
  obtain ⟨s, hs⟩ := h.run_div
  refine ⟨s, hs, fun n => ?_⟩
  rcases run_div_sound p po (r 0) hs n with ⟨l, k, hn, -, hl⟩ | hn
  · rw [h.runN_eq n] at hn; cases hn; exact hl
  · rw [h.runN_eq n] at hn; cases hn

/-- On an infinite run the threads are never removed, and a step that emits nothing creates none
(a spawn emits its `spawn` event). -/
theorem IsRun.ids_succ {p : Prog σ μ ε E C R M} {po : POrc} {r : Nat → Cfg σ μ E C R}
    {ls : Nat → List (Ev E M)} (h : IsRun p po r ls) (n : Nat) :
    (∀ t ∈ (r n).thr.map Thr.id, t ∈ (r (n + 1)).thr.map Thr.id) ∧
      (ls n = [] → (r (n + 1)).thr.map Thr.id = (r n).thr.map Thr.id) := by
  obtain ⟨-, i, -, hs⟩ := poolStep_inl (h n)
  exact ⟨fun t ht => hs.cases.ids_mono ht, hs.cases.ids_eq_of_nil⟩

/-! ## Stalled threads -/

/-- The default progress predicate: step `n` emits an event. -/
def stepEmits (ls : Nat → List (Ev E M)) : Nat → Prop := fun n => ls n ≠ []

/-- **Thread `t` is stalled**: scheduled infinitely often, and from some point on none of the pool
steps that run it is progress; a thread that the scheduler starves is not stalled. It counts pool
steps, so a thread that loops inside one atomic step is not covered: that step makes the pool's run
diverge with no further pool step. -/
def ThreadStalled {τ : Type} (sch : Nat → Option τ) (prog : Nat → Prop) (t : τ) : Prop :=
  InfOften (fun m => sch m = some t) ∧ EvAlways (fun m => sch m = some t → ¬ prog m)

/-- **The pool is stalled**: from some point on, no pool step is progress. -/
def PoolStalled (prog : Nat → Prop) : Prop := EvAlways (fun m => ¬ prog m)

/-- **A stalled pool that keeps running threads, among the finitely many `ts`, has a stalled
thread.** -/
theorem exists_threadStalled {τ : Type} {sch : Nat → Option τ} {prog : Nat → Prop} (ts : List τ)
    (hN : ∀ m t, sch m = some t → t ∈ ts) (h : PoolStalled prog)
    (hbusy : InfOften (fun m => (sch m).isSome)) : ∃ t, ThreadStalled sch prog t := by
  refine Classical.byContradiction fun hno => ?_
  have hfin : ∀ t, EvAlways (fun m => ¬ sch m = some t) := by
    intro t
    refine not_infOften.mp fun hinf => hno ⟨t, hinf, ?_⟩
    exact h.mono fun m hm _ => hm
  let K : τ → Nat := fun t => Classical.choose (hfin t)
  have hK : ∀ t m, K t ≤ m → ¬ sch m = some t := fun t => Classical.choose_spec (hfin t)
  obtain ⟨m, hm, hsome⟩ := hbusy (ts.map K).sum
  cases hc : sch m with
  | none => rw [hc] at hsome; cases hsome
  | some t =>
    obtain ⟨l, l', hl⟩ := List.append_of_mem (List.mem_map_of_mem (f := K) (hN m t hc))
    rw [hl, List.sum_append, List.sum_cons] at hm
    exact hK t m (by omega) hc

/-- On an infinite run every step runs a thread. -/
theorem IsRun.sched_isSome {p : Prog σ μ ε E C R M} {po : POrc} {r : Nat → Cfg σ μ E C R}
    {ls : Nat → List (Ev E M)} (h : IsRun p po r ls) (n : Nat) : (IsRun.sched po r n).isSome := by
  have hn := h n
  unfold IsRun.sched
  cases hp : (r n).pick (po.sched n) with
  | none => simp [poolStep, hp] at hn
  | some _ => rfl

/-- **On an infinite run whose threads stay among finitely many, a stalled pool has a stalled
thread.** -/
theorem IsRun.exists_threadStalled {p : Prog σ μ ε E C R M} {po : POrc} {r : Nat → Cfg σ μ E C R}
    {ls : Nat → List (Ev E M)} (h : IsRun p po r ls) {prog : Nat → Prop} (ts : List Tid)
    (hN : ∀ n, ∀ t ∈ (r n).thr.map Thr.id, t ∈ ts) (hs : PoolStalled prog) :
    ∃ t, ThreadStalled (IsRun.sched po r) prog t := by
  refine Concurrency.exists_threadStalled ts (fun m t ht => ?_) hs
    (fun n => ⟨n, Nat.le_refl n, h.sched_isSome n⟩)
  have hr : t ∈ (r m).readyList := List.mem_of_getElem? ht
  exact hN m t (List.mem_filter.mp hr).1

/-- **Under the default progress predicate, a stalled pool on an infinite run has a stalled
thread**, with no bound on the threads assumed: a spawn emits its `spawn` event, so a pool stalled
from step `m₀` on, emitting nothing, creates no thread after it, and the threads of `r m₀` bound
the run's. -/
theorem IsRun.exists_threadStalled_emits {p : Prog σ μ ε E C R M} {po : POrc}
    {r : Nat → Cfg σ μ E C R} {ls : Nat → List (Ev E M)} (h : IsRun p po r ls)
    (hs : PoolStalled (stepEmits ls)) : ∃ t, ThreadStalled (IsRun.sched po r) (stepEmits ls) t := by
  obtain ⟨m₀, hm₀⟩ := hs
  have hmono : ∀ a b, a ≤ b → ∀ t ∈ (r a).thr.map Thr.id, t ∈ (r b).thr.map Thr.id := by
    intro a b hab
    induction hab with
    | refl => exact fun _ h => h
    | step _ ih => exact fun t ht => (h.ids_succ _).1 t (ih t ht)
  have hconst : ∀ d, (r (m₀ + d)).thr.map Thr.id = (r m₀).thr.map Thr.id := by
    intro d
    induction d with
    | zero => rfl
    | succ d ih =>
      have hnil : ls (m₀ + d) = [] := by
        have := hm₀ (m₀ + d) (by omega)
        simpa [stepEmits] using this
      show (r (m₀ + d + 1)).thr.map Thr.id = _
      rw [(h.ids_succ (m₀ + d)).2 hnil, ih]
  refine h.exists_threadStalled ((r m₀).thr.map Thr.id) (fun n t ht => ?_) ⟨m₀, hm₀⟩
  by_cases hn : n ≤ m₀
  · exact hmono n m₀ hn t ht
  · have := hconst (n - m₀)
    rw [show m₀ + (n - m₀) = n by omega] at this
    rwa [this] at ht

end FVM.Concurrency
