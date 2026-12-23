import FVM.Libraries.Concurrency.Pool.Events.Run

/-!
# Threads in a log: projections, re-interleavings, thread-relative dependencies

A run of several threads is one log in which each event belongs to a thread (`tid : E → T`, for a
type of thread names `T` with decidable equality; for the pool's trace, the thread's id `Tid`).
Its **projection** on a thread is that thread's events in log order (`projThr`; without the tag, the
image under `selThr`). Another log with the same projections is a **re-interleaving**
(`SameThreads`): the same events on every thread, in the same order, merged differently (docs:
pool, "Threads in a run log").

Indices of the interleaved log change under re-interleaving, so nothing a thread decides may name
one. The rules for what follows UB need this: truncation at the UB and arbitrary continuation
report the same UB when every accepted log has a re-interleaving whose prefixes are all accepted
(`PrefixReachable`; `rules_coincide'`, `Pool.PostUB`), and that transfers to a language's runs
only if a re-interleaved run is again a run (docs: pool, "Truncation and arbitrary
continuation").

Hence a dependency names an earlier event **of the same thread by its index in the thread's
projection** (`DepsWf`), and a resolve event names its issue event the same way (`AsyncWf`);
which events the log holds, and so which of a thread's events its projection counts, is the
instance's choice. Both checks are instances of a **thread-local check** (`ThreadCausal`): a
per-event check that reads only the past of the event's thread. A thread-local check is decided by
the projections (`threadCausal_iff`), so every re-interleaving keeps it
(`ThreadCausal.of_sameThreads`; `DepsWf.of_sameThreads`, `AsyncWf.of_sameThreads`), and an event
is identified across re-interleavings by its thread and its index in it (`lookup`,
`lookup_of_sameThreads`; `threadIndex` computes that index from a position in the log).

**Asynchronous operations.** An operation whose effect completes later than its request (a bulk
copy, or an arrival at a barrier whose wait is a later operation) is logged as an **issue** event
and a later **resolve** event of the same thread (`Phase`). The log is one sequence in issue
order, so log order is not program order for the effect: a model that orders an asynchronous
operation must place its effect between its issue and its resolve, not at either event's index in
the log. The issues of a thread's projection that no event resolves are its operations still in
flight (`pending`).
-/

namespace FVM.Concurrency

universe u v

variable {E : Type u} {T : Type v} [DecidableEq T] (tid : E → T)

/-! ## Projections and re-interleavings -/

/-- The events of thread `t`, in log order. -/
def projThr (L : List E) (t : T) : List E := L.filter fun e => tid e == t

@[simp] theorem proj_nil (t : T) : projThr tid ([] : List E) t = [] := rfl

theorem proj_append (L L' : List E) (t : T) :
    projThr tid (L ++ L') t = projThr tid L t ++ projThr tid L' t := List.filter_append _ _

theorem proj_snoc_self (L : List E) (e : E) :
    projThr tid (L ++ [e]) (tid e) = projThr tid L (tid e) ++ [e] := by
  simp [projThr, List.filter_append]

theorem proj_snoc_other (L : List E) (e : E) {t : T} (h : tid e ≠ t) :
    projThr tid (L ++ [e]) t = projThr tid L t := by
  simp [projThr, List.filter_append, h]

/-- Keep thread `t`'s events of a log tagged by thread, without their tag: the filter whose image
of a list (`List.filterMap`) is thread `t`'s events. -/
def selThr {N : Type u} (t : T) : T × N → Option N := fun p => if p.1 = t then some p.2 else none

/-- Selecting thread `t`'s events is projecting on `t` and dropping the tag. -/
theorem filterMap_sel {N : Type u} (L : List (T × N)) (t : T) :
    L.filterMap (selThr t) = (projThr Prod.fst L t).map Prod.snd := by
  induction L with
  | nil => rfl
  | cons p L ih =>
    simp only [selThr, projThr, List.filterMap_cons, List.filter_cons, beq_iff_eq] at ih ⊢
    by_cases h : p.1 = t <;> simp [h, ih]

/-- **`L'` re-interleaves `L`**: the same events on every thread, in the same order. -/
def SameThreads (L L' : List E) : Prop := ∀ t, projThr tid L t = projThr tid L' t

theorem SameThreads.refl (L : List E) : SameThreads tid L L := fun _ => rfl

theorem SameThreads.symm {L L' : List E} (h : SameThreads tid L L') : SameThreads tid L' L :=
  fun t => (h t).symm

theorem SameThreads.trans {L₁ L₂ L₃ : List E} (h₁ : SameThreads tid L₁ L₂)
    (h₂ : SameThreads tid L₂ L₃) : SameThreads tid L₁ L₃ :=
  fun t => (h₁ t).trans (h₂ t)

/-- Appending the same events to two re-interleavings gives two re-interleavings. -/
theorem SameThreads.append {L L' : List E} (h : SameThreads tid L L') (M : List E) :
    SameThreads tid (L ++ M) (L' ++ M) :=
  fun t => by rw [proj_append, proj_append, h t]

/-- **An event's identity across re-interleavings**: its thread and its index in that thread's
projection. -/
def lookup (L : List E) (t : T) (k : Nat) : Option E := (projThr tid L t)[k]?

/-- A re-interleaving keeps every event's identity. -/
theorem lookup_of_sameThreads {L L' : List E} (h : SameThreads tid L L') (t : T) (k : Nat) :
    lookup tid L t k = lookup tid L' t k := by
  simp only [lookup, h t]

/-- The index in its thread of the event at index `i` of the log: the number of events of its
thread before it. -/
def threadIndex (L : List E) (i : Nat) (h : i < L.length) : Nat :=
  (projThr tid (L.take i) (tid L[i])).length

/-- The event at index `i` of the log is found back by its thread and its thread index. -/
theorem lookup_threadIndex (L : List E) (i : Nat) (h : i < L.length) :
    lookup tid L (tid L[i]) (threadIndex tid L i h) = some L[i] := by
  have key : ∀ (A B : List E) (e : E),
      (projThr tid (A ++ e :: B) (tid e))[(projThr tid A (tid e)).length]? = some e := by
    intro A B e
    simp [projThr, List.filter_append]
  have := key (L.take i) (L.drop (i + 1)) L[i]
  rwa [← List.drop_eq_getElem_cons h, List.take_append_drop] at this

/-! ## Thread-local checks -/

/-- **A thread-local check**: the causal model (`Causal`) of a per-event check `J` that sees only
the past of the event's own thread. -/
def ThreadCausal (J : List E → E → Prop) : RunModel E :=
  Causal fun H e => J (projThr tid H (tid e)) e

instance (J : List E → E → Prop) [∀ H e, Decidable (J H e)] (L : List E) :
    Decidable (ThreadCausal tid J (.fin L)) :=
  inferInstanceAs (Decidable (Causal _ (.fin L)))

/-- One more event: a thread-local check accepts it iff it accepts the log and `J` accepts the
event against its thread's projection. -/
theorem threadCausal_snoc (J : List E → E → Prop) (L : List E) (e : E) :
    ThreadCausal tid J (.fin (L ++ [e])) ↔
      ThreadCausal tid J (.fin L) ∧ J (projThr tid L (tid e)) e :=
  causal_snoc _ L e

/-- **A thread-local check is decided by the projections**: it accepts a log iff `J`, read as a
causal model, accepts every thread's projection. -/
theorem threadCausal_iff (J : List E → E → Prop) (L : List E) :
    ThreadCausal tid J (.fin L) ↔ ∀ t, Causal J (.fin (projThr tid L t)) := by
  induction L using snoc_induction with
  | nil => simp [ThreadCausal]
  | snoc L e ih =>
    rw [threadCausal_snoc, ih]
    constructor
    · rintro ⟨hL, he⟩ t
      by_cases ht : tid e = t
      · subst ht; rw [proj_snoc_self, causal_snoc]; exact ⟨hL _, he⟩
      · rw [proj_snoc_other tid L e ht]; exact hL t
    · intro h
      refine ⟨fun t => ?_, ?_⟩
      · by_cases ht : tid e = t
        · subst ht; have := h (tid e); rw [proj_snoc_self, causal_snoc] at this; exact this.1
        · have := h t; rwa [proj_snoc_other tid L e ht] at this
      · have := h (tid e); rw [proj_snoc_self, causal_snoc] at this; exact this.2

/-- **Every re-interleaving keeps a thread-local check.** -/
theorem ThreadCausal.of_sameThreads {J : List E → E → Prop} {L L' : List E}
    (h : SameThreads tid L L') (hL : ThreadCausal tid J (.fin L)) :
    ThreadCausal tid J (.fin L') := by
  rw [threadCausal_iff] at hL ⊢
  exact fun t => h t ▸ hL t

/-! ## Thread-relative dependencies -/

/-- **Well-formed thread-relative dependencies**: each dependency of an event is the index of
an earlier event of its thread, in that thread's projection. -/
def DepsWf (deps : E → List Nat) : RunModel E :=
  ThreadCausal tid fun H e => ∀ j ∈ deps e, j < H.length

instance (deps : E → List Nat) (L : List E) : Decidable (DepsWf tid deps (.fin L)) :=
  inferInstanceAs (Decidable (ThreadCausal tid _ (.fin L)))

/-- Thread-relative dependencies are well formed iff every thread's projection cites only
earlier indices of itself. -/
theorem depsWf_iff (deps : E → List Nat) (L : List E) :
    DepsWf tid deps (.fin L) ↔ ∀ t, DepsEarlier deps (projThr tid L t) := by
  simp only [DepsWf, threadCausal_iff, depsEarlier_iff_causal]

/-- **A re-interleaving keeps well-formed dependencies**, and every dependency names the same
event in both logs (`lookup_of_sameThreads`). -/
theorem DepsWf.of_sameThreads {deps : E → List Nat} {L L' : List E}
    (h : SameThreads tid L L') (hL : DepsWf tid deps (.fin L)) : DepsWf tid deps (.fin L') :=
  ThreadCausal.of_sameThreads tid h hL

/-! ## Issue and resolve -/

/-- Where an event stands in its operation: an operation completes at one event, or it is
asynchronous, and completes at a later event of its thread. -/
inductive Phase where
  /-- an ordinary operation, complete at its event -/
  | sync
  /-- the request of an asynchronous operation, whose effect is not yet complete -/
  | issue
  /-- the completion of the asynchronous operation issued by the `k`-th event of the same
  thread -/
  | resolve (k : Nat)
  deriving DecidableEq, Repr

/-- The check of one event against its thread's past `H`: a resolve names an earlier issue of
the thread that no earlier event resolved. -/
def AsyncOk (phase : E → Phase) (H : List E) (e : E) : Prop :=
  match phase e with
  | .resolve k => H[k]?.map phase = some .issue ∧ ∀ e' ∈ H, phase e' ≠ .resolve k
  | _ => True

instance (phase : E → Phase) (H : List E) (e : E) : Decidable (AsyncOk phase H e) := by
  unfold AsyncOk; split <;> infer_instance

/-- **Well-formed issue/resolve links**: every resolve names an earlier issue event of its
thread, and resolves it once. Issues may be left unresolved: a finite log may stop before
the completion. -/
def AsyncWf (phase : E → Phase) : RunModel E :=
  ThreadCausal tid (AsyncOk phase)

instance (phase : E → Phase) (L : List E) : Decidable (AsyncWf tid phase (.fin L)) :=
  inferInstanceAs (Decidable (ThreadCausal tid _ (.fin L)))

/-- **A re-interleaving keeps well-formed issue/resolve links.** -/
theorem AsyncWf.of_sameThreads {phase : E → Phase} {L L' : List E}
    (h : SameThreads tid L L') (hL : AsyncWf tid phase (.fin L)) : AsyncWf tid phase (.fin L') :=
  ThreadCausal.of_sameThreads tid h hL

/-- The thread indices of the issues in `H` (one thread's projection) that no event of `H`
resolves: the asynchronous operations still in flight. -/
def pending (phase : E → Phase) (H : List E) : List Nat :=
  (List.range H.length).filter fun k =>
    (H[k]?.map phase == some .issue) && H.all fun e => phase e != .resolve k

/-! ## Prefix-reachable predicates -/

/-- **Prefix-reachability by a relation `R`** of a predicate on logs: every accepted log `L` has
an `R`-related log all of whose prefixes are accepted. With `R` the identity this is
prefix-closure (`PrefixReachableBy.eq_iff`); with `R` the re-interleavings (`SameThreads`) it is
`PrefixReachable`. It is the hypothesis under which truncation after a fault reports what
arbitrary continuation does, provided the runs with a fault are closed under `R`
(`rules_coincide'`, `Pool.PostUB`). -/
def PrefixReachableBy (R : List E → List E → Prop) (C : List E → Prop) : Prop :=
  ∀ L, C L → ∃ L', R L L' ∧ ∀ n, C (L'.take n)

/-- A larger relation keeps prefix-reachability. -/
theorem PrefixReachableBy.mono {R R' : List E → List E → Prop} (hR : ∀ L L', R L L' → R' L L')
    {C : List E → Prop} (h : PrefixReachableBy R C) : PrefixReachableBy R' C :=
  fun L hL => let ⟨L', hr, hp⟩ := h L hL; ⟨L', hR L L' hr, hp⟩

/-- **Prefix-reachability by the identity is prefix-closure.** -/
theorem PrefixReachableBy.eq_iff {C : List E → Prop} :
    PrefixReachableBy (· = ·) C ↔ PrefixClosed C := by
  constructor
  · intro h L L' hL
    obtain ⟨L₀, rfl, hp⟩ := h _ hL
    have := hp L.length
    rwa [List.take_left] at this
  · intro h L hL
    exact ⟨L, rfl, fun n => h _ (L.drop n) (by rw [List.take_append_drop]; exact hL)⟩

/-- **Prefix-reachability** of a predicate on logs: every accepted log has a re-interleaving all of
whose prefixes are accepted. A prefix-closed predicate has it (`PrefixReachable.of_prefixClosed`,
no re-interleaving needed). With thread-relative dependencies a re-interleaving keeps every event
as it is (`DepsWf.of_sameThreads`). A re-interleaving need not keep the common-thread order of a
pool's log (a child's events after its `spawn`), so a pool's runs with a fault are not closed under
it once such a run has an event of a spawned thread, which a re-interleaving may put before the
spawn (`FVM.Tests.Concurrency.Pool.PostUB`, `not_closed`). The re-interleavings that keep it
(`SameCommon`, `Pool.Reinterleave`) keep the runs with a fault of a program blind to the shared
memory, under the conditions of `reinterleaveClosed_sameCommon` (`Pool.Blind`). -/
abbrev PrefixReachable (C : List E → Prop) : Prop := PrefixReachableBy (SameThreads tid) C

/-- A prefix-closed predicate is prefix-reachable. -/
theorem PrefixReachable.of_prefixClosed {C : List E → Prop} (h : PrefixClosed C) :
    PrefixReachable tid C :=
  (PrefixReachableBy.eq_iff.mpr h).mono fun L _ h => h ▸ SameThreads.refl tid L

end FVM.Concurrency
