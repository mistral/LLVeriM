/-!
# Events, runs and models of runs

A memory's handler is deterministic: every nondeterministic choice is an argument of its request
(docs: memory layer, "Operations and the handler"). A run of several threads logs every request
with its result, and a model of runs judges the whole log, finite or infinite (docs: pool,
"Events and runs").

* **Events.** An `Event` is a request, its result as `Except` (an answer, or the error the
  handler raised), the dependencies it cites and an annotation. An event can record a failing
  request, so a model reading such a log sees the choice behind an error and can reject the run.
  The pool's runs log events of their own (`Ev`, `Pool.Basic`); no map from a pool run to a log
  of `Event`s is defined (docs: pool, "What the library leaves open").
* **Dependencies** index the citing event's thread: an index `j` names the `j`-th event of that
  thread's projection (`DepsWf`, `Pool.Events.Thread`). Which events the log holds, and so which of
  a thread's events its projection counts, is the instance's choice.
* **Runs and models.** A `Run` is a finite log or an infinite stream; a model of runs
  (`RunModel`) is any predicate on runs, not necessarily an acyclicity condition, nor one decided
  by finite prefixes (docs: pool, "Models of runs").
* **Past-determined models.** `Causal J` is the model induced by a per-event check `J` against
  the events before it in the log; `PastDetermined M` says `M` is of that form. By
  `pastDetermined_iff` this is exactly a safety property (`IsSafety`): the empty run is accepted,
  acceptance of finite logs is prefix-closed, and an infinite run is accepted iff all its finite
  prefixes are. So the prefix reduction (`PastDetermined.inf_iff`) is proved for the
  past-determined models only, and there it is the third condition of a safety property: it
  restates the hypothesis, it does not derive it. What is left for a concrete
  model is to show that its definition on whole runs, read along a log that follows program order
  and puts each write before the reads that read from it, is a safety property. A model whose
  reads read from writes of the run is not one if it lets two threads that each read a location,
  then write the location the other reads, each read the other's write: every log that follows
  program order puts one of the two reads before the write it reads from, so the model needs a
  check of the whole run.

The order of the writes to a location, and the write a read reads from, are not the log order:
they are choices of the event (in its request or annotation). Reading them off the log order would
exclude the outcome where two threads each write two locations, in opposite orders, and each
thread's second write is overwritten by the other thread's first, which some models allow.

Events here are not indexed by their answer type: the request has a type `Q` and the answer a
type `R` fixed for the instance. An instance whose requests are indexed by the answer type
(`Op : Type → Type`, as a memory model's are) erases the index into its own request code and
answer sum. Keeping the index as a field would put events in `Type 1`, and the events of a trace
are in `Type`.

**Credits.** Safety properties (`IsSafety`) are those of L. Lamport, "Proving the Correctness of
Multiprocess Programs", IEEE TSE 3(2), 1977, which named them, and of B. Alpern and
F. B. Schneider, "Defining Liveness", IPL 21(4), 1985, which defined them on infinite executions;
here runs may be finite. A model that accepts or rejects a whole run whose events carry a read's
source and a write's place in the coherence order follows the candidate executions of axiomatic
memory models, J. Alglave, L. Maranget and M. Tautschnig, "Herding Cats", TOPLAS 36(2), 2014
(docs: credits, "The pool").
-/

namespace FVM.Concurrency

universe u

/-! ## Events -/

/-- An event: a request `Q`, its result (the answer `R`, or the error `Err` the handler raised), the
dependencies it cites, and an annotation the language supplies (an access mode, a scope, the choices
of a read's source and of a write's place among the writes to its location, …). The dependencies are
indices into the projection of the event's own thread (`DepsWf`, `Pool.Events.Thread`), never
indices of the interleaved log. -/
structure Event (Q R Err A : Type) where
  /-- the request -/
  req : Q
  /-- the handler's answer, or the error it raised -/
  res : Except Err R
  /-- the earlier events of the same thread the event depends on, as indices into the thread's
  projection -/
  deps : List Nat
  /-- what the language attaches to the event -/
  ann : A

/-- Rename the request of an event, keeping the rest: to forget the choice it carries, for
instance. -/
def Event.mapReq {Q Q' R Err A : Type} (f : Q → Q') (e : Event Q R Err A) : Event Q' R Err A :=
  { e with req := f e.req }

@[simp] theorem Event.mapReq_res {Q Q' R Err A : Type} (f : Q → Q') (e : Event Q R Err A) :
    (e.mapReq f).res = e.res := rfl

@[simp] theorem Event.mapReq_deps {Q Q' R Err A : Type} (f : Q → Q') (e : Event Q R Err A) :
    (e.mapReq f).deps = e.deps := rfl

/-- The event of one handler step: the request with the handler's result, error or not. -/
def stepEvent {Q R Err A μ : Type} (run : Q → μ → Except Err (R × μ)) (q : Q) (deps : List Nat)
    (ann : A) (m : μ) : Event Q R Err A :=
  ⟨q, (run q m).map Prod.fst, deps, ann⟩

/-- The logged result is the handler's: the answer on success, the error on failure. -/
@[simp] theorem stepEvent_res {Q R Err A μ : Type} (run : Q → μ → Except Err (R × μ)) (q : Q)
    (deps : List Nat) (ann : A) (m : μ) :
    (stepEvent run q deps ann m).res = (run q m).map Prod.fst := rfl

/-! ## Prefix-closed predicates on finite logs -/

section Finite

variable {E : Type u}

/-- Induction on a log from its end: a log grows one event at a time, at the end. -/
theorem snoc_induction {motive : List E → Prop} (nil : motive [])
    (snoc : ∀ L e, motive L → motive (L ++ [e])) : ∀ L, motive L := by
  intro L
  rw [← List.reverse_reverse L]
  induction L.reverse with
  | nil => exact nil
  | cons e l ih => rw [List.reverse_cons]; exact snoc _ e ih

/-- A predicate on finite logs is prefix-closed when every prefix of an accepted log is
accepted. -/
def PrefixClosed (C : List E → Prop) : Prop := ∀ L L', C (L ++ L') → C L

/-- Every event cites only earlier indices of the log. On a thread's projection this is the
well-formedness of thread-relative dependencies (`depsWf_iff`, `Pool.Events.Thread`). -/
def DepsEarlier (deps : E → List Nat) (L : List E) : Prop :=
  ∀ i (h : i < L.length), ∀ j ∈ deps L[i], j < i

instance (deps : E → List Nat) (L : List E) : Decidable (DepsEarlier deps L) :=
  inferInstanceAs (Decidable (∀ i (h : i < L.length), ∀ j ∈ deps L[i], j < i))

theorem depsEarlier_prefixClosed (deps : E → List Nat) : PrefixClosed (DepsEarlier deps) := by
  intro L L' h i hi j hj
  exact h i (by simp; omega) j (by rw [List.getElem_append_left hi]; exact hj)

@[simp] theorem depsEarlier_nil (deps : E → List Nat) : DepsEarlier deps [] :=
  fun _ h => absurd h (Nat.not_lt_zero _)

/-- Appending an event keeps `DepsEarlier` iff the event cites only indices less than its own. -/
theorem depsEarlier_snoc (deps : E → List Nat) (L : List E) (e : E) :
    DepsEarlier deps (L ++ [e]) ↔ DepsEarlier deps L ∧ ∀ j ∈ deps e, j < L.length := by
  constructor
  · intro h
    refine ⟨depsEarlier_prefixClosed deps L [e] h, fun j hj => ?_⟩
    have := h L.length (by simp) j
    rw [List.getElem_concat_length rfl] at this
    exact this hj
  · rintro ⟨hL, he⟩ i hi j hj
    by_cases hlt : i < L.length
    · rw [List.getElem_append_left hlt] at hj; exact hL i hlt j hj
    · have : i = L.length := by simp at hi; omega
      subst this
      rw [List.getElem_concat_length rfl] at hj
      exact he j hj

end Finite

/-! ## Whole runs, finite or infinite -/

section Whole

variable {E : Type u}

/-- **A whole run**: a finite log or an infinite stream of events. -/
inductive Run (E : Type u) where
  /-- a run that ends, with its log -/
  | fin (L : List E)
  /-- a run that does not end: its `n`-th event for each `n` -/
  | inf (s : Nat → E)

/-- The first `n` events of an infinite stream. -/
def Run.pre (s : Nat → E) : Nat → List E
  | 0 => []
  | n + 1 => Run.pre s n ++ [s n]

@[simp] theorem Run.pre_zero (s : Nat → E) : Run.pre s 0 = [] := rfl

@[simp] theorem Run.pre_length (s : Nat → E) (n : Nat) : (Run.pre s n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [Run.pre, ih]

theorem Run.pre_add (s : Nat → E) (n d : Nat) : ∃ L', Run.pre s (n + d) = Run.pre s n ++ L' := by
  induction d with
  | zero => exact ⟨[], by simp⟩
  | succ d ih =>
    obtain ⟨L', h⟩ := ih
    exact ⟨L' ++ [s (n + d)], by rw [← Nat.add_assoc, Run.pre, h, List.append_assoc]⟩

theorem Run.pre_take (s : Nat → E) {i n : Nat} (h : i ≤ n) :
    (Run.pre s n).take i = Run.pre s i := by
  obtain ⟨L', hL'⟩ := Run.pre_add s i (n - i)
  rw [Nat.add_sub_cancel' h] at hL'
  rw [hL']
  have := List.take_left (l₁ := Run.pre s i) (l₂ := L')
  rwa [Run.pre_length] at this

@[simp] theorem Run.pre_getElem (s : Nat → E) (n i : Nat) (h : i < (Run.pre s n).length) :
    (Run.pre s n)[i] = s i := by
  induction n with
  | zero => simp at h
  | succ n ih =>
    simp only [Run.pre, List.getElem_append]
    split
    · exact ih _
    · rename_i hlt
      have : i = n := by simp at h hlt; omega
      subst this; simp

/-- Map every event of a run. -/
def Run.map {E' : Type u} (f : E → E') : Run E → Run E'
  | .fin L => .fin (L.map f)
  | .inf s => .inf (f ∘ s)

/-- **A model of runs**: any predicate on whole runs (finite or infinite), true of the runs it
accepts. It need not be an acyclicity condition, nor be determined by finite prefixes. -/
abbrev RunModel (E : Type u) := Run E → Prop

/-- **The model induced by a per-event check** `J`, which sees the event and the events before
it in the log (its log-past). -/
def Causal (J : List E → E → Prop) : RunModel E
  | .fin L => ∀ i (h : i < L.length), J (L.take i) L[i]
  | .inf s => ∀ i, J (Run.pre s i) (s i)

/-- A causal model is decidable on finite logs when its check is. -/
instance (J : List E → E → Prop) [∀ H e, Decidable (J H e)] (L : List E) :
    Decidable (Causal J (.fin L)) :=
  inferInstanceAs (Decidable (∀ i (h : i < L.length), J (L.take i) L[i]))

/-- **The hypothesis for the prefix reduction**: the model checks each event against its
log-past only. By `pastDetermined_iff` this is exactly a safety property (`IsSafety`). That a
model defined on whole runs, read along a log that follows program order and puts each write
before the reads that read from it, is past-determined is each model's obligation. A model whose
reads read from writes of the run, and that lets two threads each read a write the other makes
after its own read, is not (module doc). -/
def PastDetermined (M : RunModel E) : Prop := ∃ J : List E → E → Prop, ∀ ρ, M ρ ↔ Causal J ρ

theorem causal_prefixClosed (J : List E → E → Prop) :
    PrefixClosed (fun L => Causal J (.fin L)) := by
  intro L L' h i hi
  have := h i (by simp; omega)
  rwa [List.getElem_append_left hi, List.take_append_of_le_length (Nat.le_of_lt hi)] at this

@[simp] theorem causal_nil (J : List E → E → Prop) : Causal J (.fin []) :=
  fun _ h => absurd h (Nat.not_lt_zero _)

/-- A causal model accepts a log extended by one event iff it accepts the log and the check
accepts the event against it. -/
theorem causal_snoc (J : List E → E → Prop) (L : List E) (e : E) :
    Causal J (.fin (L ++ [e])) ↔ Causal J (.fin L) ∧ J L e := by
  constructor
  · intro h
    refine ⟨causal_prefixClosed J L [e] h, ?_⟩
    have := h L.length (by simp)
    rwa [List.getElem_concat_length rfl, List.take_left] at this
  · rintro ⟨hL, he⟩ i hi
    by_cases hlt : i < L.length
    · rw [List.getElem_append_left hlt, List.take_append_of_le_length (Nat.le_of_lt hlt)]
      exact hL i hlt
    · have hi' : i = L.length := by simp at hi; omega
      subst hi'
      rw [List.getElem_concat_length rfl, List.take_left]
      exact he

theorem causal_inf_iff (J : List E → E → Prop) (s : Nat → E) :
    Causal J (.inf s) ↔ ∀ n, Causal J (.fin (Run.pre s n)) := by
  constructor
  · intro h n i hi
    have hin : i ≤ n := by rw [Run.pre_length] at hi; omega
    rw [Run.pre_take s hin, Run.pre_getElem]
    exact h i
  · intro h i
    have := h (i + 1) i (by rw [Run.pre_length]; omega)
    rwa [Run.pre_take s (Nat.le_succ i), Run.pre_getElem] at this

/-- `DepsEarlier` is the causal model of the check "every cited index is less than mine". -/
theorem depsEarlier_iff_causal (deps : E → List Nat) (L : List E) :
    DepsEarlier deps L ↔ Causal (fun H e => ∀ j ∈ deps e, j < H.length) (.fin L) := by
  refine forall_congr' fun i => forall_congr' fun h => ?_
  simp only [List.length_take, Nat.min_eq_left (Nat.le_of_lt h)]

/-- **Prefix reduction**: under `PastDetermined`, an infinite run is accepted iff every finite
prefix of its log is. By `pastDetermined_iff` this is the third condition of `IsSafety`, which
`PastDetermined` is equivalent to. -/
theorem PastDetermined.inf_iff {M : RunModel E} (hM : PastDetermined M) (s : Nat → E) :
    M (.inf s) ↔ ∀ n, M (.fin (Run.pre s n)) := by
  obtain ⟨J, hJ⟩ := hM
  simp only [hJ]
  exact causal_inf_iff J s

/-- Under `PastDetermined`, acceptance of finite logs is prefix-closed. -/
theorem PastDetermined.prefixClosed {M : RunModel E} (hM : PastDetermined M) :
    PrefixClosed (fun L => M (.fin L)) := by
  obtain ⟨J, hJ⟩ := hM
  intro L L' h
  exact (hJ _).2 (causal_prefixClosed J L L' ((hJ _).1 h))

/-- A model that is not prefix-closed on finite logs is not past-determined. -/
theorem not_pastDetermined {M : RunModel E} (h : ¬ PrefixClosed (fun L => M (.fin L))) :
    ¬ PastDetermined M :=
  fun hM => h hM.prefixClosed

/-- **A safety property of runs**: the empty run is accepted, acceptance of finite logs is
prefix-closed, and an infinite run is accepted iff all its finite prefixes are. -/
def IsSafety (M : RunModel E) : Prop :=
  M (.fin []) ∧ PrefixClosed (fun L => M (.fin L)) ∧
    ∀ s, M (.inf s) ↔ ∀ n, M (.fin (Run.pre s n))

/-- **`PastDetermined` is exactly safety.** The per-event check can always be taken to be
`J L e := M (.fin (L ++ [e]))`: the model itself, asked about the log extended by the event. -/
theorem pastDetermined_iff {M : RunModel E} : PastDetermined M ↔ IsSafety M := by
  constructor
  · intro hM
    refine ⟨?_, hM.prefixClosed, hM.inf_iff⟩
    obtain ⟨J, hJ⟩ := hM
    exact (hJ _).2 (causal_nil J)
  · rintro ⟨h0, hpc, hinf⟩
    refine ⟨fun L e => M (.fin (L ++ [e])), fun ρ => ?_⟩
    cases ρ with
    | fin L =>
      show M (.fin L) ↔ ∀ i (h : i < L.length), M (.fin (L.take i ++ [L[i]]))
      constructor
      · intro hL i hi
        rw [List.take_append_getElem]
        exact hpc _ (L.drop (i + 1)) (by rw [List.take_append_drop]; exact hL)
      · intro h
        cases hL : L with
        | nil => exact h0
        | cons a l =>
          have hlt : l.length < (a :: l).length := by simp
          have := h l.length (by rw [hL]; exact hlt)
          simp only [hL] at this
          rwa [List.take_append_getElem, List.take_of_length_le (by simp)] at this
    | inf s =>
      show M (.inf s) ↔ ∀ i, M (.fin (Run.pre s i ++ [s i]))
      rw [hinf]
      constructor
      · intro h i; exact h (i + 1)
      · intro h n
        cases n with
        | zero => exact h0
        | succ k => exact h k

end Whole

end FVM.Concurrency
