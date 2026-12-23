import FVM.Libraries.Concurrency.Pool.Run

/-!
# The pool's reaction to a fault: the post-UB rule

A move that ends in a thread's error, a bad join or a failed barrier operation is a fault of the
pool. What follows it is a parameter of the pool (`PostUB`; docs: pool, "Truncation and
arbitrary continuation"):

* `stop`: the pool stops at the fault, the other threads frozen where they are: truncation. It is
  what `Reach`, `MoveFault`, `poolStep` and `run` define, and every theorem about them is about it
  (`PostUB.Reach.stop_iff`).
* `arb`: the faulting move is taken (its events are emitted) and, if the fault is undefined
  behaviour, the faulting thread then **continues arbitrarily** (`ArbStep`): each of its moves may
  end in any way, with any events, any language state and so any memory, or be one of the pool's
  own moves (a wake-up). The other threads go on running the program. A fault of another kind
  (`Fault.kind`, read off the program's kinds `Prog.kind` and `Prog.poolKinds`: an exit, a trap,
  an exhausted resource, an unsupported construct) ends the run as under `stop`: an exit of the
  process ends every thread, and a defined failure is not a licence to continue arbitrarily. A join
  fault and a barrier fault have the kinds the language gives them (`PoolKinds`): by default
  (`PoolKinds.default`) a join fault is `ub` whatever its reason (`JoinFail.defaultKind`), which
  over-approximates the undefined behaviour of a bad join, and a barrier fault
  is `ub` but for an arrival or a drop against a barrier's exit order, of kind `unsupported`: there
  the run leaves what the model describes (`BarFail.defaultKind`).

`PostUB.Reach u` is reachability under rule `u`, with the faults of kind `ub` taken so far (each one
continued, `PostUB.Reach.kind_ub`). `ArbRun` is a run of arbitrary continuation with the faults in
it: a run of `PostUB.Reach .arb`, or one ended by the fault of a thread that had not faulted before
(a fault of another kind than `ub` is never taken, so it can only end a run, `PostUB.FaultRun.arb_end`).
`PostUB.FaultRun u` is a run with a given fault: under `stop`, a run that ends in it, the faulting move's
events included; under `arb`, a run of arbitrary continuation that has it, which may go on after it
if it is `ub`, and may then end in another thread's fault (a process that exits after one of its
threads' UB has run into that UB). `PostUB.Reports u Mdl` says that the rule reports **undefined
behaviour** for a model of runs (`RunModel`; docs: pool, "Models of runs"): some run with a
fault of kind `ub` is consistent. A fault of another kind (an exit, a trap, an exhausted resource,
an unsupported construct) is the end of a run, not a report: an instance whose process ends by an
exit, as one does when its main thread returns, has a fault in every run that ends. Arbitrary
continuation is the library's meaning of what follows UB: UB is reported exactly when some
consistent whole run, with the faulting thread continued arbitrarily, exists. On the pool's runs:

* **Truncation reports no more** (`stop_arb`, `PostUB.Reports.stop_arb`): a run that ends in a fault is a
  run of arbitrary continuation with that fault, for every model.
* **The rules coincide on prefix-closed models** (`rules_coincide`): cut an arbitrary-continuation
  run after its first fault (`arb_to_stop`), which is `ub` when the run has a `ub` fault.
  **And on models prefix-reachable by a relation `R`** (`PrefixReachableBy`, `rules_coincide'`)
  when the pool's runs with a `ub` fault are closed under `R` (`ReinterleaveClosed R`). The
  re-interleavings (`SameThreads`), which keep each thread's events, do not close them as soon as a
  run with a fault has an event of a spawned thread: that event may move before its `spawn`. The
  relation they are closed under keeps the common-thread order too (`SameCommon`,
  `Pool.Reinterleave`; docs: pool, "Common-thread re-orderings"), for programs blind to the shared
  memory, under the conditions of `reinterleaveClosed_sameCommon` (`Pool.Blind`): thread ids do not
  depend on the interleaving (`Reach.spawns`), and a bad join emits its event, so whether it is bad
  is read off the log (`Reach.join_bad`), but for a join that faults because another thread waits to
  join the same thread, which reads the other threads' waits: its event is about every thread
  (`JoinFail.global`). A judgement that accepts a log when it accepts each event
  after the ones before it is prefix-closed, so `rules_coincide` applies to it. On a model that lets
  a read take its value from a later write the rules may differ: the run cut at its fault loses the
  write that a read before the fault reads, so such a model needs arbitrary continuation and a
  judgement of the whole run.
* **Arbitrary continuation is sound** (`arb_sound`): if it reports no UB for a model, then for a
  replacement of the program's steps that end in UB (`Prog.Repl`: a step that `p` ends in an
  error of kind `ub` ends instead, after the same events and in the same state, in any way), and
  for a program whose memory-event hook emits nothing for an unchanged memory (`ext m m = []`, as
  the default hook does), every consistent finite run is a fault-free run of `p` with the same
  trace and configuration, and every consistent finite run that ends in a fault is a run of `p`
  that ends in the same fault, of another kind than `ub`: the replacement's exits and traps are
  the program's. So replacing undefined behaviour by anything gains no consistent finite run, on a
  fixed model, for replacements that keep what the step did before the error; `Prog.replWith`
  builds one from any choice of how each such step ends. An error of another kind is not replaced:
  it is defined behaviour, which the replacement keeps.

**Minimality** (every arbitrary-continuation trace of a thread is a trace of some replacement) is
not stated here (docs: pool, "What the library leaves open"). A thread is a step function
on a fixed control type, called at its control and language state; an arbitrary continuation that
passes twice through the same control and state with different choices is no run of any single
replacement step function. Minimality needs replacements over an extended control type (`C ⊕ D`,
the replay of the continuation as straight-line code), which the pool's `Prog` does not take.

**Credits.** The soundness of arbitrary continuation (`arb_sound`) has the shape of the guarantee
of a verified compiler for a safe source, none of whose behaviours goes wrong: every behaviour of
the compiled program is one of the source's, property (2) of X. Leroy, "Formal Verification of a
Realistic Compiler", CACM 52(7), 2009 (docs: credits, "The pool").
-/

namespace FVM.Concurrency

open FVM FVM.Memory

variable {σ μ ε E C R M : Type}

/-! ## The rule -/

/-- **The pool's reaction to a fault**: stop there (truncation), or let the faulting thread
continue arbitrarily. -/
inductive PostUB where
  /-- the run ends at the fault, the other threads frozen where they are -/
  | stop
  /-- a fault of kind `ub` is taken, and its thread then moves arbitrarily; any other fault ends
  the run as under `stop` -/
  | arb
  deriving DecidableEq, Repr

/-- **An arbitrary move of thread `i`**: a thread that has not finished ends a step in any way
(`any`: any own events `l`, any language state `s'`, so any memory, any end or error `r`), which
the pool answers as it answers a step (`Cfg.answer`: an end the pool faults on, a bad join, is a
fault with the failed join's event), or makes one of the pool's moves (`move`: a wake-up from a
join, faulting or not). Whether such a move faults does not matter: the thread is past its UB, and
the run goes on after it. -/
inductive ArbStep (p : Prog σ μ ε E C R M) (po : POrc) (k : Cfg σ μ E C R) (i : Tid) :
    List (Ev E M) → Cfg σ μ E C R → Prop where
  /-- an unfinished thread ends a step with any events, any state and any end or error, answered
  by the pool -/
  | any {th : Thr σ μ E C R} {l : List E} {s' : σ} {r : Except ε (Next σ μ C R)}
      {l' : List (Ev E M)} {res : Except (Fault ε) Unit} {k' : Cfg σ μ E C R} :
      k.get i = some th → (∀ r, th.status ≠ .done r) →
      k.answer p i th l (r, s') = .ret l' (res, k') → ArbStep p po k i l' k'
  /-- a move the pool itself makes, such as a wake-up from a join, faulting or not -/
  | move {l : List (Ev E M)} {res : Except (Fault ε) Unit} {k' : Cfg σ μ E C R} :
      move p po k i = some (.ret l (res, k')) → ArbStep p po k i l k'

/-- An arbitrary move that ends a step the pool does not fault on. -/
theorem ArbStep.after {p : Prog σ μ ε E C R M} {po : POrc} {k : Cfg σ μ E C R} {i : Tid}
    {th : Thr σ μ E C R} {l : List E} {s' : σ} {nx : Next σ μ C R} (hth : k.get i = some th)
    (hnd : ∀ r, th.status ≠ .done r) (hnf : nx.fault (ε := ε) i = none) :
    ArbStep p po k i (tagEv i l ++ tagMem p i k.mem (p.L.get s') ++ nx.evs i th.next)
      (k.after p i th l s' nx) :=
  .any (l := l) (s' := s') (r := .ok nx) (res := .ok ()) hth hnd (by simp [Cfg.answer, hnf])

/-- A move of the pool is an arbitrary move. -/
theorem MoveOk.arb {p : Prog σ μ ε E C R M} {po : POrc} {k k' : Cfg σ μ E C R} {i : Tid}
    {l : List (Ev E M)} (h : MoveOk p po k i l k') : ArbStep (ε := ε) p po k i l k' := .move h

/-- A move that faults is an arbitrary move. -/
theorem MoveFault.arb {p : Prog σ μ ε E C R M} {po : POrc} {k k' : Cfg σ μ E C R} {i : Tid}
    {l : List (Ev E M)} {f : Fault ε} (h : MoveFault p po k i l f k') : ArbStep p po k i l k' :=
  .move h

/-- **Every event of an arbitrary move is the moving thread's**, which exists, and an arbitrary
move that emits nothing keeps the threads that exist. -/
theorem ArbStep.tags {p : Prog σ μ ε E C R M} {po : POrc} {k k' : Cfg σ μ E C R} {i : Tid}
    {l : List (Ev E M)} (h : ArbStep p po k i l k') :
    k.has i = true ∧ (∀ e ∈ l, e.1 = i) ∧ (l = [] → ∀ t, k'.has t = k.has t) := by
  cases h with
  | any hth _ ha => exact ⟨Cfg.has_of_get hth, Cfg.answer_tags (Cfg.get_id hth) _ ha⟩
  | move hm => exact move_tags hm

/-- **The kind of a fault**, for the program's classifier `κ` of thread errors (`Prog.kind`) and its
kinds `π` of the pool's own faults (`Prog.poolKinds`): a thread error's kind under `κ`; a join
fault's kind under `π`, by its reason (`JoinFail`: a bad join or detach); and a barrier fault's kind
under `π`, by its reason (`BarFail`: an arrival at or a drop from a barrier that does not exist, an
arrival or a drop by a member gone, a divergence at a strict barrier, an arrival or a drop against a
barrier's exit order, an arrival naming a count other than the one an earlier arrival of its phase
named, a pool stuck at a strict barrier). By default (`PoolKinds.default`) a join fault is `ub`
whatever its reason (`JoinFail.defaultKind`), which over-approximates the undefined behaviour of a
bad join, and a barrier fault is `ub` but against a barrier's exit order, where a language's
definition may leave unclear what a member's end does to the others, of kind `unsupported`
(`BarFail.defaultKind`). A language whose definition makes a bad join a defined error, or a barrier
fault undefined behaviour, a defined end or a construct it does not describe, gives its own `π`. No
default, since a statement names the kinds it reads: the program's (`p.kind p.poolKinds`) or, where
it means FVM's defaults, `Prog.defaultKind` and `PoolKinds.default`, and a default here would read
FVM's kinds where the language gave its own. -/
def Fault.kind (κ : ε → ErrKind) (π : PoolKinds) (f : Fault ε) : ErrKind :=
  match f with
  | .err e => κ e
  | .join _ why => π.join why
  | .bar _ why => π.bar why

/-- **A fault has kind `ub` exactly when its classifier calls it so**: a thread error when `κ`
does, a join or a barrier fault when `π` does for its reason. -/
theorem Fault.kind_eq_ub_iff {κ : ε → ErrKind} {π : PoolKinds} {f : Fault ε} :
    f.kind κ π = .ub ↔ (∀ e, f = .err e → κ e = .ub) ∧
      (∀ t why, f = .join t why → π.join why = .ub) ∧
      ∀ b why, f = .bar b why → π.bar why = .ub := by
  cases f with
  | err e =>
    exact ⟨fun h => ⟨fun _ he => (by cases he; exact h), fun _ _ he => (by cases he),
      fun _ _ he => (by cases he)⟩, fun h => h.1 e rfl⟩
  | join t why =>
    exact ⟨fun h => ⟨fun _ he => (by cases he), fun _ _ he => (by cases he; exact h),
      fun _ _ he => (by cases he)⟩, fun h => h.2.1 t why rfl⟩
  | bar b why =>
    exact ⟨fun h => ⟨fun _ he => (by cases he), fun _ _ he => (by cases he),
      fun _ _ he => (by cases he; exact h)⟩, fun h => h.2.2 b why rfl⟩

/-- **The kind of a join fault** is the one the pool's kinds give its reason. -/
theorem Fault.kind_join {κ : ε → ErrKind} {π : PoolKinds} {t : Tid} {why : JoinFail} :
    (Fault.join t why).kind κ π = π.join why := rfl

/-- **The kind of a barrier fault** is the one the pool's kinds give its reason. -/
theorem Fault.kind_bar {κ : ε → ErrKind} {π : PoolKinds} {b : Tid} {why : BarFail} :
    (Fault.bar b why).kind κ π = π.bar why := rfl

/-- **The default kind of a barrier fault is `ub` exactly when the fault is not against a barrier's
exit order.** -/
theorem BarFail.defaultKind_eq_ub_iff {why : BarFail} : why.defaultKind = .ub ↔ why ≠ .exit := by
  cases why <;> decide

/-- **Reachability under the post-UB rule `u`**, with the trace and the faults taken so far (each
with its thread). A thread that has not faulted moves as in `Reach`; under `arb`, a faulting move
of kind `ub` is taken, and its thread moves arbitrarily from then on. A fault of another kind is
never taken here: it ends the run (`PostUB.FaultRun`). -/
inductive PostUB.Reach (u : PostUB) (p : Prog σ μ ε E C R M) (po : POrc) (k₀ : Cfg σ μ E C R) :
    List (Ev E M) → Cfg σ μ E C R → List (Tid × Fault ε) → Prop where
  /-- the start, with no events and no fault -/
  | refl : PostUB.Reach u p po k₀ [] k₀ []
  /-- a move without a fault of a thread that has not faulted -/
  | step {l l' : List (Ev E M)} {k k' : Cfg σ μ E C R} {i : Tid} {A : List (Tid × Fault ε)} :
      PostUB.Reach u p po k₀ l k A → (∀ f, (i, f) ∉ A) → MoveOk p po k i l' k' →
      PostUB.Reach u p po k₀ (l ++ l') k' A
  /-- under `arb`, a thread that has not faulted takes a fault of kind `ub`, which is recorded -/
  | fault {l l' : List (Ev E M)} {k k' : Cfg σ μ E C R} {i : Tid} {f : Fault ε}
      {A : List (Tid × Fault ε)} :
      u = .arb → f.kind p.kind p.poolKinds = .ub → PostUB.Reach u p po k₀ l k A → (∀ f, (i, f) ∉ A) →
      MoveFault p po k i l' f k' →
      PostUB.Reach u p po k₀ (l ++ l') k' ((i, f) :: A)
  /-- a thread that has faulted moves arbitrarily (`ArbStep`) -/
  | arb {l l' : List (Ev E M)} {k k' : Cfg σ μ E C R} {i : Tid} {f : Fault ε}
      {A : List (Tid × Fault ε)} :
      PostUB.Reach u p po k₀ l k A → (i, f) ∈ A → ArbStep p po k i l' k' →
      PostUB.Reach u p po k₀ (l ++ l') k' A

/-- **A run of arbitrary continuation, with the faults in it**: a run of `PostUB.Reach .arb` with the
faults it took (each of kind `ub`, its thread continued), or such a run ended by the faulting move
of a thread that has not faulted, that fault first in the list. A fault of another kind than `ub`
is never taken, so this is the only way it enters a run, and the run ends there
(`PostUB.FaultRun.arb_end`): an exit ends the process, also after another thread's UB. -/
inductive ArbRun (p : Prog σ μ ε E C R M) (po : POrc) (k₀ : Cfg σ μ E C R) :
    List (Ev E M) → List (Tid × Fault ε) → Prop where
  /-- a run of `PostUB.Reach .arb`, with the faults it took -/
  | reach {L : List (Ev E M)} {k : Cfg σ μ E C R} {A : List (Tid × Fault ε)} :
      PostUB.Reach .arb p po k₀ L k A → ArbRun p po k₀ L A
  /-- a run of `PostUB.Reach .arb` ended by the fault `f` of a thread `i` that has not faulted -/
  | ends {l l' : List (Ev E M)} {k k' : Cfg σ μ E C R} {A : List (Tid × Fault ε)} {i : Tid}
      {f : Fault ε} :
      PostUB.Reach .arb p po k₀ l k A → (∀ g, (i, g) ∉ A) → MoveFault p po k i l' f k' →
      ArbRun p po k₀ (l ++ l') ((i, f) :: A)

/-- **A run with a fault** of thread `i`, with trace `L`: under `stop`, a run that ends in the
fault, the faulting move's events included; under `arb`, a run of arbitrary continuation that has
the fault (`ArbRun`): if it is `ub`, the run may go on after it, `i` moving arbitrarily, and end in
another thread's fault; a fault of another kind always ends its run (`PostUB.FaultRun.arb_end`). -/
def PostUB.FaultRun (u : PostUB) (p : Prog σ μ ε E C R M) (po : POrc) (k₀ : Cfg σ μ E C R)
    (L : List (Ev E M)) (i : Tid) (f : Fault ε) : Prop :=
  match u with
  | .stop => ∃ l k l' k', FVM.Concurrency.Reach p po k₀ l k ∧ MoveFault p po k i l' f k' ∧ L = l ++ l'
  | .arb => ∃ A, ArbRun p po k₀ L A ∧ (i, f) ∈ A

/-- **The rule `u` reports undefined behaviour** for the model `Mdl`: some run with a fault of kind
`ub` (`Fault.kind`, through the program's classifier) is consistent. A fault of another kind is the
end of a run (an exit, a trap, an exhausted resource) or a construct the semantics makes no claim
about (`unsupported`), not undefined behaviour: counting it would make every run that ends by an
exit a report, and `arb_sound` empty for such a program. -/
def PostUB.Reports (u : PostUB) (Mdl : RunModel (Ev E M)) (p : Prog σ μ ε E C R M) (po : POrc)
    (k₀ : Cfg σ μ E C R) : Prop :=
  ∃ L i f, f.kind p.kind p.poolKinds = .ub ∧ PostUB.FaultRun u p po k₀ L i f ∧ Mdl (.fin L)

/-! ## `stop` is the pool as it is -/

theorem Reach.toPostUB {u : PostUB} {p : Prog σ μ ε E C R M} {po : POrc} {k₀ k : Cfg σ μ E C R}
    {l : List (Ev E M)} (h : Reach p po k₀ l k) : PostUB.Reach (ε := ε) u p po k₀ l k [] := by
  induction h with
  | refl => exact .refl
  | tail _ hs ih => exact .step ih (fun _ h => by cases h) hs

/-- With no fault taken, reachability under any rule is `Reach`. -/
theorem PostUB.Reach.reach {u : PostUB} {p : Prog σ μ ε E C R M} {po : POrc} {k₀ k : Cfg σ μ E C R}
    {l : List (Ev E M)} {A : List (Tid × Fault ε)} (h : PostUB.Reach u p po k₀ l k A) :
    A = [] → FVM.Concurrency.Reach p po k₀ l k := by
  induction h with
  | refl => intro; exact .refl _
  | step _ _ hs ih => intro hA; exact (ih hA).tail hs
  | fault _ _ _ _ _ _ => intro hA; cases hA
  | arb _ hi _ _ => intro hA; subst hA; cases hi

/-- **Under `stop`, reachability is `Reach`**, with no fault taken. -/
theorem PostUB.Reach.stop_iff {p : Prog σ μ ε E C R M} {po : POrc} {k₀ k : Cfg σ μ E C R}
    {l : List (Ev E M)} {A : List (Tid × Fault ε)} :
    PostUB.Reach .stop p po k₀ l k A ↔ FVM.Concurrency.Reach p po k₀ l k ∧ A = [] := by
  constructor
  · intro h
    have hA : A = [] := by
      induction h with
      | refl => rfl
      | step _ _ _ ih => exact ih
      | fault hu _ _ _ _ _ => cases hu
      | arb _ hi _ ih => subst ih; cases hi
    exact ⟨h.reach hA, hA⟩
  · rintro ⟨h, rfl⟩; exact h.toPostUB

/-! ## Truncation reports no more -/

/-- **A run that ends in a fault is a run of arbitrary continuation with that fault.** -/
theorem stop_arb {p : Prog σ μ ε E C R M} {po : POrc} {k₀ : Cfg σ μ E C R} {L : List (Ev E M)}
    {i : Tid} {f : Fault ε} (h : PostUB.FaultRun .stop p po k₀ L i f) : PostUB.FaultRun .arb p po k₀ L i f := by
  obtain ⟨l, k, l', k', hr, he, rfl⟩ := h
  exact ⟨_, .ends hr.toPostUB (fun _ h => by cases h) he, List.mem_cons_self ..⟩

/-- **Truncation reports UB only when arbitrary continuation does**, for every model. -/
theorem PostUB.Reports.stop_arb {Mdl : RunModel (Ev E M)} {p : Prog σ μ ε E C R M} {po : POrc}
    {k₀ : Cfg σ μ E C R} (h : PostUB.Reports (ε := ε) .stop Mdl p po k₀) :
    PostUB.Reports (ε := ε) .arb Mdl p po k₀ :=
  let ⟨L, i, f, hk, hf, hm⟩ := h; ⟨L, i, f, hk, Concurrency.stop_arb hf, hm⟩

/-! ## Arbitrary continuation cut at its first fault -/

/-- **A run with a fault starts with a run that ends in its first fault**, which is of kind `ub`:
`PostUB.Reach` takes no other. -/
theorem PostUB.Reach.first_fault {p : Prog σ μ ε E C R M} {po : POrc} {k₀ k : Cfg σ μ E C R}
    {L : List (Ev E M)} {A : List (Tid × Fault ε)} (h : PostUB.Reach .arb p po k₀ L k A) :
    A ≠ [] → ∃ L₁ i f R, f.kind p.kind p.poolKinds = .ub ∧ PostUB.FaultRun .stop p po k₀ L₁ i f ∧
      L = L₁ ++ R := by
  induction h with
  | refl => intro h; exact absurd rfl h
  | step _ _ _ ih =>
    intro hA
    obtain ⟨L₁, i, f, R, hk, hf, rfl⟩ := ih hA
    exact ⟨L₁, i, f, R ++ _, hk, hf, by rw [List.append_assoc]⟩
  | @fault l l' k k' i f A _ hk hr _ he ih =>
    intro _
    by_cases hA : A = []
    · exact ⟨l ++ l', i, f, [], hk, ⟨l, k, l', k', hr.reach hA, he, rfl⟩, by simp⟩
    · obtain ⟨L₁, i', f', R, hk', hf, rfl⟩ := ih hA
      exact ⟨L₁, i', f', R ++ l', hk', hf, by rw [List.append_assoc]⟩
  | arb _ _ _ ih =>
    intro hA
    obtain ⟨L₁, i, f, R, hk, hf, rfl⟩ := ih hA
    exact ⟨L₁, i, f, R ++ _, hk, hf, by rw [List.append_assoc]⟩

/-- **A run of arbitrary continuation with a fault starts with a run that ends in its first
fault**: one of kind `ub`, or the fault itself (when nothing before it faulted). So a run with a
`ub` fault starts with a run that ends in a `ub` fault. -/
theorem arb_to_stop {p : Prog σ μ ε E C R M} {po : POrc} {k₀ : Cfg σ μ E C R} {L : List (Ev E M)}
    {i : Tid} {f : Fault ε} (h : PostUB.FaultRun .arb p po k₀ L i f) :
    ∃ L₁ i' f' R, PostUB.FaultRun .stop p po k₀ L₁ i' f' ∧ L = L₁ ++ R ∧
      (f'.kind p.kind p.poolKinds = .ub ∨ (i', f') = (i, f)) := by
  obtain ⟨A, hr, hi⟩ := h
  cases hr with
  | reach hr =>
    obtain ⟨L₁, i', f', R, hk, hf, hL⟩ := hr.first_fault (fun hA => by subst hA; cases hi)
    exact ⟨L₁, i', f', R, hf, hL, .inl hk⟩
  | @ends l l' k k' A j g hr _ he =>
    by_cases hA : A = []
    · subst hA
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp hi)
      exact ⟨l ++ l', i, f, [], ⟨l, k, l', k', hr.reach rfl, he, rfl⟩, by simp, .inr rfl⟩
    · obtain ⟨L₁, i', f', R, hk, hf, rfl⟩ := hr.first_fault hA
      exact ⟨L₁, i', f', R ++ l', hf, by rw [List.append_assoc], .inl hk⟩

/-- The first fault `arb_to_stop` gives for a run with a `ub` fault is `ub`. -/
theorem Fault.kind_of_first {κ : ε → ErrKind} {π : PoolKinds} {i i' : Tid} {f f' : Fault ε}
    (h : f'.kind κ π = .ub ∨ (i', f') = (i, f)) (hk : f.kind κ π = .ub) : f'.kind κ π = .ub :=
  h.elim id fun he => by obtain ⟨-, rfl⟩ := Prod.mk.inj he; exact hk

/-- **UB reported under arbitrary continuation starts with a run that ends in a `ub` fault**, a
prefix of the consistent run. To show that a program reports no UB, it is enough to show that every
run that ends in its first fault, of kind `ub`, has no consistent extension. -/
theorem PostUB.Reports.first_ub {Mdl : RunModel (Ev E M)} {p : Prog σ μ ε E C R M} {po : POrc}
    {k₀ : Cfg σ μ E C R} (h : PostUB.Reports (ε := ε) .arb Mdl p po k₀) :
    ∃ L₁ i f R, f.kind p.kind p.poolKinds = .ub ∧ PostUB.FaultRun .stop p po k₀ L₁ i f ∧
      Mdl (.fin (L₁ ++ R)) := by
  obtain ⟨L, i, f, hk, hf, hm⟩ := h
  obtain ⟨L₁, i', f', R, hf', rfl, h1⟩ := arb_to_stop hf
  exact ⟨L₁, i', f', R, Fault.kind_of_first h1 hk, hf', hm⟩

/-! ## Only UB is continued -/

/-- **Every fault taken under a rule has kind `ub`**: arbitrary continuation follows UB only. -/
theorem PostUB.Reach.kind_ub {u : PostUB} {p : Prog σ μ ε E C R M} {po : POrc} {k₀ k : Cfg σ μ E C R}
    {L : List (Ev E M)} {A : List (Tid × Fault ε)} (h : PostUB.Reach u p po k₀ L k A) :
    ∀ x ∈ A, x.2.kind p.kind p.poolKinds = .ub := by
  induction h with
  | refl => intro x hx; cases hx
  | step _ _ _ ih => exact ih
  | fault _ hk _ _ _ ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hk
    · exact ih x hx
  | arb _ _ _ ih => exact ih

/-- **The first event of a run under either post-UB rule is by a thread of the start**, and a
run with no event keeps the threads of the start. -/
theorem PostUB.Reach.head_has {u : PostUB} {p : Prog σ μ ε E C R M} {po : POrc}
    {k₀ k : Cfg σ μ E C R} {L : List (Ev E M)} {A : List (Tid × Fault ε)}
    (h : PostUB.Reach u p po k₀ L k A) :
    (L = [] → ∀ t, k.has t = k₀.has t) ∧ ∀ e, L.head? = some e → k₀.has e.1 = true := by
  have comb : ∀ {l l' : List (Ev E M)} {k k' : Cfg σ μ E C R} {i : Tid},
      ((l = [] → ∀ t, k.has t = k₀.has t) ∧ ∀ e, l.head? = some e → k₀.has e.1 = true) →
      (k.has i = true ∧ (∀ e ∈ l', e.1 = i) ∧ (l' = [] → ∀ t, k'.has t = k.has t)) →
      ((l ++ l' = [] → ∀ t, k'.has t = k₀.has t) ∧
        ∀ e, (l ++ l').head? = some e → k₀.has e.1 = true) := by
    intro l l' k k' i ⟨ih1, ih2⟩ ⟨hi, ht, hl⟩
    refine ⟨fun h t => ?_, fun e he => ?_⟩
    · rw [List.append_eq_nil_iff] at h
      rw [hl h.2 t, ih1 h.1 t]
    · cases l with
      | cons a l => exact ih2 e (by simpa using he)
      | nil =>
        cases l' with
        | nil => cases he
        | cons b l' =>
          simp only [List.nil_append, List.head?_cons, Option.some.injEq] at he
          subst he
          rw [ht b (List.mem_cons_self ..), ← ih1 rfl]; exact hi
  induction h with
  | refl => exact ⟨fun _ _ => rfl, fun e he => by cases he⟩
  | step _ _ hs ih => exact comb ih (move_tags hs)
  | fault _ _ _ _ he ih => exact comb ih (move_tags he)
  | arb _ _ ha ih => exact comb ih ha.tags

/-- **Under arbitrary continuation, a fault that is not `ub` ends its run**: the run is a run of
`PostUB.Reach .arb` (other threads' UB continued in it) followed by the faulting move, and nothing
after it. So the end of the process (an exit) stops every thread under both rules. -/
theorem PostUB.FaultRun.arb_end {p : Prog σ μ ε E C R M} {po : POrc} {k₀ : Cfg σ μ E C R}
    {L : List (Ev E M)} {i : Tid} {f : Fault ε} (h : PostUB.FaultRun .arb p po k₀ L i f)
    (hk : f.kind p.kind p.poolKinds ≠ .ub) :
    ∃ l k A l' k', PostUB.Reach .arb p po k₀ l k A ∧ MoveFault p po k i l' f k' ∧ L = l ++ l' := by
  obtain ⟨A, hr, hi⟩ := h
  cases hr with
  | reach hr => exact absurd (hr.kind_ub _ hi) hk
  | @ends l l' k k' A j g hr _ he =>
    rcases List.mem_cons.mp hi with he' | hi
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj he'
      exact ⟨l, k, A, l', k', hr, he, rfl⟩
    · exact absurd (hr.kind_ub _ hi) hk

/-- **On a prefix-closed model the two rules report the same UB.** -/
theorem rules_coincide {Mdl : RunModel (Ev E M)} (hM : PrefixClosed fun L => Mdl (.fin L))
    (p : Prog σ μ ε E C R M) (po : POrc) (k₀ : Cfg σ μ E C R) :
    PostUB.Reports (ε := ε) .stop Mdl p po k₀ ↔ PostUB.Reports (ε := ε) .arb Mdl p po k₀ := by
  refine ⟨PostUB.Reports.stop_arb, fun h => ?_⟩
  obtain ⟨L₁, i, f, R, hk, hf, hm⟩ := h.first_ub
  exact ⟨L₁, i, f, hk, hf, hM L₁ R hm⟩

/-- **The pool's runs with a `ub` fault are closed under the relation `rel`**: a log `rel`-related
to a run with a `ub` fault is one, with some `ub` fault. With `rel` the identity it always holds
(`ReinterleaveClosed.eq`). With `rel` the re-interleavings (`SameThreads`) it fails as soon as a run
with a fault has an event of a spawned thread: a re-interleaving may put that event before the
`spawn`, which no run emits (`not_closed` in `FVM.Tests.Concurrency.Pool.PostUB`). The relation
must keep the common-thread order (`SameCommon`, `Pool.Reinterleave`), and then it holds for
programs blind to the shared memory, under the conditions of `reinterleaveClosed_sameCommon`
(`Pool.Blind`). -/
def ReinterleaveClosed (rel : List (Ev E M) → List (Ev E M) → Prop) (p : Prog σ μ ε E C R M)
    (po : POrc) (k₀ : Cfg σ μ E C R) : Prop :=
  ∀ (L L' : List (Ev E M)) (i : Tid) (f : Fault ε), f.kind p.kind p.poolKinds = .ub →
    PostUB.FaultRun .arb p po k₀ L i f → rel L L' →
      ∃ (i' : Tid) (f' : Fault ε), f'.kind p.kind p.poolKinds = .ub ∧ PostUB.FaultRun .arb p po k₀ L' i' f'

/-- Every pool's runs with a `ub` fault are closed under the identity. -/
theorem ReinterleaveClosed.eq {p : Prog σ μ ε E C R M} {po : POrc} {k₀ : Cfg σ μ E C R} :
    ReinterleaveClosed (ε := ε) (· = ·) p po k₀ :=
  fun _ _ i f hk h hL => ⟨i, f, hk, hL ▸ h⟩

/-- **On a model prefix-reachable by `rel` the two rules report the same UB**, for a pool whose
runs with a `ub` fault are closed under `rel`. With `rel` the identity this is `rules_coincide`. -/
theorem rules_coincide' {rel : List (Ev E M) → List (Ev E M) → Prop} {Mdl : RunModel (Ev E M)}
    (hM : PrefixReachableBy rel fun L => Mdl (.fin L)) {p : Prog σ μ ε E C R M} {po : POrc}
    {k₀ : Cfg σ μ E C R} (hP : ReinterleaveClosed (ε := ε) rel p po k₀) :
    PostUB.Reports (ε := ε) .stop Mdl p po k₀ ↔ PostUB.Reports (ε := ε) .arb Mdl p po k₀ := by
  refine ⟨PostUB.Reports.stop_arb, fun ⟨L, i, f, hk, hf, hm⟩ => ?_⟩
  obtain ⟨L', hs, hpre⟩ := hM L hm
  obtain ⟨i', f', hk', hf'⟩ := hP L L' i f hk hf hs
  obtain ⟨L₁, i'', f'', Rest, hf'', rfl, h1⟩ := arb_to_stop hf'
  have := hpre L₁.length
  rw [List.take_left] at this
  exact ⟨L₁, i'', f'', Fault.kind_of_first h1 hk', hf'', this⟩

/-- **No fault of the pool's that ends a run after a fault of kind `ub`**, in the runs of arbitrary
continuation from `k₀`: once a run of `PostUB.Reach .arb` has taken a fault, no thread that has not
faulted takes a join or a barrier fault of a kind other than `ub` under the program's kinds
(`Prog.poolKinds`). Such a fault ends its run (`PostUB.FaultRun.arb_end`), and it emits its event
(`badJoin`, `badBar`), where a thread's error that ends a run may be silent (`Prog.QuietEnds`): a
re-ordering of the run may move that event before others, and no run logs events after the fault
that ends it. A fault of kind `ub` is taken and continued, and a fault before any `ub` fault ends a
run that has none, so neither needs excluding. The closures of the runs with a `ub` fault under
re-orderings ask for it (`reinterleaveClosed_sameCommon`, `blockClosed`, `Pool.Blind`; their facet
forms, `Pool.Facets.Blind`). It holds when every join and barrier fault is `ub`
(`NoPoolEndAfterUB.of_kinds_ub`); under the default kinds, the only fault it excludes is a breach of
a barrier's exit order (`NoUnsupportedBarAfterUB`, `noPoolEndAfterUB_default_iff`). A program
whose join faults are `ub` and that never requests a barrier meets it from a start where no thread
waits at one, whatever its barrier faults' kinds (`NoPoolEndAfterUB.of_noBarReq`, `Pool.Blind`); a
program that requests one may not, since a faulted thread's arbitrary moves may create a barrier
and spawn a thread that faults on it. -/
def NoPoolEndAfterUB (p : Prog σ μ ε E C R M) (po : POrc) (k₀ : Cfg σ μ E C R) : Prop :=
  ∀ (l : List (Ev E M)) (k : Cfg σ μ E C R) (A : List (Tid × Fault ε)) (i : Tid)
    (l' : List (Ev E M)) (f : Fault ε) (k' : Cfg σ μ E C R),
    PostUB.Reach .arb p po k₀ l k A → A ≠ [] → (∀ g, (i, g) ∉ A) → (∀ e, f ≠ .err e) →
      f.kind p.kind p.poolKinds ≠ .ub → ¬ MoveFault p po k i l' f k'

/-- **No fault against a barrier's exit order after a fault of kind `ub`**, in the runs of
arbitrary continuation from `k₀`: once a run of `PostUB.Reach .arb` has taken a fault, no thread
that has not faulted faults against a barrier's exit order (`BarFail.exit`). It is the form
`NoPoolEndAfterUB` takes under the default kinds of the pool's faults (`PoolKinds.default`), whose
only fault of a kind other than `ub` is that one (`noPoolEndAfterUB_default_iff`). -/
def NoUnsupportedBarAfterUB (p : Prog σ μ ε E C R M) (po : POrc) (k₀ : Cfg σ μ E C R) : Prop :=
  ∀ (l : List (Ev E M)) (k : Cfg σ μ E C R) (A : List (Tid × Fault ε)) (i : Tid)
    (l' : List (Ev E M)) (b : Tid) (k' : Cfg σ μ E C R),
    PostUB.Reach .arb p po k₀ l k A → A ≠ [] → (∀ g, (i, g) ∉ A) →
      ¬ MoveFault p po k i l' (.bar b .exit) k'

/-- **Under the default kinds of the pool's faults, `NoPoolEndAfterUB` is
`NoUnsupportedBarAfterUB`**: the defaults make every join fault and every barrier fault `ub` but one
against a barrier's exit order (`PoolKinds.default`, `JoinFail.defaultKind`, `BarFail.defaultKind`). -/
theorem noPoolEndAfterUB_default_iff {p : Prog σ μ ε E C R M} {po : POrc}
    {k₀ : Cfg σ μ E C R} (hπ : p.poolKinds = .default) :
    NoPoolEndAfterUB p po k₀ ↔ NoUnsupportedBarAfterUB p po k₀ := by
  refine ⟨fun h l k A i l' b k' hr hA hi =>
      h l k A i l' (.bar b .exit) k' hr hA hi (fun _ he => by cases he)
        (by rw [Fault.kind_bar, hπ]; decide),
    fun h l k A i l' f k' hr hA hi hne hk => ?_⟩
  cases f with
  | err e => exact absurd rfl (hne e)
  | join t why => rw [Fault.kind_join, hπ] at hk; exact absurd rfl hk
  | bar b why =>
    rw [Fault.kind_bar, hπ, Ne, BarFail.defaultKind_eq_ub_iff, Classical.not_not] at hk
    subst hk
    exact h l k A i l' b k' hr hA hi

/-- **With every join and barrier fault of kind `ub`, no fault of the pool's ends a run**
(`NoPoolEndAfterUB`), from any start: such a fault is then continued like any fault of kind
`ub`. -/
theorem NoPoolEndAfterUB.of_kinds_ub {p : Prog σ μ ε E C R M} {po : POrc} {k₀ : Cfg σ μ E C R}
    (hj : ∀ why, p.poolKinds.join why = .ub) (hb : ∀ why, p.poolKinds.bar why = .ub) :
    NoPoolEndAfterUB p po k₀ := by
  intro _ _ _ _ _ f _ _ _ _ hne hk
  cases f with
  | err e => exact absurd rfl (hne e)
  | join _ why => exact absurd (hj why) hk
  | bar _ why => exact absurd (hb why) hk

/-! ## Arbitrary continuation is sound -/

/-- **A replacement of the program's steps that end in UB**: a step function that agrees with
`p`'s, except where `p`'s step ends in an error of kind `ub` (`Prog.kind`): there it emits the same
events, reaches the same language state, and ends the step in any way (`nx`) instead of the error.
An error of another kind (an exit, a trap) is kept. -/
def Prog.Repl (p : Prog σ μ ε E C R M) (step' : Tid → C → SemM ε σ E (Next σ μ C R)) : Prop :=
  ∀ i c o s, (step' i c).run o s = (p.step i c).run o s ∨
    ∃ l e s' nx, p.kind e = .ub ∧ (p.step i c).run o s = .ret l (.error e, s') ∧
      (step' i c).run o s = .ret l (.ok nx, s')

/-- **The replacement that ends each step that ends in UB at `f i c e`**, after the same events and
in the same state: a replacement of the program's steps that end in UB (`Prog.replWith_repl`). -/
def Prog.replWith (p : Prog σ μ ε E C R M) (f : Tid → C → ε → Next σ μ C R) :
    Tid → C → SemM ε σ E (Next σ μ C R) :=
  fun i c o => ExceptT.mk fun s => match (p.step i c).run o s with
    | .ret l (.error e, s') =>
      if p.kind e = .ub then .ret l (.ok (f i c e), s') else .ret l (.error e, s')
    | r => r

theorem Prog.replWith_repl (p : Prog σ μ ε E C R M) (f : Tid → C → ε → Next σ μ C R) :
    p.Repl (p.replWith f) := by
  intro i c o s
  have hr : ((p.replWith f) i c).run o s = match (p.step i c).run o s with
      | .ret l (.error e, s') =>
        if p.kind e = .ub then .ret l (.ok (f i c e), s') else .ret l (.error e, s')
      | r => r := rfl
  rw [hr]
  cases h : (p.step i c).run o s with
  | div t => exact .inl rfl
  | ret l r =>
    obtain ⟨res, s'⟩ := r
    cases res with
    | error e =>
      by_cases hk : p.kind e = .ub
      · exact .inr ⟨l, e, s', f i c e, hk, rfl, by simp [hk]⟩
      · exact .inl (by simp [hk])
    | ok nx => exact .inl rfl

/-- One move of a replacement: the program's, or the replaced end of a step that ends in UB. -/
theorem move_repl {p : Prog σ μ ε E C R M} {step' : Tid → C → SemM ε σ E (Next σ μ C R)}
    (hR : p.Repl step') (po : POrc) (k : Cfg σ μ E C R) (i : Tid) :
    move { p with step := step' } po k i = move p po k i ∨
      ∃ th c l e s nx, k.get i = some th ∧ th.status = .run c ∧ p.kind e = .ub ∧
        (p.step i c).run (po.thr i) (k.stateOf p th) = .ret l (.error e, s) ∧
        move { p with step := step' } po k i = some (k.answer p i th l (.ok nx, s)) := by
  unfold move
  cases hth : k.get i with
  | none => exact .inl rfl
  | some th =>
    dsimp only
    cases hst : th.status with
    | run c =>
      rcases hR i c (po.thr i) (k.stateOf p th) with h | ⟨l, e, s, nx, hk, h1, h2⟩
      · left
        show some (k.answerT p i th ((step' i c).run (po.thr i) (k.stateOf p th))) = _
        rw [h]
      · right
        refine ⟨th, c, l, e, s, nx, rfl, hst, hk, h1, ?_⟩
        show some (k.answerT p i th ((step' i c).run (po.thr i) (k.stateOf p th))) = _
        rw [h2]; rfl
    | done r => exact .inl rfl
    | blocked w => exact .inl rfl

/-- A running thread's step that ends in its error is a fault of the pool. -/
theorem MoveFault.of_error {p : Prog σ μ ε E C R M} {po : POrc} {k : Cfg σ μ E C R} {i : Tid}
    {th : Thr σ μ E C R} {c : C} {l : List E} {e : ε} {s : σ} (hth : k.get i = some th)
    (hst : th.status = .run c)
    (h : (p.step i c).run (po.thr i) (k.stateOf p th) = .ret l (.error e, s)) :
    MoveFault p po k i (tagEv i l ++ tagMem p i k.mem (p.L.get s)) (.err e)
      (k.save p i th l s th.status) := by
  unfold MoveFault move
  rw [hth]
  dsimp only
  rw [hst]
  dsimp only
  rw [h]
  simp [Cfg.answerT, Cfg.answer, hst]

/-- Updating a thread twice is updating it with the second entry, when the first keeps its id. -/
theorem Cfg.upd_upd (k : Cfg σ μ E C R) {i : Tid} {th th' : Thr σ μ E C R} (h : th.id = i) :
    (k.upd i th).upd i th' = k.upd i th' := by
  simp only [Cfg.upd, List.map_map]
  congr 1
  apply List.map_congr_left
  intro u _
  simp only [Function.comp_apply]
  split
  · simp
  · simp

/-- After an erroring step's events and state are saved, ending the step in `nx` as an arbitrary
move gives the configuration the replaced step gives. -/
theorem after_save {p : Prog σ μ ε E C R M} {k : Cfg σ μ E C R} {i : Tid} {th : Thr σ μ E C R}
    (hid : th.id = i) {l : List E} {s : σ} {st : Status μ C R} {nx : Next σ μ C R} :
    (k.save p i th l s st).after p i { th with st := s, hist := th.hist ++ l, status := st } [] s
        nx =
      k.after p i th l s nx := by
  have h2 := k.upd_upd (i := i) (th := { th with st := s, hist := th.hist ++ l, status := st })
    (th' := { th with st := s, hist := th.hist ++ l, status := nx.status th.next,
                      kids := nx.kids th.kids }) hid
  simp only [Cfg.after, Cfg.save, List.append_nil, Thr.next] at h2 ⊢
  have h3 := congrArg Cfg.thr h2
  simp only [Cfg.upd] at h3 ⊢
  rw [h3]

/-- **A run of a replacement is a run of arbitrary continuation**, with the same trace and
configuration: a replaced step is the program's faulting move, of kind `ub`, followed by an
arbitrary move that ends the step, provided the hook reads nothing off an unchanged memory. -/
theorem Reach.repl {p : Prog σ μ ε E C R M} {step' : Tid → C → SemM ε σ E (Next σ μ C R)}
    (hR : p.Repl step') (hext : ∀ m, p.ext m m = []) {po : POrc} {k₀ k : Cfg σ μ E C R}
    {L : List (Ev E M)} (h : Reach { p with step := step' } po k₀ L k) :
    ∃ A : List (Tid × Fault ε), PostUB.Reach .arb p po k₀ L k A := by
  induction h with
  | refl => exact ⟨[], .refl⟩
  | @tail k₁ k₂ l l' i _ hs ih =>
    obtain ⟨A, hA⟩ := ih
    rcases move_repl hR po k₁ i with heq | ⟨th, c, l₁, e, s, nx, hth, hst, hk, herr, hm⟩
    · have hs' : MoveOk p po k₁ i l' k₂ := by unfold MoveOk; rw [← heq]; exact hs
      by_cases hf : ∃ f, (i, f) ∈ A
      · obtain ⟨f, hf⟩ := hf; exact ⟨A, .arb hA hf hs'.arb⟩
      · exact ⟨A, .step hA (fun f h => hf ⟨f, h⟩) hs'⟩
    · have hs2 : move { p with step := step' } po k₁ i = some (.ret l' (.ok (), k₂)) := hs
      rw [hm] at hs2
      simp only [Cfg.answer, Option.some.injEq] at hs2
      split at hs2
      · cases hs2
      · rename_i hnf
        simp only [T.ret.injEq, Prod.mk.injEq] at hs2
        obtain ⟨rfl, -, rfl⟩ := hs2
        have hid := Cfg.get_id hth
        have hany : ∀ k : Cfg σ μ E C R, k = k₁ → ArbStep p po k i
            (tagEv i l₁ ++ tagMem p i k₁.mem (p.L.get s) ++ nx.evs i th.next)
            (k₁.after p i th l₁ s nx) := fun k hk => by
              subst hk; exact .after hth (by rw [hst]; intro r h; cases h) hnf
        by_cases hf : ∃ f, (i, f) ∈ A
        · obtain ⟨f, hf⟩ := hf
          exact ⟨A, .arb hA hf (hany k₁ rfl)⟩
        · refine ⟨(i, .err e) :: A, ?_⟩
          have hfault := PostUB.Reach.fault (f := .err e) rfl hk hA (fun f h => hf ⟨f, h⟩)
            (MoveFault.of_error hth hst herr)
          let ks := k₁.save p i th l₁ s th.status
          have hth' :
              ks.get i = some { th with st := s, hist := th.hist ++ l₁, status := th.status } :=
            Cfg.get_upd_self hth (by simpa using hid)
          have harb := ArbStep.after (p := p) (po := po) (k := ks) (i := i) (l := []) (s' := s)
            (nx := nx) hth' (by simp only [hst]; intro r h; cases h) hnf
          rw [after_save hid] at harb
          have hmem : ks.mem = p.L.get s := rfl
          have hev : tagEv i [] ++ tagMem p i ks.mem (p.L.get s) ++
              nx.evs i ({ th with st := s, hist := th.hist ++ l₁, status := th.status } :
                Thr σ μ E C R).next =
              (nx.evs i th.next : List (Ev E M)) := by
            simp [tagEv, tagMem, tagAccs, hmem, hext, Thr.next]
          rw [hev] at harb
          have := PostUB.Reach.arb hfault (List.mem_cons_self ..) harb
          simpa [List.append_assoc] using this

/-- **A run of `PostUB.Reach .arb` that has taken a fault, and one more move of a thread that faults,
is a run with a `ub` fault**: the thread moves arbitrarily if it has faulted, and otherwise its
fault ends the run (`ArbRun`). An exit after another thread's UB leaves that UB in the run. -/
theorem PostUB.Reach.ub_of_moveFault {p : Prog σ μ ε E C R M} {po : POrc} {k₀ k k' : Cfg σ μ E C R}
    {l l' : List (Ev E M)} {A : List (Tid × Fault ε)} {i : Tid} {f : Fault ε}
    (hA : PostUB.Reach .arb p po k₀ l k A) (hne : A ≠ []) (he : MoveFault p po k i l' f k') :
    ∃ j g, g.kind p.kind p.poolKinds = .ub ∧ PostUB.FaultRun .arb p po k₀ (l ++ l') j g := by
  obtain ⟨⟨j, g⟩, hg⟩ := List.exists_mem_of_ne_nil A hne
  refine ⟨j, g, hA.kind_ub _ hg, ?_⟩
  by_cases hi : ∃ g', (i, g') ∈ A
  · obtain ⟨g', hg'⟩ := hi
    exact ⟨A, .reach (.arb hA hg' he.arb), hg⟩
  · exact ⟨_, .ends hA (fun g h => hi ⟨g, h⟩) he, List.mem_cons_of_mem _ hg⟩

/-- **Arbitrary continuation is sound, for every model**: if it reports no UB, then for a
replacement of the program's steps that end in UB, when the memory-event hook emits nothing for an
unchanged memory (`hext`), every consistent finite run is a fault-free run of the program with the
same trace and configuration, and every consistent finite run that ends in a fault is a run of the
program that ends in the same fault, which is not `ub`. An instance whose runs end by an
exit (a fault of kind `trap`) has its consistent ending runs here: the replacement ends where the
program does, never in a fault the program does not have. -/
theorem arb_sound {p : Prog σ μ ε E C R M} {step' : Tid → C → SemM ε σ E (Next σ μ C R)}
    (hR : p.Repl step') (hext : ∀ m, p.ext m m = []) {Mdl : RunModel (Ev E M)} {po : POrc}
    {k₀ : Cfg σ μ E C R} (hno : ¬ PostUB.Reports (ε := ε) .arb Mdl p po k₀) :
    (∀ L k, Reach { p with step := step' } po k₀ L k → Mdl (.fin L) → Reach p po k₀ L k) ∧
      ∀ L i (f : Fault ε), PostUB.FaultRun .stop { p with step := step' } po k₀ L i f → Mdl (.fin L) →
        f.kind p.kind p.poolKinds ≠ .ub ∧ PostUB.FaultRun .stop p po k₀ L i f := by
  refine ⟨fun L k h hm => ?_, fun L i f hf hm => ?_⟩
  · obtain ⟨A, hA⟩ := Reach.repl hR hext h
    cases A with
    | nil => exact hA.reach rfl
    | cons a A =>
      exact absurd ⟨L, a.1, a.2, hA.kind_ub _ (List.mem_cons_self ..),
        ⟨a :: A, .reach hA, List.mem_cons_self ..⟩, hm⟩ hno
  · obtain ⟨l, k, l', k', hr, he, rfl⟩ := hf
    obtain ⟨A, hA⟩ := Reach.repl hR hext hr
    -- the faulting move of the replacement is the program's with the same fault, or the
    -- program's step ends there in UB
    have he2 : move { p with step := step' } po k i = some (.ret l' (.error f, k')) := he
    have hMoveFault : MoveFault p po k i l' f k' ∨
        ∃ e, p.kind e = .ub ∧ MoveFault p po k i l' (.err e) k' := by
      rcases move_repl hR po k i with heq | ⟨th, c, l₁, e, s, nx, hth, hst, hk, herr, hm⟩
      · exact .inl (by unfold MoveFault; rw [← heq]; exact he2)
      · rw [hm] at he2
        simp only [Cfg.answer, Option.some.injEq] at he2
        split at he2
        · -- the replacement ends the step on a bad join: the program's UB, then that end as an
          -- arbitrary move, is a reported run
          rename_i f' hf'
          exfalso
          simp only [T.ret.injEq, Prod.mk.injEq, Except.error.injEq] at he2
          obtain ⟨rfl, rfl, rfl⟩ := he2
          have hid := Cfg.get_id hth
          let ks := k.save p i th l₁ s th.status
          have hth' :
              ks.get i = some { th with st := s, hist := th.hist ++ l₁, status := th.status } :=
            Cfg.get_upd_self hth (by simpa using hid)
          have hnd : ∀ r, ({ th with st := s, hist := th.hist ++ l₁, status := th.status } :
              Thr σ μ E C R).status ≠ .done r := by simp only [hst]; intro r h; cases h
          have harb : ArbStep p po ks i (f'.evs i) ks := by
            refine .any (r := .ok nx) (l := []) (s' := s) (res := .error f') hth' hnd ?_
            have hks :
                ks.save p i { th with st := s, hist := th.hist ++ l₁, status := th.status } [] s
                  th.status = ks := by
              simp only [ks, Cfg.save, Cfg.upd, List.append_nil, List.map_map]
              congr 1
              apply List.map_congr_left
              intro u _
              simp only [Function.comp_apply]
              split <;> simp_all
            have hmem : ks.mem = p.L.get s := rfl
            simp only [Cfg.answer]
            rw [hf', hks, hmem]
            simp [tagEv, tagMem, tagAccs, hext]
          have hharb :
              ArbStep p po k i (tagEv i l₁ ++ tagMem p i k.mem (p.L.get s) ++ f'.evs i) ks :=
            .any (r := .ok nx) (l := l₁) (s' := s) (res := .error f') hth
              (by rw [hst]; intro r h; cases h) (by simp [Cfg.answer, hf', ks])
          by_cases hfi : ∃ g, (i, g) ∈ A
          · obtain ⟨g, hg⟩ := hfi
            exact hno ⟨_, i, g, hA.kind_ub _ hg, ⟨A, .reach (.arb hA hg hharb), hg⟩, hm⟩
          · have hfault := PostUB.Reach.fault (f := .err e) rfl hk hA (fun g h => hfi ⟨g, h⟩)
              (MoveFault.of_error hth hst herr)
            have := PostUB.Reach.arb hfault (List.mem_cons_self ..) harb
            exact hno ⟨_, i, .err e, hk, ⟨_, .reach (by simpa [List.append_assoc] using this),
              List.mem_cons_self ..⟩, hm⟩
        · cases he2
    -- a fault before this move is UB of the program, and the run with it is reported
    cases A with
    | cons a A =>
      obtain ⟨g, hpe⟩ : ∃ g, MoveFault p po k i l' g k' :=
        hMoveFault.elim (⟨f, ·⟩) fun ⟨_, _, h⟩ => ⟨_, h⟩
      obtain ⟨j, g', hk, hfr⟩ := hA.ub_of_moveFault (List.cons_ne_nil _ _) hpe
      exact absurd ⟨_, j, g', hk, hfr, hm⟩ hno
    | nil =>
      have hreach := hA.reach rfl
      rcases hMoveFault with hpe | ⟨e, hk, hpe⟩
      · refine ⟨fun hk => hno ⟨_, i, f, hk, stop_arb ⟨l, k, l', k', hreach, hpe, rfl⟩, hm⟩, ?_⟩
        exact ⟨l, k, l', k', hreach, hpe, rfl⟩
      · exact absurd ⟨_, i, .err e, hk, stop_arb ⟨l, k, l', k', hreach, hpe, rfl⟩, hm⟩ hno

end FVM.Concurrency
