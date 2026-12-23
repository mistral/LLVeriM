import FVM.Libraries.Concurrency.Pool.PostUB
import FVM.Core.Trace.Adequacy

/-!
# Runs with silenced threads: a thread stops at its undefined behaviour, the others go on

A judgement that reads a whole run (a write logged after a fault can make a model reject a read
before it) needs a rule for what follows undefined behaviour. `Pool.PostUB` has two: truncation,
where the run stops at the first fault, the other threads frozen where they are (the
scheduler-driven run, `poolStep`, `run`), and arbitrary continuation (`PostUB.arb`), where the
faulting thread may do anything from then on and the others go on. The rule here for whole-run
judgements is **letter-first**: the faulting thread stops at its fault, the others go on (docs:
pool, "Letter-first"). It is named for the letter of the language's definition, which it
follows most closely: the undefined behaviour is the faulting thread's, and the other threads run
as the program says. Truncation sees less of such a run.

**The letter-first run** (`LetterFirst.run`) is one run of arbitrary continuation, taken by the
scheduler: a thread whose move ends in a fault of kind `ub` (`Fault.kind`, through the program's
classifier `Prog.kind`) is **silenced**, it takes no further move, and the other threads go on, the
scheduler's answer `sched n` picking among the threads that can move and are not silenced
(`LetterFirst.State.ready`). A fault of another kind (an exit, a trap, an exhausted resource, an
unsupported construct) ends the run, as it ends a run of arbitrary continuation
(`PostUB.FaultRun.arb_end`). The run also ends when no thread that is not silenced can move, or, under a
cap, once it has taken that many steps after its first fault (`LetterFirst.End.cut`): a thread
waiting for one silenced may spin for good. Its **first fault** is where the truncating run ends
(`LetterFirst.FirstFault`): the events up to the end of its move and the configuration it left.

Holds:
1. `LetterFirst.State`, `LetterFirst.step` (one step), `LetterFirst.run` (the run, a least fixpoint
   as `run`), `LetterFirst.End.out` (the end as the truncating run would report it: the first
   fault, whatever ended the run after it).
2. `ReachJ`: reachability with silenced threads, each having taken one fault of kind `ub` and no
   move after it, each faulting move judged by the events a judge `J` admits (`Judge`); its runs
   (`RunJ`) and its judgement (`ReportsJ`), which reports at least as much for a judge that admits
   more (`ReportsJ.mono`) and is sound (`reportsJ_sound`). Every judgement here is an instance,
   named by its judge (`Judge.whole`, `Judge.keep`, `Judge.ubAlways`, `Judge.unexec`). With each
   faulting move judged by all the events it emitted (`LetterFirst.Reach`), its runs are runs of
   arbitrary continuation (`LetterFirst.Reach.arb`), each silenced thread continuing with no move at
   all, and with no thread silenced it is `Reach` (`ReachJ.reach`).
3. **A letter-first run is such a run** (`LetterFirst.step_inv`, `LetterFirst.State.Inv`): every
   state it passes through is reached by `LetterFirst.Reach` with its trace, and its first fault
   ends a truncating run that is a prefix of the trace (`PostUB.FaultRun .stop`); a finished letter-first
   run ends where no thread that is not silenced can move, or where its cap cut it
   (`LetterFirst.End.cut`), or in a fault of another kind than `ub` of a thread not silenced, a run
   of arbitrary continuation (`LetterFirst.run_sound`, `ArbRun`).
4. **Letter-first** (`LetterFirst.Reports`, last sections): the judgement over the runs with
   silenced threads (`LetterFirst.Run`), between truncation and arbitrary continuation. Its runs
   are runs of arbitrary continuation with no arbitrary move (`LetterFirst.Reach.arb`); that they
   are all of those is the intended reading, not proved here. It is sound
   (`LetterFirst.reports_sound`), and the letter-first run reports UB only when it does
   (`LetterFirst.End.Inv.reports`). It keeps each faulting move's events; with them judged whole or
   filtered (`Judge.keep`, and `Judge.ubAlways` for the moves that fault with UB whatever their
   oracle) it reports at least as much (`LetterFirst.Reports.toKeep`,
   `LetterFirst.Reports.toUbAlways`).
5. **Unexecuted faulting operations** (`Judge.unexec`, last section): each faulting operation not
   executed, its events filtered by two filters. It meets the rule that a judgement after UB
   reports no less UB than the language's definition only for filters that meet it, which is the
   instance's argument. The judge `Judge.ubAlways keep drop` reports at least
   `Judge.unexec keep drop` (`ReportsJ.ubAlways_of_unexec`), `Judge.keep keep` at least
   `Judge.unexec keep keep`, which filters every faulting move by `keep`
   (`ReportsJ.keep_of_unexec`), and with nothing filtered it is letter-first
   (`reportsJ_unexec_iff_letterFirst`).

Each comparison between these judgements is `ReportsJ.mono` for two judges.

The letter-first run is a sample, as the scheduler-driven run is: one schedule and one choice of
each thread's oracle. A model that accepts the letter-first run's log has a consistent run with
silenced threads (and so of arbitrary continuation); one that rejects it says nothing of the other
runs.
-/

namespace FVM.Concurrency

open FVM FVM.Memory Lean.Order

variable {σ μ ε E C R M : Type}

/-! ## The letter-first run -/

/-- **The first fault of a letter-first run**, where the truncating run ends: its thread, the
fault, the number of events up to the end of its move, and the configuration the move left. -/
structure LetterFirst.FirstFault (σ μ ε E C R : Type) where
  /-- the faulting thread -/
  tid : Tid
  /-- the fault -/
  fault : Fault ε
  /-- the number of events of the run up to the end of the faulting move -/
  len : Nat
  /-- the configuration the faulting move left -/
  cfg : Cfg σ μ E C R
  /-- the pool step index after the faulting move -/
  step : Nat

/-- **A letter-first run's state**: the pool step index, the configuration, the silenced threads
with their faults (latest first, as `PostUB.Reach`'s list), the number of events emitted so far, and
the first fault. -/
structure LetterFirst.State (σ μ ε E C R : Type) where
  /-- the pool step index, the scheduler's argument -/
  n : Nat := 0
  /-- the configuration -/
  cfg : Cfg σ μ E C R
  /-- the silenced threads, each with the fault of kind `ub` it took, latest first -/
  silenced : List (Tid × Fault ε) := []
  /-- the number of events emitted so far -/
  len : Nat := 0
  /-- the first fault, once there is one -/
  first : Option (LetterFirst.FirstFault σ μ ε E C R) := none

/-- The start of a letter-first run from configuration `k`: step `0`, no thread silenced. -/
def LetterFirst.State.init (k : Cfg σ μ E C R) : LetterFirst.State σ μ ε E C R := { cfg := k }

/-- Whether thread `t` is silenced. -/
def LetterFirst.State.isSilenced (s : LetterFirst.State σ μ ε E C R) (t : Tid) : Bool :=
  s.silenced.any (·.1 == t)

/-- **The threads that can move and are not silenced**, in creation order. -/
def LetterFirst.State.ready (s : LetterFirst.State σ μ ε E C R) : List Tid :=
  s.cfg.readyList.filter fun t => !s.isSilenced t

/-- **How a letter-first run ends**: its last state, and why: `.ok ()` when no thread that is not
silenced can move or when the run was cut (`cut`), or the fault of thread `i` of another kind than
`ub` that ended it. -/
structure LetterFirst.End (σ μ ε E C R : Type) where
  /-- the last state -/
  st : LetterFirst.State σ μ ε E C R
  /-- why the run ended -/
  stop : Except (Tid × Fault ε) Unit
  /-- the run was cut: it had taken its cap of steps after its first fault (`LetterFirst.step`),
  threads still able to move -/
  cut : Bool := false

/-- **Whether a letter-first run is cut** at state `s` under the cap `cap = some c`: it has taken
at least `c` steps since its first fault. With no cap, or before a fault, never. -/
def LetterFirst.State.cutAt (cap : Option Nat) (s : LetterFirst.State σ μ ε E C R) : Bool :=
  match cap, s.first with
  | some c, some f => f.step + c ≤ s.n
  | _, _ => false

theorem LetterFirst.State.cutAt_first {cap : Option Nat} {s : LetterFirst.State σ μ ε E C R}
    (h : s.cutAt cap = true) : s.first.isSome = true := by
  unfold LetterFirst.State.cutAt at h
  split at h
  · rename_i hf; simp [hf]
  · cases h

/-- **The end of a letter-first run as the truncating run reports it**: its first fault with the
configuration that fault left, whatever ended the run after it; with no fault, how it ended. -/
def LetterFirst.End.out (e : LetterFirst.End σ μ ε E C R) : Out σ μ ε E C R :=
  match e.st.first with
  | some f => (.error (f.tid, f.fault), f.cfg)
  | none => (e.stop, e.st.cfg)

/-- **Where thread `i`'s move from `s`, emitting `l`, leads**: a move without a fault goes on; a
fault of kind `ub` silences `i` (the first one is recorded) and goes on; either ends the run when
no thread that is not silenced can move. A fault of another kind ends the run. -/
def LetterFirst.afterMove (p : Prog σ μ ε E C R M) (s : LetterFirst.State σ μ ε E C R) (i : Tid)
    (l : List (Ev E M)) : Except (Fault ε) Unit × Cfg σ μ E C R →
      LetterFirst.State σ μ ε E C R ⊕ LetterFirst.End σ μ ε E C R
  | (.ok (), k') =>
    let s' := { s with n := s.n + 1, cfg := k', len := s.len + l.length }
    if s'.ready.isEmpty then .inr ⟨s', .ok (), false⟩ else .inl s'
  | (.error f, k') =>
    if f.kind p.kind p.poolKinds = .ub then
      let s' := { s with n := s.n + 1, cfg := k', len := s.len + l.length,
                         silenced := (i, f) :: s.silenced,
                         first := s.first <|> some ⟨i, f, s.len + l.length, k', s.n + 1⟩ }
      if s'.ready.isEmpty then .inr ⟨s', .ok (), false⟩ else .inl s'
    else
      .inr ⟨{ s with n := s.n + 1, cfg := k', len := s.len + l.length }, .error (i, f), false⟩

/-- **One step of the letter-first run**, at most `cap` steps after its first fault (none: no
cap): the run is cut once it has taken them (`LetterFirst.State.cutAt`); otherwise the scheduler's
answer `sched n` picks one of the threads that can move and are not silenced
(`LetterFirst.State.ready`), which moves (`LetterFirst.afterMove`); with none, the run ends. A step
that diverges diverges the run. With no thread silenced it picks as `poolStep` does. A cut run is a
prefix of the uncut one: it misses what the threads would do later, never adds a move. -/
def LetterFirst.step (p : Prog σ μ ε E C R M) (po : POrc) (cap : Option Nat)
    (s : LetterFirst.State σ μ ε E C R) :
    T (Ev E M) (LetterFirst.State σ μ ε E C R ⊕ LetterFirst.End σ μ ε E C R) :=
  if s.cutAt cap then .ret [] (.inr ⟨s, .ok (), true⟩) else
  match s.ready[po.sched s.n % s.ready.length]? with
  | none => .ret [] (.inr ⟨s, .ok (), false⟩)
  | some i =>
    match move p po s.cfg i with
    | none => .ret [] (.inr ⟨s, .ok (), false⟩)
    | some (.ret l r) => .ret l (LetterFirst.afterMove p s i l r)
    | some (.div d) => .div d

/-- **The letter-first run**, the scheduler-driven run with silenced threads, from `k`, at most
`cap` steps after its first fault: steps of `LetterFirst.step` from the start until the run ends. A
least fixpoint, so a run that never ends is the `div` of its whole stream. -/
def LetterFirst.run (p : Prog σ μ ε E C R M) (po : POrc) (k : Cfg σ μ E C R)
    (cap : Option Nat := none) : T (Ev E M) (LetterFirst.End σ μ ε E C R) :=
  iter (LetterFirst.step p po cap) (LetterFirst.State.init k)

/-! ## Reachability with silenced threads

A thread whose move ends in a fault of kind `ub` is **silenced**: it takes no further move, and the
other threads go on. What the judged log keeps of the faulting move is a parameter, the **judge**
`J` (`Judge`). One reachability (`ReachJ`), its runs (`RunJ`) and its judgement (`ReportsJ`) give
each judgement after UB of this module as an instance, named by its judge:
* each faulting move judged by all the events it emitted (`Judge.whole`): letter-first, with its
  own names `LetterFirst.Reach`, `LetterFirst.Run`, `LetterFirst.FaultRun` and
  `LetterFirst.Reports`;
* by its events whole or filtered by `keep` (`Judge.keep keep`);
* by its events whole, filtered by `keep`, or filtered by `drop` when it is UB whatever its oracle
  (`Judge.ubAlways keep drop`);
* by its events filtered, the faulting operation not executed (`Judge.unexec keep drop`).

A judge that admits more, on the faulting moves the program makes, reports at least as much
(`ReachJ.mono`, `RunJ.mono`, `ReportsJ.mono`): each comparison between the judgements is that
lemma for two judges. Every judgement is sound (`reportsJ_sound`). -/

/-- **How a faulting move is judged**: `J k i f l' l''` says that thread `i`'s move from `k`,
which logged `l'` and ended in the fault `f`, may be judged by the events `l''`. -/
abbrev Judge (σ μ ε E C R M : Type) : Type :=
  Cfg σ μ E C R → Tid → Fault ε → List (Ev E M) → List (Ev E M) → Prop

/-- **Reachability with silenced threads, each faulting move judged by `J`**, with the judged
trace and the silenced threads, each with its fault (latest first): a thread not silenced moves as
in `Reach`, or takes a fault of kind `ub` and is silenced, the trace taking the events `J` judges
the move by; a silenced thread takes no move. -/
inductive ReachJ (J : Judge σ μ ε E C R M) (p : Prog σ μ ε E C R M) (po : POrc)
    (k₀ : Cfg σ μ E C R) : List (Ev E M) → Cfg σ μ E C R → List (Tid × Fault ε) → Prop where
  /-- the start, with no events and no thread silenced -/
  | refl : ReachJ J p po k₀ [] k₀ []
  /-- a move without a fault of a thread not silenced -/
  | step {l l' : List (Ev E M)} {k k' : Cfg σ μ E C R} {i : Tid} {A : List (Tid × Fault ε)} :
      ReachJ J p po k₀ l k A → (∀ f, (i, f) ∉ A) → MoveOk p po k i l' k' →
      ReachJ J p po k₀ (l ++ l') k' A
  /-- a thread not silenced takes a fault of kind `ub`, and is silenced; the move's events are
  judged as `J` says -/
  | fault {l l' l'' : List (Ev E M)} {k k' : Cfg σ μ E C R} {i : Tid} {f : Fault ε}
      {A : List (Tid × Fault ε)} :
      f.kind p.kind p.poolKinds = .ub → ReachJ J p po k₀ l k A → (∀ f, (i, f) ∉ A) →
      MoveFault p po k i l' f k' → J k i f l' l'' → ReachJ J p po k₀ (l ++ l'') k' ((i, f) :: A)

/-- **A run with silenced threads, each faulting move judged by `J`, with the faults in it**: a
run of `ReachJ`, its faults those of the silenced threads, or such a run ended by the fault of a
thread not silenced, that fault first in the list and its move's events judged as `J` says. A
fault of another kind than `ub` only enters a run this way, and ends it: an exit ends the process,
also after another thread's undefined behaviour. -/
inductive RunJ (J : Judge σ μ ε E C R M) (p : Prog σ μ ε E C R M) (po : POrc)
    (k₀ : Cfg σ μ E C R) : List (Ev E M) → List (Tid × Fault ε) → Prop where
  /-- a run of `ReachJ`, with its silenced threads' faults -/
  | reach {L : List (Ev E M)} {k : Cfg σ μ E C R} {A : List (Tid × Fault ε)} :
      ReachJ J p po k₀ L k A → RunJ J p po k₀ L A
  /-- a run of `ReachJ` ended by the fault `f` of a thread `i` not silenced -/
  | ends {l l' l'' : List (Ev E M)} {k k' : Cfg σ μ E C R} {A : List (Tid × Fault ε)} {i : Tid}
      {f : Fault ε} :
      ReachJ J p po k₀ l k A → (∀ g, (i, g) ∉ A) → MoveFault p po k i l' f k' →
      J k i f l' l'' → RunJ J p po k₀ (l ++ l'') ((i, f) :: A)

/-- **A run with fault `f` of thread `i`, each faulting move judged by `J`**: a run of `RunJ` that
has it. -/
def FaultRunJ (J : Judge σ μ ε E C R M) (p : Prog σ μ ε E C R M) (po : POrc)
    (k₀ : Cfg σ μ E C R) (L : List (Ev E M)) (i : Tid) (f : Fault ε) : Prop :=
  ∃ A, RunJ J p po k₀ L A ∧ (i, f) ∈ A

/-- **The judgement after UB with each faulting move judged by `J` reports undefined behaviour**
for the model `Mdl`: some run with silenced threads (`RunJ`) that has a fault of kind `ub` has a
log the model accepts. -/
def ReportsJ (J : Judge σ μ ε E C R M) (Mdl : RunModel (Ev E M)) (p : Prog σ μ ε E C R M)
    (po : POrc) (k₀ : Cfg σ μ E C R) : Prop :=
  ∃ L i f, f.kind p.kind p.poolKinds = .ub ∧ FaultRunJ J p po k₀ L i f ∧ Mdl (.fin L)

section J
variable {J J' : Judge σ μ ε E C R M} {p : Prog σ μ ε E C R M} {po : POrc}
  {k₀ : Cfg σ μ E C R}

/-- **Every silenced thread took a fault of kind `ub`.** -/
theorem ReachJ.kind_ub {k : Cfg σ μ E C R} {L : List (Ev E M)} {A : List (Tid × Fault ε)}
    (h : ReachJ J p po k₀ L k A) : ∀ x ∈ A, x.2.kind p.kind p.poolKinds = .ub := by
  induction h with
  | refl => intro x hx; cases hx
  | step _ _ _ ih => exact ih
  | fault hk _ _ _ _ ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hk
    · exact ih x hx

/-- **With no thread silenced, it is `Reach`**: no move was judged. -/
theorem ReachJ.reach {k : Cfg σ μ E C R} {L : List (Ev E M)} (h : ReachJ J p po k₀ L k []) :
    Reach p po k₀ L k := by
  suffices H : ∀ {L k A}, ReachJ J p po k₀ L k A → A = [] → Reach p po k₀ L k from H h rfl
  intro L k A h
  induction h with
  | refl => intro; exact .refl _
  | step _ _ hs ih => intro hA; exact (ih hA).tail hs
  | fault _ _ _ _ _ _ => intro hA; cases hA

/-- **A judge that admits more keeps every run**: when `J'` admits all that `J` admits of the
faulting moves the program makes (`MoveFault`), a run judged by `J` is one judged by `J'`, with the
same judged trace, configuration and silenced threads. -/
theorem ReachJ.mono
    (hJ : ∀ {k i l' f k' l''}, MoveFault p po k i l' f k' → J k i f l' l'' → J' k i f l' l'')
    {k : Cfg σ μ E C R} {L : List (Ev E M)} {A : List (Tid × Fault ε)}
    (h : ReachJ J p po k₀ L k A) : ReachJ J' p po k₀ L k A := by
  induction h with
  | refl => exact .refl
  | step _ hi hs ih => exact .step ih hi hs
  | fault hk _ hi he hl ih => exact .fault hk ih hi he (hJ he hl)

/-- **So does a run with its faults** (`RunJ`), the move whose fault ends it included. -/
theorem RunJ.mono
    (hJ : ∀ {k i l' f k' l''}, MoveFault p po k i l' f k' → J k i f l' l'' → J' k i f l' l'')
    {L : List (Ev E M)} {A : List (Tid × Fault ε)} (h : RunJ J p po k₀ L A) :
    RunJ J' p po k₀ L A := by
  cases h with
  | reach h => exact .reach (h.mono hJ)
  | ends h hi he hl => exact .ends (h.mono hJ) hi he (hJ he hl)

/-- **A judge that admits more reports at least as much**, for every model: the lattice of the
judgements after UB, each comparison an instance. -/
theorem ReportsJ.mono {Mdl : RunModel (Ev E M)}
    (hJ : ∀ {k i l' f k' l''}, MoveFault p po k i l' f k' → J k i f l' l'' → J' k i f l' l'')
    (h : ReportsJ J Mdl p po k₀) : ReportsJ J' Mdl p po k₀ :=
  let ⟨L, i, f, hk, ⟨A, hr, hi⟩, hm⟩ := h; ⟨L, i, f, hk, ⟨A, hr.mono hJ, hi⟩, hm⟩

/-- **Soundness, for every judge and every model**: if the judgement reports no UB, every run
with silenced threads whose judged log the model accepts silences none and is a run of the
program. -/
theorem reportsJ_sound {Mdl : RunModel (Ev E M)} (hno : ¬ ReportsJ J Mdl p po k₀) :
    ∀ L k A, ReachJ J p po k₀ L k A → Mdl (.fin L) → A = [] ∧ Reach p po k₀ L k := by
  intro L k A h hm
  cases A with
  | nil => exact ⟨rfl, h.reach⟩
  | cons a A =>
    exact absurd ⟨L, a.1, a.2, h.kind_ub _ (List.mem_cons_self ..),
      ⟨a :: A, .reach h, List.mem_cons_self ..⟩, hm⟩ hno

end J

/-- **The judge of letter-first**: a faulting move is judged by all the events it emitted. -/
abbrev Judge.whole : Judge σ μ ε E C R M := fun _ _ _ l' l'' => l'' = l'

/-- **Reachability with silenced threads** (`ReachJ`, each faulting move judged by all its events),
with the trace and the silenced threads, each with its fault (latest first): a thread not
silenced moves as in `Reach`, or takes a fault of kind `ub` and is silenced; a silenced thread
takes no move. -/
abbrev LetterFirst.Reach (p : Prog σ μ ε E C R M) (po : POrc) (k₀ : Cfg σ μ E C R) :
    List (Ev E M) → Cfg σ μ E C R → List (Tid × Fault ε) → Prop :=
  ReachJ Judge.whole p po k₀

/-- **A run with silenced threads is a run of arbitrary continuation**, each silenced thread
continuing with no move. -/
theorem LetterFirst.Reach.arb {p : Prog σ μ ε E C R M} {po : POrc} {k₀ k : Cfg σ μ E C R}
    {l : List (Ev E M)} {A : List (Tid × Fault ε)} (h : LetterFirst.Reach p po k₀ l k A) :
    PostUB.Reach .arb p po k₀ l k A := by
  induction h with
  | refl => exact .refl
  | step _ hi hs ih => exact .step ih hi hs
  | fault hk _ hi he hl ih => subst hl; exact .fault rfl hk ih hi he

/-- With no thread silenced, it is `Reach` (`ReachJ.reach`). -/
theorem LetterFirst.Reach.reach {p : Prog σ μ ε E C R M} {po : POrc} {k₀ k : Cfg σ μ E C R}
    {l : List (Ev E M)} (h : LetterFirst.Reach (ε := ε) p po k₀ l k []) :
    Concurrency.Reach p po k₀ l k :=
  ReachJ.reach h

/-! ## A letter-first run is a run with silenced threads -/

/-- **What a letter-first run's first fault `fo` says** of the run from `k₀` with trace `L` and
silenced threads `A`: there is one once a thread is silenced; it is of kind `ub` and ends a
truncating run (`Reach`, then the faulting move, `MoveFault`) whose trace, of `len` events, is a
prefix of `L`, in the configuration recorded. -/
def LetterFirst.FirstFault.Ok (p : Prog σ μ ε E C R M) (po : POrc) (k₀ : Cfg σ μ E C R)
    (L : List (Ev E M)) (A : List (Tid × Fault ε)) :
    Option (LetterFirst.FirstFault σ μ ε E C R) → Prop
  | none => A = []
  | some f => f.fault.kind p.kind p.poolKinds = .ub ∧ (f.tid, f.fault) ∈ A ∧ ∃ l k l' Rest,
      Concurrency.Reach p po k₀ l k ∧ MoveFault p po k f.tid l' f.fault f.cfg ∧
      f.len = (l ++ l').length ∧ L = l ++ l' ++ Rest

theorem LetterFirst.FirstFault.Ok.append {p : Prog σ μ ε E C R M} {po : POrc}
    {k₀ : Cfg σ μ E C R} {L : List (Ev E M)} {A : List (Tid × Fault ε)}
    {fo : Option (LetterFirst.FirstFault σ μ ε E C R)}
    (h : LetterFirst.FirstFault.Ok p po k₀ L A fo) (l : List (Ev E M)) :
    LetterFirst.FirstFault.Ok p po k₀ (L ++ l) A fo := by
  cases fo with
  | none => exact h
  | some f =>
    obtain ⟨hk, hA, l₁, k, l', Rest, hr, he, hl, rfl⟩ := h
    exact ⟨hk, hA, l₁, k, l', Rest ++ l, hr, he, hl, by simp⟩

/-- A first fault stays what `LetterFirst.FirstFault.Ok` says when another thread is silenced and
the trace grows. -/
theorem LetterFirst.FirstFault.Ok.cons {p : Prog σ μ ε E C R M} {po : POrc}
    {k₀ : Cfg σ μ E C R} {L : List (Ev E M)} {A : List (Tid × Fault ε)}
    {f : LetterFirst.FirstFault σ μ ε E C R} (h : LetterFirst.FirstFault.Ok p po k₀ L A (some f))
    (x : Tid × Fault ε) (l : List (Ev E M)) :
    LetterFirst.FirstFault.Ok p po k₀ (L ++ l) (x :: A) (some f) := by
  obtain ⟨hk, hA, l₁, k, l', Rest, hr, he, hl, rfl⟩ := h
  exact ⟨hk, List.mem_cons_of_mem _ hA, l₁, k, l', Rest ++ l, hr, he, hl, by simp⟩

/-- **What a letter-first run's state `s` says** of the run from `k₀` with trace `L`: its
configuration is reached with its silenced threads (`LetterFirst.Reach`), it counts the trace's
events, and its first fault is as `LetterFirst.FirstFault.Ok` says. -/
structure LetterFirst.State.Inv (p : Prog σ μ ε E C R M) (po : POrc) (k₀ : Cfg σ μ E C R)
    (L : List (Ev E M)) (s : LetterFirst.State σ μ ε E C R) : Prop where
  /-- the configuration is reached with the silenced threads -/
  reach : LetterFirst.Reach p po k₀ L s.cfg s.silenced
  /-- the events are counted -/
  len : s.len = L.length
  /-- the first fault ends a truncating run, a prefix of the trace -/
  first : LetterFirst.FirstFault.Ok p po k₀ L s.silenced s.first

/-- **What a letter-first run's end `e` says** of the run from `k₀` with trace `L`: it counts the
trace's events and its first fault is as `LetterFirst.FirstFault.Ok` says; a cut run has a first
fault; when it ended with `.ok ()` its configuration is reached with its silenced threads, and
unless it was cut no thread that is not silenced can move; when a fault of thread `i` of another
kind than `ub` ended it, that thread was not silenced and the fault ends a run reached with the
silenced threads. -/
def LetterFirst.End.Inv (p : Prog σ μ ε E C R M) (po : POrc) (k₀ : Cfg σ μ E C R)
    (L : List (Ev E M)) (e : LetterFirst.End σ μ ε E C R) : Prop :=
  e.st.len = L.length ∧ LetterFirst.FirstFault.Ok p po k₀ L e.st.silenced e.st.first ∧
    (e.cut = true → e.st.first.isSome = true) ∧
    match e.stop with
    | .ok () => LetterFirst.Reach p po k₀ L e.st.cfg e.st.silenced ∧
        (e.cut = false → e.st.ready = [])
    | .error (i, f) => f.kind p.kind p.poolKinds ≠ .ub ∧ ∃ L₁ k l,
        LetterFirst.Reach p po k₀ L₁ k e.st.silenced ∧ (∀ g, (i, g) ∉ e.st.silenced) ∧
        MoveFault p po k i l f e.st.cfg ∧ L = L₁ ++ l

/-- What a letter-first step's result says of the run from `k₀` with trace `L`. -/
def LetterFirst.Res (p : Prog σ μ ε E C R M) (po : POrc) (k₀ : Cfg σ μ E C R)
    (L : List (Ev E M)) : LetterFirst.State σ μ ε E C R ⊕ LetterFirst.End σ μ ε E C R → Prop
  | .inl s => s.Inv p po k₀ L
  | .inr e => e.Inv p po k₀ L

theorem LetterFirst.State.init_inv (p : Prog σ μ ε E C R M) (po : POrc)
    (k₀ : Cfg σ μ E C R) : (LetterFirst.State.init (ε := ε) k₀).Inv p po k₀ [] :=
  ⟨.refl, rfl, rfl⟩

theorem LetterFirst.State.ready_of_nil {s : LetterFirst.State σ μ ε E C R}
    (h : s.silenced = []) : s.ready = s.cfg.readyList := by
  simp [LetterFirst.State.ready, LetterFirst.State.isSilenced, h]

theorem getElem?_mod_eq_none {α : Type} {l : List α} {a : Nat} :
    l[a % l.length]? = none ↔ l = [] := by
  constructor
  · intro h
    rw [List.getElem?_eq_none_iff] at h
    cases l with
    | nil => rfl
    | cons x xs =>
      have : a % (xs.length + 1) < xs.length + 1 := Nat.mod_lt a (Nat.zero_lt_succ xs.length)
      simp only [List.length_cons] at h
      omega
  · intro h; subst h; rfl

/-- A thread a letter-first step picks can move and is not silenced. -/
theorem LetterFirst.State.mem_ready {s : LetterFirst.State σ μ ε E C R} {i : Tid}
    (h : i ∈ s.ready) : s.cfg.ready i ∧ ∀ f, (i, f) ∉ s.silenced := by
  simp only [LetterFirst.State.ready, List.mem_filter, Bool.not_eq_eq_eq_not, Bool.not_true] at h
  refine ⟨(List.mem_filter.mp h.1).2, fun f hf => ?_⟩
  have : s.isSilenced i = true := List.any_eq_true.mpr ⟨(i, f), hf, by simp⟩
  rw [h.2] at this; cases this

/-- The state after a move: on, or the end when no thread that is not silenced can move. -/
theorem LetterFirst.res_ifEmpty {p : Prog σ μ ε E C R M} {po : POrc} {k₀ : Cfg σ μ E C R}
    {L : List (Ev E M)} {s : LetterFirst.State σ μ ε E C R} (h : s.Inv p po k₀ L) :
    LetterFirst.Res p po k₀ L (if s.ready.isEmpty then .inr ⟨s, .ok (), false⟩ else .inl s) := by
  split
  · rename_i he
    exact ⟨h.len, h.first, by simp, h.reach, fun _ => List.isEmpty_iff.mp he⟩
  · exact h

/-- **A letter-first step keeps the invariant**: from a state reached with its silenced threads,
a step's result is reached so, with the step's events (`LetterFirst.State.Inv`,
`LetterFirst.End.Inv`). -/
theorem LetterFirst.step_inv {p : Prog σ μ ε E C R M} {po : POrc} {k₀ : Cfg σ μ E C R}
    {L : List (Ev E M)} {s : LetterFirst.State σ μ ε E C R} (hs : s.Inv p po k₀ L)
    {l : List (Ev E M)} {cap : Option Nat}
    {r : LetterFirst.State σ μ ε E C R ⊕ LetterFirst.End σ μ ε E C R}
    (h : LetterFirst.step p po cap s = .ret l r) : LetterFirst.Res p po k₀ (L ++ l) r := by
  unfold LetterFirst.step at h
  split at h
  · rename_i hc
    cases h
    rw [List.append_nil]
    exact ⟨hs.len, hs.first, fun _ => LetterFirst.State.cutAt_first hc, hs.reach,
      fun h => by cases h⟩
  split at h
  · rename_i hn
    cases h
    rw [List.append_nil]
    exact ⟨hs.len, hs.first, by simp, hs.reach, fun _ => getElem?_mod_eq_none.mp hn⟩
  · rename_i i hi
    obtain ⟨hrd, hni⟩ := LetterFirst.State.mem_ready (List.mem_of_getElem? hi)
    split at h
    · rename_i hm
      have := move_isSome p po s.cfg i
      rw [hm, hrd] at this; cases this
    · rename_i l₁ r' hm
      cases h
      obtain ⟨res, k'⟩ := r'
      cases res with
      | ok u =>
        cases u
        refine LetterFirst.res_ifEmpty ⟨.step hs.reach hni hm, ?_, hs.first.append l⟩
        simp [hs.len]
      | error f =>
        simp only [LetterFirst.afterMove]
        split
        · rename_i hk
          refine LetterFirst.res_ifEmpty ⟨.fault hk hs.reach hni hm rfl, by simp [hs.len], ?_⟩
          have hf := hs.first
          cases hfo : s.first with
          | some f₀ => rw [hfo] at hf; exact hf.cons _ l
          | none =>
            rw [hfo] at hf
            exact ⟨hk, List.mem_cons_self .., L, s.cfg, l, [], (hf ▸ hs.reach).reach, hm,
              by simp [hs.len], by simp⟩
        · rename_i hk
          exact ⟨by simp [hs.len], hs.first.append l, by simp, hk, L, s.cfg, l, hs.reach, hni,
            hm, rfl⟩
    · cases h

/-- **Every state a letter-first run reaches keeps the invariant**, with the events on the way. -/
theorem LetterFirst.star_inv {p : Prog σ μ ε E C R M} {po : POrc} {k₀ : Cfg σ μ E C R}
    {cap : Option Nat} {s s' : LetterFirst.State σ μ ε E C R} {l : List (Ev E M)}
    (h : (toTStep (LetterFirst.step p po cap)).Star s l s') :
    ∀ {L}, s.Inv p po k₀ L → s'.Inv p po k₀ (L ++ l) := by
  induction h with
  | refl => intro L hs; simpa using hs
  | next s s₁ s₂ es t hst _ ih =>
    intro L hs
    simp only [toTStep] at hst
    split at hst
    · rename_i l r hr
      cases hst
      have := LetterFirst.step_inv hs hr
      simpa using ih this
    · cases hst; simpa using ih hs

/-- **A finished letter-first run ends as `LetterFirst.End.Inv` says**, with its trace: reached
with its silenced threads, each having taken a fault of kind `ub` and no move after it. -/
theorem LetterFirst.run_sound (p : Prog σ μ ε E C R M) (po : POrc) (k₀ : Cfg σ μ E C R)
    {cap : Option Nat} {L : List (Ev E M)} {e : LetterFirst.End σ μ ε E C R}
    (h : LetterFirst.run p po k₀ cap = .ret L e) : e.Inv p po k₀ L := by
  suffices H : ∀ s : LetterFirst.State σ μ ε E C R, ∀ L₀, s.Inv p po k₀ L₀ →
      ∀ l e, iter (LetterFirst.step p po cap) s = .ret l e → e.Inv p po k₀ (L₀ ++ l) by
    simpa using H _ [] (LetterFirst.State.init_inv p po k₀) L e h
  apply iter.fixpoint_induct (LetterFirst.step p po cap) (fun X => ∀ s L₀, s.Inv p po k₀ L₀ →
    ∀ l e, X s = .ret l e → e.Inv p po k₀ (L₀ ++ l))
  · exact admissible_pi _ fun s => admissible_pi _ fun L₀ => admissible_pi _ fun _ =>
      adm_at s (T.adm_of_div (fun y : T (Ev E M) (LetterFirst.End σ μ ε E C R) =>
        ∀ l e, y = .ret l e → LetterFirst.End.Inv p po k₀ (L₀ ++ l) e) fun _ _ _ h => by cases h)
  · intro X ih s L₀ hs l e hx
    replace hx : (LetterFirst.step p po cap s >>= kont X) = .ret l e := hx
    cases hst : LetterFirst.step p po cap s with
    | div d => rw [hst] at hx; cases hx
    | ret l₁ r =>
      rw [hst, T.ret_bind] at hx
      have hr := LetterFirst.step_inv hs hst
      cases r with
      | inr e' =>
        simp only [kont_inr, T.pure_eq, T.prepend_ret] at hx
        cases hx; rw [List.append_nil]; exact hr
      | inl s' =>
        simp only [kont_inl] at hx
        obtain ⟨l', hy, rfl⟩ := T.prepend_eq_ret hx
        simpa using ih s' (L₀ ++ l₁) hr l' e hy

/-! ## What the letter-first run reports -/

/-- The faults of a letter-first run's end: its silenced threads' and, first, the fault that
ended it. -/
def LetterFirst.End.faults (e : LetterFirst.End σ μ ε E C R) : List (Tid × Fault ε) :=
  match e.stop with
  | .ok () => e.st.silenced
  | .error x => x :: e.st.silenced

/-- **A finished letter-first run is a run of arbitrary continuation** (`ArbRun`) with its faults,
each silenced thread continuing with no move: a judgement over those runs that accepts its trace
accepts one of them (docs: pool, "Runs with silenced threads"). -/
theorem LetterFirst.End.Inv.arbRun {p : Prog σ μ ε E C R M} {po : POrc} {k₀ : Cfg σ μ E C R}
    {L : List (Ev E M)} {e : LetterFirst.End σ μ ε E C R} (h : e.Inv p po k₀ L) :
    ArbRun p po k₀ L e.faults := by
  obtain ⟨_, _, _, h⟩ := h
  unfold LetterFirst.End.faults
  split at h
  · rename_i he; simp only [he]; exact .reach h.1.arb
  · rename_i i f he
    simp only [he]
    obtain ⟨_, L₁, k, l, hr, hni, hp, rfl⟩ := h
    exact .ends hr.arb hni hp

/-- **What a letter-first run reports is a truncating run's end** (`LetterFirst.End.out`,
`StepResultSound`), whose trace is a prefix of the letter-first run's: its first fault, or with none
how it ended, the whole trace then the truncating run's. So with no fault taken the letter-first run
ends, with its whole trace, as a truncating run may end (`StepResultSound`), and continuing past a
fault changes what is reported only through what the judgement reads off the longer trace. -/
theorem LetterFirst.End.Inv.sound {p : Prog σ μ ε E C R M} {po : POrc} {k₀ : Cfg σ μ E C R}
    {L : List (Ev E M)} {e : LetterFirst.End σ μ ε E C R} (h : e.Inv p po k₀ L) :
    ∃ L₁ Rest, L = L₁ ++ Rest ∧ (e.st.first = none → Rest = []) ∧
      StepResultSound p po k₀ [] L₁ (.inr e.out) := by
  obtain ⟨_, hf, hc, h⟩ := h
  unfold LetterFirst.End.out
  cases hfo : e.st.first with
  | some f =>
    rw [hfo] at hf
    obtain ⟨_, _, l, k, l', Rest, hr, he, _, rfl⟩ := hf
    exact ⟨l ++ l', Rest, rfl, by simp, k, l, l', hr, he, by simp⟩
  | none =>
    rw [hfo] at hf
    have hcut : e.cut = false := by rw [hfo] at hc; simpa using hc
    refine ⟨L, [], by simp, fun _ => rfl, ?_⟩
    simp only [LetterFirst.FirstFault.Ok] at hf
    split at h
    · rename_i he
      simp only [he, StepResultSound, List.nil_append]
      exact ⟨(hf ▸ h.1).reach, LetterFirst.State.ready_of_nil hf ▸ h.2 hcut⟩
    · rename_i i f he
      simp only [he, StepResultSound, List.nil_append]
      obtain ⟨_, L₁, k, l, hr, _, hp, rfl⟩ := h
      exact ⟨k, L₁, l, (hf ▸ hr).reach, hp, rfl⟩

/-! ## Letter-first: a judgement over the runs with silenced threads

A judgement that reads a whole run needs a rule for what follows a thread's undefined behaviour.
**Letter-first** takes the runs in which a thread's moves end with its first fault of kind `ub`
and the other threads go on (`LetterFirst.Reach`), possibly ended by another thread's fault of
another kind (`LetterFirst.Run`, as `ArbRun` is for arbitrary continuation); it reports UB when one
of them with a fault of kind `ub` is consistent (`LetterFirst.Reports`). Its place between the two
rules of `Pool.PostUB` (docs: pool, "Letter-first"):

* **Truncation reports no more** (`PostUB.Reports.stop_letterFirst`): a run that ends in a fault is a run
  with that fault silenced. **Arbitrary continuation reports at least as much**
  (`LetterFirst.Reports.arb`): a silenced thread is a thread that continues with no move. On a
  prefix-closed model the three agree (`rules_coincide_letterFirst`).
* **Arbitrary continuation with no arbitrary move.** A run with silenced threads is a run of
  arbitrary continuation in which no thread moves after its fault, each faulting thread's moves
  ending with its fault (`LetterFirst.Reach.arb`). The intended reading is that letter-first is
  exactly arbitrary continuation with no arbitrary move, so that what arbitrary continuation reports
  beyond letter-first needs an arbitrary move after a fault in every run that witnesses it; neither
  that converse nor that consequence is proved here. A move is meant, not an event: an arbitrary
  move may emit nothing and still change the configuration (a thread that ends lets its joiner
  through).
* **The faulting move's events stay** in the judged log, as under truncation. A language's
  definition that says a UB operation does not execute removes them (`Judge.unexec`, last
  section); `Judge.keep` and `Judge.ubAlways` judge them filtered too.
* **Soundness** (`LetterFirst.reports_sound`): when letter-first reports no UB, every consistent
  run with silenced threads silences none and is a run of the program, and every consistent such
  run ended by a fault ends in the program's fault, not `ub`. On the letter-first run
  (`LetterFirst.run`): it reports UB only when letter-first does (`LetterFirst.End.Inv.reports`),
  and otherwise its consistent end is the truncating run's (`LetterFirst.End.Inv.no_ub`).
-/

/-- A run of the pool is a run with no thread silenced. -/
theorem Reach.toLetterFirst {p : Prog σ μ ε E C R M} {po : POrc} {k₀ k : Cfg σ μ E C R}
    {l : List (Ev E M)} (h : Reach p po k₀ l k) : LetterFirst.Reach (ε := ε) p po k₀ l k [] := by
  induction h with
  | refl => exact .refl
  | tail _ hs ih => exact .step ih (fun _ h => by cases h) hs

/-- **A run with silenced threads, with the faults in it** (`RunJ`, each faulting move judged by
all its events): a run of `LetterFirst.Reach`, its faults those of the silenced threads, or such a
run ended by the fault of a thread not silenced, that fault first in the list. A fault of another
kind than `ub` only enters a run this way, and ends it: an exit ends the process, also after
another thread's undefined behaviour. -/
abbrev LetterFirst.Run (p : Prog σ μ ε E C R M) (po : POrc) (k₀ : Cfg σ μ E C R) :
    List (Ev E M) → List (Tid × Fault ε) → Prop :=
  RunJ Judge.whole p po k₀

/-- **A run with silenced threads is a run of arbitrary continuation**, each silenced thread
continuing with no move. -/
theorem LetterFirst.Run.arbRun {p : Prog σ μ ε E C R M} {po : POrc} {k₀ : Cfg σ μ E C R}
    {L : List (Ev E M)} {A : List (Tid × Fault ε)} (h : LetterFirst.Run p po k₀ L A) :
    ArbRun p po k₀ L A := by
  cases h with
  | reach h => exact .reach (LetterFirst.Reach.arb h)
  | ends h hi he hl => subst hl; exact .ends (LetterFirst.Reach.arb h) hi he

/-- **A run with the fault `f` of thread `i`, judged letter-first**: a run with silenced threads
that has it. -/
abbrev LetterFirst.FaultRun (p : Prog σ μ ε E C R M) (po : POrc) (k₀ : Cfg σ μ E C R)
    (L : List (Ev E M)) (i : Tid) (f : Fault ε) : Prop :=
  FaultRunJ Judge.whole p po k₀ L i f

/-- **Letter-first reports undefined behaviour** for the model `Mdl`: some run with silenced
threads that has a fault of kind `ub` is consistent (`ReportsJ`, each faulting move judged by all
its events). -/
abbrev LetterFirst.Reports (Mdl : RunModel (Ev E M)) (p : Prog σ μ ε E C R M) (po : POrc)
    (k₀ : Cfg σ μ E C R) : Prop :=
  ReportsJ Judge.whole Mdl p po k₀

/-- A run with a fault judged letter-first is a run of arbitrary continuation with it. -/
theorem LetterFirst.FaultRun.arb {p : Prog σ μ ε E C R M} {po : POrc} {k₀ : Cfg σ μ E C R}
    {L : List (Ev E M)} {i : Tid} {f : Fault ε} (h : LetterFirst.FaultRun p po k₀ L i f) :
    Concurrency.PostUB.FaultRun .arb p po k₀ L i f :=
  let ⟨A, hr, hi⟩ := h; ⟨A, LetterFirst.Run.arbRun hr, hi⟩

/-- **A run that ends in a fault is a run with that fault, judged letter-first.** -/
theorem PostUB.FaultRun.stop_letterFirst {p : Prog σ μ ε E C R M} {po : POrc} {k₀ : Cfg σ μ E C R}
    {L : List (Ev E M)} {i : Tid} {f : Fault ε} (h : PostUB.FaultRun .stop p po k₀ L i f) :
    LetterFirst.FaultRun p po k₀ L i f := by
  obtain ⟨l, k, l', k', hr, he, rfl⟩ := h
  exact ⟨_, .ends hr.toLetterFirst (fun _ h => by cases h) he rfl, List.mem_cons_self ..⟩

/-- **Truncation reports UB only when letter-first does**, for every model. -/
theorem PostUB.Reports.stop_letterFirst {Mdl : RunModel (Ev E M)} {p : Prog σ μ ε E C R M} {po : POrc}
    {k₀ : Cfg σ μ E C R} (h : PostUB.Reports (ε := ε) .stop Mdl p po k₀) :
    LetterFirst.Reports (ε := ε) Mdl p po k₀ :=
  let ⟨L, i, f, hk, hf, hm⟩ := h; ⟨L, i, f, hk, hf.stop_letterFirst, hm⟩

/-- **Letter-first reports UB only when arbitrary continuation does**, for every model. -/
theorem LetterFirst.Reports.arb {Mdl : RunModel (Ev E M)} {p : Prog σ μ ε E C R M} {po : POrc}
    {k₀ : Cfg σ μ E C R} (h : LetterFirst.Reports (ε := ε) Mdl p po k₀) :
    Concurrency.PostUB.Reports (ε := ε) .arb Mdl p po k₀ :=
  let ⟨L, i, f, hk, hf, hm⟩ := h; ⟨L, i, f, hk, LetterFirst.FaultRun.arb hf, hm⟩

/-- **On a prefix-closed model truncation, letter-first and arbitrary continuation report the same
UB** (`rules_coincide`). -/
theorem rules_coincide_letterFirst {Mdl : RunModel (Ev E M)}
    (hM : PrefixClosed fun L => Mdl (.fin L)) (p : Prog σ μ ε E C R M) (po : POrc)
    (k₀ : Cfg σ μ E C R) :
    (PostUB.Reports (ε := ε) .stop Mdl p po k₀ ↔ LetterFirst.Reports (ε := ε) Mdl p po k₀) ∧
      (LetterFirst.Reports (ε := ε) Mdl p po k₀ ↔ PostUB.Reports (ε := ε) .arb Mdl p po k₀) :=
  have h := rules_coincide (ε := ε) hM p po k₀
  ⟨⟨PostUB.Reports.stop_letterFirst, fun h' => h.mpr h'.arb⟩,
    ⟨LetterFirst.Reports.arb, fun h' => (h.mpr h').stop_letterFirst⟩⟩

/-- **On a model prefix-reachable by `rel` the three report the same UB**, for a pool whose runs
with a `ub` fault are closed under `rel` (`rules_coincide'`). -/
theorem rules_coincide_letterFirst' {rel : List (Ev E M) → List (Ev E M) → Prop}
    {Mdl : RunModel (Ev E M)} (hM : PrefixReachableBy rel fun L => Mdl (.fin L))
    {p : Prog σ μ ε E C R M} {po : POrc} {k₀ : Cfg σ μ E C R}
    (hP : ReinterleaveClosed (ε := ε) rel p po k₀) :
    (PostUB.Reports (ε := ε) .stop Mdl p po k₀ ↔ LetterFirst.Reports (ε := ε) Mdl p po k₀) ∧
      (LetterFirst.Reports (ε := ε) Mdl p po k₀ ↔ PostUB.Reports (ε := ε) .arb Mdl p po k₀) :=
  have h := rules_coincide' hM hP
  ⟨⟨PostUB.Reports.stop_letterFirst, fun h' => h.mpr h'.arb⟩,
    ⟨LetterFirst.Reports.arb, fun h' => (h.mpr h').stop_letterFirst⟩⟩

/-! ### Soundness -/

/-- **Letter-first is sound, for every model**: if it reports no UB, every consistent run with
silenced threads silences none and is a run of the program, and every consistent run ended by a
fault (judged letter-first) ends in the program's fault, which is not `ub`, with no fault before
it. The first part is `reportsJ_sound`. -/
theorem LetterFirst.reports_sound {Mdl : RunModel (Ev E M)} {p : Prog σ μ ε E C R M} {po : POrc}
    {k₀ : Cfg σ μ E C R} (hno : ¬ LetterFirst.Reports (ε := ε) Mdl p po k₀) :
    (∀ L k A, LetterFirst.Reach p po k₀ L k A → Mdl (.fin L) →
      A = [] ∧ Concurrency.Reach p po k₀ L k) ∧
      ∀ L i (f : Fault ε), LetterFirst.FaultRun p po k₀ L i f → Mdl (.fin L) →
        f.kind p.kind p.poolKinds ≠ .ub ∧ Concurrency.PostUB.FaultRun .stop p po k₀ L i f := by
  refine ⟨reportsJ_sound hno, fun L i f hf hm => ?_⟩
  obtain ⟨A, hr, hi⟩ := hf
  have hk : f.kind p.kind p.poolKinds ≠ .ub := fun hk => hno ⟨L, i, f, hk, ⟨A, hr, hi⟩, hm⟩
  refine ⟨hk, ?_⟩
  cases hr with
  | reach h => exact absurd (h.kind_ub _ hi) hk
  | @ends l l' l'' k k' A' j g h hj he hl =>
    subst hl
    cases A' with
    | cons a A' =>
      exact absurd ⟨_, a.1, a.2, h.kind_ub _ (List.mem_cons_self ..),
        ⟨_, .ends h hj he rfl, List.mem_cons_of_mem _ (List.mem_cons_self ..)⟩, hm⟩ hno
    | nil =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp hi)
      exact ⟨l, k, _, k', h.reach, he, rfl⟩

/-! ### The letter-first run, judged letter-first -/

/-- **A finished letter-first run is a run with silenced threads** (`LetterFirst.Run`), with its
faults. -/
theorem LetterFirst.End.Inv.run {p : Prog σ μ ε E C R M} {po : POrc} {k₀ : Cfg σ μ E C R}
    {L : List (Ev E M)} {e : LetterFirst.End σ μ ε E C R} (h : e.Inv p po k₀ L) :
    LetterFirst.Run p po k₀ L e.faults := by
  obtain ⟨_, _, _, h⟩ := h
  unfold LetterFirst.End.faults
  split at h
  · rename_i he; simp only [he]; exact .reach h.1
  · rename_i i f he
    simp only [he]
    obtain ⟨_, L₁, k, l, hr, hni, hp, rfl⟩ := h
    exact .ends hr hni hp rfl

/-- A letter-first run's first fault is one of its silenced threads'. -/
theorem LetterFirst.End.Inv.first_mem {p : Prog σ μ ε E C R M} {po : POrc}
    {k₀ : Cfg σ μ E C R} {L : List (Ev E M)} {e : LetterFirst.End σ μ ε E C R}
    (h : e.Inv p po k₀ L) {f : LetterFirst.FirstFault σ μ ε E C R} (hf : e.st.first = some f) :
    f.fault.kind p.kind p.poolKinds = .ub ∧ (f.tid, f.fault) ∈ e.faults := by
  obtain ⟨_, ho, _, _⟩ := h
  rw [hf] at ho
  refine ⟨ho.1, ?_⟩
  unfold LetterFirst.End.faults
  split
  · exact ho.2.1
  · exact List.mem_cons_of_mem _ ho.2.1

/-- **A letter-first run whose log the model accepts reports UB only when letter-first does**: its
first fault, of kind `ub`, is in a consistent run with silenced threads. -/
theorem LetterFirst.End.Inv.reports {Mdl : RunModel (Ev E M)} {p : Prog σ μ ε E C R M}
    {po : POrc} {k₀ : Cfg σ μ E C R} {L : List (Ev E M)} {e : LetterFirst.End σ μ ε E C R}
    (h : e.Inv p po k₀ L) {f : LetterFirst.FirstFault σ μ ε E C R} (hf : e.st.first = some f)
    (hm : Mdl (.fin L)) : LetterFirst.Reports Mdl p po k₀ :=
  have ⟨hk, hi⟩ := h.first_mem hf
  ⟨L, f.tid, f.fault, hk, ⟨_, h.run, hi⟩, hm⟩

/-- **When letter-first reports no UB, a letter-first run whose log the model accepts has no fault
of kind `ub`**: it silences no thread, and it ends as the truncating run (`StepResultSound`, the
whole log). -/
theorem LetterFirst.End.Inv.no_ub {Mdl : RunModel (Ev E M)} {p : Prog σ μ ε E C R M} {po : POrc}
    {k₀ : Cfg σ μ E C R} (hno : ¬ LetterFirst.Reports (ε := ε) Mdl p po k₀) {L : List (Ev E M)}
    {e : LetterFirst.End σ μ ε E C R} (h : e.Inv p po k₀ L) (hm : Mdl (.fin L)) :
    e.st.silenced = [] ∧ e.st.first = none ∧ StepResultSound p po k₀ [] L (.inr e.out) := by
  have hfirst : e.st.first = none := by
    cases hf : e.st.first with
    | none => rfl
    | some f => exact absurd (h.reports hf hm) hno
  have hsil : e.st.silenced = [] := by
    have := h.2.1
    rw [hfirst] at this
    exact this
  obtain ⟨L₁, Rest, hL, hR, hs⟩ := h.sound
  rw [hR hfirst, List.append_nil] at hL
  exact ⟨hsil, hfirst, hL ▸ hs⟩

/-! ### The faulting moves' events, judged optionally

A faulting move's events are those its step emitted before its error (`Cfg.answer`; docs: pool,
"The events of a faulting move"): every judgement so far keeps them in the judged log, as
truncation does (`PostUB.FaultRun .stop`). When the fault does not depend on them (an instance's step that
writes, then fails a check), they can make a whole-run model reject a run whose UB, read without
them, is there: a write of the faulting step can make the model reject another thread's read. Two
judges filter them:
* **`Judge.keep keep`** judges each faulting move's events either whole or filtered by `keep`, so
  its judgement reports all that letter-first reports (`LetterFirst.Reports.toKeep`) and, with
  `keep` keeping every event, nothing more (`reportsJ_keep_iff_of`). An instance chooses `keep` so
  that the events a fault may depend on stay: a read's value can make the fault (a read whose value
  makes the operation undefined), and dropping such a read would report UB for every value.
* **`Judge.ubAlways keep drop`** also judges the events of a move that **faults with UB whatever
  its oracle** (`UBAlways`) filtered by `drop`. When the fault does not depend on what the move
  reads (a read or a copy whose access fails after its read was logged), keeping its reads asks the
  model to accept them with the values the run gave them, which it may reject though the run
  without them is consistent. A language's definition that says such an operation does not execute
  counts its reads as no reads of the run. `Judge.ubAlways` drops them only for a move that faults
  with UB whatever its oracle: whatever values its reads take, which come from that oracle, the
  move is UB. Its judgement reports at least as much as that of `Judge.keep keep`
  (`ReportsJ.ubAlways_of_keep`), with `drop` keeping every event it is that judgement
  (`reportsJ_ubAlways_iff_of`), and it is sound (`reportsJ_ubAlways_sound`). A move whose fault
  depends on its oracle (on the value a read takes) keeps its reads. -/

/-- **Thread `i`'s move from `k` faults with UB whatever its own oracle**: under every oracle of
`i`, the other threads' unchanged (`POrc.setThr`), it is a fault of kind `ub`. Everything the move
draws from its oracle, the values its reads take included, leaves it UB. -/
def UBAlways (p : Prog σ μ ε E C R M) (po : POrc) (k : Cfg σ μ E C R) (i : Tid) : Prop :=
  ∀ o : Orc, ∃ l f k', MoveFault p (po.setThr i o) k i l f k' ∧ f.kind p.kind p.poolKinds = .ub

/-- Thread `i`'s own oracle put back leaves the pool oracle as it was. -/
theorem POrc.setThr_self (po : POrc) (i : Tid) : po.setThr i (po.thr i) = po := by
  obtain ⟨thr, s⟩ := po
  simp only [POrc.setThr, POrc.mk.injEq, and_true]
  funext j
  by_cases h : j = i
  · subst h; simp
  · simp [h]

/-- **A move that faults with UB whatever its oracle faults with UB under the run's.** -/
theorem UBAlways.kind {p : Prog σ μ ε E C R M} {po : POrc} {k k' : Cfg σ μ E C R} {i : Tid}
    {l : List (Ev E M)} {f : Fault ε} (h : UBAlways p po k i) (he : MoveFault p po k i l f k') :
    f.kind p.kind p.poolKinds = .ub := by
  obtain ⟨l₁, f₁, k₁, he₁, hk⟩ := h (po.thr i)
  rw [POrc.setThr_self] at he₁
  have : some (T.ret l (Except.error f, k')) = some (T.ret l₁ (Except.error f₁, k₁)) :=
    he.symm.trans he₁
  cases this
  exact hk

/-- **The judge that keeps a faulting move's events whole or filters them by `keep`**: its events
`l'` whole, or filtered by `keep`. -/
def Judge.keep (keep : Ev E M → Bool) : Judge σ μ ε E C R M :=
  fun _ _ _ l' l'' => l'' = l' ∨ l'' = l'.filter keep

/-- **The judge that also filters by `drop` the events of the moves that fault with UB whatever
their oracle**: a faulting move's events `l'` whole, filtered by `keep`, or, when it faults with UB
whatever its oracle (`UBAlways`), filtered by `drop`. -/
def Judge.ubAlways (keep drop : Ev E M → Bool) (p : Prog σ μ ε E C R M) (po : POrc) :
    Judge σ μ ε E C R M :=
  fun k i _ l' l'' => l'' = l' ∨ l'' = l'.filter keep ∨ (UBAlways p po k i ∧ l'' = l'.filter drop)

/-- **With one filter, the third way of judging a faulting move is the second**:
`Judge.ubAlways keep keep` judges a faulting move as `Judge.keep keep` does. -/
theorem Judge.ubAlways_self_iff {keep : Ev E M → Bool} {p : Prog σ μ ε E C R M} {po : POrc}
    {k : Cfg σ μ E C R} {i : Tid} {f : Fault ε} {l' l'' : List (Ev E M)} :
    Judge.ubAlways keep keep p po k i f l' l'' ↔ Judge.keep keep k i f l' l'' := by
  constructor
  · rintro (h | h | ⟨-, h⟩)
    · exact .inl h
    · exact .inr h
    · exact .inr h
  · rintro (h | h)
    · exact .inl h
    · exact .inr (.inl h)

theorem LetterFirst.Reach.toKeep {keep : Ev E M → Bool} {p : Prog σ μ ε E C R M} {po : POrc}
    {k₀ k : Cfg σ μ E C R} {L : List (Ev E M)} {A : List (Tid × Fault ε)}
    (h : LetterFirst.Reach p po k₀ L k A) : ReachJ (Judge.keep keep) p po k₀ L k A :=
  ReachJ.mono (fun _ hl => .inl hl) h

/-- With `keep` keeping every event, filtering keeps the events whole. -/
theorem filter_of_keep {keep : Ev E M → Bool} (hk : ∀ e, keep e = true) {l l' : List (Ev E M)}
    (h : l = l' ∨ l = l'.filter keep) : l = l' := by
  rcases h with rfl | rfl
  · rfl
  · exact List.filter_eq_self.mpr fun e _ => hk e

/-- **Judging the faulting moves' events optionally reports at least as much**, whatever `keep`. -/
theorem LetterFirst.Reports.toKeep {keep : Ev E M → Bool} {Mdl : RunModel (Ev E M)}
    {p : Prog σ μ ε E C R M} {po : POrc} {k₀ : Cfg σ μ E C R}
    (h : LetterFirst.Reports (ε := ε) Mdl p po k₀) : ReportsJ (Judge.keep keep) Mdl p po k₀ :=
  ReportsJ.mono (fun _ hl => .inl hl) h

/-- **With `keep` keeping every event it is letter-first.** -/
theorem reportsJ_keep_iff_of {keep : Ev E M → Bool} (hk : ∀ e, keep e = true)
    {Mdl : RunModel (Ev E M)} {p : Prog σ μ ε E C R M} {po : POrc} {k₀ : Cfg σ μ E C R} :
    ReportsJ (Judge.keep keep) Mdl p po k₀ ↔ LetterFirst.Reports (ε := ε) Mdl p po k₀ :=
  ⟨ReportsJ.mono fun _ hl => filter_of_keep hk hl, LetterFirst.Reports.toKeep⟩

/-- **Soundness** (`reportsJ_sound`, for the judge `Judge.keep keep`): if its judgement reports no
UB, every consistent run judged by it silences none and is a run of the program, and letter-first
reports no UB either. -/
theorem reportsJ_keep_sound {keep : Ev E M → Bool} {Mdl : RunModel (Ev E M)}
    {p : Prog σ μ ε E C R M} {po : POrc} {k₀ : Cfg σ μ E C R}
    (hno : ¬ ReportsJ (Judge.keep keep) Mdl p po k₀) :
    (∀ L k A, ReachJ (Judge.keep keep) p po k₀ L k A → Mdl (.fin L) →
      A = [] ∧ Reach p po k₀ L k) ∧ ¬ LetterFirst.Reports (ε := ε) Mdl p po k₀ :=
  ⟨reportsJ_sound hno, fun h => hno h.toKeep⟩

section UbAlways
variable {keep drop : Ev E M → Bool} {p : Prog σ μ ε E C R M} {po : POrc}
  {k₀ : Cfg σ μ E C R}

/-- With one filter, a faulting move's events are among those `Judge.ubAlways keep drop`
admits. -/
theorem Judge.keep.toUbAlways {k : Cfg σ μ E C R} {i : Tid} {f : Fault ε}
    {l' l'' : List (Ev E M)} (h : Judge.keep keep k i f l' l'') :
    Judge.ubAlways keep drop p po k i f l' l'' :=
  Or.elim h .inl fun h => .inr (.inl h)

theorem ReachJ.ubAlways_of_keep {k : Cfg σ μ E C R} {L : List (Ev E M)}
    {A : List (Tid × Fault ε)} (h : ReachJ (Judge.keep keep) p po k₀ L k A) :
    ReachJ (Judge.ubAlways keep drop p po) p po k₀ L k A :=
  ReachJ.mono (fun _ => Judge.keep.toUbAlways) h

/-- **Judging the events of the moves that fault whatever their oracle optionally never reports
less**, whatever `keep` and `drop`. -/
theorem ReportsJ.ubAlways_of_keep {Mdl : RunModel (Ev E M)}
    (h : ReportsJ (Judge.keep keep) Mdl p po k₀) :
    ReportsJ (Judge.ubAlways keep drop p po) Mdl p po k₀ :=
  ReportsJ.mono (fun _ => Judge.keep.toUbAlways) h

/-- **Nor less than letter-first.** -/
theorem LetterFirst.Reports.toUbAlways {Mdl : RunModel (Ev E M)}
    (h : LetterFirst.Reports (ε := ε) Mdl p po k₀) :
    ReportsJ (Judge.ubAlways keep drop p po) Mdl p po k₀ :=
  ReportsJ.mono (fun _ hl => .inl hl) h

/-- With `drop` keeping every event, the third way of judging a faulting move's events is the
second. -/
theorem Judge.ubAlways.of_drop (hd : ∀ e, drop e = true) {k : Cfg σ μ E C R} {i : Tid}
    {f : Fault ε} {l' l'' : List (Ev E M)} (h : Judge.ubAlways keep drop p po k i f l' l'') :
    Judge.keep keep k i f l' l'' := by
  rcases h with h | h | ⟨-, rfl⟩
  · exact .inl h
  · exact .inr h
  · exact .inl (List.filter_eq_self.mpr fun e _ => hd e)

/-- **With `drop` keeping every event it is the judgement of `Judge.keep keep`.** -/
theorem reportsJ_ubAlways_iff_of (hd : ∀ e, drop e = true) {Mdl : RunModel (Ev E M)} :
    ReportsJ (Judge.ubAlways keep drop p po) Mdl p po k₀ ↔
      ReportsJ (Judge.keep keep) Mdl p po k₀ :=
  ⟨ReportsJ.mono fun _ hl => hl.of_drop hd, ReportsJ.ubAlways_of_keep⟩

/-- **Soundness** (`reportsJ_sound`, for this judge): if its judgement reports no UB, every
consistent run judged by it silences none and is a run of the program, and neither the judgement
of `Judge.keep keep` nor letter-first reports UB. -/
theorem reportsJ_ubAlways_sound {Mdl : RunModel (Ev E M)}
    (hno : ¬ ReportsJ (Judge.ubAlways keep drop p po) Mdl p po k₀) :
    (∀ L k A, ReachJ (Judge.ubAlways keep drop p po) p po k₀ L k A → Mdl (.fin L) →
      A = [] ∧ Reach p po k₀ L k) ∧
      ¬ ReportsJ (Judge.keep keep) Mdl p po k₀ ∧ ¬ LetterFirst.Reports (ε := ε) Mdl p po k₀ :=
  ⟨reportsJ_sound hno, fun h => hno h.ubAlways_of_keep, fun h => hno h.toUbAlways⟩

end UbAlways
/-! ### Unexecuted faulting operations

A language's definition may say that an operation whose behaviour is undefined does not execute:
what it would have written is no write of the run, and what it read is no read of it unless its
fault depends on it (docs: pool, "The events of a faulting move").
**`Judge.unexec keep drop`** judges the runs with silenced threads in which each faulting move of
kind `ub` has its events filtered: by `drop` when it faults with UB whatever its oracle
(`UBAlways`), its fault depending on nothing it drew; otherwise by `keep`. An instance makes `keep`
drop the operation's writes and keep the reads its fault may depend on, and `drop` drop every
access. A fault of another kind (an exit) ends the run with its events whole.

**The approximation rule.** A judgement after UB must report no less UB than the language's
definition. A filter may remove only events of an operation the definition says does not execute,
and must keep every event the fault may depend on: dropping a read whose value makes the fault
would judge a run the definition does not have. Whether an instance's `keep` and `drop` meet the
rule is the instance's argument, not proved here (a definition stated in prose has no formal
semantics). Its place among the judgements:

* The judgement of `Judge.ubAlways keep drop` reports at least that of `Judge.unexec keep drop`
  (`ReportsJ.ubAlways_of_unexec`), and that of `Judge.keep keep` at least that of
  `Judge.unexec keep keep`, the unexecuted judge that filters every faulting move by `keep`
  (`ReportsJ.keep_of_unexec`). Both report more only through a run in which some faulting move is
  judged otherwise than `Judge.unexec` says: its events whole, filtered by `keep` where
  `Judge.unexec` filters by `drop` (a move UB whatever its oracle), or filtered by `keep` at a
  fault of another kind (an exit): the excess is stated, not bounded here.
* With nothing filtered it is letter-first (`reportsJ_unexec_iff_letterFirst`): letter-first is
  the unexecuted judgement exactly when no faulting move logs an event the filters remove
  (`reportsJ_unexec_iff_of_fixed`), as for a program whose failing operations log nothing. -/

/-- **The judge of a faulting move with its operation unexecuted** (its events `l'`, its fault
`f`): of a fault of kind `ub`, its events filtered by `drop` when the move faults with UB whatever
its oracle (`UBAlways`), otherwise by `keep`; of another fault, its events whole. -/
def Judge.unexec (keep drop : Ev E M → Bool) (p : Prog σ μ ε E C R M) (po : POrc) :
    Judge σ μ ε E C R M :=
  fun k i f l' l'' =>
    (f.kind p.kind p.poolKinds = .ub ∧ UBAlways p po k i ∧ l'' = l'.filter drop) ∨
      (f.kind p.kind p.poolKinds = .ub ∧ ¬ UBAlways p po k i ∧ l'' = l'.filter keep) ∨
      (f.kind p.kind p.poolKinds ≠ .ub ∧ l'' = l')

section Unexec
variable {keep drop : Ev E M → Bool} {p : Prog σ μ ε E C R M} {po : POrc}
  {k₀ : Cfg σ μ E C R}

/-- The events of a faulting move, its operation unexecuted, are among those `Judge.ubAlways`
admits. -/
theorem Judge.unexec.toUbAlways {k : Cfg σ μ E C R} {i : Tid} {f : Fault ε}
    {l' l'' : List (Ev E M)} (h : Judge.unexec keep drop p po k i f l' l'') :
    Judge.ubAlways keep drop p po k i f l' l'' := by
  rcases h with ⟨-, hU, h⟩ | ⟨-, -, h⟩ | ⟨-, h⟩
  · exact .inr (.inr ⟨hU, h⟩)
  · exact .inr (.inl h)
  · exact .inl h

/-- **The judgement of `Judge.ubAlways` reports at least the unexecuted judgement.** -/
theorem ReportsJ.ubAlways_of_unexec {Mdl : RunModel (Ev E M)}
    (h : ReportsJ (Judge.unexec keep drop p po) Mdl p po k₀) :
    ReportsJ (Judge.ubAlways keep drop p po) Mdl p po k₀ :=
  ReportsJ.mono (fun _ hl => hl.toUbAlways) h

/-- **The judgement of `Judge.keep keep` reports at least the unexecuted judgement that filters
every faulting move of kind `ub` by `keep`** (`Judge.unexec`; a fault of another kind is judged
whole), for every `keep`, such as one that drops the faulting operations' writes and keeps their
reads. -/
theorem ReportsJ.keep_of_unexec {Mdl : RunModel (Ev E M)}
    (h : ReportsJ (Judge.unexec keep keep p po) Mdl p po k₀) :
    ReportsJ (Judge.keep keep) Mdl p po k₀ :=
  ReportsJ.mono (fun _ hl => Judge.ubAlways_self_iff.mp hl.toUbAlways) h

/-- When neither filter removes an event of a faulting move, its events are judged whole, and
conversely its events whole are judged so. -/
theorem Judge.unexec_iff_of {k : Cfg σ μ E C R} {i : Tid} {f : Fault ε} {l' l'' : List (Ev E M)}
    (hfix : l'.filter keep = l' ∧ l'.filter drop = l') :
    Judge.unexec keep drop p po k i f l' l'' ↔ l'' = l' := by
  constructor
  · rintro (⟨-, -, h⟩ | ⟨-, -, h⟩ | ⟨-, h⟩)
    · exact h.trans hfix.2
    · exact h.trans hfix.1
    · exact h
  · rintro rfl
    by_cases hk : f.kind p.kind p.poolKinds = .ub
    · by_cases hU : UBAlways p po k i
      · exact .inl ⟨hk, hU, hfix.2.symm⟩
      · exact .inr (.inl ⟨hk, hU, hfix.1.symm⟩)
    · exact .inr (.inr ⟨hk, rfl⟩)

/-- **The unexecuted judgement is letter-first when no faulting move logs an event the filters
remove**: then each faulting move is judged with its events whole, as letter-first judges it. -/
theorem reportsJ_unexec_iff_of_fixed {Mdl : RunModel (Ev E M)}
    (hfix : ∀ k i l' (f : Fault ε) k', MoveFault p po k i l' f k' →
      l'.filter keep = l' ∧ l'.filter drop = l') :
    ReportsJ (Judge.unexec keep drop p po) Mdl p po k₀ ↔
      LetterFirst.Reports (ε := ε) Mdl p po k₀ :=
  ⟨ReportsJ.mono fun he hl => (Judge.unexec_iff_of (hfix _ _ _ _ _ he)).mp hl,
    ReportsJ.mono fun he hl => (Judge.unexec_iff_of (hfix _ _ _ _ _ he)).mpr hl⟩

/-- **With nothing filtered the unexecuted judgement is letter-first.** -/
theorem reportsJ_unexec_iff_letterFirst (hk : ∀ e, keep e = true) (hd : ∀ e, drop e = true)
    {Mdl : RunModel (Ev E M)} :
    ReportsJ (Judge.unexec keep drop p po) Mdl p po k₀ ↔
      LetterFirst.Reports (ε := ε) Mdl p po k₀ :=
  reportsJ_unexec_iff_of_fixed fun _ _ _ _ _ _ =>
    ⟨List.filter_eq_self.mpr fun e _ => hk e, List.filter_eq_self.mpr fun e _ => hd e⟩

end Unexec

end FVM.Concurrency
