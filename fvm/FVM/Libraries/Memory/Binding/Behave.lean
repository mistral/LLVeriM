import FVM.Libraries.Memory.Binding.Pool
import FVM.Libraries.Concurrency.Model.Modes

/-!
# What a program does under a binding: runs, faults, races

A binding judges the pool's runs of a program over requests (`Binding.prog`,
`FVM.Libraries.Memory.Binding.Pool`) and says what a fault, a race and a raised flag lead to. This
module puts these together.

* **Races under the binding's rule** (`Binding.Racy`): two accesses of the log's graph race under
  the binding's `RaceRule` (`Graph.RaceR`: one location, one a write, not acting together, the
  rule's order ordering neither). The rule's order is the one races are measured with, which need
  not be the model's: SC's `(po ∪ rf)⁺` orders a read after the racing write it reads from.
* **DRF-SC's race** (`Graph.Race`, `Graph.Racy`, `Graph.ApartRace`): the notion of race the DRF-SC
  theorems take as their hypothesis, apart from the binding's rule. A data race is two accesses to
  one location, at least one a write, not both atomic (`ModeClass.atomic`), that a happens-before
  orders neither way; an apart race, two such accesses whose modes are apart (`ModeClass.apart`:
  they do not act atomically together, atomic or not), as two atomic accesses of different
  extents. A rule of C11's shape races exactly on these two (`RaceRule.C11.raceR_iff`,
  `FVM.Libraries.Memory.Binding.RaceVal`). DRF-SC under the race rule asks apart-race freedom of
  each graph (`Graph.ApartFree`); an instance with no apart modes has none (`Graph.apartFree_of`).
* **The behaviours of a program under a binding** (`Binding.Behaves`): from the main thread at
  `c₀`, a pool run of `b.prog p pick` whose log the binding's judgement accepts
  (`Binding.runModel`) is a behaviour (`run`); an accepted run with a fault of kind `ub` (an error
  of the memory by `Binding.kind`, a bad join by `Binding.poolKinds`, `ub` by default) under the
  binding's post-UB rule is undefined behaviour (`ub`), so these are what `PostUB.Reports b.postUB`
  reports (`reports_iff`); an accepted run that ends in a fault of another kind, no fault before
  it, ends there (`ends`: a trap or an exhausted resource, which are defined ends, or a construct
  the semantics makes no claim about, `unsupported`; none of them is UB); an accepted run whose
  graph has a race the rule makes an error of kind `k` ends in that error (`race k`,
  `Graph.RaceErr`), and so does one whose graph raises a flag the binding maps to `k` (`flag k`,
  `Binding.flagErr`). A binding whose rule makes no race an error has no race behaviour
  (`no_race_of_err`): a racing read gets the model's value, or the instance's under a rule that
  revalues it (`Binding.ofRule`), and the run goes on.
* The behaviours quantify over the programs' choices (`pick`) and oracles: a choice no consistent
  run makes gives a run the judgement rejects, not a behaviour.
-/

namespace FVM.Concurrency

open FVM.Memory.Binding FVM.Memory.WeakModels
open FVM FVM.Memory

/-! ## Data races -/

namespace Graph

variable {Md X V O : Type} [ModeClass Md] (G : Graph Md X V O)

/-- `e` is an atomic access: its mode is classified atomic. -/
def IsAtomic (e : Eid) : Prop := G.has (Lab.md ModeClass.atomic) e

/-- **A data race** between `a` and `b` under the happens-before `hb`: two accesses to one
location, at least one of them a write, not both atomic, that `hb` orders neither way. The race of
the DRF-SC theorems; a binding's own races are its rule's (`Graph.RaceR`). -/
def Race (hb : Rel) (a b : Eid) : Prop :=
  a ≠ b ∧ G.sameLoc a b ∧ (G.isW a ∨ G.isW b) ∧ ¬ (G.IsAtomic a ∧ G.IsAtomic b) ∧
    ¬ hb a b ∧ ¬ hb b a

/-- **The graph has a data race** under `hb`. -/
def Racy (hb : Rel) : Prop := ∃ a b, G.Race hb a b

theorem Race.symm {G : Graph Md X V O} {hb : Rel} {a b : Eid} (h : G.Race hb a b) :
    G.Race hb b a :=
  let ⟨h1, ⟨x, h2, h3⟩, h4, h5, h6, h7⟩ := h
  ⟨Ne.symm h1, ⟨x, h3, h2⟩, h4.symm, fun ⟨h8, h9⟩ => h5 ⟨h9, h8⟩, h7, h6⟩

/-- `a` and `b` have modes that are apart (`ModeClass.apart`, through `Lab.apart`): as accesses
they do not act atomically together. -/
def Apart (a b : Eid) : Prop := ∃ la lb, G.lab a = some la ∧ G.lab b = some lb ∧ la.apart lb

/-- **An apart race** between `a` and `b` under `hb`: two accesses to one location, at least one
of them a write, whose modes are apart, that `hb` orders neither way. Atomic or not, they do not
act atomically together, so they race; when one is not atomic it is a data race too
(`Graph.Race`). -/
def ApartRace (hb : Rel) (a b : Eid) : Prop :=
  a ≠ b ∧ G.sameLoc a b ∧ (G.isW a ∨ G.isW b) ∧ G.Apart a b ∧ ¬ hb a b ∧ ¬ hb b a

/-- **The graph has no apart race** under `hb`. -/
def ApartFree (hb : Rel) : Prop := ∀ a b, ¬ G.ApartRace hb a b

/-- **With no apart modes there is no apart race.** -/
theorem apartFree_of {G : Graph Md X V O} (h : ∀ m m' : Md, ModeClass.apart m m' = false)
    (hb : Rel) : G.ApartFree hb := by
  rintro a b ⟨-, -, -, ⟨la, lb, -, -, hl⟩, -, -⟩
  revert hl
  unfold Lab.apart
  split
  · rw [h]; exact Bool.false_ne_true
  · exact Bool.false_ne_true

end Graph

end FVM.Concurrency

namespace FVM.Memory.Binding

open FVM FVM.Concurrency FVM.Memory.WeakModels
open FVM FVM.Memory

/-! ## Behaviours under a binding -/

/-- **What a run of a program under a binding does**: run (consistently, so far or to its end),
undefined behaviour (a thread's fault of kind `ub`, under the binding's post-UB rule), end in a
fault of another kind, race (a race the binding's rule makes an error), or raise a flag (a check
of the model mapped to an error). -/
inductive Behaviour (Err : Type) where
  /-- the run goes on or ends, consistently, without a fault -/
  | run
  /-- thread `i` has undefined behaviour: its fault `f` is of kind `ub` -/
  | ub (i : Tid) (f : Fault Err)
  /-- the run ends in thread `i`'s fault `f`, of a kind other than `ub` -/
  | ends (i : Tid) (f : Fault Err)
  /-- a race ends the run in an error of kind `k` (`Graph.RaceErr`) -/
  | race (k : ErrKind)
  /-- a flag the model raises ends the run in an error of kind `k` (`Binding.flagErr`) -/
  | flag (k : ErrKind)

namespace Binding

variable {Q : Type → Type} {Err E Md X V O : Type} (b : Binding Q Err E Md X V O) [DecidableEq X]

/-- **A racy log**: two accesses of the log's graph race under the binding's rule
(`Graph.RaceR`). -/
def Racy (L : List (Ev E (Access X V b.AMd))) : Prop := ∃ a a', (b.graph L).RaceR b.rule a a'

variable {C R : Type}

/-- **The behaviours of the program `p` under the binding**, from the main thread at `c₀`, its
oracle choices decoded by `pick`, scheduled and answered by `po`: the logs of runs the binding's
judgement accepts, with what each does. A fault's kind is the binding's: an error of the memory's
by `kind`, a join fault's by `poolKinds`. -/
inductive Behaves [ModeClass Md] (p : RProg Q C R) (pick : {β : Type} → (q : Q β) → Nat → b.D.Ch q)
    (po : POrc) (c₀ : C) : List (Ev E (Access X V b.AMd)) → Behaviour Err → Prop where
  /-- an accepted run -/
  | run {L : List (Ev E (Access X V b.AMd))} {k : Cfg b.TSt b.LMem E C R} :
      Reach (b.prog p pick) po (b.initCfg c₀) L k → b.runModel (.fin L) → Behaves p pick po c₀ L .run
  /-- an accepted run with a fault of kind `ub` of thread `i`, under the binding's post-UB rule -/
  | ub {L : List (Ev E (Access X V b.AMd))} {i : Tid} {f : Fault Err} :
      f.kind b.kind b.poolKinds = .ub → PostUB.FaultRun b.postUB (b.prog p pick) po (b.initCfg c₀) L i f →
      b.runModel (.fin L) → Behaves p pick po c₀ L (.ub i f)
  /-- an accepted run that ends in thread `i`'s fault of another kind than `ub`, with no fault
  before it (the same under both post-UB rules: a fault that is not `ub` ends its run) -/
  | ends {L : List (Ev E (Access X V b.AMd))} {i : Tid} {f : Fault Err} :
      f.kind b.kind b.poolKinds ≠ .ub → PostUB.FaultRun .stop (b.prog p pick) po (b.initCfg c₀) L i f →
      b.runModel (.fin L) → Behaves p pick po c₀ L (.ends i f)
  /-- an accepted run whose graph has a race the binding's rule makes an error of kind `κ` -/
  | race {L : List (Ev E (Access X V b.AMd))} {k : Cfg b.TSt b.LMem E C R} {κ : ErrKind} :
      Reach (b.prog p pick) po (b.initCfg c₀) L k → b.runModel (.fin L) →
      (b.graph L).RaceErr b.rule κ → Behaves p pick po c₀ L (.race κ)
  /-- an accepted run whose graph raises a flag the binding maps to an error of kind `κ` -/
  | flag {L : List (Ev E (Access X V b.AMd))} {k : Cfg b.TSt b.LMem E C R} {κ : ErrKind} :
      Reach (b.prog p pick) po (b.initCfg c₀) L k → b.runModel (.fin L) →
      b.flagErr (b.graph L) κ → Behaves p pick po c₀ L (.flag κ)

variable [ModeClass Md] {p : RProg Q C R} {pick : {β : Type} → (q : Q β) → Nat → b.D.Ch q}
  {po : POrc} {c₀ : C}

/-- **The undefined behaviour of a program under a binding is what its post-UB rule reports** for
the binding's judgement; a run that ends in a fault of another kind (an exit, a trap) is no
report. -/
theorem reports_iff :
    PostUB.Reports b.postUB b.runModel (b.prog p pick) po (b.initCfg c₀) ↔
      ∃ L i f, b.Behaves p pick po c₀ L (.ub i f) := by
  constructor
  · rintro ⟨L, i, f, hk, hf, hm⟩; exact ⟨L, i, f, .ub hk hf hm⟩
  · rintro ⟨L, i, f, h⟩
    cases h with
    | ub hk hf hm => exact ⟨L, i, f, hk, hf, hm⟩

/-- **A defined end is not undefined behaviour**: the fault a run ends in has a kind other than
`ub`, and the run is a run of arbitrary continuation with that fault too, which ends there
(`PostUB.FaultRun.arb_end`). -/
theorem ends_kind {L : List (Ev E (Access X V b.AMd))} {i : Tid} {f : Fault Err}
    (h : b.Behaves p pick po c₀ L (.ends i f)) :
    f.kind b.kind b.poolKinds ≠ .ub ∧ PostUB.FaultRun .arb (b.prog p pick) po (b.initCfg c₀) L i f := by
  cases h with
  | ends hk hf _ => exact ⟨hk, stop_arb hf⟩

omit [ModeClass Md] in
/-- **Under a binding, truncation and arbitrary continuation report the same UB**
(`rules_coincide`): the undefined behaviour does not depend on the post-UB rule. -/
theorem faults_stop_iff_arb :
    PostUB.Reports (ε := Err) .stop b.runModel (b.prog p pick) po (b.initCfg c₀) ↔
      PostUB.Reports (ε := Err) .arb b.runModel (b.prog p pick) po (b.initCfg c₀) :=
  b.rules_coincide _ _ _

/-- **A race behaviour is a race error of the run's graph** under the binding's rule. -/
theorem race_err {L : List (Ev E (Access X V b.AMd))} {k : ErrKind}
    (h : b.Behaves p pick po c₀ L (.race k)) : (b.graph L).RaceErr b.rule k := by
  cases h with
  | race _ _ he => exact he

/-- **A binding whose rule makes no race an error has no race behaviour**: a racy run goes on, its
racing reads given the model's values, or the instance's under a rule that revalues them. -/
theorem no_race_of_err (hr : ∀ l l', b.rule.err l l' = none) {L : List (Ev E (Access X V b.AMd))}
    {k : ErrKind} : ¬ b.Behaves p pick po c₀ L (.race k) :=
  fun h => Graph.not_raceErr hr (b.race_err h)

/-- **A flag behaviour is a flag the run's graph raises**, mapped to its kind. -/
theorem flag_err {L : List (Ev E (Access X V b.AMd))} {k : ErrKind}
    (h : b.Behaves p pick po c₀ L (.flag k)) : b.flagErr (b.graph L) k := by
  cases h with
  | flag _ _ he => exact he

end Binding

end FVM.Memory.Binding
