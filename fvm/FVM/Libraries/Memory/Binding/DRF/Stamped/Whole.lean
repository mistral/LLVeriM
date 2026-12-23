import FVM.Libraries.Memory.Binding.DRF.Stamped.Accept
import FVM.Libraries.Memory.Binding.Whole

/-!
# DRF-SC over a program's whole runs, for a model given by time stamps

A language whose model is given by time stamps binds it to sequential consistency with a race rule
that gives racing reads the language's value, its runs judged whole (`Binding.BehavesW`; docs:
bindings, "Time-stamped executions"). It gets DRF-SC over its programs' whole runs: if every whole
run of a program the binding accepts has its races at exempt locations only, every valid execution
of the model that the program runs is sequentially consistent at every other location.

* **What the language supplies** (`StampedExec.RunBy`): for an execution of the program, a graph of
  its events and values, the map of its accesses to the graph's events (`StampedExec.OnGraph`), a
  rank that orders the graph as the time stamps do (`StampedExec.Rank`), the rule's order inside
  happens-before once the execution's non-racing reads take their sources
  (`StampedExec.HbInside`), and a run of the program whose graph is the run's, its sourced reads
  (`Graph.runSrc`) naming their sources and the others none (`StampedExec.Realizes`): a property of
  the language's threads and memory, how a read names its source, which no generic statement
  gives. The tests meet it for one execution of a toy language whose reads name the key of their
  source through the oracle.
* **The execution's run is accepted** (`StampedExec.RunBy.accepted`): a whole run of the program
  has the accepted graph of `StampedExec.OnGraph.run_accepted`, so it is a behaviour of the
  program under the whole-run judgement.
* **DRF-SC** (`StampedExec.RunBy.drf_sc_except`, `StampedExec.RunBy.drf_sc`): the execution's
  races are among that run's (`StampedExec.OnGraph.drf_sc_except`). The run may race where the
  execution does not, so DRF-SC over whole runs may give fewer locations than the theorem on one
  execution (`StampedExec.drf_sc_except`).
-/

namespace FVM.Memory.Binding

open FVM FVM.Concurrency Graph

namespace StampedExec

variable {Q : Type → Type} {Err E Md X V O C R Es : Type} [DecidableEq X] [ModeClass Md]

/-- **The program realises the run of `G`** under the binding `b`: a run of `p` from `c₀` has the
log whose graph is `G` with the run's sourced reads (`Graph.runSrc`) taking their latest writes in
the rank `τ` and the others none (`Graph.latestAt`). The sourced reads are among the execution's
non-racing reads (`StampedExec.OnGraph.runSrc_notRacy`), so a language meets it when each of its
reads may name the source the execution gives it, or none, whatever the others name. -/
def Realizes (b : Binding Q Err E Md X V O) (p : RProg Q C R) (c₀ : C) (G : Graph Md X V O)
    (τ : Eid → Nat) : Prop :=
  ∃ (pick : {β : Type} → (q : Q β) → Nat → b.D.Ch q) (po : POrc)
    (L : List (Ev E (Access X V b.AMd))) (k : Cfg b.TSt b.LMem E C R),
    Reach (b.prog p pick) po (b.initCfg c₀) L k ∧ b.graph L = G.latestAt τ (G.runSrc τ b.rule)

/-- **A time-stamped execution the program `p` runs** under the binding `b`, from the control
`c₀`: what a language supplies to judge the executions of its model by `b`'s whole runs. -/
structure RunBy (T : StampedExec Es X) (b : Binding Q Err E Md X V O) (p : RProg Q C R) (c₀ : C)
    where
  /-- the graph event of each access of the execution -/
  ev : Es → X → Eid
  /-- the graph of the run: the execution's events, labels and values -/
  G : Graph Md X V O
  /-- the rank of the graph's events: the order the run performs them in -/
  τ : Eid → Nat
  /-- the execution is on the graph under the binding's rule -/
  onGraph : T.OnGraph ev G b.rule
  /-- the rank orders the graph as the time stamps do -/
  rank : T.Rank ev G τ
  /-- every read of the execution takes each location it reads from some write -/
  src : ∀ e x, T.rd e x → ∃ w, T.rf e x w
  /-- the graph's reads read the values the execution's sources write -/
  val : ∀ e x w, T.rf e x w →
    (G.lab (ev e x)).bind Lab.rval? = (G.lab (ev w x)).bind Lab.wval?
  /-- the rule's order lies inside happens-before once the execution's non-racing reads are
  sourced -/
  hbInside : T.HbInside ev G b.rule τ
  /-- a run of the program has the run's graph, its sourced reads naming their sources -/
  realizes : Realizes b p c₀ G τ

variable {T : StampedExec Es X} {b : Binding Q Err E Md X V O} {p : RProg Q C R} {c₀ : C}

/-- **The execution's run is a whole run the binding accepts** (docs: bindings, "Time-stamped
executions"): for a binding whose model is SC under its rule, the rule giving racing reads the
language's value (`ok`, which passes their labels) and its order growing with the sources, a run of
the program with the graph of `StampedExec.OnGraph.run_accepted` is a behaviour under the whole-run
judgement. -/
theorem RunBy.accepted (h : T.RunBy b p c₀) (hv : T.Valid) {src : Sourceless}
    {ok : Graph Md X V O → Eid → Lab Md X V O → Prop}
    (hm : b.model = (SC.split src).underRule b.rule) (hr : b.rule.read = .inst ok)
    (hmono : b.rule.RfMono)
    (hok : ∀ H : Graph Md X V O, H.thr = h.G.thr → ∀ g l, H.RacyReadR b.rule g → H.lab g = some l →
      ok H g l)
    (hsrc : src = .anyValue ∨
      ∀ g, h.G.isR g → ∃ w, h.G.isW w ∧ h.G.sameLoc g w ∧ h.τ w < h.τ g) :
    ∃ (pick : {β : Type} → (q : Q β) → Nat → b.D.Ch q) (po : POrc)
      (L : List (Ev E (Access X V b.AMd))), b.BehavesW p pick po c₀ L .run ∧
        b.graph L = h.G.latestAt h.τ (h.G.runSrc h.τ b.rule) := by
  obtain ⟨pick, po, L, k, hreach, hg⟩ := h.realizes
  obtain ⟨hW, hok', G', hW', hre, hc⟩ :=
    h.onGraph.run_accepted h.rank hv h.src h.val hmono h.hbInside hok hsrc
  refine ⟨pick, po, L, .run hreach ?_, hg⟩
  unfold Binding.WCons Binding.CG
  rw [hg, hm]
  refine ⟨hW, ?_⟩
  unfold SplitModel.underRule
  rw [hr]
  exact And.intro trivial ⟨hok', G', hW', hre, hc, trivial⟩

/-- **DRF-SC with exempt locations over the program's whole runs** (docs: bindings, "Time-stamped
executions"): if every whole run of `p` the binding accepts has its races under the binding's rule
at locations `ex` exempts only, a valid execution the program runs is sequentially consistent at
every other location. -/
theorem RunBy.drf_sc_except (h : T.RunBy b p c₀) (hv : T.Valid) {src : Sourceless}
    {ok : Graph Md X V O → Eid → Lab Md X V O → Prop}
    (hm : b.model = (SC.split src).underRule b.rule) (hr : b.rule.read = .inst ok)
    (hmono : b.rule.RfMono)
    (hok : ∀ H : Graph Md X V O, H.thr = h.G.thr → ∀ g l, H.RacyReadR b.rule g → H.lab g = some l →
      ok H g l)
    (hsrc : src = .anyValue ∨
      ∀ g, h.G.isR g → ∃ w, h.G.isW w ∧ h.G.sameLoc g w ∧ h.τ w < h.τ g)
    (ex : X → Prop)
    (hrace : ∀ (pick : {β : Type} → (q : Q β) → Nat → b.D.Ch q) (po : POrc)
      (L : List (Ev E (Access X V b.AMd))), b.BehavesW p pick po c₀ L .run →
        ∀ a a' x, (b.graph L).RaceR b.rule a a' → (b.graph L).loc? a = some x → ex x)
    (x : X) (hx : ¬ ex x) : T.ScAt x := by
  obtain ⟨pick, po, L, hB, hg⟩ := h.accepted hv hm hr hmono hok hsrc
  have hrace' := hrace pick po L hB
  rw [hg] at hrace'
  exact (h.onGraph.latestAt _).drf_sc_except ex
    (fun a a' y _ => h.onGraph.runSrc_hb hmono h.hbInside a a' y) hv hrace' x hx

/-- **DRF-SC over the program's whole runs**: if no whole run of `p` the binding accepts has a race
under the binding's rule, a valid execution the program runs is sequentially consistent
(`RunBy.drf_sc_except` with nothing exempt). -/
theorem RunBy.drf_sc (h : T.RunBy b p c₀) (hv : T.Valid) {src : Sourceless}
    {ok : Graph Md X V O → Eid → Lab Md X V O → Prop}
    (hm : b.model = (SC.split src).underRule b.rule) (hr : b.rule.read = .inst ok)
    (hmono : b.rule.RfMono)
    (hok : ∀ H : Graph Md X V O, H.thr = h.G.thr → ∀ g l, H.RacyReadR b.rule g → H.lab g = some l →
      ok H g l)
    (hsrc : src = .anyValue ∨
      ∀ g, h.G.isR g → ∃ w, h.G.isW w ∧ h.G.sameLoc g w ∧ h.τ w < h.τ g)
    (hrace : ∀ (pick : {β : Type} → (q : Q β) → Nat → b.D.Ch q) (po : POrc)
      (L : List (Ev E (Access X V b.AMd))), b.BehavesW p pick po c₀ L .run →
        ∀ a a', ¬ (b.graph L).RaceR b.rule a a')
    (x : X) : T.ScAt x :=
  h.drf_sc_except hv hm hr hmono hok hsrc (fun _ => False)
    (fun pick po L hB a a' _ hra _ => hrace pick po L hB a a' hra) x id

end StampedExec

end FVM.Memory.Binding
