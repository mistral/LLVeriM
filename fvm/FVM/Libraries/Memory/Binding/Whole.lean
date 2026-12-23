import FVM.Libraries.Memory.Binding.Behave
import FVM.Libraries.Concurrency.Pool.LetterFirst
import FVM.Libraries.Memory.Binding.ArbMoves
import FVM.Libraries.Concurrency.PoolGraph.Infinite
import FVM.Libraries.Concurrency.PoolGraph.Take

/-!
# The whole-run judgement of a binding

The in-order judgement (`Binding.runModel`) accepts a run when the graph of **each prefix** of its
log is well formed and consistent. It loses no consistent graph only for truncation-exact models
(`Lawful.trunc_exact`): under a model with load buffering (coherence-only) a read may name, as its
source, a write that comes later in the log, and the prefix that ends at the read has no such write;
under a race rule that gives a racing read an undefined value, whether a read is undefined can
depend on a racing write logged after it (docs: bindings, "The race rule"). Such models are judged
on the **whole run**:

* **The judgement** (`Binding.wholeModel`): a run that ends is consistent when the graph of its
  whole log is well formed and consistent (`Binding.WCons`); a run that does not end, when every
  read that names a source has one and its possibly infinite graph is consistent through its
  well-formed closed finite prefixes (`ConsistentInf`, `FVM.Libraries.Concurrency.Graph.Infinite`),
  the graph of the stream at the model's threads (`Binding.runIG`). The infinite form checks the
  whole model on each closed finite prefix, which is exact for a model whose whole-run part is
  closed under closed prefixes (coherence-only, whose whole-run part is trivial); a whole-run part
  that a prefix may fail (an undefined value on credit) needs an obligation on the prefix's
  continuations instead, not done here.
* **What follows UB is arbitrary continuation**, by definition (`PostUB.arb`): the judgement is not
  prefix-closed, so truncation at the fault would miss UB that only a continuation makes consistent
  (docs: pool, "Truncation and arbitrary continuation"). The binding's own post-UB rule is not read.
* **The behaviours** (`Binding.BehavesW`): accepted runs, UB (a fault of kind `ub` in an accepted
  run of arbitrary continuation, `reportsW_iff`), defined ends, and the errors the rule's races and
  the model's raised flags end a run in, all judged on the whole log. **Arbitrary continuation is
  sound** for it (`arb_sound_whole`, from `arb_sound`, which holds for every model).
* **Judged letter-first** (`Binding.BehavesT`; docs: pool, "Letter-first"): the same behaviours, UB
  being a fault of kind `ub` in an accepted run in which each faulting thread's moves end with its
  fault and the others go on (`LetterFirst.FaultRun`, `FVM.Libraries.Concurrency.Pool.LetterFirst`;
  `letterFirst_reports_iff`). It lies between the two rules: every in-order report of the binding is one
  (`reports_inorder_t`), every behaviour is a whole-run behaviour (`BehavesT.whole`), the two differ
  only in UB (`behavesW_iff_T`), and what the whole-run judgement reports beyond it needs a move
  after a fault (`ubW_needs_move`). It is sound for runs with silenced threads
  (`letterFirst_sound_whole`); `arb_sound_whole`'s replacements are not covered. It keeps each faulting
  move's own events, which the judgement with each faulting operation unexecuted removes (`ReportsJ`
  at `Judge.unexec`, `FVM.Libraries.Concurrency.Pool.LetterFirst`).
* **The faulting moves' events judged optionally**, for every program whose events are the binding's
  accesses: with a faulting move's writes optional (`ReportsJ (Judge.keep notWrite)`,
  `reports_keep_whole`) a write of a step that then fails a check cannot make the run inconsistent;
  with the accesses of a move that faults whatever its oracle optional too
  (`ReportsJ (Judge.ubAlways notWrite notAccess)`, `reports_ubAlways_whole`) neither can its reads. The
  program that writes, then fails, is a language's thread program over a guessing heap that writes
  before the check that fails; a program over requests (`b.prog`) logs nothing at an erroring
  request, so it gains nothing there.
* **A silenced thread's accesses, given sources the model accepts, keep a log consistent**
  (`wcons_insert_group`), for a model extensible by groups of events: the model's part of the
  obligation that keeping a faulting move's reads (`ReportsJ (Judge.keep notWrite)`) loses no report
  of the judgement with each faulting operation unexecuted
  (`ReportsJ (Judge.unexec notWrite notAccess)`). The default judgement of the theorems here stays
  arbitrary continuation.
* **The obligations without truncation-exactness** (`Binding.LawfulW`): one-thread agreement with
  the whole-run judgement (`one_thread`, `one_thread_err`), and the decoder's obligations of
  `Binding.Lawful` unchanged. The decoder keeps a log `pre`-consistent in order: it offers the
  in-order continuations, and after a `pre`-consistent pool log it has an answer to every request
  of a running thread (`answer_of_reachW`). Runs that name a later write as a read's source are
  behaviours through the program's own choices (`pick`), judged on the whole run, not through the
  decoder.
* **The in-order judgement is a special case**: every in-order consistent log is consistent as a
  whole (`Cons.whole`), so every in-order behaviour is a whole-run behaviour (`Behaves.whole`); on
  one thread a truncation-exact model makes the two agree (`cons_of_wcons_one`, through
  `poolGraph_take`: the graph of a log prefix that keeps its reads' sources is a restriction of the
  log's graph), so a lawful binding is lawful under the whole-run judgement (`Lawful.lawfulW`); and
  on the stream of a log the infinite form is `WCons` for a model closed under closed prefixes that
  reads only events (`infCons_ofList`).
  Both judgements report the same undefined behaviour when the log of every run with a `ub` fault
  that is consistent as a whole has a re-ordering consistent in order that is again such a run;
  `FVM.Libraries.Memory.Binding.RunPo` proves it under truncation (`reports_stop_whole_iff`,
  `reports_stop_whole_iff_blocks`), from a whole-run report under arbitrary continuation it is
  open. The hypothesis cannot range over every log: prefix-reachability by common-thread
  re-orderings (`PrefixReachableBy SameCommon WCons`) is false for the toy binding to SC, a
  truncation-exact model. Two failed joins of one thread for the same reason are not ordered by the
  graph, though a common-thread re-ordering keeps their order, so a read before the first may read a
  write after the second (`FVM.Tests.Memory.Binding.Whole`, `not_prefixReachable`). A failed join is
  ordered in the graph by why it failed (`Lab.early`, `Lab.rejoin`, `Graph.badE`), so a graph in
  which it would have succeeded is not consistent (the same file, `logE`).
-/

namespace FVM.Memory.Binding

open FVM FVM.Concurrency FVM.Memory.WeakModels
open FVM FVM.Memory

namespace Binding

variable {Q : Type → Type} {Err E Md X V O : Type} (b : Binding Q Err E Md X V O) [DecidableEq X]

/-! ## The judgement -/

/-- A stream of logged events at the model's threads. -/
def mstr (s : Str (Ev E (Access X V b.AMd))) : Str (Nat × PoolEv E (Access X V b.AMd)) :=
  s.map fun e => (b.thr e.1, e.2)

/-- **The possibly infinite graph of a run**, read off the keys as `Binding.graph` is. -/
noncomputable def runIG (s : Str (Ev E (Access X V b.AMd))) : IG Md X V O :=
  streamIG b.plab (PoolEv.src b.rsrc) (PoolEv.key b.wkey) (b.mstr s)

/-- **A log consistent as a whole**: the graph of the whole log is well formed and consistent. -/
def WCons (L : List (Ev E (Access X V b.AMd))) : Prop := b.CG b.model.toModel L

/-- **A stream of logged events consistent through its graph**: every read that names a source
has one, and the possibly infinite graph is well formed with every well-formed closed finite
prefix consistent (`ConsistentInf`). On the stream of a log it is `WCons` for a model closed
under closed prefixes that reads only events (`infCons_ofList`). -/
def InfCons (s : Str (Ev E (Access X V b.AMd))) : Prop :=
  SrcsFound b.plab (PoolEv.src b.rsrc) (PoolEv.key b.wkey) (b.mstr s) ∧
    ConsistentInf b.model.cons (b.runIG s)

/-- **The whole-run judgement of a binding's runs**: a run that ends, on the graph of its whole
log; a run that does not end, through the closed finite prefixes of its graph, every read that
names a source having one (`InfCons`). -/
def wholeModel : RunModel (Ev E (Access X V b.AMd))
  | .fin L => b.WCons L
  | .inf s => b.InfCons fun n => some (s n)

variable {b}

/-- **An in-order consistent log is consistent as a whole**: its last prefix is itself. -/
theorem Cons.whole {L : List (Ev E (Access X V b.AMd))} (h : b.Cons L) : b.WCons L := by
  have := h L.length
  rwa [List.take_length] at this

/-- The in-order judgement of a run that ends implies the whole-run one. -/
theorem runModel_whole {L : List (Ev E (Access X V b.AMd))} (h : b.runModel (.fin L)) :
    b.wholeModel (.fin L) :=
  Cons.whole h

/-- **On the stream of a log, the infinite form is the whole-run judgement**, for a model whose
consistency is closed under closed prefixes and reads only events (`GraphModel.runModel_fin`'s
argument, on the binding's labels). -/
theorem infCons_ofList
    (hpc : ∀ (G : Graph Md X V O) (k : Nat → Nat), G.Wf → G.PorfClosed k → b.model.cons G →
      b.model.cons (G.restrict k))
    (hext : ReadsEvents b.model.cons) (L : List (Ev E (Access X V b.AMd))) :
    b.InfCons (Str.ofList L) ↔ b.WCons L := by
  have hn : ∀ q ∈ b.mlog L, q.1 < numThr (b.mlog L) := fun q hq => lt_nthr hq
  have hstr : b.mstr (Str.ofList L) = Str.ofList (b.mlog L) := Str.map_ofList _ L
  have hG : b.runIG (Str.ofList L) = IG.ofGraph (b.graph L) := by
    unfold runIG Binding.graph; rw [hstr]
    exact streamIG_ofList b.plab _ _ _ hn
  have hrfG : ∀ r, srcStr b.plab (PoolEv.src b.rsrc) (PoolEv.key b.wkey)
      (Str.ofList (b.mlog L)) r = (IG.ofGraph (b.graph L)).rf r := fun r => by
    have := congrFun (congrArg IG.rf hG) r
    rwa [runIG, hstr] at this
  have hsrc : ∀ r k, (evAt b.plab (b.mlog L) r).bind (PoolEv.src b.rsrc) = some k →
      ∃ w, (b.graph L).rf r = some w := fun r k hk => by
    show ∃ w, srcOf _ _ _ (b.mlog L) _ r = some w
    unfold srcOf
    rw [hk]
    exact ⟨_, rfl⟩
  unfold InfCons WCons CG
  rw [hG, hstr]
  constructor
  · rintro ⟨hs, hc⟩
    have hW : (b.graph L).Wf := by
      refine wf_of_ofGraph hc.1 (fun r w h => ?_) (fun a c h => ⟨Graph.mem_of_has h.1, Graph.mem_of_has h.2.1⟩)
      have h' : srcOf b.plab (PoolEv.src b.rsrc) (PoolEv.key b.wkey) (b.mlog L)
          (numThr (b.mlog L)) r = some w := h
      unfold srcOf at h'
      split at h'
      · cases h'
      · rename_i k hk
        obtain ⟨q, hq, -⟩ := Option.bind_eq_some_iff.mp hk
        have hmr := mem_of_evAt b.plab hn hq
        rcases srcOf_spec b.plab h with ⟨hw, -⟩ | rfl
        · exact ⟨hmr, Graph.mem_of_has hw⟩
        · exfalso
          have hfound := hs r k (by rw [evStr_ofList]; exact hk)
          rw [hrfG, IG.ofGraph_rf_none fun w hw hm => ?_] at hfound
          · cases hfound
          · rw [h] at hw; cases hw
            exact missingSrc_not_mem b.plab (b.mlog L) _ (fun _ => none) (fun _ _ => False) hm
    exact ⟨hW, (consistentInf_ofGraph b.model.cons hpc hext _ hW).mp hc⟩
  · rintro ⟨hW, hc⟩
    refine ⟨fun r k hk => ?_, (consistentInf_ofGraph b.model.cons hpc hext _ hW).mpr hc⟩
    rw [evStr_ofList] at hk
    obtain ⟨w, hw⟩ := hsrc r k hk
    obtain ⟨hr, hw', -⟩ := hW.rf_dom r w hw
    rw [hrfG, IG.ofGraph_rf hw (Graph.mem_of_has hr) (Graph.mem_of_has hw')]
    rfl

/-! ## Behaviours under the whole-run judgement -/

variable {C R : Type}

variable (b) in
/-- **The behaviours of a program under the whole-run judgement**: the logs of runs of
`b.prog p pick` consistent as a whole, with what each does; undefined behaviour under arbitrary
continuation, whatever the binding's post-UB rule. -/
inductive BehavesW [ModeClass Md] (p : RProg Q C R) (pick : {β : Type} → (q : Q β) → Nat → b.D.Ch q)
    (po : POrc) (c₀ : C) : List (Ev E (Access X V b.AMd)) → Behaviour Err → Prop where
  /-- a run consistent as a whole -/
  | run {L : List (Ev E (Access X V b.AMd))} {k : Cfg b.TSt b.LMem E C R} :
      Reach (b.prog p pick) po (b.initCfg c₀) L k → b.WCons L → BehavesW p pick po c₀ L .run
  /-- a run of arbitrary continuation with a fault of kind `ub` of thread `i`, consistent as a
  whole -/
  | ub {L : List (Ev E (Access X V b.AMd))} {i : Tid} {f : Fault Err} :
      f.kind b.kind b.poolKinds = .ub → PostUB.FaultRun .arb (b.prog p pick) po (b.initCfg c₀) L i f →
      b.WCons L → BehavesW p pick po c₀ L (.ub i f)
  /-- a run that ends in thread `i`'s fault of another kind than `ub`, with no fault before it,
  consistent as a whole -/
  | ends {L : List (Ev E (Access X V b.AMd))} {i : Tid} {f : Fault Err} :
      f.kind b.kind b.poolKinds ≠ .ub → PostUB.FaultRun .stop (b.prog p pick) po (b.initCfg c₀) L i f →
      b.WCons L → BehavesW p pick po c₀ L (.ends i f)
  /-- a run consistent as a whole whose graph has a race the binding's rule makes an error of
  kind `κ` -/
  | race {L : List (Ev E (Access X V b.AMd))} {k : Cfg b.TSt b.LMem E C R} {κ : ErrKind} :
      Reach (b.prog p pick) po (b.initCfg c₀) L k → b.WCons L →
      (b.graph L).RaceErr b.rule κ → BehavesW p pick po c₀ L (.race κ)
  /-- a run consistent as a whole whose graph raises a flag the binding maps to an error of kind
  `κ` -/
  | flag {L : List (Ev E (Access X V b.AMd))} {k : Cfg b.TSt b.LMem E C R} {κ : ErrKind} :
      Reach (b.prog p pick) po (b.initCfg c₀) L k → b.WCons L →
      b.flagErr (b.graph L) κ → BehavesW p pick po c₀ L (.flag κ)

variable [ModeClass Md] {p : RProg Q C R} {pick : {β : Type} → (q : Q β) → Nat → b.D.Ch q}
  {po : POrc} {c₀ : C}

/-- **The undefined behaviour of a program under the whole-run judgement is what arbitrary
continuation reports** for it. -/
theorem reportsW_iff :
    PostUB.Reports .arb b.wholeModel (b.prog p pick) po (b.initCfg c₀) ↔
      ∃ L i f, b.BehavesW p pick po c₀ L (.ub i f) := by
  constructor
  · rintro ⟨L, i, f, hk, hf, hm⟩; exact ⟨L, i, f, .ub hk hf hm⟩
  · rintro ⟨L, i, f, h⟩
    cases h with
    | ub hk hf hm => exact ⟨L, i, f, hk, hf, hm⟩

/-- **A defined end is not undefined behaviour**, under the whole-run judgement too. -/
theorem endsW_kind {L : List (Ev E (Access X V b.AMd))} {i : Tid} {f : Fault Err}
    (h : b.BehavesW p pick po c₀ L (.ends i f)) :
    f.kind b.kind b.poolKinds ≠ .ub ∧ PostUB.FaultRun .arb (b.prog p pick) po (b.initCfg c₀) L i f := by
  cases h with
  | ends hk hf _ => exact ⟨hk, stop_arb hf⟩

/-- **A race behaviour is a race error of the run's graph** under the binding's rule. -/
theorem raceW_err {L : List (Ev E (Access X V b.AMd))} {k : ErrKind}
    (h : b.BehavesW p pick po c₀ L (.race k)) : (b.graph L).RaceErr b.rule k := by
  cases h with
  | race _ _ he => exact he

/-- A binding whose rule makes no race an error has no race behaviour. -/
theorem no_raceW_of_err (hr : ∀ l l', b.rule.err l l' = none)
    {L : List (Ev E (Access X V b.AMd))} {k : ErrKind} : ¬ b.BehavesW p pick po c₀ L (.race k) :=
  fun h => Graph.not_raceErr hr (raceW_err h)

/-- **Every in-order behaviour is a whole-run behaviour**: an in-order consistent log is
consistent as a whole, and a run that ends in a fault is a run of arbitrary continuation with it,
whatever the binding's post-UB rule. -/
theorem Behaves.whole {L : List (Ev E (Access X V b.AMd))} {β : Behaviour Err}
    (h : b.Behaves p pick po c₀ L β) : b.BehavesW p pick po c₀ L β := by
  cases h with
  | run hr hm => exact .run hr (Cons.whole hm)
  | ub hk hf hm =>
    refine .ub hk ?_ (Cons.whole hm)
    cases hpu : b.postUB with
    | stop => rw [hpu] at hf; exact stop_arb hf
    | arb => rw [hpu] at hf; exact hf
  | ends hk hf hm => exact .ends hk hf (Cons.whole hm)
  | race hr hm hy => exact .race hr (Cons.whole hm) hy
  | flag hr hm hy => exact .flag hr (Cons.whole hm) hy

omit [ModeClass Md] in
/-- **Arbitrary continuation is sound for the whole-run judgement**: if it reports no UB, then for
a replacement of the program's steps that end in UB (`Prog.Repl`), every run consistent as a whole
is a run of the program, and every such run that ends in a fault ends in one of the program's,
not `ub` (`arb_sound`). -/
theorem arb_sound_whole {step' : Tid → C → SemM Err b.TSt E (Next b.TSt b.LMem C R)}
    (hR : (b.prog p pick).Repl step')
    (hno : ¬ PostUB.Reports (ε := Err) .arb b.wholeModel (b.prog p pick) po (b.initCfg c₀)) :
    (∀ L k, Reach { b.prog p pick with step := step' } po (b.initCfg c₀) L k → b.WCons L →
      Reach (b.prog p pick) po (b.initCfg c₀) L k) ∧
    ∀ L i (f : Fault Err), PostUB.FaultRun .stop { b.prog p pick with step := step' } po (b.initCfg c₀) L i f →
      b.WCons L →
        f.kind b.kind b.poolKinds ≠ .ub ∧ PostUB.FaultRun .stop (b.prog p pick) po (b.initCfg c₀) L i f :=
  arb_sound hR (fun m => Logged.delta_self m) hno

/-! ## Behaviours judged letter-first -/

variable (b) in
/-- **The behaviours of a program under the whole-run judgement, judged letter-first**: as
`BehavesW`, except that undefined behaviour is a fault of kind `ub` in a run with silenced threads
consistent as a whole (`LetterFirst.FaultRun`: each faulting thread's moves end with its fault, the
others go on), not in a run of arbitrary continuation (docs: pool, "Letter-first"). Runs, defined
ends, races and flags are `BehavesW`'s (`behavesW_iff_T`). -/
inductive BehavesT [ModeClass Md] (p : RProg Q C R) (pick : {β : Type} → (q : Q β) → Nat → b.D.Ch q)
    (po : POrc) (c₀ : C) : List (Ev E (Access X V b.AMd)) → Behaviour Err → Prop where
  /-- a run consistent as a whole -/
  | run {L : List (Ev E (Access X V b.AMd))} {k : Cfg b.TSt b.LMem E C R} :
      Reach (b.prog p pick) po (b.initCfg c₀) L k → b.WCons L → BehavesT p pick po c₀ L .run
  /-- a run with silenced threads with a fault of kind `ub` of thread `i`, consistent as a whole -/
  | ub {L : List (Ev E (Access X V b.AMd))} {i : Tid} {f : Fault Err} :
      f.kind b.kind b.poolKinds = .ub →
      LetterFirst.FaultRun (b.prog p pick) po (b.initCfg c₀) L i f →
      b.WCons L → BehavesT p pick po c₀ L (.ub i f)
  /-- a run that ends in thread `i`'s fault of another kind than `ub`, with no fault before it,
  consistent as a whole -/
  | ends {L : List (Ev E (Access X V b.AMd))} {i : Tid} {f : Fault Err} :
      f.kind b.kind b.poolKinds ≠ .ub → PostUB.FaultRun .stop (b.prog p pick) po (b.initCfg c₀) L i f →
      b.WCons L → BehavesT p pick po c₀ L (.ends i f)
  /-- a run consistent as a whole whose graph has a race the binding's rule makes an error of
  kind `κ` -/
  | race {L : List (Ev E (Access X V b.AMd))} {k : Cfg b.TSt b.LMem E C R} {κ : ErrKind} :
      Reach (b.prog p pick) po (b.initCfg c₀) L k → b.WCons L →
      (b.graph L).RaceErr b.rule κ → BehavesT p pick po c₀ L (.race κ)
  /-- a run consistent as a whole whose graph raises a flag the binding maps to an error of kind
  `κ` -/
  | flag {L : List (Ev E (Access X V b.AMd))} {k : Cfg b.TSt b.LMem E C R} {κ : ErrKind} :
      Reach (b.prog p pick) po (b.initCfg c₀) L k → b.WCons L →
      b.flagErr (b.graph L) κ → BehavesT p pick po c₀ L (.flag κ)

/-- **The undefined behaviour of a program judged letter-first is what `LetterFirst.Reports`
reports** for the whole-run judgement. -/
theorem letterFirst_reports_iff :
    LetterFirst.Reports b.wholeModel (b.prog p pick) po (b.initCfg c₀) ↔
      ∃ L i f, b.BehavesT p pick po c₀ L (.ub i f) := by
  constructor
  · rintro ⟨L, i, f, hk, hf, hm⟩; exact ⟨L, i, f, .ub hk hf hm⟩
  · rintro ⟨L, i, f, h⟩
    cases h with
    | ub hk hf hm => exact ⟨L, i, f, hk, hf, hm⟩

/-- **Every behaviour judged letter-first is a whole-run behaviour**: a run with silenced threads is
a run of arbitrary continuation (`LetterFirst.FaultRun.arb`). -/
theorem BehavesT.whole {L : List (Ev E (Access X V b.AMd))} {β : Behaviour Err}
    (h : b.BehavesT p pick po c₀ L β) : b.BehavesW p pick po c₀ L β := by
  cases h with
  | run hr hm => exact .run hr hm
  | ub hk hf hm => exact .ub hk hf.arb hm
  | ends hk hf hm => exact .ends hk hf hm
  | race hr hm hy => exact .race hr hm hy
  | flag hr hm hy => exact .flag hr hm hy

/-- **The two judgements differ only in undefined behaviour**: runs, defined ends, races and flags
are the same. -/
theorem behavesW_iff_T {L : List (Ev E (Access X V b.AMd))} {β : Behaviour Err}
    (hβ : ∀ i f, β ≠ .ub i f) : b.BehavesW p pick po c₀ L β ↔ b.BehavesT p pick po c₀ L β := by
  refine ⟨fun h => ?_, BehavesT.whole⟩
  cases h with
  | run hr hm => exact .run hr hm
  | ub _ _ _ => exact absurd rfl (hβ _ _)
  | ends hk hf hm => exact .ends hk hf hm
  | race hr hm hy => exact .race hr hm hy
  | flag hr hm hy => exact .flag hr hm hy

/-- **What the whole-run judgement reports beyond letter-first needs an arbitrary move**: when
letter-first reports no UB, every whole-run UB behaviour is witnessed only by runs of arbitrary
continuation that move a thread after its fault (`arb_extra_needs_move`). -/
theorem ubW_needs_move
    (hno : ¬ LetterFirst.Reports b.wholeModel (b.prog p pick) po (b.initCfg c₀))
    {L : List (Ev E (Access X V b.AMd))} {i : Tid} {f : Fault Err}
    (h : b.BehavesW p pick po c₀ L (.ub i f)) :
    ∀ A n, ArbRunN (b.prog p pick) po (b.initCfg c₀) L A n → (i, f) ∈ A → 0 < n := by
  cases h with
  | ub hk _ hm => exact fun A n hr hi => arb_extra_needs_move hno hk hr hi hm

/-- **Every in-order behaviour of a binding that truncates at UB is a behaviour judged
letter-first**: an in-order consistent log is consistent as a whole, and a run that ends in a fault
is a run with that fault silenced. -/
theorem Behaves.letter (hpu : b.postUB = .stop) {L : List (Ev E (Access X V b.AMd))}
    {β : Behaviour Err} (h : b.Behaves p pick po c₀ L β) : b.BehavesT p pick po c₀ L β := by
  cases h with
  | run hr hm => exact .run hr (Cons.whole hm)
  | ub hk hf hm => rw [hpu] at hf; exact .ub hk hf.stop_letterFirst (Cons.whole hm)
  | ends hk hf hm => exact .ends hk hf (Cons.whole hm)
  | race hr hm hy => exact .race hr (Cons.whole hm) hy
  | flag hr hm hy => exact .flag hr (Cons.whole hm) hy

omit [ModeClass Md] in
/-- **The in-order judgement reports UB only when letter-first does**, whatever the binding's
post-UB rule: the two rules agree on the in-order judgement (`faults_stop_iff_arb`), a truncated
run is a run with its fault silenced, and an in-order consistent log is consistent as a whole. -/
theorem reports_inorder_t
    (h : PostUB.Reports b.postUB b.runModel (b.prog p pick) po (b.initCfg c₀)) :
    LetterFirst.Reports b.wholeModel (b.prog p pick) po (b.initCfg c₀) := by
  have hs : PostUB.Reports .stop b.runModel (b.prog p pick) po (b.initCfg c₀) := by
    cases hpu : b.postUB with
    | stop => rw [hpu] at h; exact h
    | arb => rw [hpu] at h; exact b.faults_stop_iff_arb.mpr h
  obtain ⟨L, i, f, hk, hf, hm⟩ := hs
  exact ⟨L, i, f, hk, hf.stop_letterFirst, runModel_whole hm⟩

omit [ModeClass Md] in
/-- **Letter-first is sound for the whole-run judgement** (`LetterFirst.reports_sound`): if it
reports no UB, every run with silenced threads consistent as a whole silences none and is a run of
the program, and every such run ended by a fault ends in one of the program's, not `ub`, with no
fault before it. This replaces `arb_sound_whole` for this judgement; a replacement of UB steps by
anything (`Prog.Repl`) is not covered: its run may move a thread after its UB. -/
theorem letterFirst_sound_whole
    (hno : ¬ LetterFirst.Reports (ε := Err) b.wholeModel (b.prog p pick) po (b.initCfg c₀)) :
    (∀ L k A, LetterFirst.Reach (b.prog p pick) po (b.initCfg c₀) L k A → b.WCons L →
      A = [] ∧ Reach (b.prog p pick) po (b.initCfg c₀) L k) ∧
    ∀ L i (f : Fault Err), LetterFirst.FaultRun (b.prog p pick) po (b.initCfg c₀) L i f → b.WCons L →
      f.kind b.kind b.poolKinds ≠ .ub ∧ PostUB.FaultRun .stop (b.prog p pick) po (b.initCfg c₀) L i f :=
  LetterFirst.reports_sound hno

/-! ## The faulting moves' writes, judged optionally -/

/-- **An event that is not a writing access**: a write and a read-modify-write are what the optional
judgement (`ReportsJ` at `Judge.keep`) may drop from a faulting move's events; a read, which the
fault may depend on (a value that makes it), and every other event stay. -/
def notWrite {E X V Md : Type} (e : Ev E (Access X V Md)) : Bool :=
  match e.2 with
  | .mem (.write ..) => false
  | .mem (.update ..) => false
  | _ => true

omit [ModeClass Md] in
/-- **With a faulting move's writes optional, the whole-run judgement reports all that letter-first
reports** (`LetterFirst.Reports.toKeep`), for every program whose events are the binding's accesses,
and more only through a run whose faulting move's writes, dropped, let it be consistent: a write of
a step that then fails a check, which would make another thread's read racing. A language's threads
over a guessing heap that write before such a check are such a program. -/
theorem reports_keep_whole {σ' μ' ε' C' R' : Type} {q : Prog σ' μ' ε' E C' R' (Access X V b.AMd)}
    {k₀ : Cfg σ' μ' E C' R'} (h : LetterFirst.Reports b.wholeModel q po k₀) :
    ReportsJ (Judge.keep notWrite) b.wholeModel q po k₀ :=
  h.toKeep

/-- **An event that is not a memory access**: what the optional judgement keeps of a faulting move
that faults with UB whatever its oracle (`ReportsJ` at `Judge.ubAlways`, `UBAlways`): its reads,
which its fault does not depend on, and its writes are dropped; a creation, a join, a barrier event
and an observable event stay. -/
def notAccess {E X V Md : Type} (e : Ev E (Access X V Md)) : Bool :=
  match e.2 with
  | .mem _ => false
  | _ => true

omit [ModeClass Md] in
/-- **With the accesses of a move that faults whatever its oracle optional too, the whole-run
judgement reports all that `ReportsJ (Judge.keep notWrite)` reports** (`ReportsJ.ubAlways_of_keep`),
hence all that letter-first reports, for every program whose events are the binding's accesses; more
only through a run whose faulting move, UB whatever values its reads take, has its accesses dropped.
-/
theorem reports_ubAlways_whole {σ' μ' ε' C' R' : Type} {q : Prog σ' μ' ε' E C' R' (Access X V b.AMd)}
    {k₀ : Cfg σ' μ' E C' R'} (h : ReportsJ (Judge.keep notWrite) b.wholeModel q po k₀) :
    ReportsJ (Judge.ubAlways notWrite notAccess q po) b.wholeModel q po k₀ :=
  h.ubAlways_of_keep

/-! ## A silenced thread's accesses, given sources the model accepts

A faulting move may log reads, then fail for a reason that does not depend on what they read (docs:
pool, "The events of a faulting move"). The run's log is `L₁ ++ x ++ L₂`, `x` the move's events, all
of the faulting thread `t`, which is silenced, so no event of `L₂` is at `t`'s model thread; the
judgement with the faulting operation unexecuted judges `L₁ ++ L₂` (`ReportsJ` at `Judge.unexec`).
**When `L₁ ++ L₂` is consistent as a whole, so is `L₁ ++ x' ++ L₂` for accesses `x'` of `t` whose
labels and sources extend its graph** (`wcons_insert_group`: reads from the coherence-maximal
writes, or of the initial value where no write is, `ExtList`), for a model whose consistency is
extensible by such groups, as SC and RC11 with initial values are (`ExtList.snocs_pre`,
`ExtList.snocs_pre_rc11`). The graph is read off each thread's events and the keys, so the accesses
may sit anywhere after `t`'s other events (`graph_move`), and appended to a thread no event joins
they are sinks of every relation of the model. Some values and sources thus keep the judged log
consistent; whether the program's choices give them is the instance's to show. -/

/-- The model threads a log uses: those of its two parts. -/
theorem nthr_append {P : Type} (A B : List (Nat × P)) : numThr (A ++ B) = max (numThr A) (numThr B) := by
  simp only [numThr, List.map_append, List.foldr_append]
  exact foldr_max_eq _ _

omit [DecidableEq X] [ModeClass Md] in
/-- **Moving a thread's events past events of other threads keeps each model thread's events**:
the events `x`, all of pool thread `t`, moved after `L₂`, none of whose events is at `t`'s model
thread. -/
theorem mlog_move {L₁ L₂ x : List (Ev E (Access X V b.AMd))} {t : Tid} (hx : ∀ e ∈ x, e.1 = t)
    (h2 : ∀ e ∈ L₂, b.thr e.1 ≠ b.thr t) :
    SameThreads Prod.fst (b.mlog (L₁ ++ x ++ L₂)) (b.mlog (L₁ ++ L₂ ++ x)) := by
  intro u
  have happ : ∀ A B : List (Nat × PoolEv E (Access X V b.AMd)),
      Concurrency.projThr Prod.fst (A ++ B) u =
        Concurrency.projThr Prod.fst A u ++ Concurrency.projThr Prod.fst B u :=
    fun A B => List.filter_append ..
  simp only [Binding.mlog, List.map_append, happ]
  by_cases hu : u = b.thr t
  · have h0 : Concurrency.projThr Prod.fst (L₂.map fun e => (b.thr e.1, e.2)) u = [] := by
      refine List.filter_eq_nil_iff.mpr fun q hq => ?_
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hq
      simpa [hu] using h2 e he
    rw [h0]; simp
  · have h0 : Concurrency.projThr Prod.fst (x.map fun e => (b.thr e.1, e.2)) u = [] := by
      refine List.filter_eq_nil_iff.mpr fun q hq => ?_
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hq
      simpa [hx e he] using Ne.symm hu
    rw [h0]; simp

omit [ModeClass Md] in
/-- **Moving a thread's events past events of other threads keeps the graph**: it is read off each
model thread's events and the keys (`poolGraph_of_sameThreads`), over the same model threads. -/
theorem graph_move {L₁ L₂ x : List (Ev E (Access X V b.AMd))} {t : Tid} (hx : ∀ e ∈ x, e.1 = t)
    (h2 : ∀ e ∈ L₂, b.thr e.1 ≠ b.thr t) : b.graph (L₁ ++ x ++ L₂) = b.graph (L₁ ++ L₂ ++ x) := by
  have hn : numThr (b.mlog (L₁ ++ x ++ L₂)) = numThr (b.mlog (L₁ ++ L₂ ++ x)) := by
    simp only [Binding.mlog, List.map_append, nthr_append]; omega
  unfold Binding.graph
  rw [hn]
  exact poolGraph_of_sameThreads _ _ _ (mlog_move hx h2) _

omit [ModeClass Md] in
/-- **A log consistent as a whole stays so with a group of accesses of a thread no event joins
appended**, their labels with their sources extending the log's graph (`ExtList`), for a model
whose consistency is extensible by such groups (`hext`); sources and keys as in
`graph_append_snocs`. The whole-run counterpart of `pre_append_group`, which keeps every prefix
`pre`-consistent. -/
theorem wcons_append_group {init : X → V} (hirr : ∀ k : b.K, ¬ k < k)
    (htr : ∀ x y z : b.K, x < y → y < z → x < z) {H : List (Ev E (Access X V b.AMd))} {t : Tid}
    (hext : ∀ (G : Graph Md X V O) (es : List (Lab Md X V O × Option Eid)),
      ExtList init (b.thr t) G es → G.Wf → b.model.cons G →
      (∀ a, G.lab a ≠ some (.join (b.thr t))) →
        (G.snocs (b.thr t) es).Wf ∧ b.model.cons (G.snocs (b.thr t) es))
    (hw : b.WCons H) (hJ : b.NotJoined H t)
    (A : Nat → Access X V b.AMd) (S : Nat → Option Eid) {n : Nat}
    (hE : ExtList init (b.thr t) (b.graph H) ((List.range n).map fun i => (b.alab (A i), S i)))
    (hs0 : ∀ i < n, PoolEv.src (E := E) b.rsrc (.mem (A i)) = none → S i = none)
    (hs : ∀ i < n, ∀ k, PoolEv.src (E := E) b.rsrc (.mem (A i)) = some k → ∃ w, S i = some w ∧
      (b.graph H).isW w ∧ (b.graph H).loc? w = (b.alab (A i)).loc? ∧
      keyAt b.plab (PoolEv.key b.wkey) (b.mlog H) w = some k)
    (hk : ∀ i < n, (b.alab (A i)).isW = true → ∃ kn,
      PoolEv.key (E := E) b.wkey (.mem (A i)) = some kn ∧
      (∀ e ∈ H, (b.plab e.2).any Lab.isW = true → ∃ k, PoolEv.key b.wkey e.2 = some k ∧ k < kn) ∧
      ∀ i' < i, (b.alab (A i')).isW = true → (b.alab (A i')).loc? = (b.alab (A i)).loc? →
        ∃ k, PoolEv.key (E := E) b.wkey (.mem (A i')) = some k ∧ k < kn) :
    b.WCons (H ++ tagAccs t ((List.range n).map A)) := by
  obtain ⟨hW0, hc0⟩ := hw
  have hlive := b.graph_notJoined hJ
  have hext' : ∀ j ≤ n,
      ((b.graph H).snocs (b.thr t) ((List.range j).map fun i => (b.alab (A i), S i))).Wf ∧
      b.model.cons ((b.graph H).snocs (b.thr t) ((List.range j).map fun i => (b.alab (A i), S i))) :=
    fun j hj => by
      have := hE.take j
      rw [← List.map_take, List.take_range, Nat.min_eq_left hj] at this
      exact hext _ _ this hW0 hc0 hlive
  have heq := b.graph_append_snocs hirr htr A S (fun j hj => (hext' j hj).1) hs0 hs hk n
    (Nat.le_refl n)
  unfold WCons CG
  rw [heq]
  exact hext' n (Nat.le_refl n)

omit [ModeClass Md] in
/-- **A silenced thread's accesses, given sources the model accepts, keep a log consistent as a
whole**, for a faulting move that logs reads, then fails for a reason that does not depend on
what they read: when `L₁ ++ L₂` is consistent as
a whole, thread `t` is not joined in it and has no event in `L₂`, a group of accesses of `t` whose
labels and sources extend the log's graph (`ExtList`) inserted between `L₁` and `L₂` keeps it
consistent, for a model whose consistency is extensible by such groups (`hext`; sources and keys
as in `wcons_append_group`). -/
theorem wcons_insert_group {init : X → V} (hirr : ∀ k : b.K, ¬ k < k)
    (htr : ∀ x y z : b.K, x < y → y < z → x < z) {L₁ L₂ : List (Ev E (Access X V b.AMd))}
    {t : Tid}
    (hext : ∀ (G : Graph Md X V O) (es : List (Lab Md X V O × Option Eid)),
      ExtList init (b.thr t) G es → G.Wf → b.model.cons G →
      (∀ a, G.lab a ≠ some (.join (b.thr t))) →
        (G.snocs (b.thr t) es).Wf ∧ b.model.cons (G.snocs (b.thr t) es))
    (hw : b.WCons (L₁ ++ L₂)) (hJ : b.NotJoined (L₁ ++ L₂) t)
    (h2 : ∀ e ∈ L₂, b.thr e.1 ≠ b.thr t)
    (A : Nat → Access X V b.AMd) (S : Nat → Option Eid) {n : Nat}
    (hE : ExtList init (b.thr t) (b.graph (L₁ ++ L₂))
      ((List.range n).map fun i => (b.alab (A i), S i)))
    (hs0 : ∀ i < n, PoolEv.src (E := E) b.rsrc (.mem (A i)) = none → S i = none)
    (hs : ∀ i < n, ∀ k, PoolEv.src (E := E) b.rsrc (.mem (A i)) = some k → ∃ w, S i = some w ∧
      (b.graph (L₁ ++ L₂)).isW w ∧ (b.graph (L₁ ++ L₂)).loc? w = (b.alab (A i)).loc? ∧
      keyAt b.plab (PoolEv.key b.wkey) (b.mlog (L₁ ++ L₂)) w = some k)
    (hk : ∀ i < n, (b.alab (A i)).isW = true → ∃ kn,
      PoolEv.key (E := E) b.wkey (.mem (A i)) = some kn ∧
      (∀ e ∈ L₁ ++ L₂, (b.plab e.2).any Lab.isW = true →
        ∃ k, PoolEv.key b.wkey e.2 = some k ∧ k < kn) ∧
      ∀ i' < i, (b.alab (A i')).isW = true → (b.alab (A i')).loc? = (b.alab (A i)).loc? →
        ∃ k, PoolEv.key (E := E) b.wkey (.mem (A i')) = some k ∧ k < kn) :
    b.WCons (L₁ ++ tagAccs t ((List.range n).map A) ++ L₂) := by
  have hx : ∀ e ∈ tagAccs (E := E) t ((List.range n).map A), e.1 = t := by
    intro e he
    simp only [tagAccs, List.mem_map] at he
    obtain ⟨a, -, rfl⟩ := he
    rfl
  have h := wcons_append_group hirr htr hext hw hJ A S hE hs0 hs hk
  unfold WCons CG at h ⊢
  rw [graph_move hx h2]
  exact h

/-! ## Obligations without truncation-exactness -/

variable (b) in
/-- **A binding lawful under the whole-run judgement**: `Binding.Lawful` without `trunc_exact`,
one-thread agreement read with the whole-run judgement. The decoder's obligations are unchanged:
it keeps a log `pre`-consistent in order. -/
class LawfulW : Prop where
  /-- one-thread agreement, on the main thread: the sequential memory answers a sequence of
  requests iff the guessing memory answers it with a log consistent as a whole -/
  one_thread : ∀ tr : List (ReqAns Q),
    (∃ s, b.SeqRun b.initSeq tr s) ↔ ∃ m H, b.GRun .root b.init [] tr m H ∧ b.WCons H
  /-- one-thread agreement on errors, with the whole-run judgement -/
  one_thread_err : ∀ (tr : List (ReqAns Q)) {β : Type} (q : Q β) (e : Err),
    (∃ s, b.SeqRun b.initSeq tr s ∧ b.runSeq q s = .error e) ↔
      ∃ m H c, b.GRun .root b.init [] tr m H ∧ b.WCons H ∧ b.run (b.D.dec q c) m = .error e
  /-- errors do not depend on the choice, after a `pre`-consistent log (`Lawful.err_indep`) -/
  err_indep : ∀ (H : List (Ev E (Access X V b.AMd))) (m : b.μ), b.GReaches H m → b.Pre H →
    ∀ {β : Type} (q : Q β) (c c' : b.D.Ch q) (e : Err),
      b.run (b.D.dec q c) m = .error e → b.run (b.D.dec q c') m = .error e
  /-- a chosen answer keeps a `pre`-consistent log `pre`-consistent (`Lawful.choose_sound`) -/
  choose_sound : ∀ (H : List (Ev E (Access X V b.AMd))) (m : b.μ), b.GReaches H m →
    ∀ (t : Tid) {β : Type} (q : Q β) (c : b.D.Ch q) (v : β) (m' : b.μ), b.Pre H →
    b.choose H t q c → b.run (b.D.dec q c) m = .ok (v, m') →
    b.Pre (H ++ b.evs t (b.D.dec q c) m v m')
  /-- every request of a thread not joined has a chosen answer (`Lawful.choose_nonempty`) -/
  choose_nonempty : ∀ (H : List (Ev E (Access X V b.AMd))) (m : b.μ), b.GReaches H m →
    ∀ (t : Tid) {β : Type} (q : Q β), b.Pre H → b.NotJoined H t → ∃ c, b.choose H t q c
  /-- label fidelity (`LabFaithful`) -/
  lab_faithful : b.LabFaithful
  /-- decoder completeness at the level of labels, over admissible accesses
  (`Lawful.choose_onto`, `PreExt`) -/
  choose_onto : ∀ (H : List (Ev E (Access X V b.AMd))) (m : b.μ), b.GReaches H m →
    ∀ (t : Tid) {β : Type} (q : Q β) (v : β),
    (∃ c v' m', b.run (b.D.dec q c) m = .ok (v', m')) → b.PreExt H t (b.qlab q v) →
    ∃ c v' m', b.choose H t q c ∧ b.run (b.D.dec q c) m = .ok (v', m') ∧ b.qlab q v' = b.qlab q v
  /-- the wake-up test over-approximates the decoder (`Lawful.wake_ok`); the default test has it
  by `rfl` -/
  wake_ok : ∀ (H : List (Ev E (Access X V b.AMd))) (m : b.μ), b.GReaches H m → b.Pre H →
    ∀ (t : Tid) {β : Type} (q : Q β) (ready : β → Bool) (c : b.D.Ch q) (v : β) (m' : b.μ),
    b.choose H t q c → b.run (b.D.dec q c) m = .ok (v, m') → ready v = true →
    b.wake q ready m = true := by intros; rfl

omit [ModeClass Md] in
/-- **After a `pre`-consistent pool log, a binding lawful under the whole-run judgement has an
answer to every request of a running thread**, each keeping the log `pre`-consistent
(`answer_of_reach`, which uses only the decoder's obligations). -/
theorem answer_of_reachW [hb : b.LawfulW] (hthr : Function.Injective b.thr)
    {k : Cfg b.TSt b.LMem E C R} {L : List (Ev E (Access X V b.AMd))}
    (h : Reach (b.prog p pick) po (b.initCfg c₀) L k) (hP : b.Pre L)
    {i : Tid} {th : Thr b.TSt b.LMem E C R} {c : C} (hi : k.get i = some th) (hc : th.status = .run c)
    {β : Type} (q : Q β) :
    ∃ ch, b.choose L i q ch ∧ ∀ v m', b.run (b.D.dec q ch) k.mem.mem = .ok (v, m') →
      b.Pre (L ++ b.evs i (b.D.dec q ch) k.mem.mem v m') := by
  have hr := reaches_of_reach h
  obtain ⟨ch, hch⟩ := hb.choose_nonempty L _ hr i q hP (notJoined_of_reach hthr h hi hc)
  exact ⟨ch, hch, fun v m' hrun => hb.choose_sound L _ hr i q ch v m' hP hch hrun⟩

/-! ## A truncation-exact binding is lawful under the whole-run judgement -/

omit [DecidableEq X] [ModeClass Md] in
/-- A one-thread guessing run appends memory events of its thread only. -/
theorem grun_mem {t : Tid} {m m' : b.μ} {H₀ H : List (Ev E (Access X V b.AMd))}
    {tr : List (ReqAns Q)} (h : b.GRun t m H₀ tr m' H) :
    ∃ H₁, H = H₀ ++ H₁ ∧ ∀ e ∈ H₁, e.1 = t ∧ ∃ a, e.2 = .mem a := by
  induction h with
  | nil => exact ⟨[], by simp, by simp⟩
  | @cons m₁ m₂ m₃ H₂ H₃ β q c v tr _ _ ih =>
    obtain ⟨H₁, rfl, h₁⟩ := ih
    refine ⟨tagAccs t (b.acc (b.D.dec q c) m₁ v m₂) ++ H₁, by simp, fun e he => ?_⟩
    rcases List.mem_append.mp he with he | he
    · simp only [tagAccs, List.mem_map] at he
      obtain ⟨a, -, rfl⟩ := he
      exact ⟨rfl, a, rfl⟩
    · exact h₁ e he

/-- The threads a log of one thread's events uses: that thread's, once. -/
theorem nthr_one {P : Type} {k : Nat} : ∀ (L : List (Nat × P)), L ≠ [] → (∀ q ∈ L, q.1 = k) →
    numThr L = k + 1
  | [], h, _ => absurd rfl h
  | [q], _, hk => by simp [numThr, hk q (List.mem_singleton_self _)]
  | q :: q' :: L, _, hk => by
    have ih := nthr_one (q' :: L) (List.cons_ne_nil _ _)
      (fun x hx => hk x (List.mem_cons_of_mem _ hx))
    have hq := hk q (List.mem_cons_self ..)
    simp only [numThr, List.map_cons, List.foldr_cons] at ih ⊢
    rw [ih, hq]; omega

omit [ModeClass Md] in
/-- A label of a pool graph is the label of an event of the log, of its thread. -/
theorem lab_poolGraph_some {P K : Type} [LT K] [DecidableEq K] {lab : P → Option (Lab Md X V O)}
    {src key : P → Option K} {L : List (Nat × P)} {n : Nat} {e : Eid} {l : Lab Md X V O}
    (h : (poolGraph lab src key L n).lab e = some l) : ∃ p ∈ L, p.1 = e.tid ∧ lab p.2 = some l := by
  have hm : l ∈ (labelRun lab L).proj e.tid := by
    unfold Graph.lab at h
    simp only [poolGraph, poolLabels, LabRun.graph, List.getElem?_map] at h
    cases hr : (List.range n)[e.tid]? with
    | none => simp [hr] at h
    | some u =>
      obtain ⟨hlt, hu⟩ := List.getElem?_eq_some_iff.mp hr
      rw [List.getElem_range] at hu
      subst hu
      simp only [hr, Option.map_some, Option.bind_some] at h
      exact List.mem_of_getElem? h
  rw [labelRun_proj] at hm
  obtain ⟨p, hp, hl⟩ := List.mem_filterMap.mp hm
  obtain ⟨hpL, ht⟩ := List.mem_filter.mp hp
  exact ⟨p, hpL, by simpa using ht, hl⟩

omit [ModeClass Md] in
/-- **On one thread, a log consistent as a whole under a truncation-exact model is consistent in
order**: a read's source is never later in its thread (it would close a `po ∪ rf` cycle, which
`pre` rejects), so each prefix of the log is a closed prefix of its graph (`poolGraph_take`),
consistent by truncation-exactness. The empty log is consistent by hypothesis. -/
theorem cons_of_wcons_one (hte : b.model.TruncExact) {t : Tid}
    {H : List (Ev E (Access X V b.AMd))} (hH : ∀ e ∈ H, e.1 = t ∧ ∃ a, e.2 = .mem a)
    (h0 : b.CG b.model.toModel []) (hw : b.WCons H) : b.Cons H := by
  intro n
  by_cases hn : H.take n = []
  · rw [hn]; exact h0
  obtain ⟨hW, hpre, hfin⟩ := hw
  -- the graph of the log and its events: all of thread `b.thr t`, memory events
  have htag : ∀ q ∈ b.mlog H, q.1 = b.thr t := fun q hq => by
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hq
    exact congrArg b.thr (hH e he).1
  have hmem : ∀ e l, (b.graph H).lab e = some l → e.tid = b.thr t ∧ ∃ a, l = b.alab a := by
    intro e l hl
    obtain ⟨q, hq, hqt, hql⟩ := lab_poolGraph_some hl
    obtain ⟨e', he', rfl⟩ := List.mem_map.mp hq
    obtain ⟨-, a, ha⟩ := hH e' he'
    refine ⟨by rw [← hqt]; exact congrArg b.thr (hH e' he').1, a, ?_⟩
    simp only [ha, Binding.plab, PoolEv.labVia, Option.some.injEq] at hql
    exact hql.symm
  have hnotLab : ∀ (a : Access X V b.AMd) (u : Nat), b.alab a ≠ .spawn u ∧ b.alab a ≠ .join u ∧
      b.alab a ≠ .early u ∧ ∀ n, b.alab a ≠ .arrive u n := by
    intro a u; cases a <;> simp [Binding.alab, Access.lab, Lab.mapMd]
  have hnotPool : ∀ e u, (b.graph H).lab e ≠ some (.spawn u) ∧ (b.graph H).lab e ≠ some (.join u) := by
    intro e u
    refine ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨-, a, ha⟩ := hmem e _ h; exact (hnotLab a u).1 ha.symm
    · obtain ⟨-, a, ha⟩ := hmem e _ h; exact (hnotLab a u).2.1 ha.symm
  have hnotEarly : ∀ e u, (b.graph H).lab e ≠ some (.early u) := fun e u h => by
    obtain ⟨-, a, ha⟩ := hmem e _ h; exact (hnotLab a u).2.2.1 ha.symm
  have hnotArr : ∀ e u n, (b.graph H).lab e ≠ some (.arrive u n) := fun e u n h => by
    obtain ⟨-, a, ha⟩ := hmem e _ h; exact (hnotLab a u).2.2.2 n ha.symm
  have hnotDrop : ∀ e u n, (b.graph H).lab e ≠ some (.drop u n .sync) := fun e u n h => by
    obtain ⟨-, a, ha⟩ := hmem e _ h; cases a <;> simp [Binding.alab, Access.lab, Lab.mapMd] at ha
  -- a read's source comes before it
  have hsrc : ∀ r w, (b.graph H).rf r = some w → w.tid = r.tid ∧ w.idx < r.idx := by
    intro r w hrw
    obtain ⟨⟨lr, hlr, -⟩, ⟨lw, hlw, -⟩, -⟩ := hW.rf_dom r w hrw
    have hrt := (hmem r lr hlr).1
    have hwt := (hmem w lw hlw).1
    have htid : w.tid = r.tid := by rw [hrt, hwt]
    refine ⟨htid, Nat.lt_of_not_le fun hle => ?_⟩
    have hac := hte.porf.porf _ hW hpre
    have hrfE : (b.graph H).porf w r := .inr hrw
    rcases Nat.lt_or_eq_of_le hle with hlt | heq
    · have hsb : (b.graph H).porf r w :=
        .inl (.single (Graph.poStep_iff_union.mpr (.inl ⟨htid.symm, hlt, by simp [Graph.mem, hlw]⟩)))
      exact hac r (.tail (.single hsb) hrfE)
    · have : w = r := by cases w; cases r; simp_all
      subst this
      exact hac w (.single hrfE)
  -- the prefix's graph is the restriction
  have hmt : b.mlog (H.take n) = (b.mlog H).take n := List.map_take ..
  have hne : b.mlog (H.take n) ≠ [] := by simpa [Binding.mlog] using hn
  have hn' : numThr (b.mlog (H.take n)) = numThr (b.mlog H) := by
    rw [nthr_one _ hne (fun q hq => htag q (by rw [hmt] at hq; exact List.mem_of_mem_take hq)),
      nthr_one _ (fun h => hne (by rw [hmt, h]; simp)) htag]
  obtain ⟨c, hc⟩ : ∃ c, c = labCount b.plab ((b.mlog H).take n) := ⟨_, rfl⟩
  have hrfc : (b.graph H).RfClosed c := by
    intro r w hrw hr
    obtain ⟨ht, hlt⟩ := hsrc r w hrw
    rw [ht]; omega
  have hpc : (b.graph H).PorfClosed c := by
    intro a b' hab hb
    rcases Or.imp_left Graph.poStep_iff_union.mp hab with ((⟨ht, hlt, -⟩ | ⟨hl, -⟩ | ⟨hl, -⟩ |
      ⟨u, hl, -⟩ | (⟨u, hl, -⟩ | ⟨u, hl, -⟩) | ⟨u, m, ⟨hl, -⟩ | ⟨hl, -⟩⟩) | hrw)
    · rw [ht]; omega
    · exact absurd hl ((hnotPool a _).1)
    · exact absurd hl ((hnotPool b' _).2)
    · exact absurd hl ((hnotPool a u).1)
    · exact absurd hl (hnotEarly a u)
    · exact absurd hl ((hnotPool a u).2)
    · exact absurd hl (hnotArr a u m)
    · exact absurd hl (hnotDrop a u m)
    · exact hrfc b' a hrw hb
  have hg : b.graph (H.take n) = (b.graph H).restrict c := by
    unfold Binding.graph
    rw [hn', hmt, hc]
    exact poolGraph_take b.plab n hW (by rw [← hc]; exact hrfc)
  refine ⟨?_, ?_, ?_⟩ <;> rw [hg]
  · exact hW.restrict hrfc
  · exact b.model.pre_restrict _ c hW hpc hpre
  · exact hte.fin_restrict _ c hW hpc hfin

omit [ModeClass Md] in
/-- **A lawful binding is lawful under the whole-run judgement**: on one thread the two judgements
agree for its truncation-exact model (`cons_of_wcons_one`), and the decoder's obligations are the
same. The in-order theory is the special case. -/
instance Lawful.lawfulW [hb : b.Lawful] : b.LawfulW := by
  have h0 : b.CG b.model.toModel [] := by
    obtain ⟨m, H, hr, hc⟩ := (hb.one_thread []).mp ⟨_, .nil _⟩
    cases hr
    exact hc 0
  have conv : ∀ {tr m H}, b.GRun .root b.init [] tr m H → (b.WCons H ↔ b.Cons H) := by
    intro tr m H hr
    obtain ⟨H₁, rfl, h₁⟩ := grun_mem hr
    exact ⟨cons_of_wcons_one hb.trunc_exact (by simpa using h₁) h0, Cons.whole⟩
  exact {
    one_thread := fun tr => by
      rw [hb.one_thread tr]
      exact ⟨fun ⟨m, H, hr, hc⟩ => ⟨m, H, hr, (conv hr).mpr hc⟩,
        fun ⟨m, H, hr, hc⟩ => ⟨m, H, hr, (conv hr).mp hc⟩⟩
    one_thread_err := fun tr {_} q e => by
      rw [hb.one_thread_err tr q e]
      exact ⟨fun ⟨m, H, c, hr, hc, he⟩ => ⟨m, H, c, hr, (conv hr).mpr hc, he⟩,
        fun ⟨m, H, c, hr, hc, he⟩ => ⟨m, H, c, hr, (conv hr).mp hc, he⟩⟩
    err_indep := hb.err_indep
    choose_sound := hb.choose_sound
    choose_nonempty := hb.choose_nonempty
    lab_faithful := hb.lab_faithful
    choose_onto := hb.choose_onto
    wake_ok := hb.wake_ok }

omit [ModeClass Md] in
/-- **Under a truncation-exact model, a binding lawful under the whole-run judgement is lawful**
(the converse of `Lawful.lawfulW`): on one thread the two judgements agree
(`cons_of_wcons_one`), the empty log being consistent by one-thread agreement on no request. -/
theorem LawfulW.lawful (hte : b.model.TruncExact) [hb : b.LawfulW] : b.Lawful := by
  have h0 : b.CG b.model.toModel [] := by
    obtain ⟨m, H, hr, hc⟩ := (hb.one_thread []).mp ⟨_, .nil _⟩
    cases hr
    exact hc
  have conv : ∀ {tr m H}, b.GRun .root b.init [] tr m H → (b.WCons H ↔ b.Cons H) := by
    intro tr m H hr
    obtain ⟨H₁, rfl, h₁⟩ := grun_mem hr
    exact ⟨cons_of_wcons_one hte (by simpa using h₁) h0, Cons.whole⟩
  exact {
    one_thread := fun tr => by
      rw [hb.one_thread tr]
      exact ⟨fun ⟨m, H, hr, hc⟩ => ⟨m, H, hr, (conv hr).mp hc⟩,
        fun ⟨m, H, hr, hc⟩ => ⟨m, H, hr, (conv hr).mpr hc⟩⟩
    one_thread_err := fun tr {_} q e => by
      rw [hb.one_thread_err tr q e]
      exact ⟨fun ⟨m, H, c, hr, hc, he⟩ => ⟨m, H, c, hr, (conv hr).mp hc, he⟩,
        fun ⟨m, H, c, hr, hc, he⟩ => ⟨m, H, c, hr, (conv hr).mpr hc, he⟩⟩
    err_indep := hb.err_indep
    choose_sound := hb.choose_sound
    choose_nonempty := hb.choose_nonempty
    lab_faithful := hb.lab_faithful
    choose_onto := hb.choose_onto
    trunc_exact := hte
    wake_ok := hb.wake_ok }

end Binding

end FVM.Memory.Binding
