import VersoManual
import FVM.Core
import FVM.Libraries.Concurrency.Pool
import FVM.Libraries.Concurrency.PoolLogic
import FVM.Libraries.Concurrency.PoolGraph
import FVM.Libraries.Concurrency.Model
import FVM.Libraries.IEEEFloat
import FVM.Libraries.FrontendKit.Loops
import FVM.Libraries.Memory.WeakModels
import FVM.Libraries.Memory.Races
import FVM.Libraries.Memory.Binding
import FVM.Libraries.SyncObjects
import FVM.Libraries.GpuKit
import FVM.Libraries.OS

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean
open FVM.Memory.WeakModels

set_option pp.rawOnError true
-- The repository wraps Lean at 100 columns; Verso warns from 60 by default.
set_option verso.code.warnLineLength 100

#doc (Manual) "Glossary" =>
%%%
tag := "glossary"
%%%

This glossary says what each term of the manual means, and links to the section that explains it.
An entry opens with what the term applies to when it is a property or a part ("Of a graph model:"),
then gives a short definition, a "Not …" pointer where another term is easily confused with it,
the links, the main declarations and, where the literature names the idea otherwise, its textbook
name; the {ref "credits"}[Credits] chapter gives the sources. Words in _italics_ inside an entry
have entries of their own.

Each term has one meaning in the manual's text; code names, textbook names and a word's ordinary
uses may differ. Where a term could be read in another sense, its entry says which sense is kept,
and the other sense takes a qualified term, such as _memory block_ beside _block_ or _pool
configuration_ beside _configuration_. The symbols `⊑` and `⊥` serve two orders: the order of
definedness, on computations and partial streams (_below_, with the _bottom_); and entailment
on _assertions_, with the least assertion. Some capital letters, such as `F`, `P`, `E` and `G`,
change role from one chapter to another; the text says what each stands for where it uses it.

# A
%%%
tag := "glossary-a"
number := false
htmlSplit := .never
%%%

: above

  Of a depth `k`: at depth `k` or more, inside the _activation_ at depth `k`; a step that lands at a
  depth less than `k` _falls under_ `k`. Of two computations: more defined. See
  {ref "trace-layer-depths-and-requirements"}[Depths and requirements]. Declarations:
  {name}`FVM.TStep.SilentAbove`, {name}`FVM.TStep.DivAbove`, {name}`FVM.TStep.StarAbove`.

: absorb

  Of a step that a _run log_ keeps between two events, by program order and reads-from: they make a
  path from the step's start to its end, or reach whatever follows the step's end from its start,
  or reach the step's end from whatever precedes its start. A cycle through absorbed steps that
  meet the other conditions of {name}`FVM.Memory.Binding.acyclic_union_absorb` gives one of program
  order and reads-from; in a log whose barrier events follow the phases, program order and
  reads-from absorb each pair of events of one barrier in _phase order_. See
  {ref "bindings-from-whole-runs-to-runs-in-order"}[From whole runs to runs in order]. Declarations:
  {name}`FVM.Memory.Binding.Absorbs`, {name}`FVM.Concurrency.Graph.BarChain.absorbs`.

: accepted step by step

  Of a _labelled run_: the graph of each prefix, with reads-from and the coherence order restricted
  to it, passes the _step check_. See {ref "pool-graph-exactness-of-step-checks"}[Exactness of step
  checks]. Declaration: {name}`FVM.Concurrency.LabRun.Stepwise`.

: access

  A read, write, _update_ or fence that an operation performed, with its values and mode; in _access
  policy_, _policed access_ and _threaded access_, a step that makes a _request_. See
  {ref "pool-graph-the-logging-memory"}[The logging memory]. Declarations:
  {name}`FVM.Concurrency.Access`, {name}`FVM.Concurrency.MemEvents`.

: access group

  The events, one per location, of one access covering several locations; the language names each
  event's group through its _access mode_. Several accesses may name one group: _no tearing_ tells
  them apart by their thread and first event too, the _lift over accesses_ by their thread alone.
  See {ref "graphs-and-models-accesses-wider-than-a-location"}[Accesses wider than a location].
  Declarations: {name}`FVM.Concurrency.Lab.agrp`, a label's _untorn_ group;
  {name}`FVM.Concurrency.Lab.aacc`, the access that no tearing compares.

: access log

  The _accesses_ performed so far, oldest first, that the _logging memory_ keeps in its _global
  part_. Not a _run log_. See {ref "pool-graph-the-logging-memory"}[The logging memory].
  Declarations: {name}`FVM.Concurrency.Logged`, {name}`FVM.Concurrency.Logged.delta` (the _hook_).

: access mode

  A programming language's mode of an access, which a _graph model_ reads only through functions of
  the mode: the classifiers of a type class, chiefly whether the access is atomic, releases,
  acquires or is sequentially consistent, whether two modes are _apart_ and whether an access is
  _untorn_; and, for accesses wider than a location, the language's function that gives an access's
  _access group_. See {ref "graphs-and-models-access-modes"}[Access modes]. Declaration:
  {name}`FVM.Concurrency.ModeClass`.

: access policy

  A language's deterministic check of each _policy request_ against its _policy state_ and a value
  read from the memory, before the _handler_ runs it. See
  {ref "memory-layer-access-policies"}[Access policies]. Declarations: {name}`FVM.Memory.Policy`,
  {name}`FVM.Memory.policyStep`.

: activation

  One run of a function, from call to return, whose state is its _frame_. The one at depth `k` is
  _live_ while `k` is at most the _depth_; the one at depth 0 stands for the whole run. See
  {ref "ideas-calls"}[Calls], {ref "machine-layer-frames-and-primitives"}[Frames and primitives] and
  {ref "trace-layer-depths-and-requirements"}[Depths and requirements]. Textbook name: activation of
  a procedure.

: adequacy

  With _primitives that never diverge_, the _machine_ over the _trace base_ is an _event step_'s
  run: a call diverges exactly when its _step sequence_ is infinite. Not _fuel adequacy_. See
  {ref "trace-layer-adequacy-of-the-machine"}[Adequacy of the machine]. Declarations:
  {name}`FVM.SemT.runM_run_eq`, {name}`FVM.SemT.callBig_run_eq`. Textbook name: computational
  adequacy.

: admissible

  Of a property of computations: it passes from the elements of a _chain_ to its _supremum_, so,
  through the empty chain, it holds of the _bottom_. Not _admit_. See
  {ref "background-fixpoint-induction"}[Fixpoint induction]. Declaration:
  {name Lean.Order.admissible}`admissible`. Textbook name: admissible (or inclusive) predicate.

: admissible triple

  A _triple_ that is _admissible_ in its program, so that fixpoint induction can prove it;
  {name}`FVM.PartialWP` makes it so where `divOK` holds. See
  {ref "logic-layer-admissible-triples"}[Admissible triples]. Declaration:
  {name}`FVM.admissible_triple`. Textbook name: Scott-admissible predicate.

: admit

  Of two runs in a _refinement_: the _source_'s admits the _target_'s if it reaches an outcome of
  the class `U` or they _match_. Not _admissible_
  ({ref "choice-layer-refinement-through-loops"}[Refinement through loops]). See
  {ref "choice-layer-matching-runs"}[Matching runs]. Declaration: {name}`FVM.SemM.Admits`.

: affine

  Of ownership in the memory layer: owning `P ∗ Q` gives owning `P`. See
  {ref "memory-layer-ownership"}[Ownership]. Declaration: {name}`FVM.Memory.own_weaken`. Textbook
  name: affine, as opposed to linear, separation logic.

: aggregator module

  A module, or umbrella, that imports its submodules, such as `FVM/Core/Machine.lean`; the build
  takes in only what the roots import. See {ref "maintaining-where-the-code-lives"}[Where the code
  lives].

: agree

  Of two _event steps_ on a set of states: from each, they take the same step, and a step that
  continues stays in the set. See {ref "trace-layer-budgets-on-the-trace-base"}[Budgets on the trace
  base]. Declarations: {name}`FVM.TStep.AgreeOn`, {name}`FVM.TStep.AgreeOn.run_eq`.

: agreed group

  In the _pool logic_, for threads that write one value to the same cells with no order between
  their writes: cells that a thread holding them in full puts in the ghost state, with the value
  `V` and tokens that it receives and may pass on at a spawn. A token holder's step that uses the
  group borrows the cells and leaves each at its old value or at `V`, so a cell that a holder wrote
  holds `V`; a thread holding every token closes the group and gets the cells back. Not the
  _token_ of the lock resource. See {ref "pool-logic-agreed-groups"}[Agreed groups]. Declarations:
  {name}`FVM.Concurrency.AgG`, {name}`FVM.Concurrency.AgV`, {name}`FVM.Concurrency.AgPSpec`.

: agrees with the empty run log

  Of the _pool configuration_ a run starts from: its thread ids form a _spawn tree_ and its joined
  threads have finished. See {ref "pool-graph-reading-the-graph-off-the-keys"}[Reading the graph off
  the keys] and {ref "pool-layer-the-shape-of-a-run-log"}[The shape of a run log]. Declaration:
  {name}`FVM.Concurrency.ShapeInv`.

: ahead, behind

  Of the _meetings_ of a _rendezvous protocol_, for a rendezvous _slot_ in the _pool logic_: behind
  it, the first meetings in the protocol's order, as many as the slot records, up to the last one
  its member arrived at; ahead of it, each later meeting that lists its member, who arrives with the
  slot at the first of them. A slot with a meeting ahead is not over: a thread that holds one
  neither finishes nor blocks on a join, and its member _quits_ only if it _attends_ none of the
  meetings ahead, at a rendezvous without _exit order_. See
  {ref "pool-logic-rendezvous-and-the-meeting-rule"}[Rendezvous and the meeting rule].
  Declarations: {name FVM.Concurrency.RdvProtocol.ahead}`RdvProtocol.ahead`,
  {name FVM.Concurrency.RSlot.pos}`RSlot.pos`, {name FVM.Concurrency.RdvView.Idle}`RdvView.Idle`.

: allocator's synchronisation

  The rule of C and C++ for reusing the storage of their allocation functions, as a reuse rule: of
  two overlapping heap blocks, the thread that allocates one of them reads the other's end, the
  write that marked it gone, before the event that marks the allocation. See
  {ref "sync-objects-the-allocators-synchronisation"}[The allocator's synchronisation].
  Declarations: {name}`FVM.SyncObjects.AllocatorSync`, {name}`FVM.SyncObjects.allocatorRule`.

: allowed set

  The values a choice may take, `Allowed : α → Prop`; a _sound_ _decoder_, landing in it, shows that
  it is not empty. See {ref "choice-layer-soundness-and-completeness-of-a-decoder"}[Soundness and
  completeness of a decoder]. Declarations: {name}`FVM.decode_spec`,
  {name}`FVM.empty_allowed_vacuous`, {name}`FVM.allowed_nonempty`. Textbook name, for an empty set:
  a miracle, which Dijkstra's law of the excluded miracle rules out.

: answered mark

  In the _bookkeeping_ of a thread of a _launch_: the mark that makes its next barrier call, already
  answered, do nothing and clear it. See {ref "gpu-kit-counting-iterations"}[Counting iterations].
  Declarations: {name}`FVM.GpuKit.BarBook.passed`, {name}`FVM.GpuKit.BarBook.pass`,
  {name}`FVM.GpuKit.BarBook.unpass`.

: any-behaviour reading

  Reading a _class of outcomes_, such as _undefined behaviour_, as any _behaviour_: one reached
  under some _resolution of the internal choices_ allows everything; it agrees with reading them as
  ordinary outcomes on _non-trivial specifications_. See {ref "machine-layer-time-travel"}[Time
  travel] and {ref "choice-layer-outcomes-read-as-any-behaviour"}[Outcomes read as any behaviour].
  Declarations: {name}`FVM.BehAny`, {name}`FVM.behAny_iff_exc`, {name}`FVM.SemM.behAny_iff_exc`.
  Textbook name: undefined behaviour as ⊤ (the top of sets of behaviours), "anything may happen".

: apart

  Of two access modes: their accesses do not act atomically together, even when both are atomic. See
  {ref "graphs-and-models-access-modes"}[Access modes]. Declaration:
  {name}`FVM.Concurrency.ModeClass`.

: apart race

  Two accesses to one location, at least one a write, whose modes are _apart_, atomic or not, that
  RC11's _happens-before_ leaves unordered: with the _data race_, the _race_ of _DRF-SC_. See
  {ref "bindings-drf-sc"}[DRF-SC]. Declaration: {name}`FVM.Concurrency.Graph.ApartRace`.

: applies

  Of a _local triple_ at a state: its precondition is owned there alone, at every oracle and
  history, in a memory that meets the invariant. See {ref "memory-layer-a-triple-that-applies"}[A
  triple that applies]. Declarations: {name}`FVM.Memory.Applies`, {name}`FVM.Memory.Applies.toWp`.

: approximation rule

  What a judgement that filters a faulting move's events, as the judge
  {name}`FVM.Concurrency.Judge.unexec` does, must obey: report no less _undefined behaviour_ than
  the definition, so its filters remove only events of the operation that does not execute; and
  invent none, so they keep every event the fault may depend on. No theorem checks either duty: the
  language must ensure both. See {ref "pool-layer-the-events-of-a-faulting-move"}[The events of a
  faulting move].

: arbitrary continuation

  The _post-UB rule_ giving _undefined behaviour_ its meaning: after a fault of error kind
  {name FVM.Memory.ErrKind.ub}`ub`, each later move of the faulting thread ends its step in any way,
  or is one the pool makes for it; a fault of another kind ends the run. See
  {ref "pool-layer-truncation-and-arbitrary-continuation"}[Truncation and arbitrary continuation].
  Declarations: {name FVM.Concurrency.PostUB.arb}`PostUB.arb`, {name}`FVM.Concurrency.ArbStep`,
  {name}`FVM.Concurrency.ArbRun`.

: arrival key

  The language's name for the _dynamic instance_ of a barrier that an arrival reached; at a _strict_
  barrier, a phase's arrivals must carry the same one, and an arrival whose key differs from an
  earlier arrival's in the phase faults. At a _rendezvous_, the key with which arrivals meet: only
  arrivals with one key and one _member list_ share a _meeting_, and at a strict rendezvous an
  arrival whose key differs from a _pending_ arrival's is a _clash_ when their lists share a thread
  that has not quit. Not a memory _key_. See
  {ref "pool-layer-the-barrier-object"}[The barrier object] and
  {ref "pool-layer-the-rendezvous-object"}[The rendezvous object]. Declarations:
  {name}`FVM.Concurrency.BKey`, {name}`FVM.Concurrency.RArr`.

: arrival that synchronises with nothing

  An arrival at a _barrier_ or a _rendezvous_ of _drop kind_
  {name FVM.Concurrency.DropKind.unsync}`unsync`: it only counts toward its _phase_ or _meeting_,
  passing on nothing its thread wrote, as for a language whose arrivals leave the ordering to
  fences. A pool run's graph gives it no barrier edge, only a _causal edge_ to every _leave_ of its
  phase. Whether it waits is a separate option. The conditions under which the library proves the
  _bridge_'s acyclicity exclude it, so a run with one is covered only when the language proves that
  acyclicity itself. See {ref "pool-layer-the-barrier-object"}[The barrier object] and
  {ref "bindings-from-whole-runs-to-runs-in-order"}[From whole runs to runs in order].
  Declarations: {name FVM.Concurrency.ArrOpt.kd}`ArrOpt.kd`, {name}`FVM.Concurrency.Lab.UnsyncPair`.

: assertion

  What a triple asks of a run's start or promises at its end; in a _local triple_, a predicate on
  _resources_ also reading oracles, state and history. See
  {ref "background-triples-and-weakest-preconditions"}[Triples and weakest preconditions] and
  {ref "memory-layer-permissions-and-resources"}[Permissions and resources]. Declarations:
  {name Std.WP.Assertion}`Assertion`, {name}`FVM.Memory.MProp`, {name}`FVM.Memory.SAssn`.

: at every oracle

  At every value of the reader of the _semantic monad_, both _oracles_ together. Not "at every
  internal oracle", over which the _any-behaviour reading_ ranges. See
  {ref "effects-layer-why-the-oracle-is-a-reader"}[Why the oracles are in a reader].

: atom

  A conjunct of a _separating conjunction_, opaque to the _separation tactics_ unless reducible or
  given to `sep_entail`. See {ref "memory-layer-separation-tactics"}[Separation tactics].

: attend, attending member

  Of a member of a _meeting_, under a _rendezvous protocol_: to be among the members that the
  protocol says arrive at it; by default every member does. A listed member that does not attend
  _quits_ the rendezvous before the meeting, which completes without it. The _meeting rule_ and the
  _gather_ read the attending members only, in member order. See
  {ref "pool-logic-rendezvous-and-the-meeting-rule"}[Rendezvous and the meeting rule]. Declaration:
  {name FVM.Concurrency.RdvProtocol.live}`RdvProtocol.live`.

: automaton with data

  An automaton that reads one thread's events and whose states hold data, such as the values the
  thread's reads returned: for each thread, the states its reading starts in, and a step that reads
  one event. It _accepts_ a list of events that some sequence of steps from a start reads. See
  {ref "pool-layer-each-threads-facts-along-every-judged-run"}[Each thread's facts along every
  judged run]. Declarations: {name}`FVM.Concurrency.ThreadAuto`,
  {name}`FVM.Concurrency.ThreadAuto.Reads`, {name}`FVM.Concurrency.ThreadAuto.Accepts`. Textbook
  name: close to a finite-memory automaton, or register automaton, whose data sit in finitely many
  registers.

: axiom gate

  The _gate_ `scripts/axioms.sh`: it loads every module of the core and the libraries, with their
  tests and validation, imported or not, replays every constant through the kernel, fails on a
  constant using an axiom beyond the _standard axioms_, and lists the constants trusted without
  proof (`opaque`, `@[extern]`, `@[implemented_by]`); with `--language`, it gates a language
  package from its `layers.toml`. See
  {ref "maintaining-what-the-build-does-not-catch"}[What the build does not catch].

# B
%%%
tag := "glossary-b"
number := false
htmlSplit := .never
%%%

: back edge

  An _edge_ of a loop step that goes round again; a total _Floyd rule_'s _measure_ decreases on it.
  See {ref "logic-layer-floyd-rules-for-iter"}[Floyd rules for `iter`]. Textbook name: back edge,
  narrower in control-flow graphs: an edge to a dominator, here a _loop-closing jump_.

: bad ends by kind

  Of a pool run, for a _pool program_: a _fault_ whose _error kind_, under the program's _error
  classifier_ and its kinds of the pool's own faults, a termination claim does not allow, every
  kind but {name FVM.Memory.ErrKind.trap}`trap`; and a stop at which some thread has not finished.
  The pool's counterpart of the _error assertion for termination_. See
  {ref "pool-layer-termination-of-pool-runs"}[Termination of pool runs]. Declarations:
  {name}`FVM.Concurrency.Out.BadByKind`, {name}`FVM.Concurrency.Out.badByKind_iff`.

: bad join

  A join of oneself, or a join or _detach_ of a thread not created yet, joined already or detached
  already, or a join of a thread that another thread waits to join too while it has not finished
  ({name}`FVM.Concurrency.JoinFail.pending`): a _fault_ of the error kind the language gives it,
  {name FVM.Memory.ErrKind.ub}`ub` by default, and one that _join permissions_ exclude: a permission
  is held only for another thread that exists and has been neither joined nor detached, and a join
  or a detach consumes it. See {ref "pool-layer-errors-and-their-kinds"}[Errors and their kinds] and
  {ref "pool-logic-join-permissions"}[Join permissions]. Declarations:
  {name}`FVM.Concurrency.Fault`, {name}`FVM.Concurrency.JoinFail`,
  {name}`FVM.Concurrency.PoolKinds`.

: bare local triple

  The memory layer's triple for a language whose whole state is the memory: facts on the _global
  part_ stand apart, and its exception postcondition drops the assertion beside it. See
  {ref "memory-layer-the-program-logic-on-the-bare-state"}[The program logic on the bare state].
  Declarations: {name}`FVM.Memory.LTripleBare`, {name}`FVM.Memory.LTriple.toLTripleBare`.

: bare request

  A _request_ through the memory's _lens_ alone, without the _thread's state_; in threaded _unknown
  code_, it must keep the _joint invariant_ at every thread's state. Not the "bare" of a _bare local
  triple_. See {ref "memory-layer-the-running-threads-state"}[The running thread's state].
  Declarations: {name}`FVM.Memory.KeepsJAll`, {name}`FVM.Memory.ViaRunT`.

: barrier

  A pool object that counts its members in _phases_: each arrives, waiting for the phase to complete
  or not, or drops out for good, counting toward the expected number from the phase it drops in, or
  from the next one if it arrived in that phase; a phase completes when the arrivals and the members
  gone reach the expected number, or, when an arrival of the phase named a count, when the arrivals
  alone reach it, and in either case its _pending count_ is zero. See
  {ref "pool-layer-the-barrier-object"}[The barrier object] and
  {ref "pool-layer-barriers-in-the-pool"}[Barriers in the pool]. Declarations:
  {name}`FVM.Concurrency.Bar`, {name}`FVM.Concurrency.BarReq`, {name}`FVM.Concurrency.Cfg.barMove`.
  Textbook name: with members that drop out, a phaser.

: barrier fault

  A failed operation on a _barrier_ or a _rendezvous_, a _fault_ of the pool's own. The object may
  be missing: an arrival, a drop, a _barrier test_ or a _free_ at a barrier that does not exist or
  was freed, or an arrival or a quit at a rendezvous that does not exist. The operation may break
  membership or order: one by a _member gone_, an arrival not in its _member list_, or a breach of
  _exit order_. Or it may fail a check: a key mismatch or a _clash_ where the object is _strict_, a
  pool stuck at a strict object, a _named count_ that differs from the phase's, or a check that the
  operation asks (an arrival that would complete its phase when it must not, a _pending count_ left
  outside the bound the operation names, an arrival that needs a barrier test of the phase before
  that no test made, or one that must not exceed what its phase expects when the phase's arrivals
  are all in). Each reason has the _error kind_ the language gives it. Not a _bad join_. See
  {ref "pool-layer-errors-and-their-kinds"}[Errors and their kinds] and
  {ref "pool-layer-the-barrier-object"}[The barrier object]. Declarations:
  {name FVM.Concurrency.Fault.bar}`Fault.bar`, {name}`FVM.Concurrency.BarFail`,
  {name}`FVM.Concurrency.ArrOpt`.

: barrier pair

  Of a _run log_ judged by a _binding_: two barrier or rendezvous entries that the graph labels, the
  later one about a thread or an object that the earlier one is about, the earlier before the
  later. The _form along facets_ keeps these pairs alone of the _kept log order_. See
  {ref "bindings-from-whole-runs-to-runs-in-order"}[From whole runs to runs in order]. Declaration:
  {name}`FVM.Memory.Binding.Binding.KeptBar`.

: barrier protocol

  Of a _barrier_, in the _pool logic_: what its creation fixes for the proof: its _slots_, its
  number of _phases_, whether it is strict and its _arrival keys_, the _level_ of each phase, what
  each slot hands in and takes out at each phase, under the _phase rule_, and its _observer
  rights_; for a phase that waits on transactions, also what each slot adds to the _pending count_
  and the phase's _completion rights_. Not the protocols of the _synchronisation objects_. See
  {ref "pool-logic-barriers-and-the-phase-rule"}[Barriers and the phase rule]. Declaration:
  {name}`FVM.Concurrency.BarProtocol`.

: barrier request

  A thread's request of an operation on a _barrier_ or a _rendezvous_, by how its step ends: a
  creation, an arrival, a wait for a _phase_, a drop, a _barrier test_, a _free_, or a rendezvous
  request, which the pool carries as one case of the barrier requests. A _pool request_; not a
  _request_ to a memory model.
  See {ref "pool-layer-moves-and-pool-requests"}[Moves and pool requests] and
  {ref "pool-logic-the-pool-specification"}[The pool specification]. Declarations:
  {name}`FVM.Concurrency.BarReq`, {name FVM.Concurrency.BarReq.rdv}`BarReq.rdv`.

: barrier test

  A thread's request whether a _phase_ of a _barrier_ has completed, which never waits: it selects
  the phase by its number, or by parity, the last phase completed when its parity is the one asked.
  A true answer that selects a completed phase is the thread's _leave_ of that phase; any other
  answer orders nothing. It changes nothing at the barrier but a flag, set by a true test of the
  phase before the current one, that an arrival may need. At a barrier that does not exist or was
  freed it is a _barrier fault_. See {ref "pool-layer-barriers-in-the-pool"}[Barriers in the pool]
  and {ref "pool-logic-barriers-and-the-phase-rule"}[Barriers and the phase rule]. Declarations:
  {name FVM.Concurrency.BarReq.test}`BarReq.test`, {name}`FVM.Concurrency.BarSel`,
  {name FVM.Concurrency.Bar.answer}`Bar.answer`, {name FVM.Concurrency.Bar.tested}`Bar.tested`.

: base

  The innermost monad of a monad built from transformers; it says how runs end and what they record.
  See {ref "background-exception-postconditions"}[Exception postconditions],
  {ref "ideas-what-the-machine-layer-adds"}[What the machine layer adds],
  {ref "machine-layer-the-monad-semb-and-its-base"}[The monad `SemB` and its base],
  {ref "bases-what-a-base-is"}[What a base is] and {ref "bases-choosing-a-base"}[Choosing a base].

: behaviour

  What a run shows: its result or _outcome_, its final state, and what the _base_ recorded; under a
  _binding_, a run the binding's judgement accepts, with what it does: goes on, has undefined
  behaviour, ends in a fault, or ends in the error of a _race_ or a _flag_. See
  {ref "machine-layer-time-travel"}[Time travel] and
  {ref "bindings-behaviours-and-data-races"}[Behaviours and data races]. Declaration, under a
  binding: {name}`FVM.Memory.Binding.Binding.Behaves`. Textbook name: behaviour; CompCert's kinds
  (terminates, diverges, reacts, goes wrong) correspond to FVM's
  {ref "trace-layer-three-kinds-of-run"}[Three kinds of run].

: behaviour set

  The _behaviours_ of a program in the _any-behaviour reading_, under one _environment oracle_ from
  one state, internal _counters_ forgotten. A _refinement_ with equality up to internal counters
  gives inclusion; the converse needs a _relocatable_ source. See
  {ref "choice-layer-outcomes-read-as-any-behaviour"}[Outcomes read as any behaviour]. Declarations:
  {name}`FVM.SemM.Beh`, {name}`FVM.SemM.behAny`, {name}`FVM.SemM.beh_of_refines`,
  {name}`FVM.SemM.refines_of_beh`. Textbook name: the behaviours of a program, in CompCert.

: `bekic`

  The theorem that solving two recursive equations one unknown at a time gives the least solution;
  no layer uses it. See {ref "iteration-layer-solving-one-loop-at-a-time"}[Solving one loop at a
  time]. Declarations: {name}`FVM.bekic`, {name}`FVM.bekic_subst`. Textbook name: Bekić's lemma, or
  Bekić's identity.

: below

  Of two computations: `x ⊑ y`, read "`x` is at most as defined as `y`": where `x` gives a result,
  `y` gives the same one, and `y` may give one where `x` gives none. Of two _possibly infinite
  graphs_, in their order of definedness: each thread's stream extends, with known relations kept
  ({ref "graphs-and-models-infinite-graphs"}[Infinite graphs]). See
  {ref "background-computations-ordered-by-definedness"}[Computations ordered by definedness].
  Declaration: {name Lean.Order.PartialOrder}`PartialOrder`. Textbook name: information order, or
  approximation order.

: big step

  The semantics in which a call means the callee's whole run: set up its frame, then run the _frame
  loop_, answering calls likewise; it equals the _machine_. See {ref "ideas-calls"}[Calls] and
  {ref "machine-layer-the-big-step-as-a-least-fixpoint"}[The big step as a least fixpoint].
  Declaration: {name}`FVM.callBig`. Textbook name: big-step (natural) semantics, or monadic
  denotational semantics.

: big-step frame step

  One round of the _frame loop_: run a _frame's step_, answering a call request by a given meaning
  of calls and resuming the _suspended frame_. See {ref "ideas-calls"}[Calls] and
  {ref "machine-layer-the-big-step-as-a-least-fixpoint"}[The big step as a least fixpoint].
  Declaration: {name}`FVM.bigStep`.

: big-step meaning of a configuration

  What the _big step_ makes of a _configuration_: run the current activation, then resume each
  _suspended frame_; the machine equals it. See
  {ref "machine-layer-why-the-machine-equals-the-big-step"}[Why the machine equals the big step].
  Declaration: {name}`FVM.denM`.

: `BindAdm`

  The type class making `x >>= k ⊑ c` _admissible_ in `x`, for fixpoint induction on a loop followed
  by code. See {ref "base-layer-what-fvm-asks-of-a-monad"}[What FVM asks of a monad]. Declaration:
  {name}`FVM.BindAdm`.

: binding

  Of a programming language to a _graph model_: judging its runs by the model, from the events its
  steps log and each read's _source write_; in the library Bindings, the structure that does it,
  with a _guessing memory_, a _sequential memory_, the model and a _race rule_. See
  {ref "graphs-and-models-graph-models"}[Graph models],
  {ref "pool-graph-judging-runs-by-a-graph-model"}[Judging runs by a graph model] and
  {ref "bindings-what-a-binding-is"}[What a binding is]. Declarations:
  {name}`FVM.Memory.Binding.Binding`, {name}`FVM.Memory.Binding.Binding.Lawful`.

: births

  Of an _automaton with data_: the tag that a state has given a thread, which every later step
  keeps, and the tag that a start carries. With births, the _run lemma_ gives each thread one
  reading, and ties the start of each thread the run creates to the tag its parent's reading gave
  it. See {ref "pool-layer-each-threads-facts-along-every-judged-run"}[Each thread's facts along
  every judged run]. Declarations: {name}`FVM.Concurrency.ThreadAuto.Births`,
  {name}`FVM.Concurrency.ThreadAuto.Births.Follows`, {name}`FVM.Concurrency.RunJ.births`.

: blind program

  A _pool program_ whose steps do not read the shared memory: from any two memories, a step emits
  the same events and ends alike up to the memory, waiting only on constant predicates. Not _blind
  to the memory_: it may write. See {ref "pool-layer-blind-programs"}[Blind programs]. Declaration:
  {name}`FVM.Concurrency.Prog.Blind`.

: blind to the memory

  Of a step and a _lens_: on every run that ends, it neither reads nor changes the memory. Not a
  _blind program_. See {ref "memory-layer-unknown-code"}[Unknown code]. Declaration:
  {name}`FVM.Memory.MemBlind`.

: block

  A loop-free program of _commands_ that ends with a _control decision_; from a state, a _step
  function_. Not a _memory block_. See {ref "ideas-blocks"}[Blocks].

: block function

  The function from a _label_ and its arguments to the _block_ entered there: a _control-flow graph_
  as one function. See {ref "ideas-control-flow-graphs"}[Control-flow graphs]. Declaration:
  {name}`FVM.runBM`, which runs it.

: block loop

  The loop of the _block step_; by the _compression equation_, the _big step_ runs it after setting
  up the callee's frame. See {ref "machine-layer-path-compression-and-the-proof-pipeline"}[Path
  compression and the proof pipeline]. Declarations: {name}`FVM.iter_bigStep_eq_block`,
  {name}`FVM.callBig_block`.

: block monad

  `BM Label Args m := ExceptT (Label × Args) m`, in which a _control-flow graph_'s blocks run, a
  _jump_ throwing its target. See {ref "ideas-control-flow-graphs"}[Control-flow graphs].
  Declarations: {name}`FVM.BM`, {name}`FVM.jump`.

: block step

  One step of a function at block granularity: run the rest of the current block, its calls inline
  as the callees' meanings. See {ref "machine-layer-path-compression-and-the-proof-pipeline"}[Path
  compression and the proof pipeline] and {ref "machine-layer-the-proof-pipeline-end-to-end"}[The
  proof pipeline, end to end]. Declarations: {name}`FVM.blockStep`, a run in the _block monad_ read
  as one block step, and {name}`FVM.runBM`, which repeats it.

: body

  The right-hand side of a recursive definition, as a map from a candidate for the recursive call.
  Written `F`, which elsewhere names a _frame semantics_. See
  {ref "background-a-loop-as-a-least-fixpoint"}[A loop as a least fixpoint] and
  {ref "logic-layer-contracts-of-recursive-functions"}[Contracts of recursive functions]. Textbook
  name: the functional.

: body view

  A proof of a _local triple_ as a _plain triple_ over the whole state, beside an arbitrary
  _assertion_ held fixed, the owned memory one hypothesis: the body's state, whose _atoms_ are a
  literal list. Not the _body_ of a recursive definition. See {ref "memory-layer-the-body-view"}[The
  body view]. Declarations: {name}`FVM.Memory.Body`, {name}`FVM.Memory.LTriple.ofBody`,
  {name}`FVM.Memory.LTriple.bodySpecAt`.

: body walk

  The walker of the _body view_: backward rules only, each applied once, with no search and no
  solver; what no rule closes is a _verification condition_. Not _`lvcgen`_. See
  {ref "memory-layer-the-body-view"}[The body view]. Declarations:
  {name}`FVM.Memory.BodyWalk.start`, {name}`FVM.Memory.BodyWalk.Config.make`.

: bookkeeping

  What the control of a thread of a _launch_ records: the ids of its barriers and _rendezvous_, its
  activations' _iteration counts_ and its _answered mark_. See
  {ref "gpu-kit-counting-iterations"}[Counting iterations]. Declaration: {name}`FVM.GpuKit.BarBook`.

: bookkeeping access

  An access that a language emits to encode an order of its model at a location that the program
  cannot name, such as a write of one reserved location by each sequentially consistent fence; its
  _access mode_ marks it, so that a race rule and a model's relations can leave it out. Not
  _bookkeeping_. See {ref "graphs-and-models-accesses-outside-coherence"}[Accesses outside
  coherence]. Declarations: {name}`FVM.Concurrency.ModeClass.bookkeeping`,
  {name}`FVM.Concurrency.RE.programEvents`.

: bottom

  The least computation, {name Lean.Order.bot}`⊥`, the _supremum_ of the empty _chain_: the least
  _divergence_, which over the _trace base_ has no event. Not the least _assertion_, also `⊥`. See
  {ref "background-chains-and-the-bottom"}[Chains and the bottom].

: bound

  Of an expression of the _relational language_ at a new event: whether its edges leave the event
  for nowhere (_sink_), only itself (loop), or anywhere (none). See
  {ref "graphs-and-models-extension-by-a-sink"}[Extension by a sink]. Declarations:
  {name}`FVM.Concurrency.Leaving`, {name}`FVM.Concurrency.RE.Leaves`.

: bounded check

  Running or proving a loop's _unrolling_ instead of the loop: what it reaches, the loop reaches.
  See {ref "machine-layer-bounded-checks"}[Bounded checks]. Declarations:
  {name}`FVM.SemB.bounded_bug_real`, {name}`FVM.SemB.bounded_sound`. Textbook name: bounded model
  checking.

: bridge

  In the library {ref "bindings"}[Bindings]: the theorems that a log consistent as a whole has a
  re-ordering consistent in order that is again a run's log, so that the whole-run judgement and the
  judgement in order report the same undefined behaviour. For runs with barriers or rendezvous it
  has three forms, the _kept-log form_, the _form along facets_ and a form for runs that create
  their barriers, which also keeps the _order across a creation_; the pool's runs are not proved to
  meet their conditions, so for programs with barriers or rendezvous the two judgements are not
  proved to agree. See {ref "bindings-from-whole-runs-to-runs-in-order"}[From whole runs to runs in
  order]. Declarations: {name}`FVM.Memory.Binding.Binding.prefixReachable_whole`,
  {name}`FVM.Memory.Binding.Binding.reports_stop_whole_iff_of`,
  {name}`FVM.Memory.Binding.Binding.stopMoves_prefixReachable_bar`.

: budget

  The most of a resource that a run may use, beyond which it stops with an _overflow_: a _setting_,
  checked at each _charge_, as in {name FVM.FrameSem.init}`init`. See
  {ref "machine-layer-budgets-and-cuts"}[Budgets] (machine layer) and
  {ref "effects-layer-budgets"}[Budgets] (effects layer). Declaration: {name}`FVM.SemM.BudgetRel`.

: budget completeness

  An unbounded run within the _budget_ throughout, or at its end when no unbounded step lowers the
  _high-water mark_, is the run under the budget. See
  {ref "machine-layer-budget-soundness-and-completeness"}[Budget soundness and completeness] and
  {ref "effects-layer-budgets-at-every-oracle"}[Budgets at every oracle]. Declarations:
  {name}`FVM.SemM.BudgetRel.callBig_complete`, {name}`FVM.SemM.RunWithin`.

: budget soundness

  A run under the _budget_ that does not end in an _overflow_ is the unbounded run; one that
  overflows follows it until then. See
  {ref "machine-layer-budget-soundness-and-completeness"}[Budget soundness and completeness] and
  {ref "effects-layer-budgets-at-every-oracle"}[Budgets at every oracle]. Declarations:
  {name}`FVM.SemM.BudgetRel.callBig_sound`, {name}`FVM.SemM.BudgetRel.callBig_cases`.

: built

  Of an _execution graph_ under a _graph model_: reached from the empty graph one event at a time,
  each after its _program order_ and _reads-from_ predecessors, every graph on the way well-formed
  and _consistent_. See {ref "graphs-and-models-closed-prefixes-and-the-construction"}[Closed
  prefixes and the construction]. Declaration: {name}`FVM.Concurrency.Built`.

: bundle

  The conditions that one way of judging a language's runs, _judged in order_ or _judged on whole
  runs_, asks of its _split model_, such as extension by a _sink_; judged in order adds
  _truncation-exact_. See {ref "graphs-and-models-graph-models"}[Graph models],
  {ref "graphs-and-models-how-the-parts-fit"}[How the parts fit] and
  {ref "graphs-and-models-using-graphs-and-models"}[Using graphs and models]. Declarations:
  {name}`FVM.Concurrency.SplitModel.FitW`, {name}`FVM.Concurrency.SplitModel.Fit`.

: byte binding

  The library Bindings' _binding_ of SC, RC11 and _coherence-only_ to a memory of bytes: an access
  is one event per byte, whose mode keeps the access's mode, group, location and the byte's index.
  See {ref "bindings-byte-bindings"}[Byte bindings]. Declarations:
  {name}`FVM.Memory.Binding.byteBind`, {name}`FVM.Memory.Binding.ByteMode`.

# C
%%%
tag := "glossary-c"
number := false
htmlSplit := .never
%%%

: call

  A value naming a callee and its arguments, a call description. See
  {ref "machine-layer-frames-and-primitives"}[Frames and primitives]. Also, in the _per-activation
  rule_, a step from an _own state_ to depth `k + 1`. See
  {ref "trace-layer-the-per-activation-rule"}[The per-activation rule].

: call premise

  The premise {name FVM.TStep.ActivationPremises.call}`call` of the _per-activation rule_: the
  caller is _excused_ wherever the callee of a _call_ from an invariant own state is _silent forever
  above_ its depth. See {ref "trace-layer-the-per-activation-rule"}[The per-activation rule].
  Declarations: {name}`FVM.TStep.ActivationPremises`, {name}`FVM.TStep.callee_exempt`,
  {name}`FVM.TStep.callee_not_silentAbove`, {name}`FVM.TStep.callee_frameOK_transitive`.

: causal axiom

  Of a _graph model_ in the _relational language_: the axiom `irrefl (cau ; (po ∪ rf ∪ cau)*)`,
  which forbids a cycle of _program order_, reads-from and _causal edges_ through a causal edge,
  such as a read that takes a write every run makes after it. It forbids no cycle of program order
  and reads-from alone, and holds on a graph with no causal edge. Not a _main axiom_: it puts the
  causal edges in no order of the model. Every model of the libraries carries it, last among its
  axioms. See {ref "graphs-and-models-the-causal-order"}[The causal order].
  Declarations: {name}`FVM.Concurrency.Cat.causalAx`,
  {name}`FVM.Concurrency.Graph.acyclic_porfc_of`.

: causal edge

  Of an _execution graph_: an edge of the _causal order_, an order every run puts on two events
  that carries no visibility: from an _unordered spawn_ of a thread to its events and to a join of
  it, from a join that found the thread absent to its unordered spawn, from a spawn of a thread to a
  _detach_ of it, from a detach to a failed join or detach that found the thread detached, from an
  unsynchronised arrival to the leaves of its phase, and from an unsynchronised drop to the leaves
  of the first phase it counts in. Not _program order_: no happens-before contains it. See
  {ref "graphs-and-models-the-causal-order"}[The causal order]. Declarations:
  {name}`FVM.Concurrency.Lab.cauEdge`, {name}`FVM.Concurrency.Graph.cau`,
  {name}`FVM.Concurrency.RE.cau`.

: causal order

  Of an _execution graph_: the order its _causal edges_ give, the run's order on the events that
  order nothing in _program order_, with no visibility. A model reads it only through the _causal
  axiom_, together with program order and reads-from. Not the _common-thread order_, which a
  _common-thread re-ordering_ keeps. See {ref "graphs-and-models-the-causal-order"}[The causal
  order]. Declarations: {name}`FVM.Concurrency.Graph.cau`, {name}`FVM.Concurrency.Graph.porfc`.

: cell

  An item of a _memory model_'s state, in one _memory block_. See
  {ref "memory-layer-memory-models"}[Memory models]. Declaration: {name}`FVM.Memory.MemModel.cell?`.

: certificate

  A fact about a program that a _front end_ computes, unproved, and its _well-formedness checker_
  tests. See the front-end toolkit's {ref "frontend-kit-a-front-end-and-its-checker"}[What a
  language supplies].

: chain

  A set of computations any two of which are comparable: one is _below_ the other. See
  {ref "background-chains-and-the-bottom"}[Chains and the bottom]. Declaration:
  {name Lean.Order.chain}`chain`.

: chain-complete order

  An order in which every _chain_ has a _supremum_. See
  {ref "background-chains-and-the-bottom"}[Chains and the bottom]. Declaration:
  {name Lean.Order.CCPO}`CCPO`. Textbook name: CCPO, chain-complete partial order.

: charge

  A place where a primitive uses a _budget_'s resource and checks the budget. See
  {ref "machine-layer-a-budget-as-a-parameter"}[A budget as a parameter] and
  {ref "effects-layer-one-computation-under-two-budgets"}[One computation under two budgets].
  Declarations: {name}`FVM.SemM.BudgetRel`, {name}`FVM.SemM.BudgetRel.bind`.

: choice among computations

  A command that runs one of several computations by an _oracle_'s answer. Not a _decoded choice_.
  See {ref "choice-layer-decoded-choices"}[Decoded choices]. Declarations: {name}`FVM.either`,
  {name}`FVM.chooseDef`, {name}`FVM.either_spec`, {name}`FVM.chooseDef_spec`.

: citation

  A comment's pointer to this manual, `(docs: <chapter>, "<section>")`, which `scripts/citations.py`
  checks. See {ref "maintaining-docstrings-and-citations"}[Docstrings and citations].

: clash

  At a strict _rendezvous_: an arrival whose _member list_ or _arrival key_ differs from that of a
  _pending_ arrival while the two lists share a thread that has not _quit_; a _fault_. Lists that
  share only threads that have quit do not clash. The _rendezvous protocol_ of a strict rendezvous
  asks every two of its member lists that share a thread _known gone_ at neither to _nest_, which
  excludes a clash. See {ref "pool-layer-the-rendezvous-object"}[The rendezvous object] and
  {ref "pool-logic-rendezvous-and-the-meeting-rule"}[Rendezvous and the meeting rule]. Declarations:
  {name FVM.Concurrency.Rdv.clash}`Rdv.clash`,
  {name FVM.Concurrency.BarFail.diverge}`BarFail.diverge`.

: class of outcomes

  The _outcomes_ that a predicate such as `isUB` picks, for instance _undefined behaviour_; the
  _any-behaviour reading_ applies to them. Not a _type class_. See
  {ref "machine-layer-time-travel"}[Time travel] and
  {ref "choice-layer-outcomes-read-as-any-behaviour"}[Outcomes read as any behaviour]. Declarations:
  {name}`FVM.SemB.ReachesUB`, {name}`FVM.SemM.isUB`.

: classifier

  A test of the states of a _nested loop_ that stay in the inner loop. Not an _error classifier_.
  See {ref "iteration-layer-nested-and-flat-loops"}[Nested and flat loops]. Declaration:
  {name}`FVM.tagBy`.

: clock

  In the races library's clock pass: a thread's count of the accesses and ordering operations of
  each thread it has seen. See {ref "races-how-the-pass-works"}[How it works]. Declaration:
  {name}`FVM.Memory.Races.VClock`. Textbook name: vector clock.

: closed prefix

  Of an _execution graph_: an initial segment of each thread, closed under program-order and
  _reads-from_ predecessors. See
  {ref "graphs-and-models-closed-prefixes-and-the-construction"}[Closed prefixes and the
  construction]. Declaration: {name}`FVM.Concurrency.Graph.PorfClosed`.

: closed property

  A property of the _semantic monad_'s computations that holds of `pure` and passes through bind.
  See {ref "effects-layer-closed-properties"}[Closed properties]. Declarations:
  {name}`FVM.SemM.Closed`, {name}`FVM.SemM.Both`, {name}`FVM.SemM.Guard`, {name}`FVM.Fixes`,
  {name}`FVM.TickRead`.

: closure kit

  The properties that a language proves of all its definitions, with their rules for the _walker_.
  See {ref "effects-layer-the-closure-kit"}[The closure kit]. Declarations: {name}`FVM.SemM.Closed`,
  {name}`FVM.SemM.NoDiv`, {name}`FVM.SemM.NoThrowAt`, {name}`FVM.Fixes`.

: code

  Of a thread id: its number in the graph of a pool run, distinct for distinct ids. See
  {ref "pool-graph-reading-the-graph-off-the-keys"}[Reading the graph off the keys]. Declarations:
  {name}`FVM.Concurrency.Tid.enc`, {name}`FVM.Concurrency.Tid.dec`.

: codiagonal law

  A loop around a loop equals the flat loop that treats both "go round again" exits alike. See
  {ref "iteration-layer-nested-and-flat-loops"}[Nested and flat loops]. Declaration:
  {name}`FVM.iter_codiagonal`. Textbook name: codiagonal, a law of Elgot iteration (the
  double-dagger identity).

: coherence

  The laws of a _memory model_ that relate _cells_ to the _records_ of their _memory blocks_. See
  {ref "memory-layer-the-laws"}[The laws]. Declaration: {name}`FVM.Memory.CoherentMemModel`.

: coherence axiom

  Of a _graph model_ in the _relational language_: an axiom that constrains the accesses to each
  location through the communication edges between them, such as `irrefl (hb ; eco?)`. SC's one
  coherence axiom is _update atomicity_. Not a _main axiom_. See
  {ref "graphs-and-models-models-in-a-relational-language"}[Models in a relational language].

: coherence-immediate predecessor

  Of a write: the write just before it in the _coherence order_ at its location. See
  {ref "bindings-drf-sc"}[DRF-SC]. Declaration: {name}`FVM.Concurrency.Graph.CoImm`.

: coherence key

  The key in a write's mode by which the graph of a pool run orders the writes at each location. Not
  a _key_. See {ref "pool-graph-reading-the-graph-off-the-keys"}[Reading the graph off the keys].
  Declarations: {name}`FVM.Concurrency.keyAt`, {name}`FVM.Concurrency.poolGraph`.

: coherence-only

  _RC11_ without its axiom against cycles of _program order_ and _reads-from_; it accepts the
  relaxed _crossed reads_. See {ref "graph-models-rc11-and-coherence-only"}[RC11 and
  coherence-only]. Declaration: {name}`FVM.Memory.WeakModels.Coh.cat`.

: coherence order

  Of an _execution graph_: for each location, the order in which its writes take effect. Not
  _coherence_. See {ref "graphs-and-models-events-and-graphs"}[Events and graphs]. Textbook name:
  the modification order.

: coherent

  Of an _access mode_: its accesses take part in coherence, as every mode's do by default. The
  accesses of a mode that is not are outside coherence: a model that filters coherence reads
  _reads-from_, the _coherence order_ and _from-reads_ in its coherence axioms only between coherent
  events, and two axioms over _happens-before_ say what a read may see. Not _coherence_. See
  {ref "graphs-and-models-accesses-outside-coherence"}[Accesses outside coherence]. Declarations:
  {name}`FVM.Concurrency.ModeClass.coherent`, {name}`FVM.Concurrency.RE.coherentOn`,
  {name}`FVM.Concurrency.Cat.visibilityAxioms`.

: coinductive

  Of a definition: it gives an infinite object or a property by how it unfolds (Lean's keyword
  `coinductive`). See {ref "bases-why-a-divergence-keeps-its-partial-trace"}[Why a divergence keeps
  its partial trace] and {ref "trace-layer-event-steps"}[Event steps]. Declarations:
  {name}`FVM.TStep.Diverges`, {name}`FVM.TStep.SilentForever`, {name}`FVM.TStep.SilentAbove`,
  {name}`FVM.TStep.DivAbove`.

: command

  A single action `x : m α` in the language's monad `m`. See {ref "ideas-commands"}[Commands].

: common-thread order

  Of a _run log_: the log order of every two events about a common thread or object, an event
  being about the thread that emitted it and about the thread or object it names, as a spawn, a
  join, a detach, a barrier or a rendezvous event does; a stuck pool's fault and a join that fails
  for another _pending_ join are about every thread and object. A _common-thread re-ordering_
  keeps it; a _facet re-ordering_ may move a thread's own events across a detach of it by another
  thread. Not the _causal order_ of an _execution graph_. See
  {ref "pool-layer-common-thread-re-orderings"}[Common-thread re-orderings]. Declarations:
  {name}`FVM.Concurrency.about`, {name}`FVM.Concurrency.SameCommon`.

: common-thread re-ordering

  A _re-interleaving_ of a _run log_ that keeps its _common-thread order_: the events about each
  thread and barrier stay in order. See {ref "pool-layer-common-thread-re-orderings"}[Common-thread
  re-orderings]. Declarations: {name}`FVM.Concurrency.SameCommon`,
  {name}`FVM.Concurrency.SameCommon.swapEq`. Textbook name: trace equivalence (Mazurkiewicz).

: communication

  Of an _execution graph_: its _reads-from_, _coherence order_ and _from-reads_ edges. See
  {ref "graphs-and-models-events-and-graphs"}[Events and graphs].

: communication axiom

  The axiom of _RC11_ and _coherence-only_ that no event _happens before_ itself or before an event
  that precedes it through _communication_ edges. See
  {ref "graph-models-rc11-and-coherence-only"}[RC11 and coherence-only]. Textbook name: the
  coherence axiom.

: compact

  A law of a _result view_: if the _supremum_ of a _chain_ of runs ends, one of the runs already
  does. See {ref "machine-layer-the-monad-semb-and-its-base"}[The monad `SemB` and its base] and
  {ref "machine-layer-fvmmachineview"}[`FVM.Core.Machine.View`]. Declaration:
  {name}`FVM.ResultView.adm_view`. Textbook name: compactness (compact, or finite, elements).

: complete

  Of a _decoder_: onto the _allowed set_. Not _budget completeness_. See
  {ref "choice-layer-soundness-and-completeness-of-a-decoder"}[Soundness and completeness of a
  decoder]. Declarations: {name}`FVM.decode_complete`, {name}`FVM.decode_complete_wp`.

  Also, of a _phase_ of a _barrier_ or a _meeting_ of a _rendezvous_, which completes in the move
  that makes a phase reach its _count_, or each member of a meeting either arrived at it or gone: it
  never reopens, and the threads waiting for it may leave. See
  {ref "pool-layer-the-barrier-object"}[The barrier object] and
  {ref "pool-layer-the-rendezvous-object"}[The rendezvous object]. Declarations:
  {name FVM.Concurrency.Bar.full}`Bar.full`, {name FVM.Concurrency.Rdv.complete}`Rdv.complete`.

: complete lattice

  An order in which every set has a least upper bound and a greatest lower bound. See
  {ref "background-triples-and-weakest-preconditions"}[Triples and weakest preconditions].
  Declaration: {name Lean.Order.CompleteLattice}`CompleteLattice`.

: completion right

  Of a _barrier protocol_, in the _pool logic_: the right to lower a _phase_'s _pending count_ by
  the protocol's amount for it and hand in the protocol's resource for it, spent once by whichever
  thread holds it, a member or not, with an operation on the pending count alone that does not
  wait. The rights of phase `0` go to the barrier's creator at its creation, those of a later phase
  to the holder of the _slot_ that owns them at its arrival at the phase before, or, when that
  arrival does not wait, at its true _barrier test_ of that phase; a thread passes one at a spawn
  as it passes a slot. The slots raise what the rights lower, so a complete phase has every right
  spent. See {ref "pool-logic-pending-counts"}[Pending counts]. Declarations:
  {name FVM.Concurrency.BarProtocol.rights}`BarProtocol.rights`,
  {name FVM.Concurrency.ArrOpt.Completes}`ArrOpt.Completes`,
  {name FVM.Concurrency.BarProtocol.spent_all}`BarProtocol.spent_all`.

: compression equation

  A language's proof that its _big-step frame step_, compressed past mid-block frames, is its _block
  step_. See {ref "machine-layer-path-compression-and-the-proof-pipeline"}[Path compression and the
  proof pipeline]. Declarations: {name}`FVM.comp_eq_of_step`, {name}`FVM.callBig_block`.

: computable bottom

  An element below every computation, hence the _bottom_, that a program can compute with. See
  {ref "iteration-layer-running-a-loop-with-fuel"}[Running a loop with fuel]. Declarations:
  {name}`FVM.Stuck`, {name}`FVM.Stuck.stuck`.

: computed index

  A value that a proof computes from the code, such as a bound on the events a run emits. See
  {ref "effects-layer-a-computed-index"}[A computed index]. Declaration: {name}`FVM.Walk.stepIdx`.

: configuration

  The state of the _machine_: a call, a running frame or a result, above a _stack_ of _suspended
  frames_. Not a _pool configuration_. See {ref "machine-layer-the-machine"}[The machine].
  Declaration: {name}`FVM.MState`. Textbook name: machine state, with call, regular and return
  states.

: congruence

  Of _refinement_: closed under bind, the loop operator and calls, for a _relocatable_ _source_. See
  {ref "choice-layer-congruence"}[Congruence]. Declarations: {name}`FVM.SemM.refines_bind`,
  {name}`FVM.SemM.refines_iter`, {name}`FVM.SemM.refines_callBig`.

: consistent

  Of an _execution graph_ or a run: the _graph model_ or _model of runs_ accepts it. A _judgement
  after undefined behaviour_ _reports_ undefined behaviour when one of the runs it asks about is
  consistent and has a fault of error kind {name FVM.Memory.ErrKind.ub}`ub`. See
  {ref "graphs-and-models-graph-models"}[Graph models] and {ref "pool-layer-models-of-runs"}[Models
  of runs].

: construction theorem

  For a _prefix-closed_ and _porf-acyclic_ _graph model_: the _built_ graphs are exactly the
  well-formed _consistent_ ones. See
  {ref "graphs-and-models-closed-prefixes-and-the-construction"}[Closed prefixes and the
  construction]. Declaration: {name}`FVM.Concurrency.built_iff`.

: consume

  A run consumes the internal _indices_ between its start and final _counters_, one per _internal
  choice_ through {name FVM.choose}`choose`. See
  {ref "choice-layer-the-side-condition-on-the-source"}[The side condition on the source].
  Declaration: {name}`FVM.SemM.Reloc`.

: context

  Of an _owned part_ of a state: the _resource_ with which it composes to the state's _view_. See
  {ref "memory-layer-the-view-and-its-parts"}[The view and its parts]. Declaration:
  {name}`FVM.Memory.InView`. Textbook name: the frame.

: context-synchronising

  Of an event of an instruction set: the instructions after it in its thread are fetched and
  translated anew, in the context that its effects leave, as after an instruction barrier. Not a
  _context_. See {ref "graphs-and-models-events-of-an-instruction-set"}[Events of an instruction
  set]. Declarations: {name}`FVM.Concurrency.ModeClass.contextSynchronising`,
  {name}`FVM.Concurrency.RE.contextSynchronising`.

: continuity

  The property that bind preserves the _suprema_ of _chains_; FVM asks only for its consequence
  {name}`FVM.BindAdm`. See {ref "base-layer-what-fvm-asks-of-a-monad"}[What FVM asks of a monad].
  Textbook name: Scott continuity.

: contract

  A _triple_ for every _call_ of a function, proved once and applied by `vcgen` at every call
  without unfolding the function. See {ref "logic-layer-contracts-of-recursive-functions"}[Contracts
  of recursive functions] and {ref "effects-layer-contracts-at-a-call-site"}[Contracts at a call
  site]. Declarations: {name}`FVM.rec_partial`, {name}`FVM.rec_total`,
  {name}`FVM.rec_partial_ghost`, {name}`FVM.SemM.spec_of_contract`. Textbook names: procedure
  specification (Hoare's rule for recursive procedures); the frame problem, the facts it loses about
  the rest of the state.

: control decision

  The value with which a _block_ ends, saying what happens next. See {ref "ideas-blocks"}[Blocks]
  and {ref "ideas-calls"}[Calls].

: control-flow graph

  A program of _blocks_, each named by a _label_, that end by a _jump_ or a return. See
  {ref "ideas-control-flow-graphs"}[Control-flow graphs]. Declaration: {name}`FVM.runBM`. Textbook
  name: control-flow graph (CFG).

: core

  What every language built on FVM uses: the pipeline and the _layers_ that extend it, up to the
  memory layer; it never imports a _library_. See {ref "core"}[The core].

: count

  Of a _phase_ of a _barrier_: the number it waits for: the number of members the barrier expects,
  which arrivals and _members gone_ reach together, or a _named count_, which arrivals alone reach.
  The phase completes when its count is reached and its _pending count_ is zero. Not a _count of
  creations_, nor the pending count. See {ref "pool-layer-the-barrier-object"}[The barrier object].
  Declarations: {name FVM.Concurrency.Bar.count}`Bar.count`,
  {name FVM.Concurrency.Bar.full}`Bar.full`.

: count of creations

  Of a thread, in the _ghost components_ for _rendezvous_: the number of threads and objects it has
  created, which names its next _creation_, its next child in the _spawn tree_, so that a
  _rendezvous protocol_ can name members not yet spawned. A spawn's triple there holds for that id
  alone. See {ref "pool-logic-rendezvous-and-the-meeting-rule"}[Rendezvous and the meeting rule]
  and {ref "pool-layer-thread-ids"}[Thread ids]. Declarations: {name}`FVM.Concurrency.RdvV`,
  {name}`FVM.Concurrency.Thr.kids`.

: counter

  The next _index_ to read in an _oracle_, kept in the state. See
  {ref "effects-layer-reading-an-oracle-by-index"}[Reading an oracle by index]. Declarations:
  {name}`FVM.Ticks`, {name}`FVM.HasTicks`, {name}`FVM.HasTicks.tick`, {name}`FVM.HasTicks.ticks`,
  {name}`FVM.HasTicks.setTicks`, {name}`FVM.HasTicks.bump`.

: covers

  Of a _reading of the excuse_: the depths at which an _exempt_ activation can _excuse_ a given one.
  See {ref "trace-layer-excuses"}[Excuses]. Declarations: {name}`FVM.Excuse.Covers`,
  {name}`FVM.Excuse.covers_succ`, {name}`FVM.Excuse.direct`, {name}`FVM.Excuse.transitive`.

: covers a footprint

  Of an _owned part_ and a _footprint_: the part holds every item the footprint reads, and in full
  each that it writes. See {ref "memory-layer-coverage-and-the-new-owned-part"}[Coverage and the new
  owned part]. Declaration: {name}`FVM.Memory.Covers`.

: creation

  Of a thread: a thread it spawns, or a barrier or _rendezvous_ it creates, which takes the thread's
  next child id in the _spawn tree_. See {ref "pool-layer-thread-ids"}[Thread ids]. Declarations:
  {name}`FVM.Concurrency.Thr.next`, {name}`FVM.Concurrency.Reach.spawns`.

: crossed reads

  Two threads that each read a location, then write the one the other reads, each read taking the
  other's write. See {ref "graphs-and-models"}[Graphs and models],
  {ref "pool-layer-models-of-runs"}[Models of runs] and
  {ref "pool-layer-after-undefined-behaviour"}[After undefined behaviour]. Textbook name: load
  buffering (LB), a _litmus test_.

: cut

  In the library {ref "ieee-float"}[IEEE floating point], what rounding works on: a significand `m`
  at an exponent `e`, with the accuracy of the bits dropped past it, which describes an exact value:
  `m · 2^e` itself, or a value strictly between it and `(m + 1) · 2^e`, with where it lies against
  the midpoint. The rounding bounds hold for every cut that describes the exact value and only drops
  bits, so an operation has them once its own cut is shown correct. Not a _cut map_ or a _cut
  point_. See {ref "ieee-float-rounding-error"}[How close a rounded value is]. Declarations:
  {name}`FVM.IEEEFloat.Describes`, {name}`FVM.IEEEFloat.roundAcc`. Textbook name: a significand with
  its round and sticky bits.

: cut map

  An assertion at the entry of every block of a _control-flow graph_: the jump component of a
  block's _exception postcondition_. See {ref "logic-layer-jumps-as-exceptions"}[Jumps as
  exceptions] and {ref "machine-layer-the-proof-pipeline-end-to-end"}[The proof pipeline, end to
  end]. Textbook name: Floyd's inductive assertions.

: cut point

  A state where a proof places an assertion, proving each path from one to the next. See
  {ref "iteration-layer-path-compression"}[Path compression]. Textbook name: cut point.

# D
%%%
tag := "glossary-d"
number := false
htmlSplit := .never
%%%

: data race

  Two accesses to one location, at least one a write, not both atomic, that RC11's
  _happens-before_ leaves unordered: with the _apart race_, the _race_ of _DRF-SC_. Measured apart
  from a binding's _race rule_; a rule of C11's shape has exactly these races and the apart races.
  See {ref "bindings-drf-sc"}[DRF-SC]. Declarations:
  {name}`FVM.Concurrency.Graph.Race`, {name}`FVM.Concurrency.Graph.RaceFree`.

: decoded choice

  A command that reads an _oracle_ through {name FVM.choose}`choose` and decodes the answer by a
  _decoder_, such as {name}`FVM.chooseBool`. See {ref "choice-layer-decoded-choices"}[Decoded
  choices]. Declarations: {name}`FVM.decode`, {name}`FVM.decode_eq_map`.

: decoded form

  Of a finite value of a floating-point format, given as a significand and an exponent: written as
  decoding writes it, `p` being the format's precision: a significand less than `2^p`, an exponent
  from the least one to that of the largest finite value, and the significand normal, at least
  `2^(p − 1)`, unless the exponent is the least. A finite result of rounding a _cut_ that only drops
  bits is in this form, and encoding then decoding keeps it. A property of the pair, not of an
  encoding. See {ref "ieee-float-rounding-error"}[How close a rounded value is]. Declarations:
  {name}`FVM.IEEEFloat.Decoded`, {name}`FVM.IEEEFloat.roundAcc_decoded`.

: decoder

  A function from an _oracle_'s answers to a choice's values; _sound_ if it lands in the _allowed
  set_, _complete_ if onto it. See
  {ref "choice-layer-soundness-and-completeness-of-a-decoder"}[Soundness and completeness of a
  decoder]. Declarations: {name}`FVM.decode_spec`, {name}`FVM.decode_complete`,
  {name}`FVM.decode_complete_wp`.

: definition of a language

  The language's reference description, which says which runs have no defined behaviour. See
  {ref "choice-layer-the-strength-of-a-refinement"}[The strength of a refinement] and
  {ref "pool-layer-the-events-of-a-faulting-move"}[The events of a faulting move].

: dependencies

  Of an event: the earlier events of its thread that it depends on, each named by its index among
  that thread's events, a name that a _re-interleaving_ keeps. A _thread-local check_ of the library
  `Concurrency.Pool` checks them; a _graph model_ reads them off each event's _access mode_ through
  a _static relation_. See {ref "pool-layer-threads-in-a-run-log"}[Threads in a run log] and
  {ref "graph-models-rvwmo-an-ordering-model"}[RVWMO, an ordering model]. Declarations:
  {name}`FVM.Concurrency.DepsWf`, {name}`FVM.Concurrency.ModeClass.deps`.

: depth

  The number of frames of a _configuration_ or, on an _event step_, of a state. See
  {ref "machine-layer-the-machine"}[The machine] and
  {ref "trace-layer-depths-and-requirements"}[Depths and requirements]. Declarations:
  {name}`FVM.MState.depth`, {name}`FVM.TStep.UpByOne`.

: descriptor

  Of a process: a slot of its descriptor table that holds an _open file description_, by which the
  process's system calls name the description; closed at an `exec` when marked so. Not a barrier
  _slot_. See {ref "os-the-os-state"}[The OS state]. Declarations: {name}`FVM.OS.Slot`,
  {name}`FVM.OS.State.slots`. Textbook name: a file descriptor.

: detach

  A thread's giving up the right to join a thread, whose end is then nobody's to join: a pool
  request that the detaching thread's next move answers, marking the detached thread; a join of a
  detached thread is a _bad join_. A graph gives it a label with no _program order_ edge of its
  own, and _causal edges_ from its thread's spawn and to a failed join or detach that found the
  thread detached. See
  {ref "pool-layer-waits"}[Waits].
  Declarations: {name}`FVM.Concurrency.Wait.detach`, {name}`FVM.Concurrency.Cfg.detachT`,
  {name}`FVM.Concurrency.PoolEv.detach`, {name}`FVM.Concurrency.Lab.detach`.

: diamond

  Of an _independence_: two independent moves in a row can be made in the other order, and end
  alike; the property that justifies swapping them. For two threads' moves at one _barrier_ whose
  events are independent, the configurations at the end are equal up to the order of the barrier's
  arrivals and _members gone_. See {ref "pool-layer-barrier-operations-that-commute"}[Barrier
  operations that commute]. Declarations: {name FVM.Concurrency.SwapSys.diamond}`SwapSys.diamond`,
  {name}`FVM.Concurrency.Cfg.barMove_indep`.

: discharger

  The tactic, `semwalk (disch := tac)`, for the side goals that no _walker_ rule matches. See
  {ref "effects-layer-walking-a-definition"}[Walking a definition].

: disjoint lenses

  Two _lenses_ such that writing through either leaves what the other reads. See
  {ref "memory-layer-the-running-threads-state"}[The running thread's state]. Declaration:
  {name}`FVM.Memory.LensDisjoint`.

: divergence

  A run that never ends, the _bottom_ over `Option`: neither a value nor an _outcome_. See
  {ref "background-why-divergence-is-the-bottom"}[Why divergence is not an outcome] and
  {ref "bases-the-trace-base-t"}[The trace base `T`]. Textbook name: nontermination.

: divergence postcondition

  The component of an _exception postcondition_ for the runs that the _base_ ends without a value,
  the divergences over `Option`. See {ref "background-exception-postconditions"}[Exception
  postconditions] and {ref "bases-four-divergence-postconditions"}[Four divergence postconditions].
  Declaration: {name}`FVM.DivPost`.

: `divOK`

  The side condition of {name}`FVM.PartialWP` on a precondition and an exception postcondition under
  which triples are _admissible_; instance search computes it one transformer at a time, from the
  base outwards. Over `Option`, the _divergence postcondition_ must hold where the precondition
  does. See {ref "logic-layer-admissible-triples"}[Admissible triples].

: dominate

  In a _control-flow graph_, `a` dominates `b` when every path from the entry to `b` passes through
  `a`. See {ref "frontend-kit-dominators-as-a-certificate"}[Dominators as a certificate].

: DRF-SC

  The guarantee that a program whose SC executions have no _data race_ and no _apart race_, with _SC
  modes_, has no other executions under RC11, so that what is proved of it under SC holds under
  RC11. See {ref "bindings-drf-sc"}[DRF-SC]. Declarations: {name}`FVM.Memory.Binding.drf_scA`,
  {name}`FVM.Memory.Binding.drf_sc_ruleA`. Textbook name: DRF-SC, data-race freedom implies
  sequential consistency.

: drop kind

  Of a drop from a _barrier_, an arrival at one, a spawn, or an arrival at a _rendezvous_ or a
  _quit_ from one: whether it synchronises
  ({name FVM.Concurrency.DropKind.sync}`sync`: a drop as an arrival at the first _phase_ it counts
  in does, an arrival before the phase's leaves, a spawn before the child's events) or not
  ({name FVM.Concurrency.DropKind.unsync}`unsync`: an _unsynchronised drop_, an _arrival that
  synchronises with nothing_, an _unordered spawn_). The pool's events carry it for drops, arrivals,
  spawns and quits, and so do a graph's drop, arrival and spawn labels; a quit orders nothing,
  whatever its kind. See
  {ref "pool-layer-moves-and-pool-requests"}[Moves and pool requests],
  {ref "graphs-and-models-program-order-across-threads"}[Program order across threads] and
  {ref "pool-layer-the-barrier-object"}[The barrier object]. Declaration:
  {name}`FVM.Concurrency.DropKind`. Textbook names: for a _synchronising drop_, C++'s
  `arrive_and_drop` on a `std::barrier`; for an _unsynchronised drop_, a GPU thread's exit or return
  from the kernel.

: dynamic instance

  Of a barrier call in a _GPU kernel_: where and when a thread reached it, as its frames' _sites_
  and the _iteration counts_ of their loops. See {ref "gpu-kit-the-arrival-key"}[The arrival key].
  Declaration: {name}`FVM.GpuKit.flatKey`.

: dynamic relation

  In the _relational language_: _reads-from_, _coherence order_ or _from-reads_; unlike a _static
  relation_, no difference may use one. See
  {ref "graphs-and-models-models-in-a-relational-language"}[Models in a relational language].
  Declaration: {name}`FVM.Concurrency.RE`.

# E
%%%
tag := "glossary-e"
number := false
htmlSplit := .never
%%%

: edge

  A way out of a loop step: a _back edge_ or an _exit_. See
  {ref "logic-layer-floyd-rules-for-iter"}[Floyd rules for `iter`].

: emin, emax

  Of a binary floating-point format: `2^emin` is its least normal magnitude, and its largest
  finite magnitude is less than `2^(emax + 1)`; `emax` is the exponent bias and `emin = 1 − emax`,
  127 and −126 in `binary32`. Lean's {name}`Float.Model.Format.minExponent` is not `emin` but the
  exponent of the least _subnormal number_, `emin − (p − 1)`, `p` the precision: −149 in
  `binary32`. See {ref "ieee-float-encodings-and-values"}[Encodings and values] and
  {ref "ieee-float-rounding-error"}[How close a rounded value is]. Declarations:
  {name}`Float.Model.Format.exponentBias`, {name}`Float.Model.Format.minExponent`.

: end condition

  Of a step, in the _pool logic_ with barriers or _rendezvous_: how it may end. A thread finishes,
  or blocks on a join, only once every _slot_ it holds is over, a barrier slot with its phases over
  and a rendezvous slot with no meeting ahead; no step ends at a wait for a _phase_ or a _meeting_,
  which only the answer to an arrival leads to; and a component covering one kind ends no step at a
  request of the other. See {ref "pool-logic-barriers-and-the-phase-rule"}[Barriers and the phase
  rule], {ref "pool-logic-rendezvous-and-the-meeting-rule"}[Rendezvous and the meeting rule] and
  {ref "pool-logic-barriers-and-rendezvous-together"}[Barriers and rendezvous together].
  Declarations: {name}`FVM.Concurrency.BarEndOk`, {name}`FVM.Concurrency.RdvEndOk`,
  {name}`FVM.Concurrency.SyncEndOk`.

: entry

  What a _fragment_ holds at one item: a _permission_ and a value, or nothing. See
  {ref "memory-layer-fvmmemorysep"}[`FVM.Core.Memory.Sep`]. Declaration: {name}`FVM.Memory.EJoin`.

: entry module

  A module of FVM through which a language imports it: `FVM.Core`, the umbrella of a layer, the root
  module of a library, or one of a few lower modules, such as the trace layer's event steps. Its
  name changes only as a public declaration's does, listed with its replacement by the release that
  changes it; any other module may move without notice. See
  {ref "building-a-language-which-libraries-a-language-picks"}[Which libraries a language picks].

: environment action

  What a step of an _environment frame_ does, decoded from an _environment answer_:
  {name FVM.EnvAct.ret}`ret`, {name FVM.EnvAct.unwind}`unwind`, {name FVM.EnvAct.exit}`exit`,
  {name FVM.EnvAct.abort}`abort`, {name FVM.EnvAct.spin}`spin`,
  {name FVM.EnvAct.callback}`callback`, or, only as _fallback_, {name FVM.EnvAct.none}`none`. See
  {ref "effects-layer-environment-actions"}[Environment actions]. Declarations: {name}`FVM.EnvAct`,
  {name}`FVM.EnvAct.decode`.

: environment answer

  A value from outside the program, read from the _environment oracle_. See
  {ref "effects-layer-internal-choices-and-environment-answers"}[Internal choices and environment
  answers]. Declaration: {name}`FVM.chooseEnv`.

: environment frame

  The _frame_ of a call into code that the semantics does not define; its steps take _environment
  actions_. See {ref "effects-layer-environment-frames"}[Environment frames]. Declarations:
  {name}`FVM.EnvModel.step`, {name}`FVM.EnvModel.resume`.

: environment model

  A language's hooks for its _environment frames_, such as the _fallback_ and _exit processing_. See
  {ref "effects-layer-the-environment-model"}[The environment model]. Declaration:
  {name}`FVM.EnvModel`.

: environment oracle

  The _oracle_ that gives the _environment answers_, shared by the two programs of a _refinement_.
  See {ref "effects-layer-internal-choices-and-environment-answers"}[Internal choices and
  environment answers]. Declaration: {name}`FVM.Orc`.

: equal up to the internal counter

  Of two states: equal but for the internal oracle's _counter_; the generic state relation of a
  _refinement_. See {ref "choice-layer-two-oracles-in-a-refinement"}[Two oracles in a refinement].
  Declaration: {name}`FVM.SemM.IntEqv`.

: erasure

  Forgetting the events of a run that never ends: {name}`FVM.T.erase` into the _log base_
  {name}`FVM.LogBase`, and {name}`FVM.SemM.erase` into {name FVM.LogM}`LogM`. In the _pool_,
  also a _run log_ with its memory events dropped
  ({ref "pool-layer-memory-events-in-the-run"}[Memory events in the run];
  {name}`FVM.Concurrency.eraseMem`). See {ref "bases-erasure-to-the-log-base"}[Erasure to the log
  base] and {ref "effects-layer-the-monad-logm-and-the-erasure"}[The monad `LogM` and the erasure].
  Declarations: {name}`FVM.T.wp_erase`, {name}`FVM.SemM.triple_erase_iff`.

: error

  What a _memory model_'s _handler_ returns instead of an answer, or an _outcome_ of a language,
  such as a pool thread's, to which the language's _error classifier_ gives an _error kind_. See
  {ref "memory-layer-error-kinds"}[Error kinds].

: error assertion

  A _local triple_'s assertion on the owned memory when the run ends with an _error_. See
  {ref "memory-layer-the-local-triple"}[The local triple]. Declaration: {name}`FVM.Memory.SEAssn`.

: error assertion by error kind

  The _error assertion_ that is false on undefined behaviour and unsupported errors, true on
  exhausted resources, and a given assertion on traps. See
  {ref "memory-layer-error-kinds-in-triples"}[Error kinds in triples]. Declarations:
  {name}`FVM.Memory.kindQE`, {name}`FVM.Memory.no_ub`.

: error assertion for termination

  The _error assertion by error kind_ with exhausted resources false too, as a termination claim
  asks: a triple under it proves that a run from its precondition ends with an error only at a
  trap. See
  {ref "memory-layer-error-kinds-in-triples"}[Error kinds in triples]. Declarations:
  {name}`FVM.Memory.termQE`, {name}`FVM.Memory.LTriple.terminatesTerm`.

: error classifier

  What gives each _error_ its _error kind_, in a _memory model_
  ({name FVM.Memory.MemModel.kind}`MemModel.kind`), a language or a _pool program_ (by default
  {name FVM.Memory.ErrKind.ub}`ub`). A pool program gives the kinds of the pool's own _faults_
  apart, and so does a _binding_ for the programs it runs. See
  {ref "pool-layer-errors-and-their-kinds"}[Errors and their kinds],
  {ref "memory-layer-memory-models"}[Memory models] and
  {ref "memory-layer-error-kinds-in-triples"}[Error kinds in triples]. Declarations:
  {name}`FVM.Concurrency.Prog.kind`, {name}`FVM.Concurrency.Fault.kind`,
  {name}`FVM.Concurrency.PoolKinds`, {name}`FVM.Memory.Binding.Binding.poolKinds`.

: error handler

  What {name}`tryCatch` runs when the guarded program throws. Not a _handler_. See
  {ref "memory-layer-the-local-triple"}[The local triple].

: error kind

  Of an _error_: {name FVM.Memory.ErrKind.ub}`ub`, {name FVM.Memory.ErrKind.trap}`trap`,
  {name FVM.Memory.ErrKind.exhausted}`exhausted` or
  {name FVM.Memory.ErrKind.unsupported}`unsupported`; a triple by error kind excludes the first and
  the last. Not a choice's _kind_. See {ref "memory-layer-error-kinds"}[Error kinds]. Declarations:
  {name}`FVM.Memory.ErrKind`, {name}`FVM.Memory.ErrKind.allowed`.

: event

  What a run emits: what it shows outside. See {ref "bases-events-histories-and-streams"}[Events,
  histories and streams]. Declarations: {name}`FVM.T.emit`, {name}`FVM.SemT.emit`. Textbook name:
  observable event, or external action.

: event by event

  The default reading of an _update_'s _joint source writes_: whether a source write is joint is
  decided for each event of the access alone, not for the whole access. Not the _per-access
  reading_, nor _every source joint_. See
  {ref "graphs-and-models-accesses-wider-than-a-location"}[Accesses wider than a location].
  Declarations: {name}`FVM.Concurrency.JointRel.event`, and
  {name}`FVM.Concurrency.SC.fitJ`, which takes it by default.

: event kind

  Of an event: what it is to an instruction set, a classifier of its _access mode_: an _explicit
  access_, to memory (every event's kind by default, and that of a fence an instruction names) or to
  a device, an _implicit access_, a _system event_, or a kind that the instruction set numbers. Not
  a _kind_. See {ref "graphs-and-models-events-of-an-instruction-set"}[Events of an instruction
  set]. Declarations: {name}`FVM.Concurrency.EventKind`, {name}`FVM.Concurrency.ModeClass.kind`.

: event label

  What an event of an _execution graph_ does: read, write, fence and so on. Not a block's _label_.
  See {ref "graphs-and-models-events-and-graphs"}[Events and graphs]. Declaration:
  {name}`FVM.Concurrency.Lab`.

: event predicate

  A property of an _event_ and its _index_ in the _whole trace_, which {name}`FVM.DivPost.always`
  and {name}`FVM.T.safePost` ask of every event. See
  {ref "bases-four-divergence-postconditions"}[Four divergence postconditions]. Textbook name: that
  every event meets it is a safety property of traces (Alpern and Schneider).

: event step

  A _step function_ with no monad: from a state, it emits finitely many _events_, then continues or
  leaves. See {ref "trace-layer-event-steps"}[Event steps]. Declaration: {name}`FVM.TStep`. Textbook
  name: a deterministic transition system whose transitions carry a finite trace.

: eventful divergence

  A run that never ends with every _index_ of its _trace_ known; without _gaps_, infinitely many
  _events_. See {ref "bases-four-divergence-postconditions"}[Four divergence postconditions] and
  {ref "trace-layer-traces-without-gaps"}[Traces without gaps]. Declaration:
  {name}`FVM.DivPost.eventful`. Textbook name: reactive divergence (CompCert's behaviour `Reacts`),
  or a productive run; "the trace is infinite" is a liveness property (Alpern and Schneider).

: every interleaving ends

  Of a pool configuration, at given thread oracles: when no thread can move, the stop is not bad,
  and every thread that can move moves without diverging, into a fault that is not bad or a
  configuration from which every interleaving ends. It gives termination at every scheduler. See
  {ref "pool-layer-termination-of-pool-runs"}[Termination of pool runs]. Declaration:
  {name}`FVM.Concurrency.AllEnd`. Textbook name: termination of every computation, under every
  scheduler.

: every source joint

  The reading of an _update_'s _joint source writes_ in which every _source write_ is joint,
  whatever its mode or extent; an update is read in two parts only when it reads no write. Of the
  three readings it accepts the fewest graphs. Not _event by event_, nor the _per-access reading_.
  See {ref "graphs-and-models-accesses-wider-than-a-location"}[Accesses wider than a location].
  Declaration: {name}`FVM.Concurrency.JointRel.any`.

: exact safety judgement

  Of a program under a _binding_: no _reading of a faulting move_ reports _undefined behaviour_,
  at any _oracle_; no consistent run ends `unsupported`, and none raises an error of a kind that is
  not allowed through a _race_ or a _flag_, these two judged as in the _safety judgement_, which
  implies it. A program whose readings differ is not exactly safe. Not the _exact verdict_, which
  also says where the readings report undefined behaviour. See
  {ref "bindings-the-exact-safety-judgement"}[The exact safety judgement]. Declarations:
  {name}`FVM.Memory.Binding.Binding.SafeExact`, {name}`FVM.Memory.Binding.Binding.Safe.exact`,
  {name}`FVM.Memory.Binding.Binding.safe_iff_exact_of_fixed`.

: exact verdict

  Of a program, under a language's definition that leaves open which events of a faulting operation
  stay: undefined behaviour when every _reading of a faulting move_ reports it, no claim when the
  readings differ, no undefined behaviour when none reports it. See
  {ref "pool-layer-readings-and-the-exact-verdict"}[Readings and the exact verdict] and
  {ref "bindings-the-exact-safety-judgement"}[The exact safety judgement]. Declarations:
  {name}`FVM.Concurrency.ReportsEvery`, {name}`FVM.Concurrency.ReadingsDiffer`,
  {name}`FVM.Memory.Binding.Binding.SafeExact`.

: exception postcondition

  What must hold when a run ends without a value: one component per {name}`ExceptT`, then the
  _base_'s, the _divergence postcondition_. See
  {ref "background-exception-postconditions"}[Exception postconditions].

: excuse

  What clears an _activation_ that _owes_ progress of its silence: a deeper _exempt_ activation, at
  a depth that the _reading of the excuse_ _covers_, never returns. See
  {ref "trace-layer-excuses"}[Excuses]. Declaration: {name}`FVM.TStep.Excused`.

: executable driver

  {name}`FVM.Exec.loop`: runs a step of the _trace base_ at most its _fuel_ times, in a loop whose
  recursive call is a tail call, and gives an _observer_ each state's _summary_, taken before the
  step. It tells three ends apart: a result, a timeout at the state reached, and a step whose value
  is a {name FVM.T.div}`div`, where it stops rather than loop; a finished run is the loop's _least
  fixpoint_. See {ref "trace-layer-an-executable-driver"}[An executable driver]. Declarations:
  {name}`FVM.Exec.Halt`, {name}`FVM.Exec.loop_done`, {name}`FVM.Exec.loop_outOfFuel`.

: execution graph

  Each thread's events, with _reads-from_ and a _coherence order_: what a _graph model_ judges. See
  {ref "graphs-and-models-events-and-graphs"}[Events and graphs]. Declaration:
  {name}`FVM.Concurrency.Graph`. Textbook name: a candidate execution.

: exempt

  Of an _activation_: allowed by the language to run forever, so it may _excuse_ its callers; in a
  _safe run_, by default, one that owes no progress. See
  {ref "trace-layer-depths-and-requirements"}[Depths and requirements].

: exit

  An _edge_ of a loop step that leaves the loop. See {ref "logic-layer-floyd-rules-for-iter"}[Floyd
  rules for `iter`].

: exit processing

  A hook of the _environment model_: what follows an {name FVM.EnvAct.exit}`exit` action before the
  program ends. See {ref "effects-layer-the-environment-model"}[The environment model].
  Declarations: {name}`FVM.EnvModel.exit`, {name}`FVM.EnvModel.exitResume`.

: exit order

  Of a _barrier_: its members' drops come after all their arrivals: no member arrives once another
  has gone, nor drops while the _phase_ has arrivals; of a _rendezvous_, per _meeting_: no arrival's
  member list names a thread that has quit, and no thread quits while a meeting that lists it has
  arrivals. Without it, the others may still arrive after a drop, a member gone counting as arrived,
  so a group may wait only for its members that are not gone. A breach of it is a _fault_ of _error
  kind_ {name FVM.Memory.ErrKind.unsupported}`unsupported` by default, not _undefined behaviour_; a
  language may give it another kind. See {ref "pool-layer-the-barrier-object"}[The barrier object]
  and {ref "pool-layer-the-rendezvous-object"}[The rendezvous object]. Declarations:
  {name FVM.Concurrency.Bar.exitOrd}`Bar.exitOrd`, {name FVM.Concurrency.Rdv.exitOrd}`Rdv.exitOrd`,
  {name FVM.Concurrency.BarFail.exit}`exit`, {name}`FVM.Concurrency.BarFail.defaultKind`.

: explicit access

  Of an instruction set: a read or a write that an instruction names, to memory or to a device. Not
  an _implicit access_. See {ref "graphs-and-models-events-of-an-instruction-set"}[Events of an
  instruction set]. Declaration: {name}`FVM.Concurrency.Lab.isExplicit`.

: extensible

  Of a _graph model_: a consistent _execution graph_ extended by a _sink_ whose values follow
  _reads-from_, and whose sourceless reads obey the model's rule, stays consistent; it holds when
  the model's axioms _pass_. See {ref "graphs-and-models-extension-by-a-sink"}[Extension by a sink].
  Declaration: {name}`FVM.Concurrency.Cat.cons_of_sink`.

: extension by a sink

  Of a split model, a clause of its fitness on whole runs: the part of consistency asked of every
  prefix still accepts a graph it accepts once a thread that no event joins appends a _sink_, such
  as a read or an update of the last write at its location, a write placed last in its _coherence
  order_, or a fence. It gives a _request binding_'s _decoder_ a choice for every admitted request.
  Of a _graph model_, the corresponding property is _extensible_. See
  {ref "graphs-and-models-extension-by-a-sink"}[Extension by a sink] and
  {ref "bindings-request-bindings"}[Request bindings]. Declarations:
  {name FVM.Concurrency.SplitModel.FitW.snoc_pre}`SplitModel.FitW.snoc_pre`,
  {name FVM.Concurrency.SplitModel.FitWOn.snoc_pre}`SplitModel.FitWOn.snoc_pre`.

: extent

  Of a _level_ of a _launch_'s _geometry_, along one dimension: the number of units of the next
  level, or of threads at the innermost level, that each _unit_ of the level holds along it. Not an
  access's extent, the memory it covers ({ref "graphs-and-models-access-modes"}[Access modes]). See
  {ref "gpu-kit-the-geometry"}[The geometry]. Declarations:
  {name FVM.GpuKit.Level.ext}`Level.ext`, {name}`FVM.GpuKit.Level.size`.

# F
%%%
tag := "glossary-f"
number := false
htmlSplit := .never
%%%

: facet

  Of a thread, in the pool's re-orderings: its own entry (with the barrier object of its id and the
  faults it took), or the claim to join or detach it (its existence and whether it was joined or
  detached). A detach of a thread by another one touches the claim only, and the thread's own moves
  its own entry, so the two commute; a _facet re-ordering_ keeps the events about each facet in
  order, and every _common-thread re-ordering_ is one. Not a barrier's _slot_. See
  {ref "pool-layer-common-thread-re-orderings"}[Common-thread re-orderings]. Declarations:
  {name}`FVM.Concurrency.Facet`, {name}`FVM.Concurrency.aboutF`,
  {name}`FVM.Concurrency.SameFacets`, {name}`FVM.Concurrency.SameFacetBlocks`.

: facet re-ordering

  A _re-interleaving_ of a _run log_ that keeps in order the events about each _facet_ of each
  thread. Every _common-thread re-ordering_ is one, and on a log in which no thread detaches another
  the two are the same; otherwise a thread's own events may move across a detach of it by another
  thread. See {ref "pool-layer-common-thread-re-orderings"}[Common-thread re-orderings].
  Declarations: {name}`FVM.Concurrency.SameFacets`, {name}`FVM.Concurrency.SameCommon.sameFacets`,
  {name}`FVM.Concurrency.sameFacets_iff_sameCommon`.

: failed join

  A join of a thread not created yet, or joined or detached already; its _event label_ says whether
  the thread did not exist yet (`early`) or its end was claimed already (`rejoin`). See
  {ref "graphs-and-models-program-order-across-threads"}[Program order across threads]. Declaration:
  {name}`FVM.Concurrency.Graph.badE`.

: fair termination

  Termination of a pool run at every pool oracle whose run, if infinite, is weakly fair under a
  _fairness criterion_. Not termination at every pool oracle, which it follows from. See
  {ref "pool-layer-termination-of-pool-runs"}[Termination of pool runs]. Declaration:
  {name}`FVM.Concurrency.PoolTerminatesFair`. Textbook names: fair termination; weak fairness is
  the justice of Lehmann, Pnueli and Stavi.

: fairness criterion

  A predicate that selects, at each step, the threads that a schedule must treat fairly. See
  {ref "pool-layer-fairness"}[Fairness] and
  {ref "pool-layer-fvmconcurrencypoolfair"}[`FVM.Libraries.Concurrency.Pool.Fair`]. Declarations:
  {name}`FVM.Concurrency.Criterion`, {name}`FVM.Concurrency.WeakFair`,
  {name}`FVM.Concurrency.StrongFair`. Textbook names: thread fairness criterion, weak fairness under
  it being semi-fairness (Sorensen, Evrard and Donaldson); under
  {name FVM.Concurrency.Criterion.all}`all`, weak fairness or justice, and strong fairness, fairness
  (Lehmann, Pnueli and Stavi); {name FVM.Concurrency.Criterion.started}`started`, occupancy-bound
  execution (OBE); {name FVM.Concurrency.Criterion.hsa}`hsa`, from the Heterogeneous System
  Architecture (HSA); {name FVM.Concurrency.Criterion.lobe}`lobe`, linear occupancy-bound execution
  (LOBE).

: fallback

  The _environment action_ taken for an answer whose action the callee may not take, possibly
  {name FVM.EnvAct.none}`none`. See {ref "effects-layer-environment-actions"}[Environment actions].
  Declarations: {name}`FVM.EnvModel.fallback`, {name}`FVM.EnvModel.FallbackOk`.

: falls under

  Of the _depth_, at `k`: a step lands at a depth less than `k`, and the _activation_ at depth `k`
  returns. See {ref "trace-layer-depths-and-requirements"}[Depths and requirements].

: fault

  What ends a move of the _pool_: a thread's error, of its _error kind_, or a _bad join_ or a failed
  barrier or rendezvous operation, the pool's own faults, of the kinds the language gives them: by
  default {name FVM.Memory.ErrKind.ub}`ub`, except a breach of _exit order_, which is of kind
  {name FVM.Memory.ErrKind.unsupported}`unsupported`. See
  {ref "pool-layer-errors-and-their-kinds"}[Errors and their kinds]. Declarations:
  {name}`FVM.Concurrency.Fault`, {name}`FVM.Concurrency.Fault.kind`,
  {name}`FVM.Concurrency.PoolKinds`.

: final history

  Of a run that _halted_: its _history_, then its _trace_, which {name}`FVM.T.safePost` and
  {name}`FVM.TStep.EventfulPost` read. See {ref "bases-events-histories-and-streams"}[Events,
  histories and streams].

: finite

  Of a value of a floating-point format: a signed `m · 2^e` with `m` positive, as in Lean's model,
  so never a NaN, an infinity or a zero. Not the standard's finite numbers, which include the
  zeros. Elsewhere in the manual the word keeps its ordinary sense, as in a finite run. See
  {ref "ieee-float-encodings-and-values"}[Encodings and values]. Declaration:
  {name Float.Model.UnpackedFloat.finite}`UnpackedFloat.finite`.

: fits

  Of a _run log_ and a graph: each thread's labelled events in the log are, in order, its events in
  the graph. See {ref "pool-graph-logs-that-a-consistent-graph-fits"}[Logs that a consistent graph
  fits]. Declaration: {name}`FVM.Concurrency.Fits`.

: `Fixes`

  `Fixes f x`: every run of `x` that ends leaves `f` of the state as it found it, whatever the
  oracles. See {ref "effects-layer-keeping-part-of-the-state"}[Keeping part of the state].
  Declarations: {name}`FVM.Fixes`, {name}`FVM.FixesFrom`.

: fixpoint

  A solution of a recursive definition's _unfolding equation_. See
  {ref "background-a-loop-as-a-least-fixpoint"}[A loop as a least fixpoint]. Textbook name: fixed
  point.

: fixpoint induction

  The rule that an _admissible_ property that the _body_ keeps holds of the _least fixpoint_. See
  {ref "background-fixpoint-induction"}[Fixpoint induction]. Declarations:
  {name}`FVM.iter.fixpoint_induct`, {name}`FVM.callBig_induct`. Textbook name: Scott induction, also
  called computational induction or Scott–de Bakker fixpoint induction.

: flag

  Of a model of the _relational language_: a check that reports instead of rejecting. See
  {ref "graphs-and-models-models-in-a-relational-language"}[Models in a relational language].
  Declaration: {name}`FVM.Concurrency.Cat.Raises`.

: flag options

  In the library {ref "ieee-float"}[IEEE floating point], the two rules for flags that the standard
  leaves to the implementation, such as how underflow detects tininess. Not a _configuration_. See
  {ref "ieee-float-exception-flags-and-the-implementations-options"}[Exception flags and the
  implementation's options]. Declaration: {name}`FVM.IEEEFloat.Config`.

: flagged value

  What an arithmetic operation, a conversion, a minimum or a maximum of the library
  {ref "ieee-float"}[IEEE floating point] returns: its rounded value and its flags. See
  {ref "ieee-float-flagged-values-and-the-nan-a-language-chooses"}[Flagged values and the NaN a
  language chooses]. Declaration: {name}`FVM.IEEEFloat.Out`.

: flat order

  The order on {name}`Option`: {name Option.none}`none` below everything, `some a` only below
  itself. See {ref "background-computations-ordered-by-definedness"}[Computations ordered by
  definedness]. Textbook name: flat domain.

: Floyd rule

  A rule that proves a loop from a _loop invariant_ (or _cut map_), a triple of one step and, for
  _total correctness_, a _measure_. See {ref "logic-layer-floyd-rules-for-iter"}[Floyd rules for
  `iter`]. Declarations: {name}`FVM.iter_partial`, {name}`FVM.iter_total`,
  {name}`FVM.runBM_partial`, {name}`FVM.runBM_total`. Textbook name: Floyd's inductive-assertion
  method; Hoare's while rule.

: flush rule

  A language's statement of how it flushes subnormal numbers to zero, a mode of instruction sets
  outside IEEE 754: whether a subnormal operand is read as a zero and of which sign, whether
  results are flushed, which results count as subnormal, the sign of the zero that replaces a
  flushed result, and the flags it raises. Its seven fields have no default. See
  {ref "ieee-float-flushing-subnormal-numbers-to-zero"}[Flushing subnormal numbers to zero].
  Declarations: {name}`FVM.IEEEFloat.Flush`, {name}`FVM.IEEEFloat.FlushTest`. Textbook names:
  flush-to-zero (FTZ) for results, denormals-are-zero (DAZ) for operands.

: flushed

  Of a subnormal operand, or a result that the test of a _flush rule_ picks: read as a zero, or
  replaced by one, of the sign the rule gives; a flushed result raises the flags the rule gives. See
  {ref "ieee-float-flushing-subnormal-numbers-to-zero"}[Flushing subnormal numbers to zero].
  Declarations: {name}`FVM.IEEEFloat.flushToZero`, {name}`FVM.IEEEFloat.Flush`.

: follow the phases

  Of the barrier events of an _execution graph_: no drop and no arrival that synchronises with
  nothing; each _leave_ comes right after its thread's arrival at that _phase_, and each arrival
  right before such a leave unless it ends a thread that no event joins; a thread arrives at a phase
  after the first only once it has left the phase before. One of the conditions under which the
  _kept log order_ closes no cycle with program order and reads-from. See
  {ref "bindings-from-whole-runs-to-runs-in-order"}[From whole runs to runs in order]. Declaration:
  {name}`FVM.Concurrency.Graph.BarChain`.

: footprint

  The _cells_ and _records_ that a _request_ may read or write at a state. See
  {ref "memory-layer-memory-models"}[Memory models]. Declaration: {name}`FVM.Memory.Footprint`.
  Textbook name: footprint.

: form along facets

  Of the _bridge_ for runs with barriers: the form whose re-ordering keeps only each _facet_'s order
  and follows the _causal edges_ beside program order and reads-from, so that of the _kept log
  order_ it keeps the _barrier pairs_ alone, whose acyclicity asks nothing of detaches, failed joins
  or _unordered spawns_. Not the _kept-log form_. See
  {ref "bindings-from-whole-runs-to-runs-in-order"}[From whole runs to runs in order]. Declarations:
  {name}`FVM.Memory.Binding.Binding.stopMoves_prefixReachable_barF`,
  {name}`FVM.Memory.Binding.Binding.KeptBar`, {name}`FVM.Memory.Binding.Binding.acyclic_keptBar`.

: fragment

  A map from items to _entries_: the cells, or the records, of a _resource_. See
  {ref "memory-layer-fvmmemorysep"}[`FVM.Core.Memory.Sep`]. Declaration: {name}`FVM.Memory.Frag`.

: frame

  The state of one _activation_: where it is in the code, and its values. Not separation logic's
  frame, the assertion kept beside a _local triple_, after which the _frame rule_, _frame
  preservation_ and the _frame laws_ are named. See {ref "ideas-calls"}[Calls] and
  {ref "machine-layer-frames-and-primitives"}[Frames and primitives]. Textbook name: stack frame, or
  activation record.

: frame invariant

  A property of every run, proved one _primitive_ at a time; it gives every call's _contract_. See
  {ref "machine-layer-frame-invariants"}[Frame invariants]. Declarations: {name}`FVM.FrameInv`,
  {name}`FVM.FrameInv.callBig`.

: frame invariant with linked ghosts

  A _frame invariant_ whose callee's _ghost_ is related to the caller's, not computed from it. See
  {ref "machine-layer-linked-ghosts"}[Linked ghosts]. Declarations: {name}`FVM.FrameInvLink`,
  {name}`FVM.FrameInvLink.callBig`, {name}`FVM.FrameInv.toLink`, {name}`FVM.FrameInvLink.toInv`.

: frame law

  A law of {name}`FVM.Memory.LawfulMemModel`: the _invariant_ holds initially and a successful
  _request_ keeps it, existing items outside the write _footprint_ keep their values, the _global
  part_ moves within the _rely_. See {ref "memory-layer-the-laws"}[The laws].

: frame loop

  The loop of one _activation_ in the _big step_: the _big-step frame step_, again and again. See
  {ref "machine-layer-the-big-step-as-a-least-fixpoint"}[The big step as a least fixpoint].
  Declaration: {name}`FVM.bigStep`, its step.

: frame preservation

  A _request_ that succeeds from an invariant state keeps the _context_ of an _owned part_ that
  holds in full every existing item it writes. See {ref "memory-layer-frame-preservation"}[Frame
  preservation]. Declarations: {name}`FVM.Memory.frame_preservation_w`,
  {name}`FVM.Memory.frame_preservation`.

: frame rule

  The rule that adds an assertion beside the precondition, the postcondition and the _error
  assertion_ of a _local triple_. See {ref "memory-layer-the-local-triple"}[The local triple].
  Declarations: {name}`FVM.Memory.LTriple.frame`, {name}`FVM.Memory.LTripleBare.frame`. Textbook
  name: the frame rule of separation logic.

: frame's step

  A run of {name FVM.FrameSem.fstep}`fstep`: one frame runs to its next _control decision_. Not the
  _big-step frame step_. See {ref "ideas-calls"}[Calls] and
  {ref "machine-layer-frames-and-primitives"}[Frames and primitives]. Declaration:
  {name}`FVM.FrameSem.fstep`.

: frame semantics

  A language's functions, as three _primitives_ on _frames_. See {ref "ideas-calls"}[Calls] and
  {ref "machine-layer-frames-and-primitives"}[Frames and primitives]. Declaration:
  {name}`FVM.FrameSem`.

: frame-wise refinement

  Two _frame semantics_ whose primitives refine one by one, the _source_'s being _relocatable_; then
  every call refines. See {ref "choice-layer-refinement-through-calls"}[Refinement through calls].
  Declarations: {name}`FVM.SemM.FrameRefinedBy`, {name}`FVM.SemM.refines_callBig`.

: free

  Of a _barrier_: the request that ends its life. The barrier keeps its place and its id, marked
  freed, so that ids stay unique, and a later arrival, drop, _barrier test_ or free of it is a
  _barrier fault_, as at a barrier that does not exist. A wait for a _phase_ is not checked: a phase
  that completed before the free may still be left, and one that had not never completes. A free
  has no label in a run's graph. Not the end of a _memory block_. See
  {ref "pool-layer-barriers-in-the-pool"}[Barriers in the pool]. Declarations:
  {name FVM.Concurrency.BarReq.free}`BarReq.free`, {name FVM.Concurrency.Bar.freed}`Bar.freed`.

: fresh

  Of a thread id, for a thread's _ghost view_ at a _ghost component_: an id for which a spawn's
  triple holds. The id that a running thread gives its next creation, which no thread has, is fresh
  for that thread's view. Freshness belongs to the spawner, so another id that no thread has need
  not be fresh: a component whose view names the thread's next child, as a count of creations does,
  holds that count to the thread's in its agreement. At the join permissions, an id is fresh when
  the view holds nothing for it. See {ref "pool-logic-ghost-components"}[Ghost components].
  Declarations: {name FVM.Concurrency.PGhost.Fresh}`PGhost.Fresh`,
  {name FVM.Concurrency.PGhost.fresh}`PGhost.fresh`.

: fresh creation

  In the bridge from whole runs to runs in order: an entry of a log with no event, about another
  thread than its own, as a barrier's _creation_ is, that is alone in its _move_, about an id under
  which no thread moves, and about which no earlier entry is, nor any later entry with no event. Not
  _fresh_. See {ref "bindings-from-whole-runs-to-runs-in-order"}[From whole runs to runs in order].
  Declaration: {name}`FVM.Memory.Binding.Binding.FreshUnlab`.

: from-reads

  Of an _execution graph_: a read is from-reads before the writes that overwrite the value it read.
  See {ref "graphs-and-models-events-and-graphs"}[Events and graphs]. Declarations:
  {name}`FVM.Concurrency.Graph.fr`, {name}`FVM.Concurrency.Graph.frNone`.

: front end

  The code that turns a program text into a program that the _well-formedness checker_ admits. See
  the front-end toolkit's {ref "frontend-kit-a-front-end-and-its-checker"}[What a language
  supplies].

: frozen module

  `FVM/Core/Order.lean` or `FVM/Core/Iter.lean`, base-layer modules that define the _loop operator_;
  a change to them comes alone. See {ref "maintaining-where-the-code-lives"}[Where the code lives].

: fuel

  The most _steps_ that an _unrolling_, or the _executable driver_, may take. See
  {ref "iteration-layer-running-a-loop-with-fuel"}[Running a loop with fuel] and
  {ref "trace-layer-an-executable-driver"}[An executable driver]. Textbook name: fuel, also called a
  clock.

: fuel adequacy

  A loop ends with a result exactly when some _unrolling_ ends with it. See
  {ref "iteration-layer-enough-fuel-gives-the-loop"}[Enough fuel gives the loop]. Declarations:
  {name}`FVM.iter_eq_some_iff`, {name}`FVM.ResultView.view_iter_iff`. Textbook name: the loop is the
  supremum of its Kleene approximants, as in Kleene's fixpoint theorem.

: `FVM.Spec`

  The namespace of the forms for `vcgen` of FVM's rules for loops and graphs: specifications of a
  _jump_ and a block step, and _Floyd rules_ with _holes_. See
  {ref "logic-layer-the-rules-in-vcgen"}[The rules in `vcgen`]. Declarations: {name}`FVM.Spec.jump`,
  {name}`FVM.Spec.blockStep`, {name}`FVM.Spec.iter_partial`, {name}`FVM.Spec.iter_total`,
  {name}`FVM.Spec.runBM_partial`, {name}`FVM.Spec.runBM_total`.

# G
%%%
tag := "glossary-g"
number := false
htmlSplit := .never
%%%

: gap

  Of a _partial stream_: an unknown _index_ before a known one. Loops of steps built from
  {name}`FVM.T.ret`, {name}`FVM.T.emit` and bind have none. See
  {ref "bases-events-histories-and-streams"}[Events, histories and streams] and
  {ref "trace-layer-traces-without-gaps"}[Traces without gaps]. Declarations:
  {name}`FVM.Str.GapFree`, {name}`FVM.T.GapFree`.

: gate

  A script that fails a change that breaks a rule of the repository, such as the _layer gate_. See
  {ref "maintaining-where-the-code-lives"}[Where the code lives].

: gate read

  A read of an _ordered location_ whose only effect is to decide whether its thread retries, such as
  a failed attempt to take a lock: exempt from the order of ordered locations and from the SC part
  of the conclusion of _DRF-SC_, though it counts in its race freedom. Not a _gate_. See
  {ref "bindings-drf-sc"}[DRF-SC]. Declaration: {name}`FVM.Concurrency.Graph.LockModes`.

: gather

  Of a _meeting_ of a _rendezvous_: what it collected once complete, each member that arrived, in
  member order, with its _payload_; each member that arrived leaves with it. See
  {ref "pool-layer-the-rendezvous-object"}[The rendezvous object]. Declarations:
  {name}`FVM.Concurrency.Gather`, {name}`FVM.Concurrency.Rdv.result`. Textbook name: all-gather
  (`MPI_Allgather` in MPI, the Message Passing Interface).

: geometry

  Of a _launch_: its hierarchy of threads, a list of _levels_, outermost first, from the one whose
  single unit is the _grid_ to the one whose units hold the threads. It fixes each thread's
  coordinates, the order in which the _host_ creates each level's barriers and _rendezvous_ and
  spawns the threads, and so their ids. See {ref "gpu-kit-the-geometry"}[The geometry].
  Declarations: {name}`FVM.GpuKit.Geometry`, {name}`FVM.GpuKit.Level`,
  {name FVM.GpuKit.Geometry.placeOf}`Geometry.placeOf`.

: ghost

  A value that a proof uses and the program does not. See
  {ref "logic-layer-floyd-rules-for-iter"}[Floyd rules for `iter`] and
  {ref "machine-layer-frame-invariants"}[Frame invariants]. Textbook name: ghost (auxiliary, or
  logical) variable.

: ghost component

  Ghost state that the _pool logic_ keeps beside a _pool configuration_; by default the _join
  permissions_, for threads that meet at barriers, the join permissions and the _slots_; at
  rendezvous, the join permissions, the rendezvous slots and each thread's _count of creations_; at
  both kinds together, the slots of both kinds too. See
  {ref "pool-logic-ghost-components"}[Ghost components],
  {ref "pool-logic-barriers-and-the-phase-rule"}[Barriers and the phase rule],
  {ref "pool-logic-rendezvous-and-the-meeting-rule"}[Rendezvous and the meeting rule] and
  {ref "pool-logic-barriers-and-rendezvous-together"}[Barriers and rendezvous together].
  Declarations: {name}`FVM.Concurrency.PGhost`, {name}`FVM.Concurrency.joinGhost`,
  {name}`FVM.Concurrency.barGhost`, {name}`FVM.Concurrency.rdvGhost`,
  {name}`FVM.Concurrency.syncGhost`.

: ghost measure

  A number, or, in the program-logic layer's _well-founded form_ ({name}`FVM.iter_total_ghost_wf`),
  a value of a _well-founded_ order, which the program never computes. It indexes a _loop invariant_
  or a _cut map_, and every _back edge_ or jump decreases it. A family of _contracts_ is indexed by
  a ghost of any type, such as the caller's state, and each recursive call decreases a measure of
  the call and the ghost. In `vcgen`, the indexed invariant or cut map is the _hole_ of the ghost
  forms; in `lvcgen`, a `ghost` entry gives it. A ghost measure that the state fixes can be given as
  a _measure that reads the state_. See {ref "memory-layer-total-rules"}[Total rules],
  {ref "logic-layer-floyd-rules-for-iter"}[Floyd rules for `iter`],
  {ref "logic-layer-jumps-as-exceptions"}[Jumps as exceptions],
  {ref "logic-layer-contracts-of-recursive-functions"}[Contracts of recursive functions] and
  {ref "logic-layer-a-measure-in-the-state"}[A measure in the state]. Declarations:
  {name}`FVM.iter_total_ghost`, {name}`FVM.iter_total_ghost_wf`, {name}`FVM.runBM_total_ghost_wf`,
  {name}`FVM.rec_total_ghost_wf`, {name}`FVM.callBig_rec_total_ghost_wf`,
  {name}`FVM.Spec.iter_total_ghost_wf`, {name}`FVM.Spec.runBM_total_ghost_wf`,
  {name}`FVM.GhostLoopInv`, {name}`FVM.GhostCutMap`, {name}`FVM.Memory.LTriple.iter_total_ghost`,
  {name}`FVM.Memory.LTriple.runBM_total_ghost`, {name}`FVM.Memory.LTriple.rec_total_ghostMeasure`,
  {name}`FVM.Memory.LTriple.rec_total_ghost_wf`, {name}`FVM.Memory.vc_iter_total_ghost_fr`.

: ghost update

  Of a _wait queue_ whose events synchronise: a sequentially consistent update, as the language's
  _model of runs_ sees it, of a key's _ghost word_, which a queue event of that key makes so that
  the key's queue events are ordered by _happens-before_ as they happen. Not a _ghost_: the model
  sees it and it orders accesses; it is ghost only in that no access of the language's programs
  touches its word. See {ref "sync-objects-the-wait-queue"}[The wait queue].
  Declarations: {name}`FVM.SyncObjects.QueueOps.ghost`, {name}`FVM.SyncObjects.QueueOps.SyncSpec`.

: ghost view

  What a thread's assertions receive of a _ghost component_'s state. Not the _view_ of a memory
  model. See {ref "pool-logic-the-pool-specification"}[The pool specification] and
  {ref "pool-logic-ghost-components"}[Ghost components]. Declaration:
  {name FVM.Concurrency.PGhost.view}`PGhost.view`.

: ghost word

  Of a key of a _wait queue_ whose events synchronise: the word that each _ghost update_ of the key
  updates and that only the key's queue events touch. See
  {ref "sync-objects-the-wait-queue"}[The wait queue]. Declaration:
  {name}`FVM.SyncObjects.QueueOps.SyncSpec`, whose parameter `gw` gives each key's ghost word.

: global event

  Of a pool event: about every thread and object. Exactly two kinds of event are: the _fault_ of a
  pool stuck at a barrier or a rendezvous, and a join that fails because another join of its thread
  is _pending_; each reads every thread's status or wait, which no event shows. A _common-thread
  re-ordering_ therefore keeps it in place with respect to every other event. See
  {ref "pool-layer-moves-and-pool-requests"}[Moves and pool requests] and
  {ref "pool-layer-common-thread-re-orderings"}[Common-thread re-orderings]. Declarations:
  {name}`FVM.Concurrency.PoolEv.global`, {name}`FVM.Concurrency.BarFail.global`,
  {name}`FVM.Concurrency.JoinFail.global`.

: global guard

  In a request's _guarded locality_: the condition on the _global part_ at the start. Not a _guard_.
  See {ref "memory-layer-guarded-locality"}[Guarded locality].

: global part

  The part of a _memory model_'s state that is never owned, and moves within the _rely_. See
  {ref "memory-layer-memory-models"}[Memory models] and
  {ref "memory-layer-what-the-laws-cannot-see"}[What the laws cannot see]. Declaration:
  {name}`FVM.Memory.MemModel.glob`.

: GPU kernel

  A function that a _launch_ runs in every thread of its _grid_. Not Lean's _kernel_. See
  {ref "gpu-kit"}[GPU kernel launches].

: graph model

  A predicate that accepts the _consistent_ _execution graphs_, with a _happens-before_: the central
  notion of {ref "graphs-and-models"}[Graphs and models]. Not a _memory model_, nor the library
  {ref "graph-models"}[Weak memory models]. See {ref "graphs-and-models-graph-models"}[Graph
  models]. Declaration: {name}`FVM.Concurrency.GraphModel`. Textbook name: a memory model, or an
  axiomatic consistency model; one that allows outcomes that no interleaving gives is a weak, or
  relaxed, memory model.

: grid

  All the threads of a _launch_, split into _thread groups_ of one size, gathered, in some
  languages, into larger units of one size; in a launch of several levels, the one unit of the
  outermost _level_ of its _geometry_. See {ref "gpu-kit"}[GPU kernel launches] and
  {ref "gpu-kit-the-geometry"}[The geometry].

: guarantee

  Of a thread: a relation on the memory that its steps without a thread error satisfy from a state
  where it owns its assertion beside the _shared resource_, and under which the other threads'
  assertions are _stable_. See {ref "pool-logic-guarantees-and-stability"}[Guarantees and
  stability]. Declarations: {name FVM.Concurrency.PSpec.G}`PSpec.G`,
  {name}`FVM.Concurrency.guar_of_viaRun`. Textbook name: a guarantee condition, of rely-guarantee
  reasoning.

: guard

  `Guard C Φ`: the _closed property_ `Φ` under a hypothesis `C`. Not a _global guard_. See
  {ref "effects-layer-closed-properties"}[Closed properties]. Declaration: {name}`FVM.SemM.Guard`.

: guard discipline

  Of a proof in the _pool logic_: shared cells accessed only atomically, every other cell moving
  through the _shared resource_ only at its _guard location_ by acquiring and releasing updates,
  wake-ups moving nothing, and no cell reused; what makes the graphs of the program's runs
  race-free.
  See {ref "bindings-from-the-pool-logic-to-drf-sc"}[From the pool logic to DRF-SC]. Declaration:
  {name}`FVM.Concurrency.PSpec.Guarded`.

: guard location

  Under the _guard discipline_: a location every write of which is an update, through which a cell
  passes between a thread and the _shared resource_, such as a lock word. Not a _guard_. See
  {ref "bindings-from-the-pool-logic-to-drf-sc"}[From the pool logic to DRF-SC]. Declaration:
  {name}`FVM.Concurrency.PSpec.Guarded`.

: guarded locality

  The specification of a _request_ by what it does to an _owned part_ beside any _context_, under a
  _global guard_. See {ref "memory-layer-guarded-locality"}[Guarded locality]. Declarations:
  {name}`FVM.Memory.LocalG`, {name}`FVM.Memory.LocalG.of_spec`. Textbook name: a local action, with
  its specification.

: guessing memory

  The memory of a _binding_ over which a program runs: it answers each read with the value its
  oracle choices give, naming the write it reads from by its _coherence key_, and logs every access,
  so that the _graph model_ decides which guesses a run keeps. Not the _sequential memory_. See
  {ref "bindings-what-a-binding-is"}[What a binding is]. Declarations:
  {name}`FVM.Memory.Binding.Binding`, {name}`FVM.Memory.Binding.Decode`.

# H
%%%
tag := "glossary-h"
number := false
htmlSplit := .never
%%%

: halt

  A run halts when it ends with a value; on {name}`FVM.SemT`, also with an _outcome_. See
  {ref "bases-the-trace-base-t"}[The trace base `T`] and
  {ref "trace-layer-three-kinds-of-run"}[Three kinds of run]. Declarations: {name FVM.T.ret}`T.ret`,
  {name}`FVM.TStep.Halts`. Not _terminate_, which also asks for a result that is not bad. Textbook
  name: termination.

: handler

  The function `run` of a _memory model_: a _request_'s one _response_ at a state. Not an _error
  handler_. See {ref "memory-layer-memory-models"}[Memory models] and
  {ref "memory-layer-operations-and-the-handler"}[Operations and the handler]. Declaration:
  {name}`FVM.Memory.MemModel.run`.

: happens-before

  A _graph model_'s order between a graph's events; the _clock_ pass computes its own
  ({ref "races-how-the-pass-works"}[How it works]). See {ref "graphs-and-models-graph-models"}[Graph
  models]. Declaration: {name}`FVM.Concurrency.GraphModel`.

: high-water mark

  A _ghost_ part of the state, `peak`, recording the most of a _budget_'s resource used so far. See
  {ref "machine-layer-budget-soundness-and-completeness"}[Budget soundness and completeness].
  Declaration: {name}`FVM.SemM.PeakMono`.

: history

  The _events_ emitted before a run starts. Not a _log_ nor a _thread history_. See
  {ref "bases-events-histories-and-streams"}[Events, histories and streams].

: hole

  An argument of a rule of `FVM.Spec` that the proof gives after `invariants`: a _loop invariant_,
  _cut map_ or _measure_, indexed by a _ghost measure_ in the ghost forms, or a _measure that reads
  the state_, a {name Std.WP.Variant}`Variant`. See {ref "logic-layer-the-rules-in-vcgen"}[The rules
  in `vcgen`]. Declarations: {name}`FVM.LoopInv`, {name}`FVM.LoopMeasure`, {name}`FVM.GhostLoopInv`,
  {name}`FVM.GhostCutMap`.

: hollow

  Of a thread's entry in a _pool configuration_: its language state with the memory component
  replaced by a placeholder memory, which the pool never reads, so that the pool's run in place
  holds the shared memory once and can update it _in place_. See
  {ref "pool-layer-running-in-place"}[Running in place]. Declarations:
  {name}`FVM.Concurrency.Cfg.hollow`, {name}`FVM.Concurrency.runExecIn`.

: hook

  A _pool program_'s function `ext m m'`: a step's _memory events_, read off the memory before and
  after it. See {ref "pool-layer-memory-events-in-the-run"}[Memory events in the run]. Declarations:
  {name}`FVM.Concurrency.Prog.ext`, {name}`FVM.Concurrency.Prog.ExtFree`.

: host

  The thread of a _launch_ that creates its barriers, then its _rendezvous_, spawns the threads of
  the _grid_ and joins them. See {ref "gpu-kit-the-hosts-skeleton"}[The host's skeleton].
  Declarations: {name}`FVM.GpuKit.hostCreate`, {name}`FVM.GpuKit.hostCreateAll`,
  {name}`FVM.GpuKit.hostSpawn`, {name}`FVM.GpuKit.hostJoin`.

: host's skeleton

  The steps of a _launch_'s _host_, the same for every language: it creates the barriers, then the
  _rendezvous_, spawns the threads of the _grid_ in order, joins them in the same order and ends
  with the success status, so the order fixes every id; and a launched thread's end, its _quits_
  from its rendezvous and its drops from its barriers, in the order the language chooses. A
  language builds its host's program from these functions. See
  {ref "gpu-kit-the-hosts-skeleton"}[The host's skeleton]. Declarations:
  {name}`FVM.GpuKit.hostCreateAll`, {name}`FVM.GpuKit.hostSpawn`, {name}`FVM.GpuKit.hostJoin`,
  {name}`FVM.GpuKit.exitQuit`, {name}`FVM.GpuKit.exitDrop`.

# I
%%%
tag := "glossary-i"
number := false
htmlSplit := .never
%%%

: implicit access

  Of an instruction set: a read or a write that the machine makes on an instruction's behalf, an
  instruction fetch or an access of a translation-table walk. Not an _explicit access_. See
  {ref "graphs-and-models-events-of-an-instruction-set"}[Events of an instruction set]. Declaration:
  {name}`FVM.Concurrency.Lab.isImplicit`.

: in place

  Of an update by compiled code: on the value itself, of which it holds the only reference. See
  {ref "trace-layer-an-executable-driver"}[An executable driver] and
  {ref "building-a-language-running-fast"}[Running fast]. Declarations: {name}`FVM.Exec.loop`,
  {name}`FVM.Memory.memOpInPlace`.

: independence

  Of a system of moves: a relation that says which two moves, made in a row, may be swapped; it
  need not be symmetric, and its _diamond_ justifies it. The runs of a system whose independence
  has the diamond are closed under swaps of adjacent independent moves. For a _blind program_, two
  moves are independent when they are about no common thread, or are two threads' moves at one
  _barrier_ whose events are independent, such as two arrivals of one _phase_ that name the same
  _count_. See {ref "pool-layer-barrier-operations-that-commute"}[Barrier operations that commute].
  Declarations: {name FVM.Concurrency.SwapSys.indep}`SwapSys.indep`,
  {name}`FVM.Concurrency.PoolEv.BarIndep`.

: index

  The place `n` of an _event_ in a _partial stream_ or _trace_, or of an answer in an _oracle_. Not
  a _position_. See {ref "bases-events-histories-and-streams"}[Events, histories and streams] and
  {ref "effects-layer-reading-an-oracle-by-index"}[Reading an oracle by index].

: induced action

  A _request_'s _responses_ from a _global part_ and an _owned part_ alone, over the invariant
  states that _realise_ them. See {ref "memory-layer-the-induced-action"}[The induced action].
  Declarations: {name}`FVM.Memory.Induced`, {name}`FVM.Memory.IOut`.

: initial value

  A location's value before any write, given by the language: what a _sourceless read_ returns in a
  model that asks for it. See {ref "graphs-and-models-the-initial-state"}[The initial state].
  Declarations: {name}`FVM.Concurrency.Graph.InitVal`, {name}`FVM.Concurrency.SplitModel.withInit`.

: initialising thread

  Thread `0` of an _execution graph_ when it writes the initial values before spawning any thread.
  See {ref "graphs-and-models-the-initial-state"}[The initial state]. Declaration:
  {name}`FVM.Concurrency.Graph.InitFirst`, its stronger form.

: internal choice

  A point where a run may go more than one way, the program to be correct whichever way it goes. See
  {ref "ideas-what-the-effects-and-choice-layers-add"}[What the effects and choice layers add],
  {ref "machine-layer-fixing-the-reader"}[Fixing the reader] and
  {ref "effects-layer-internal-choices-and-environment-answers"}[Internal choices and environment
  answers]. Textbook name: demonic nondeterminism.

: internal oracle

  The _oracle_ `o.int` of the _semantic monad_, which resolves the _internal choices_. See
  {ref "effects-layer-internal-choices-and-environment-answers"}[Internal choices and environment
  answers]. Declaration: {name}`FVM.Orc`.

: invariant of a memory model

  The predicate `Wf` on a _memory model_'s states that the _frame laws_ ask the initial state to
  meet and every successful _request_ to keep. See {ref "memory-layer-memory-models"}[Memory models]
  and {ref "memory-layer-the-laws"}[The laws]. Declaration: {name}`FVM.Memory.MemModel.Wf`.

: issue and resolve

  An operation logged as two events of one thread: its issue, then a later resolve that names it.
  See {ref "pool-layer-threads-in-a-run-log"}[Threads in a run log]. Declarations:
  {name}`FVM.Concurrency.Phase`, {name}`FVM.Concurrency.AsyncWf`. Textbook name: a split-phase
  operation; for a barrier, a split barrier.

: `isUB`

  The predicate on _outcomes_ that picks the _class of outcomes_ read as any behaviour. See
  {ref "machine-layer-time-travel"}[Time travel] and
  {ref "choice-layer-outcomes-read-as-any-behaviour"}[Outcomes read as any behaviour]. Declarations:
  {name}`FVM.SemB.ReachesUB`, {name}`FVM.SemM.isUB`.

: item

  A _cell_ or a _record_ of a _memory model_, owned one by one. See
  {ref "memory-layer-memory-models"}[Memory models].

: `iter_closed`

  The theorem that a property true of `pure`, closed under bind and _admissible_, holds of every
  loop whose step has it. See {ref "base-layer-fvmitermorph"}[`FVM.Core.IterMorph`] and
  {ref "trace-layer-traces-without-gaps"}[Traces without gaps]. Declaration:
  {name}`FVM.iter_closed`.

: iteration count

  Of an activation and a loop header: the number of _loop-closing jumps_ into it that the activation
  has taken since it last entered the loop. See {ref "gpu-kit-counting-iterations"}[Counting
  iterations]. Declarations: {name}`FVM.GpuKit.BarBook.iter`, {name}`FVM.GpuKit.BarBook.edge`.

: iteration morphism

  A _monad morphism_ `φ` for which `φ x ⊑ y` is _admissible_ in `x`; it commutes with every loop.
  See {ref "base-layer-changing-the-monad-under-a-loop"}[Changing the monad under a loop] and
  {ref "machine-layer-fixing-the-reader"}[Fixing the reader]. Declarations: {name}`FVM.IterMorph`,
  {name}`FVM.IterMorph.map_iter`. Textbook name of the commutation: fixpoint fusion (μ-fusion).

# J
%%%
tag := "glossary-j"
number := false
htmlSplit := .never
%%%

: join block

  A block of a _control-flow graph_ with two or more predecessors, which `vcgen` walks once. See
  {ref "logic-layer-jumps-as-exceptions"}[Jumps as exceptions]. Textbook name: join point.

: join fault

  The _fault_ of a _bad join_ or a bad detach, of the error kind the language gives it,
  {name FVM.Memory.ErrKind.ub}`ub` by default: a detach gives up the same right to join that a join
  uses. See {ref "pool-layer-errors-and-their-kinds"}[Errors and their kinds]. Declarations:
  {name}`FVM.Concurrency.Fault.join`, {name}`FVM.Concurrency.Fault.kind`,
  {name}`FVM.Concurrency.PoolKinds`.

: join permission

  The right to join a thread, which a spawn gives the parent and a join or a detach consumes. See
  {ref "pool-logic-join-permissions"}[Join permissions]. Declarations:
  {name}`FVM.Concurrency.Perms`, {name}`FVM.Concurrency.Ghost`. Textbook name: none exact; compare a
  join handle in concurrent separation logic.

: joint invariant

  A predicate on the memory and the _thread's state_ that _unknown code_ keeps when its _threaded
  accesses_ keep it, its _bare requests_ keep it at every thread's state, and its blind steps leave
  the thread's state alone. See {ref "memory-layer-the-running-threads-state"}[The running thread's
  state]. Declaration: {name}`FVM.Memory.ViaRunT`.

: joint source write

  Of an _update_: a _source write_ it acts atomically with, as the reading of joint source writes
  decides: _event by event_, an atomic one with a mode not _apart_ from its own; in the _per-access
  reading_, moreover one the whole access reads in order; with _every source joint_, any. See
  {ref "graphs-and-models-accesses-wider-than-a-location"}[Accesses wider than a location].
  Declaration: {name}`FVM.Concurrency.JointRel`.

: judge

  A predicate `J k i f l' l''`: thread `i`'s move from `k`, which logged `l'` and ended in the
  _fault_ `f`, may be judged by the events `l''`. The runs with _silenced threads_ take one, and
  their _judgement after undefined behaviour_ is named by it. See
  {ref "pool-layer-runs-with-silenced-threads"}[Runs with silenced threads]. Declarations:
  {name}`FVM.Concurrency.Judge`, {name}`FVM.Concurrency.ReachJ`, {name}`FVM.Concurrency.RunJ`,
  {name}`FVM.Concurrency.FaultRunJ`, {name}`FVM.Concurrency.ReportsJ`,
  {name}`FVM.Concurrency.Judge.whole`, {name}`FVM.Concurrency.Judge.keep`,
  {name}`FVM.Concurrency.Judge.ubAlways`, {name}`FVM.Concurrency.Judge.unexec`.

: judge that chooses per move

  The _judge_ {name FVM.Concurrency.Judge.ubAlways}`Judge.ubAlways`: for each faulting move apart,
  whatever its error kind, it admits the move's events whole or filtered by the language's filter
  `keep`, and, for a move that is _undefined behaviour_ under every _oracle_ of its thread, filtered
  by `drop`. It reports at least what each _reading of a faulting move_ reports, so a proof that it
  reports nothing gives the _exact verdict_ no undefined behaviour; the first part of the _safety
  judgement_ is its judgement. See {ref "pool-layer-readings-and-the-exact-verdict"}[Readings and
  the exact verdict]. Declarations: {name}`FVM.Concurrency.Judge.ubAlways`,
  {name}`FVM.Concurrency.ReportsJ.ubAlways_of_reading`,
  {name}`FVM.Concurrency.not_reportsEvery_of_not_ubAlways`.

: judged in order

  Of a language bound to a _graph model_: the graph is checked at each step, a rejected run stopping
  where it goes wrong. See {ref "graphs-and-models-graph-models"}[Graph models],
  {ref "graphs-and-models-using-graphs-and-models"}[Using graphs and models] and
  {ref "pool-graph-using-the-graph-of-a-pool-run"}[Using the graph of a pool run]. Declaration:
  {name}`FVM.Concurrency.SplitModel.Fit`.

: judged on whole runs

  Of a language bound to a _graph model_: only a whole run's graph is checked, as a model that is
  not _porf-acyclic_ must be. Not the _judge_ {name FVM.Concurrency.Judge.whole}`Judge.whole`. See
  {ref "graphs-and-models-graph-models"}[Graph models] and
  {ref "bindings-the-whole-run-judgement"}[The whole-run judgement]. Declarations:
  {name}`FVM.Concurrency.SplitModel.FitW`, {name}`FVM.Memory.Binding.Binding.WCons`.

: judgement after undefined behaviour

  How a _model of runs_ judges the runs of a _pool_ with a _fault_: which runs, with which events of
  the faulting move. Beside _truncation_ and _arbitrary continuation_, each is named by its _judge_.
  See {ref "pool-layer-after-undefined-behaviour"}[After undefined behaviour] and
  {ref "pool-logic-judgements-after-undefined-behaviour"}[Judgements after undefined behaviour].
  Declarations: {name}`FVM.Concurrency.PostUB.Reports`, {name}`FVM.Concurrency.ReportsJ`,
  {name}`FVM.Concurrency.PSpec.not_reportsJ`.

: jump

  The end of a _block_ that throws the next block's _label_ and arguments: `jump l args`. See
  {ref "ideas-control-flow-graphs"}[Control-flow graphs]. Declaration: {name}`FVM.jump`.

: jumps as exceptions

  A _jump_ throws in the _block monad_, so `vcgen` asks the _cut map_ at its target and walks each
  block once. See {ref "logic-layer-jumps-as-exceptions"}[Jumps as exceptions]. Declaration:
  {name}`FVM.Spec.jump`.

# K
%%%
tag := "glossary-k"
number := false
htmlSplit := .never
%%%

: justify itself

  Of a racing read that a _race rule_ gives the language's value: to take a value that makes the
  writes, and so the races, that let it take that value; why DRF-SC under a race rule ranges over
  the rule's executions. See {ref "bindings-drf-sc"}[DRF-SC].

: keep lemma

  A lemma tagged `@[lkeeps]` that a step keeps the state, by which `lvcgen` carries facts on the
  state past it. See {ref "memory-layer-the-symbolic-executor"}[The symbolic executor].
  Declarations: {name}`FVM.Memory.vc_spec_bind_keep`, {name}`FVM.Memory.LTriple.keepFact`.

: kept-log form

  Of the _bridge_ for runs with barriers: the form whose re-ordering keeps the _kept log order_ and
  follows it with program order and reads-from. It asks that the two close no cycle and, as for runs
  without barriers, that every entry with no event be about its own thread, so it misses every run
  from the initial configuration that uses a barrier or a rendezvous. Not the _form along facets_.
  See {ref "bindings-from-whole-runs-to-runs-in-order"}[From whole runs to runs in order].
  Declarations: {name}`FVM.Memory.Binding.Binding.prefixReachable_wholeB_bar`,
  {name}`FVM.Memory.Binding.Binding.KeptLog`, {name}`FVM.Memory.Binding.Binding.acyclic_keptLog`.

: kept log order

  In the bridge from whole runs to runs in order: the part of the labelled entries' _common-thread
  order_ that the graph may leave unordered, two barrier events, or a pair with a detach, a _failed
  join_ or failed detach, or an _unordered spawn_. The _kept-log form_ of the _bridge_ keeps it;
  the _form along facets_, which follows the _causal edges_ too, keeps only the _barrier pairs_. See
  {ref "bindings-from-whole-runs-to-runs-in-order"}[From whole runs to runs in order].
  Declarations: {name}`FVM.Memory.Binding.Binding.KeptLog`,
  {name}`FVM.Memory.Binding.Binding.KeptBar`.

: kernel

  Lean's proof checker; it can evaluate an _unrolling_, not a _least fixpoint_. Not a _GPU kernel_,
  nor an operating system's kernel, whose locations are _kernel locations_.
  See {ref "iteration-layer-running-a-loop-with-fuel"}[Running a loop with fuel].

: kernel location

  One location at which the operating system kernel's code orders the system calls of two threads,
  such as a lock, a reference count or a slot of the descriptor table: a word of the library `OS`,
  touched as the kernel's code touches it, keyed or drawn. An instance places each at a location of
  its own, outside what a program reaches. Not a part of Lean's _kernel_. See
  {ref "os-objects-and-kernel-locations"}[Objects and kernel locations]. Declarations:
  {name}`FVM.OS.Word`, {name}`FVM.OS.Word.drawn`, {name}`FVM.OS.Touch`.

: key

  In keyed re-orderings: the name of a part of the shared memory; a step without an error touches
  only the parts its events name. See {ref "pool-layer-keyed-re-orderings"}[Keyed re-orderings].
  Declaration: {name}`FVM.Concurrency.Prog.KeyBlind`.

: kind

  Of a choice: its _oracle_, {name FVM.ChoiceKind.int}`.int` for an _internal choice_,
  {name FVM.ChoiceKind.env}`.env` for an _environment answer_. Not an _error kind_ or a _mutex
  kind_. See
  {ref "effects-layer-internal-choices-and-environment-answers"}[Internal choices and environment
  answers]. Declarations: {name}`FVM.ChoiceKind`, {name}`FVM.Orc.get`.

: known gone

  Of a member at a _meeting_, under a _rendezvous protocol_: every member _attending_ the meeting
  is listed at an earlier meeting that lists the member and that the member does not attend. Such a
  meeting completes only once the member has _quit_, and each attending member gets past it first,
  so in every run the member has quit before any arrival at the meeting. At a strict rendezvous,
  two meetings whose _member lists_ share only members known gone at one of them need not _nest_.
  See
  {ref "pool-logic-rendezvous-and-the-meeting-rule"}[Rendezvous and the meeting rule]. Declaration:
  {name}`FVM.Concurrency.RdvProtocol.GoneAt`.

: known part

  Of a partial stream: its events up to its first _gap_, the run of the stream. See
  {ref "pool-graph-the-run-of-a-stream"}[The run of a stream]. Declarations:
  {name}`FVM.Str.known`, {name}`FVM.Concurrency.Run.ofStr`.

# L
%%%
tag := "glossary-l"
number := false
htmlSplit := .never
%%%

: label

  The name of a _block_ of a _control-flow graph_. Not an _event label_. See
  {ref "ideas-control-flow-graphs"}[Control-flow graphs].

: labelled run

  A list of _event labels_ tagged with threads, as a _run log_ gives. See
  {ref "pool-graph-exactness-of-step-checks"}[Exactness of step checks]. Declaration:
  {name}`FVM.Concurrency.LabRun`.

: lasso

  Of a _step sequence_: a finite stem of _steps_ to a state, then a cycle of one or more steps back
  to it. A lasso, silent or not, is a _divergence_, so the run does not _terminate_. See
  {ref "trace-layer-terminating-step-sequences"}[Terminating step sequences]. Declarations:
  {name}`FVM.TStep.lassoOK`, {name}`FVM.TStep.check`.

: last resort

  A rule of the _walker_ registered as `@[semwalk low]`: tried last, and kept only if the walk then
  closes every goal. See {ref "effects-layer-the-registry"}[The registry].

: launch

  The run of a _GPU kernel_ as a pool program: a _host_ starts the threads of the _grid_ and joins
  them. See {ref "gpu-kit"}[GPU kernel launches].

: launch rule

  In the library {ref "gpu-kit"}[GPU kernel launches], the specification of a whole _launch_ in the
  _pool logic_ with barriers and rendezvous, built from a language's specification of its thread
  program alone, the protocols of the launch's barriers and rendezvous, and the resource the _host_
  hands each thread; the host's half is proved once, for every language. It gives the launch no
  _barrier fault_, no join fault, and what holds at the host's end. See
  {ref "gpu-kit-the-launch-rule"}[The launch rule]. Declarations: {name}`FVM.GpuKit.SyncLaunchSpec`,
  {name}`FVM.GpuKit.syncLaunchSpec`.

: lawful

  Of a _binding_: meeting its obligations, among them one-thread agreement of its two memories, a
  decoder that always has an answer, and a _truncation-exact_ model; lawful on whole runs without
  the last. See {ref "bindings-what-a-binding-is"}[What a binding is]. Declarations:
  {name}`FVM.Memory.Binding.Binding.Lawful`, {name}`FVM.Memory.Binding.Binding.LawfulW`.

: layer

  A part of the _core_, mostly one folder of `FVM/Core/`; lowest first: base, iteration, program
  logic, machine, trace, effects, choice and memory. A module imports only its own layer and lower
  ones. Not a _library_. See
  {ref "maintaining-layers-and-imports"}[Layers and imports] and the {ref "core"}[table of layers].

: layer gate

  The _gate_ `scripts/layers.py`: every import goes to the importer's _layer_ or a lower one, a
  _library_'s where its row allows, and a language's where the row in its own package allows,
  checked there; nothing in FVM imports a language. See
  {ref "maintaining-layers-and-imports"}[Layers and imports],
  {ref "maintaining-libraries-and-imports"}[Libraries and imports] and
  {ref "building-a-language-checking-what-a-language-imports"}[Checking what a language imports].

: leaf

  Where a walk of the _walker_ ends: a command whose rule has no premise, a hypothesis, or a
  definition whose lemma is registered. See {ref "effects-layer-walking-a-definition"}[Walking a
  definition].

: least fixpoint

  The solution of a recursive equation that is _below_ every other; every loop and call of FVM is
  one. See {ref "background-a-loop-as-a-least-fixpoint"}[A loop as a least fixpoint]. Textbook
  name: least fixed point (Knaster–Tarski; Kleene's theorem is the continuous case).

: leave

  A member's going on once the barrier _phase_ it waits for has completed: the event `leave b n d`,
  where `d` says which _synchronising drops_ the leave follows. A true _barrier test_ that selects a
  completed phase is a leave too: its event `test b n (some m) d`, which a run's graph labels as the
  leave of phase `m`. A pool run's graph labels a rendezvous _meeting_'s leaves so too, the meeting
  as a phase, with `d` of `some n`. See {ref "pool-layer-barriers-in-the-pool"}[Barriers in the
  pool] and {ref "graphs-and-models-program-order-across-threads"}[Program order across threads].
  Declarations: {name}`FVM.Concurrency.PoolEv.leave`, {name}`FVM.Concurrency.PoolEv.test`,
  {name}`FVM.Concurrency.Lab.leave`.

: leaves the memory alone

  Of a step: every halted run of it ends with the memory it started from. See
  {ref "memory-layer-steps-that-leave-the-memory-alone"}[Steps that leave the memory alone].
  Declarations: {name}`FVM.Memory.MemPres`, {name}`FVM.Memory.memPres_iff_fixes`.

: lens

  A `get` and a `set` that reach a component of a state, under three laws. See
  {ref "memory-layer-a-lens-onto-the-memory"}[A lens onto the memory]. Declaration:
  {name}`FVM.Memory.Lens`. Textbook name: a very well-behaved lens.

: letter-first

  The _judgement after undefined behaviour_ over runs with _silenced threads_ whose _judge_ keeps
  each faulting move's events whole. See
  {ref "pool-layer-after-undefined-behaviour"}[After undefined behaviour],
  {ref "pool-layer-letter-first"}[Letter-first] and
  {ref "pool-logic-judgements-after-undefined-behaviour"}[Judgements after undefined behaviour].
  Declarations: {name}`FVM.Concurrency.LetterFirst.Reports`, {name}`FVM.Concurrency.Judge.whole`,
  {name}`FVM.Concurrency.LetterFirst.Reach.arb`,
  {name}`FVM.Concurrency.PSpec.not_reports_letterFirst`.

: level

  Of a _phase_ of a _barrier protocol_ or a _meeting_ of a _rendezvous protocol_: a number that
  orders the waits so that a pool cannot be stuck with a thread at a phase or a meeting: a thread
  waits at one only if every other _slot_ it holds that is not over has a higher level: a barrier
  slot at its next phase, a rendezvous slot at every meeting ahead of it. A rendezvous's levels
  never decrease along each member's meetings. Not a level of a launch's _geometry_. See
  {ref "pool-logic-barriers-and-the-phase-rule"}[Barriers and the phase rule] and
  {ref "pool-logic-barriers-and-rendezvous-together"}[Barriers and rendezvous together].
  Declarations: {name FVM.Concurrency.BarProtocol.level}`BarProtocol.level`,
  {name FVM.Concurrency.RdvProtocol.level}`RdvProtocol.level`,
  {name FVM.Concurrency.RdvProtocol.level_mono}`RdvProtocol.level_mono`,
  {name}`FVM.Concurrency.BarView.LevelOk`, {name}`FVM.Concurrency.RdvView.LevelOk`,
  {name}`FVM.Concurrency.BarCross`, {name}`FVM.Concurrency.RdvCross`.

  Also, of a _launch_'s _geometry_: one tier of its hierarchy of threads, outermost the one whose
  single unit is the _grid_, each unit of a level holding the same number of units of the next, and
  each unit of the innermost holding threads. A level gives the extent of its units per dimension,
  the barriers and rendezvous each unit has, and whether they are strict and keep _exit order_. Not
  the level of a phase or a meeting. See {ref "gpu-kit-the-geometry"}[The geometry]. Declarations:
  {name}`FVM.GpuKit.Level`, {name}`FVM.GpuKit.Geometry`.

: level rule

  In the _pool logic_, the rule that _levels_ express: a thread waits at a _phase_ only if every
  other barrier _slot_ it holds whose phases are not over has its next phase at a higher level, and
  at a _meeting_ only if every other rendezvous slot it holds has every meeting _ahead_ of it at a
  higher level. It keeps a pool from being stuck, with the _level rule across kinds_ when barriers
  and rendezvous are used together. See
  {ref "pool-logic-barriers-and-the-phase-rule"}[Barriers and the phase rule] and
  {ref "pool-logic-rendezvous-and-the-meeting-rule"}[Rendezvous and the meeting rule].
  Declarations: {name}`FVM.Concurrency.BarView.LevelOk`, {name}`FVM.Concurrency.RdvView.LevelOk`.

: level rule across kinds

  In the _pool logic_ with barriers and rendezvous together: a thread waits at a barrier's _phase_
  only if every rendezvous _slot_ it holds has every meeting _ahead_ of it at a higher level than
  the phase, and at a _meeting_ only if every barrier slot it holds whose phases are not over has
  its next phase at a higher level than the meeting. With each kind's own _level rule_, a wait asks
  every other slot the thread holds that is not over to be at a higher level. See
  {ref "pool-logic-barriers-and-rendezvous-together"}[Barriers and rendezvous together].
  Declarations: {name}`FVM.Concurrency.BarCross`, {name}`FVM.Concurrency.RdvCross`.

: lexicographic order

  Of pairs: a pair is smaller than another when its first component is smaller, or equal with a
  smaller second component; _well-founded_ on pairs of natural numbers. See
  {ref "logic-layer-well-founded-measures"}[Well-founded measures]. Declarations:
  {name}`FVM.Measure.lexNat`, {name}`FVM.Measure.lexNat_wf`.

: library

  A part of FVM beside the _core_ that a language built on FVM need not use, such as
  `Concurrency.Pool`, which gives the _pool_; built on some of the core's _layers_, on earlier
  libraries, or on none; the core never imports it. Not a _layer_. See {ref "libraries"}[Libraries]
  and {ref "maintaining-libraries-and-imports"}[Libraries and imports].

: lift

  The _local triple_ that a step that _leaves the memory alone_ gets from its _plain triple_, stated
  at every _owned part_. See {ref "memory-layer-steps-that-leave-the-memory-alone"}[Steps that leave
  the memory alone]. Declarations: {name}`FVM.Memory.LTriple.ofPresR`,
  {name}`FVM.Memory.LTriple.ofPresWP`.

: lift over accesses

  A _graph model_'s relation made to order whole accesses: an edge from one _access group_ to
  another reaches every event of the second, and the edges inside a group are dropped. A model
  that lifts its global order makes its accesses single-copy atomic. See
  {ref "graphs-and-models-whole-accesses-in-a-models-order"}[Whole accesses in a model's order].
  Declaration: {name}`FVM.Concurrency.RE.liftAccess`. Textbook name, of what it gives:
  single-copy atomicity of mixed-size accesses.

: literal

  A term that spells a value out, as the _front end_'s output in a proof file. See
  {ref "frontend-kit-programs-as-literals"}[Programs as literals].

: litmus test

  A small concurrent program with one outcome, and the question whether a model allows it. See
  {ref "graph-models"}[Weak memory models] and {ref "graph-models-how-the-models-are-checked"}[How
  the models are checked]. Textbook names of the graphs chapter's: message passing (MP) for its flag
  program, load buffering (LB) for its _crossed reads_, 2+2W for its opening cycle of writes.

: live

  Of the _activation_ at depth `k` of a state: `k` is at most the state's _depth_. Not a _live
  object_. See {ref "trace-layer-depths-and-requirements"}[Depths and requirements].

: live object

  Of a _registry of initialised objects_: an object that the registry holds and that no destruction
  has marked destroyed since the registry took it in or last initialised it. Initialising it again
  as its kind is _undefined behaviour_. Not _live_, which is said of an activation. See
  {ref "sync-objects-the-registry-of-initialised-objects"}[The registry of initialised objects].
  Declarations: {name}`FVM.SyncObjects.Obj`, {name}`FVM.SyncObjects.Registry.note`.

: local triple

  The memory layer's triple, through a _lens_: whatever else the start state owns, the end state
  still owns. Not the _bare local triple_, {name}`FVM.Memory.LTripleBare`. See
  {ref "memory-layer-the-local-triple"}[The local triple]. Declaration: {name}`FVM.Memory.LTriple`.
  Textbook name: a triple of separation logic, with the frame rule built in.

: locality

  What the laws give a lawful _memory model_: a _request_'s specification speaks of the _owned part_
  and the _global part_ only. See {ref "memory-layer-from-the-laws-to-locality"}[From the laws to
  locality]. Textbook name: the frame property of a local action.

: lock resource

  A mutex's invariant in the _shared resource_: the lock word and the protected resource when free,
  half the word and the holder's _token_ when held. See
  {ref "sync-objects-the-lock-in-the-pool-logic"}[The lock in the pool logic]. Declaration:
  {name}`FVM.SyncObjects.Lock.res`. Textbook name: a lock invariant.

: lockstep simulation

  Two loops have equal runs from related states when one computation runs both steps together. A
  _refinement_'s loops also go round in lockstep, the target's refining the source's. See
  {ref "iteration-layer-when-two-loops-are-equal"}[When two loops are equal] and
  {ref "choice-layer-refinement-through-loops"}[Refinement through loops]. Declaration:
  {name}`FVM.iter_sim`. Textbook name: lockstep bisimulation, or a relational coupling of the two
  steps.

: log

  The list of _events_ in the _log base_'s state. Not a _run log_ or an _access log_. See
  {ref "bases-the-log-base"}[The log base].

: log base

  The _base_ `StateT (List Ev) Option`: `Option` with a _log_ in its state. See
  {ref "bases-the-log-base"}[The log base] and {ref "bases-erasure-to-the-log-base"}[Erasure to the
  log base]. Declarations: {name}`FVM.LogBase`, {name FVM.LogM}`LogM`, the _semantic monad_ over it.

: log image

  Of a _graph model_: the _run logs_ that some well-formed consistent graph _fits_. See
  {ref "pool-graph-logs-that-a-consistent-graph-fits"}[Logs that a consistent graph fits].
  Declarations: {name}`FVM.Concurrency.LogCons`, {name}`FVM.Concurrency.logCons_prefixReachable`.

: logging memory

  A memory model with an _access log_ in its _global part_, to which each successful operation
  appends its _accesses_. See {ref "pool-graph-the-logging-memory"}[The logging memory].
  Declarations: {name}`FVM.Concurrency.Logged`, {name}`FVM.Concurrency.Logged.delta`. Textbook name:
  an instrumented semantics.

: logical call

  An index of a recursive function's contracts: the arguments of a call together with _ghosts_,
  such as the caller's history, mapped to the argument of the call that it runs. See
  {ref "memory-layer-partial-correctness"}[Partial correctness]. Declarations:
  {name}`FVM.Memory.LTriple.rec_ghost`, {name}`FVM.Memory.LTriple.admissible_family`.

: `LogM`

  The _semantic monad_ over the _log base_, to which the _erasure_ maps {name FVM.SemM}`SemM`. See
  {ref "effects-layer-the-monad-logm-and-the-erasure"}[The monad `LogM` and the erasure] and
  {ref "effects-layer-triples-through-the-erasure"}[Triples through the erasure]. Declarations:
  {name}`FVM.LogM`, {name}`FVM.SemM.triple_erase_iff`.

: loop-closing jump

  A jump of a _control-flow graph_ whose target _dominates_ the block that jumps. Not a _back edge_
  of a loop step. See {ref "frontend-kit-natural-loops-and-reducibility"}[Natural loops and
  reducibility]. Declaration: {name}`FVM.FrontendKit.Loops.backEdges`. Textbook name: back edge, in
  control-flow-graph theory.

: loop continuation

  `kont X`, which sends `.inl s'` to `X s'` and `.inr r` to `pure r`. See
  {ref "base-layer-a-loop-is-a-step-function"}[A loop is a step function]. Declaration:
  {name}`FVM.kont`.

: loop-free

  With no loop, as rule 2 asks of a _frame semantics_' _primitives_: a function loops by
  {name FVM.FrameSem.fstep}`fstep` continuing with `.inl`, which the _machine_ repeats. On
  {name}`FVM.SemT`, _adequacy_ needs only _primitives that never diverge_. See
  {ref "machine-layer-three-rules-for-a-frame-semantics"}[Three rules for a frame semantics] and
  {ref "trace-layer-loop-free-primitives"}[Loop-free primitives].

: loop header

  Of blocks solved one loop at a time: the block that every cycle of jumps passes through, whose
  equation remains once the other blocks are substituted away. See
  {ref "iteration-layer-solving-one-loop-at-a-time"}[Solving one loop at a time]. Declaration:
  {name}`FVM.bekic_subst`.

: loop invariant

  An assertion on _loop states_ that holds at the start and that every step keeps. See
  {ref "logic-layer-floyd-rules-for-iter"}[Floyd rules for `iter`]. Textbook name: loop invariant.

: loop operator

  `iter step s`, the one loop of FVM: it runs the _step function_ `step` from `s` until a step
  leaves. See {ref "base-layer-a-loop-is-a-step-function"}[A loop is a step function]. Declaration:
  {name}`FVM.iter`.

: loop rotation

  Turning `while c do b` into a test of `c` followed by `do b while c`; the _rolling rule_ is its
  equation. See {ref "iteration-layer-sequencing-and-moving-code"}[Sequencing and moving code].
  Declaration: {name}`FVM.iter_dinatural`. Textbook name: loop rotation (loop inversion).

: loop state

  The argument of a _step function_, from which a loop takes its next step. See
  {ref "base-layer-a-loop-is-a-step-function"}[A loop is a step function].

: lost update

  Two SC _updates_ of one location in two threads that both read no write, one coherence-before the
  other, so that the first one's write is lost: _coherence-only_ with _every source joint_ accepts
  it, SC does not.
  See {ref "bindings-drf-sc"}[DRF-SC].

: lowering

  The construction of a _memory model_ over the _shared part_ of a state from the _whole memory_:
  each request of the new model runs as a request of the whole memory at a _thread part_. See
  {ref "memory-layer-a-memory-over-the-shared-part"}[A memory over the shared part]. Declarations:
  {name}`FVM.Memory.Lowering`, {name}`FVM.Memory.Lowering.model`,
  {name}`FVM.Memory.Lowering.lawful`.

: lowest monad

  Of a theorem about runs: the least rich monad where it holds, where FVM states it once:
  {name}`FVM.SemB`, {name}`FVM.SemT` or the _semantic monad_. See
  {ref "bases-one-theorem-on-four-monads"}[One theorem on four monads]. Declarations:
  {name}`FVM.SemM.run_eq_semB`, {name}`FVM.SemM.machineStep_at`, {name}`ReaderT.triple_run_iff`.

: `lvcgen`

  The tactic that proves a _local triple_ by walking the program: steps through their `@[lspec]` or
  plain triples, loops through _total_ rules, facts on the state through _keep lemmas_; options
  bound the time that a walk which cannot succeed takes. See
  {ref "memory-layer-the-symbolic-executor"}[The symbolic executor]. Textbook name: symbolic
  execution with separation logic.

# M
%%%
tag := "glossary-m"
number := false
htmlSplit := .never
%%%

: machine

  The semantics of calls with an explicit _stack_, each step running at most one _primitive_. See
  {ref "machine-layer-the-machine"}[The machine]. Declaration: {name}`FVM.runM`. Textbook name:
  abstract machine; its stack is the big step's continuation as data (defunctionalisation).

: machine-closed

  Of fairness: every finite prefix of an admissible schedule extends to an admissible fair one. See
  {ref "pool-layer-fairness"}[Fairness]. Declarations: {name}`FVM.Concurrency.MachineClosed`,
  {name}`FVM.Concurrency.safety_indep`. Textbook name: machine closure (Abadi and Lamport).

: main axiom

  Of a _graph model_ in the _relational language_: an axiom that asks for one order of all the
  events, whatever their locations, that agrees with the edges it lists; SC's is
  `acyclic (po ∪ rf ∪ co ∪ fr)`. Not a _coherence axiom_. See
  {ref "graphs-and-models-models-in-a-relational-language"}[Models in a relational language].

: match

  Of two runs in a _refinement_: both halted, with the same events and related results and states,
  or neither ends, with equal streams. See {ref "choice-layer-matching-runs"}[Matching runs].
  Declaration: {name}`FVM.SemM.Match`.

: maximal

  Below nothing but itself, as a run that ended is. See
  {ref "iteration-layer-enough-fuel-gives-the-loop"}[Enough fuel gives the loop]. Declaration:
  {name}`FVM.iter_eq_iterFuel_of_maximal`. Textbook name: maximal element.

: may see

  Of a read, under an order: a write to the read's location that the read does not happen before,
  with no other write to the location between them. See {ref "bindings-what-a-race-does"}[What a
  race does]. Declaration: {name}`FVM.Concurrency.Graph.MaySee`.

: measure

  A value that decreases at each round of a loop or recursive call: a natural number, or in a total
  rule's _well-founded form_ a value of a _well-founded_ order; on an _event step_, a value that
  decreases at each _silent_ step, a natural number in the measure rule and a value of any
  _well-founded_ order in the per-activation rule, or at each step that continues, silent or not, in
  the measure rule for termination, which takes any _well-founded_ order. See
  {ref "logic-layer-floyd-rules-for-iter"}[Floyd rules for `iter`],
  {ref "logic-layer-well-founded-measures"}[Well-founded measures],
  {ref "trace-layer-the-measure-rule-for-silent-steps"}[The measure rule for silent steps] and
  {ref "trace-layer-terminating-step-sequences"}[Terminating step sequences]. Textbook name:
  variant, or ranking function.

: measure that reads the state

  A _measure_ whose value at a loop state, a jump or a call is computed from it and from the
  assertions' arguments, such as a counter kept in memory, given as a
  {name Std.WP.Variant}`Variant`. It is a _ghost measure_ that the state fixes, so no index is left
  to choose. See {ref "logic-layer-a-measure-in-the-state"}[A measure in the state]. Declarations:
  {name}`FVM.iter_total_variant`, {name}`FVM.runBM_total_variant`, {name}`FVM.rec_total_variant`,
  {name}`FVM.callBig_rec_total_variant`.

: meet

  `P ⊓ Q`, the greatest _assertion_ that implies both: "`P` and `Q`". See
  {ref "background-triples-and-weakest-preconditions"}[Triples and weakest preconditions]. Textbook
  name: meet, or greatest lower bound.

: meeting

  Of a _rendezvous_: the _pending_ arrivals with one key and one _member list_, numbered when the
  first opens it; it completes once each member has arrived at it or quit, and gives each member
  that arrived its _gather_. A pool run's graph labels it as a _barrier_'s _phase_ of its number,
  the rendezvous in the barrier's place: its arrivals as arrivals at that phase, of their kind, and
  its leaves as that phase's leaves
  ({ref "pool-graph-reading-the-graph-off-the-keys"}[Reading the graph off the keys]). See
  {ref "pool-layer-the-rendezvous-object"}[The rendezvous object]. Declarations:
  {name}`FVM.Concurrency.Rdv.arrivals`, {name}`FVM.Concurrency.Rdv.complete`.

: meeting number

  Of a _meeting_ of a _rendezvous_: the number the rendezvous gives it when its first arrival opens
  it, its next number, which only grows; so the rendezvous and the number name one meeting along the
  whole run, though one _member list_ may meet many times. A member waits for its meeting by
  number, and the events of its arrival and leave name it. Not a meeting's index in a _rendezvous
  protocol_; the _ghost component_ records the number of each of the protocol's meetings. See
  {ref "pool-layer-the-rendezvous-object"}[The rendezvous object]. Declarations:
  {name FVM.Concurrency.Rdv.next}`Rdv.next`, {name FVM.Concurrency.Rdv.meet_fresh}`Rdv.meet_fresh`.

: meeting rule

  Of a _rendezvous protocol_: at each _meeting_, whatever _payloads_ its attending members bring,
  what they hand in, separately, entails what they all take out of the _gather_ those payloads make,
  which lists the attending members only; so a meeting redistributes its attending members'
  resources. See {ref "pool-logic-rendezvous-and-the-meeting-rule"}[Rendezvous and the meeting
  rule]. Declaration: {name FVM.Concurrency.RdvProtocol.rule}`RdvProtocol.rule`.

: member gone

  Of a _barrier_: a member that has dropped out for good, which counts as arrived from the phase its
  drop counts in; of a _rendezvous_: a thread that has _quit_, which counts as arrived at every
  _meeting_ that lists it and is absent from what they gather. A further arrival, drop or quit by a
  member gone is a _barrier fault_. See {ref "pool-layer-the-barrier-object"}[The barrier object]
  and {ref "pool-layer-the-rendezvous-object"}[The rendezvous object]. Declarations:
  {name FVM.Concurrency.Bar.exited}`Bar.exited`, {name FVM.Concurrency.Rdv.gone}`Rdv.gone`,
  {name FVM.Concurrency.BarFail.gone}`BarFail.gone`.

: member list

  Of an arrival at a _rendezvous_: the threads of the _meeting_ it is for, the arriving thread among
  them, as the language passes them. The rendezvous neither sorts it nor removes repeats, so one set
  in two orders makes two meetings, and a thread listed twice is gathered twice. See
  {ref "pool-layer-the-rendezvous-object"}[The rendezvous object]. Declarations:
  {name FVM.Concurrency.RArr.members}`RArr.members`,
  {name FVM.Concurrency.RdvProtocol.mem}`RdvProtocol.mem`.

: memory block

  A group of _cells_ of a _memory model_, which may have a _record_. Not a _block_ of a program. See
  {ref "memory-layer-memory-models"}[Memory models].

: memory event

  An event that the pool reads off the memory through the _hook_, after the step's own events. See
  {ref "pool-layer-memory-events-in-the-run"}[Memory events in the run]. Declarations:
  {name FVM.Concurrency.PoolEv.mem}`PoolEv.mem`, {name}`FVM.Concurrency.tagMem`.

: memory model

  An instance of {name}`FVM.Memory.MemModel`: a _handler_, _items_ in _memory blocks_, a _global
  part_, _footprints_, an _invariant_, a _rely_ and an _error classifier_. Not a _graph model_. See
  {ref "memory-layer-memory-models"}[Memory models].

: min/max rule

  What a language allows a minimum or maximum of the library {ref "ieee-float"}[IEEE floating point]
  to give, for NaNs and signed zeros. See
  {ref "ieee-float-minimum-maximum-and-their-latitude"}[Minimum, maximum and their latitude].
  Declarations: {name}`FVM.IEEEFloat.MinMaxRule`, {name}`FVM.IEEEFloat.minCands`.

: mirrored path

  The rule that `FVM/Tests/Core/X.lean` tests `FVM/Core/X.lean`, and has its _layer_. See
  {ref "maintaining-where-the-code-lives"}[Where the code lives] and
  {ref "maintaining-layers-and-imports"}[Layers and imports].

: miss

  The _response_ of the _induced action_ where the _owned part_ does not _cover the footprint_. See
  {ref "memory-layer-the-induced-action"}[The induced action]. Declaration:
  {name}`FVM.Memory.IOut.miss`.

: missing source

  What a read of a pool run whose _source key_ no write carries reads from: an event outside the
  graph. See {ref "pool-graph-reading-the-graph-off-the-keys"}[Reading the graph off the keys].
  Declarations: {name}`FVM.Concurrency.missingSrc`, {name}`FVM.Concurrency.not_wf_of_srcOf_missing`.

: model of runs

  A predicate on runs, finite or infinite; the runs it accepts are _consistent_. See
  {ref "pool-layer-models-of-runs"}[Models of runs]. Declaration: {name}`FVM.Concurrency.RunModel`.
  Textbook name: an axiomatic memory model.

: modifies relation

  Of a request's _guarded locality_: how a success moves the _global part_, given the answer. See
  {ref "memory-layer-guarded-locality"}[Guarded locality].

: monad morphism

  A map from one monad's computations to another's that keeps `pure` and bind. See
  {ref "base-layer-changing-the-monad-under-a-loop"}[Changing the monad under a loop].

: monotone

  Of a function on computations: a more defined argument gives a more defined result. See
  {ref "background-a-loop-as-a-least-fixpoint"}[A loop as a least fixpoint] and
  {ref "logic-layer-contracts-of-recursive-functions"}[Contracts of recursive functions].
  Declarations: {name Lean.Order.MonoBind}`MonoBind`, {name}`FVM.monotone_iter`. Textbook name:
  monotone (order-preserving) function.

: move

  The pool's next action on a thread, a step or a wake-up, during which no other thread runs. See
  {ref "pool-layer-moves-and-pool-requests"}[Moves and pool requests]. Declarations:
  {name}`FVM.Concurrency.move`, {name}`FVM.Concurrency.MoveOk`, {name}`FVM.Concurrency.MoveFault`.

: mutex kind

  What a mutex does at a relock by its holder, and at an unlock or a condition wait by a thread
  that does not hold it, as POSIX's mutex types answer them, given by the language for each mutex:
  undefined behaviour for all three under the default type; for a normal mutex, a relock that
  blocks for good and undefined behaviour for the other two; for an error-checking one, an error
  number returned for each. For glibc's adaptive type, which checks no owner, the answers are
  glibc 2.35's (a relock blocks until another thread releases the mutex, for good when none does,
  and an unlock and a condition wait run), also where POSIX leaves the call undefined (the wait,
  and destroying a locked or waited-on mutex, which returns `EBUSY`, or `0` when no user remains),
  with two deviations from glibc: any use of a destroyed mutex is undefined behaviour, and a wait
  that finds the condition bound to another mutex, or to none yet, is outside the model. Not an
  _error kind_. See {ref "sync-objects-the-mutex"}[The mutex] and
  {ref "sync-objects-a-mutex-that-checks-no-owner"}[A mutex that checks no owner]. Declarations:
  {name}`FVM.SyncObjects.MutexKind`, {name}`FVM.SyncObjects.SyncOps.mutexKind`. Textbook name: a
  mutex type.

# N
%%%
tag := "glossary-n"
number := false
htmlSplit := .never
%%%

: named count

  A _count_ that an arrival at a _barrier_ names for its _phase_, as a barrier instruction that
  names its own count of threads does. The phase's first arrival that names one sets it, a later
  arrival of the phase that names none takes it, and one that names another is a _barrier fault_.
  Arrivals alone reach it, _members gone_ not counting, so no _synchronising drop_ precedes the
  leaves of the phase, and the next phase waits for the expected number again. See
  {ref "pool-layer-the-barrier-object"}[The barrier object]. Declarations:
  {name FVM.Concurrency.ArrOpt.need}`ArrOpt.need`, {name FVM.Concurrency.Bar.need}`Bar.need`,
  {name FVM.Concurrency.Bar.named}`Bar.named`,
  {name FVM.Concurrency.BarFail.count}`BarFail.count`.

: NaN policy

  A language's choice of NaN for a NaN result, from the operands and the default NaN. See
  {ref "ieee-float"}[IEEE floating point] and
  {ref "ieee-float-flagged-values-and-the-nan-a-language-chooses"}[Flagged values and the NaN a
  language chooses]. Declarations: {name}`FVM.IEEEFloat.NaNPolicy`,
  {name}`FVM.IEEEFloat.Out.resolve`. Textbook name: NaN propagation.

: natural loop

  Of a block `h` that a _loop-closing jump_ targets: `h` and the blocks that reach such a jump's
  source without passing through `h`. See
  {ref "frontend-kit-natural-loops-and-reducibility"}[Natural loops and reducibility]. Declarations:
  {name}`FVM.FrontendKit.Loops.inLoop`, {name}`FVM.FrontendKit.Loops.loopsAround`. Textbook name:
  natural loop, of each back edge.

: naturality

  The law that moves code run after a loop onto the loop's exit, inside it. See
  {ref "iteration-layer-sequencing-and-moving-code"}[Sequencing and moving code]. Declaration:
  {name}`FVM.iter_natural`. Textbook name: naturality, one of the five laws of Elgot iteration (the
  parameter identity of iteration theories).

: nest

  Of the _member lists_ of two _meetings_ of a strict _rendezvous_ that share a thread _known gone_
  at neither: the members that _attend_ the later meeting are all listed at the earlier one, such as
  a group and then one of its members alone. A _rendezvous protocol_ asks it of every such pair at
  a strict rendezvous, and it excludes a _clash_. Not a _nested loop_. See
  {ref "pool-logic-rendezvous-and-the-meeting-rule"}[Rendezvous and the meeting rule]. Declaration:
  {name FVM.Concurrency.RdvProtocol.uniform}`RdvProtocol.uniform`.

: nested loop

  A loop whose step is a loop; it equals the flat loop, for every _classifier_. See
  {ref "iteration-layer-nested-and-flat-loops"}[Nested and flat loops]. Declaration:
  {name}`FVM.iter_nest`.

: new owned part

  `b.after m m'`: the _owned part_ `b` after a step from `m` to `m'`, with the items that the step
  created. See {ref "memory-layer-coverage-and-the-new-owned-part"}[Coverage and the new owned
  part]. Declaration: {name}`FVM.Memory.Res.after`.

: no tearing among joint sources

  Of an _untorn_ read over several locations: the sources it reads that belong to an untorn access
  and whose modes are not _apart_ from its own belong to one write access; a location read from any
  other write, a plain one or one whose mode is apart, is not constrained. Not no _tearing_, which
  compares the sources of every untorn access, nor _no tearing in coherence_. See
  {ref "graphs-and-models-accesses-wider-than-a-location"}[Accesses wider than a location].
  Declarations: {name}`FVM.Concurrency.Graph.NoTearJ`, {name}`FVM.Concurrency.Graph.jsrc`.

: no tearing in coherence

  Of an _untorn_ read over several locations: no location is read from a write that a write of
  the access of another location's source follows in the coherence order at that location,
  whatever the modes of the sources. Unlike no _tearing_, it constrains a location read from a
  plain write. See {ref "graphs-and-models-accesses-wider-than-a-location"}[Accesses wider than a
  location]. Declaration: {name}`FVM.Concurrency.Graph.NoTearC`.

: non-trivial specification

  A specification that rules out some _behaviour_; on it, the _any-behaviour reading_ agrees with
  the ordinary one. See {ref "machine-layer-time-travel"}[Time travel]. Declaration:
  {name}`FVM.behAny_iff_exc`. Textbook name: none; they include every safety property but the
  trivial one, and every termination requirement.

# O
%%%
tag := "glossary-o"
number := false
htmlSplit := .never
%%%

: observable event

  An event of an _execution graph_ with no memory effect that the outside world sees, such as an
  output. See {ref "graphs-and-models-events-and-graphs"}[Events and graphs] and
  {ref "pool-graph-reading-the-graph-off-the-keys"}[Reading the graph off the keys]. Declaration:
  {name}`FVM.Concurrency.Lab.obs`.

: observable labels

  Of a _binding_: the label that each event a thread emits of its own, rather than the memory or the
  pool, takes in the graph, if any; an event with one is an _observable event_. A _request binding_
  takes them among the language's settings, with no default. See
  {ref "bindings-request-bindings"}[Request bindings] and
  {ref "pool-graph-reading-the-graph-off-the-keys"}[Reading the graph off the keys]. Declarations:
  {name FVM.Memory.Binding.Binding.obs}`Binding.obs`,
  {name FVM.Memory.Binding.Request.Settings.obs}`Request.Settings.obs`.

: observable sequence

  The payloads of a graph's _observable events_, along an order of its events. See
  {ref "pool-graph-exactness-of-step-checks"}[Exactness of step checks]. Declarations:
  {name}`FVM.Concurrency.Graph.obsSeq`, {name}`FVM.Concurrency.obsSeq_ids`,
  {name}`FVM.Concurrency.Reach.obsSeq`.

: observation of the context

  A request whose footprint the _context_ of an _owned part_ covers. See
  {ref "memory-layer-read-determinism-and-transport"}[Read determinism and transport]. Declaration:
  {name}`FVM.Memory.frame_outcome_kept`.

: observed step

  Of an _access policy_: the _observing request_, then the check at its answer; _unknown code_ when
  the lenses are disjoint and their writes commute. See {ref "memory-layer-access-policies"}[Access
  policies]. Declarations: {name}`FVM.Memory.policyStepObs`,
  {name}`FVM.Memory.ViaRun.observePolicy`.

: observer

  Of the _executable driver_: the function `tap` with which it folds a _summary_ of each state,
  taken before its step, and the step's events into the observer's own accumulator. Not an
  _observer right_. See {ref "trace-layer-an-executable-driver"}[An executable driver]. Declaration:
  {name}`FVM.Exec.loop`.

: observer right

  Of a _barrier protocol_, in the _pool logic_: the right to make a _barrier test_ of the barrier
  without being a member, for all its phases. The protocol fixes how many there are, none by
  default; they go to the barrier's creator at its creation and pass at a spawn as _slots_ do, and
  a phase of another barrier may carry them from one of its members to another. A test made with
  one never faults, answers as any test, takes nothing out and leaves the right with its holder; no
  arrival or drop takes it, and it binds its holder to no phase. Not the _observer_ of the
  executable driver. See {ref "pool-logic-barriers-and-the-phase-rule"}[Barriers and the phase
  rule]. Declarations: {name FVM.Concurrency.BarProtocol.observers}`BarProtocol.observers`,
  {name FVM.Concurrency.BarProtocol.oIdx}`BarProtocol.oIdx`.

: observing request

  Of an _access policy_: a memory _request_ that reads what the policy's check needs. See
  {ref "memory-layer-access-policies"}[Access policies]. Declaration:
  {name}`FVM.Memory.policyStepObs`, whose argument `obs` gives it for each _policy request_.

: open file description

  What one or more _descriptors_ refer to: a target, an access mode, status flags and an offset,
  shared by the descriptors that a duplication makes and by the process's threads; its reference
  count is a drawn _kernel location_. See {ref "os-the-os-state"}[The OS state]. Declarations:
  {name}`FVM.OS.Description`, {name}`FVM.OS.State.descriptions`,
  {name}`FVM.OS.Word.referenceCount`. Textbook name: an open file.

: oracle

  A function from _indices_ to answers, held by a reader around a language's monad, which
  {name FVM.choose}`choose` reads one index after the other. "The oracles" are the _internal oracle_
  and the _environment oracle_. See {ref "ideas-what-the-effects-and-choice-layers-add"}[What the
  effects and choice layers add], {ref "machine-layer-fixing-the-reader"}[Fixing the reader] and
  {ref "effects-layer-internal-choices-and-environment-answers"}[Internal choices and environment
  answers]. Declarations: {name}`FVM.Oracle`, {name}`FVM.Orc`.

: order across a creation

  In the bridge from whole runs to runs in order: the log order of two entries with an event, when
  an entry with no event between them, such as a barrier's _creation_, is about a thread or barrier
  of each. Not the _kept log order_. See
  {ref "bindings-from-whole-runs-to-runs-in-order"}[From whole runs to runs in order]. Declaration:
  {name}`FVM.Memory.Binding.Binding.UnlabLog`.

: ordered location

  A location whose accesses may have any mode, made safe by _happens-before_ ordering every two of
  them, one a write, such as a lock word; with _SC modes_ it gives _SC or lock modes_. See
  {ref "bindings-drf-sc"}[DRF-SC]. Declarations: {name}`FVM.Concurrency.Graph.OrdFree`,
  {name}`FVM.Concurrency.Graph.LockModes`.

: outcome

  A way a run stops without a result, other than running forever, such as an error. Not a _control
  decision_. See {ref "background-why-divergence-is-the-bottom"}[Why divergence is not an outcome],
  {ref "background-exception-postconditions"}[Exception postconditions],
  {ref "ideas-what-the-machine-layer-adds"}[What the machine layer adds] and
  {ref "machine-layer-the-monad-semb-and-its-base"}[The monad `SemB` and its base].

: outcome postcondition

  The part of the _exception postcondition_ on {name}`FVM.SemB` read on an _outcome_ and its state.
  See {ref "machine-layer-bounded-checks"}[Bounded checks] and
  {ref "machine-layer-time-travel"}[Time travel].

: over-approximate frame property

  Of the _induced action_: each _response_ of two composed parts is a _miss_ of one, or its response
  with the other composed back. See {ref "memory-layer-the-induced-action"}[The induced action].
  Declaration: {name}`FVM.Memory.ox_frame`. Textbook name: the OX frame property.

: overflow

  The stop of a run that would exceed its _budget_, an _outcome_. See
  {ref "machine-layer-budgets-and-cuts"}[Budgets]. Declaration: {name}`FVM.SemM.Overflow`.

: overflow threshold

  Of a binary floating-point format: its largest finite magnitude plus half a _unit in the last
  place_ of it, `2^(emax + 1) − 2^(emax − p)`, `p` the precision. A result rounded to nearest, ties
  to even, is infinite only when the exact value's magnitude is at least it. Not an _overflow_ of a
  _budget_. See {ref "ieee-float-encodings-and-values"}[Encodings and values] and
  {ref "ieee-float-rounding-error"}[How close a rounded value is]. Declarations:
  {name}`FVM.IEEEFloat.overflowThreshold`, {name}`FVM.IEEEFloat.roundAcc_rne_overflow`.

: owe

  An _activation_ owes _progress_, or a _return_, when a _requirement_ says so; one neither owing
  progress nor _exempt_ owes nothing and excuses no caller. Never "obligation". See
  {ref "trace-layer-depths-and-requirements"}[Depths and requirements] and
  {ref "trace-layer-activations-that-owe-a-return"}[Activations that owe a return].

: own, owned part

  A state owns an _assertion_ when a part of its _view_, an owned part, satisfies it. Not _own
  state, own step_, nor _own part of an entry_. See {ref "memory-layer-ownership"}[Ownership] and
  {ref "memory-layer-the-view-and-its-parts"}[The view and its parts]. Declarations:
  {name}`FVM.Memory.own`, {name}`FVM.Memory.ViewPart`.

: own part of an entry

  Of a thread's entry in a _pool configuration_: the entry with the marks of a join and a detach
  cleared, that is its id, language state, status, history and count of creations, which no other
  thread's move changes. Not _own, owned part_. See
  {ref "pool-layer-each-threads-facts-along-every-judged-run"}[Each thread's facts along every
  judged run]. Declaration: {name}`FVM.Concurrency.Thr.own`.

: own state, own step

  Of the _activation_ at depth `k`: a state at that depth, and a step between two such states. See
  {ref "trace-layer-the-per-activation-rule"}[The per-activation rule].

: owner word

  The 32-bit word `n + 1` of the thread whose owner code is `n`, if `n + 2 < 2^32`: the lock word
  of a mutex that the thread holds. The owner code is the language's numbering of its threads, such
  as the _code_ of the thread's id. See {ref "sync-objects-the-mutex"}[The mutex]. Declarations:
  {name}`FVM.SyncObjects.ownerWord`, {name}`FVM.SyncObjects.SyncOps.owner`.

# P
%%%
tag := "glossary-p"
number := false
htmlSplit := .never
%%%

: partial correctness

  A triple whose _divergence postcondition_ is {name}`True`, so that it allows runs that never end.
  See {ref "background-partial-and-total-correctness"}[Partial and total correctness] and, for the
  _local triple_, {ref "memory-layer-partial-correctness"}[Partial correctness].

: partial decoder

  A function `Nat → Option α` onto an _allowed set_ that may be empty, giving `none` exactly when it
  is. See {ref "choice-layer-partial-decoders"}[Partial decoders]. Declaration:
  {name}`FVM.PartialDecoder`.

: `partial_fixpoint`

  Lean's keyword that defines a function as the _least fixpoint_ of a _monotone_ body. See
  {ref "background-a-loop-as-a-least-fixpoint"}[A loop as a least fixpoint] and
  {ref "base-layer-recursion-through-a-loop"}[Recursion through a loop]. Textbook name: recursion by
  least fixpoint, as in domain theory.

: partial stream

  A function `Str E` from _indices_ to `Option E`, the events known so far, such as the _trace_ of a
  run that never ends. See {ref "bases-events-histories-and-streams"}[Events, histories and
  streams]. Declaration: {name}`FVM.Str`. Textbook name: without a _gap_, the finite or infinite
  streams, ordered by prefix.

: `PartialWP`

  The type class: a triple is _admissible_ whenever its precondition and exception postcondition
  satisfy the side condition `divOK`. See {ref "logic-layer-admissible-triples"}[Admissible
  triples]. Declaration: {name}`FVM.PartialWP`.

: passes

  Of an axiom `acyclic r` or `irrefl r`: by the sink theorem's rules, a new event is a _sink_ of
  `r`. See {ref "graphs-and-models-extension-by-a-sink"}[Extension by a sink]. Declarations:
  {name}`FVM.Concurrency.Ax.Leaves`, {name}`FVM.Concurrency.Cat.cons_of_sink`.

: past-determined

  Of a _model of runs_: it accepts a run exactly when a check accepts each event against the earlier
  ones; exactly the _safety properties_. See {ref "pool-layer-models-of-runs"}[Models of runs].
  Declarations: {name}`FVM.Concurrency.PastDetermined`, {name}`FVM.Concurrency.pastDetermined_iff`.

: path compression

  Stepping a loop on, after each step, while the state is not a _cut point_; it never changes the
  loop. See {ref "iteration-layer-path-compression"}[Path compression]. Declarations:
  {name}`FVM.comp`, {name}`FVM.iter_comp`.

: payload

  Of an arrival at a _rendezvous_: the value the thread brings to its _meeting_, encoded as a list
  of naturals. See {ref "pool-layer-the-rendezvous-object"}[The rendezvous object]. Declaration:
  {name FVM.Concurrency.RArr.val}`RArr.val`.

: pending

  Of an arrival at a _rendezvous_: still waiting, at a _meeting_ not yet completed. Of a join:
  waiting for a thread that has not finished; while two joins of one thread are pending, either may
  wake up into a _bad join_. Of a barrier _slot_, in the _pool logic_: arrived at its _phase_
  without waiting and not yet out, its holder running on; the barrier counts it as a waiting slot,
  and its holder takes its share out with a true _barrier test_ of the phase. Not the _pending
  count_. See {ref "pool-layer-the-rendezvous-object"}[The rendezvous object],
  {ref "pool-layer-waits"}[Waits] and {ref "pool-logic-barriers-and-the-phase-rule"}[Barriers and
  the phase rule]. Declarations: {name FVM.Concurrency.Rdv.pending}`Rdv.pending`,
  {name}`FVM.Concurrency.Cfg.joinPending`, {name FVM.Concurrency.BarSlot.pend}`BarSlot.pend`.

: pending count

  Of a _phase_ of a _barrier_: the transactions the phase waits for besides its arrivals, in the
  unit the language counts them in. An operation, an arrival or one on the count alone, raises it by
  an expectation and lowers it by a completion; it goes below zero when completions come first. It
  is the phase's: a completion counts in the phase open when it comes. The phase completes when its
  _count_ is reached and its pending count is zero. An operation may name a bound on it; a count
  that the operation leaves outside that bound is a _barrier fault_. In the _pool logic_, the slots
  raise it with their arrivals and the _completion rights_ lower it. Not the count. See
  {ref "pool-layer-the-barrier-object"}[The barrier object] and
  {ref "pool-logic-pending-counts"}[Pending counts]. Declarations:
  {name FVM.Concurrency.Bar.tx}`Bar.tx`, {name FVM.Concurrency.BarArr.tx}`BarArr.tx`,
  {name FVM.Concurrency.Bar.full}`Bar.full`.

: per-access reading

  The reading of an _update_'s _joint source writes_ decided for the whole access: it also asks the
  access to read consecutive events of one write access, accepts every graph that _event by event_
  accepts, and makes SC's variant not _extensible_ by a _sink_. Not _event by event_, nor
  _every source joint_. See
  {ref "graphs-and-models-accesses-wider-than-a-location"}[Accesses wider than a location].
  Declaration: {name}`FVM.Concurrency.JointRel.acc`.

: per-activation rule

  The rule {name}`FVM.TStep.activation_ok`: on steps that push at most one frame, an invariant, a
  well-founded measure and the _call premise_ show that a live _activation_ is _excused_ wherever it
  is _silent forever above_ its depth. See {ref "trace-layer-the-per-activation-rule"}[The
  per-activation rule]. Declarations: {name}`FVM.TStep.ActivationPremises`,
  {name}`FVM.TStep.FrameOK`.

: permission

  The share of an item that a _resource_ holds, in `(0, 1]`; only the full one writes. See
  {ref "memory-layer-permissions-and-resources"}[Permissions and resources]. Declaration:
  {name}`FVM.Memory.Perm`. Textbook name: fractional permission.

: phase

  Of a _barrier_: one round of arrivals, numbered from `0`; once complete, it never reopens. See
  {ref "pool-layer-the-barrier-object"}[The barrier object]. Declarations:
  {name FVM.Concurrency.Bar.phase}`Bar.phase`, {name}`FVM.Concurrency.Bar.settle`.

: phase order

  Of the barrier events of a log: at each _barrier_, the arrivals and drops of a _phase_, then its
  leaves, then the next phase's arrivals; at each _rendezvous_, likewise by _meeting_, in number
  order. See {ref "bindings-from-whole-runs-to-runs-in-order"}[From whole runs to runs in order].
  Declaration: {name}`FVM.Memory.Binding.PhaseSorted`.

: phase rule

  Of a _barrier protocol_: at each _phase_, what all the _slots_ hand in, separately, entails what
  they all take out; so a _barrier_ redistributes its members' resources. See
  {ref "pool-logic-barriers-and-the-phase-rule"}[Barriers and the phase rule]. Declaration:
  {name FVM.Concurrency.BarProtocol.phase_rule}`BarProtocol.phase_rule`.

: pipeline

  FVM's four _stages_: _commands_, _blocks_, one step that a _least fixpoint_ repeats, and
  _verification conditions_. See {ref "ideas"}[The main ideas].

: place

  Of a thread: its coordinates in nested groups of threads, outermost first, which a language with
  _scopes_ stamps in each access's _access mode_. Not a _position_. See
  {ref "graphs-and-models-scopes-places-and-proxies"}[Scopes, places and proxies]. Declarations:
  {name}`FVM.Concurrency.Place`, {name}`FVM.Concurrency.ModeClass.place`,
  {name}`FVM.Concurrency.Graph.PlacesAgree`.

: plain load

  Of the _wait queue_: the instance's load of the word at the caller's ordering, made from its
  accesses with no _ghost update_: the wait's read when it is not built to synchronise, and, when
  it is, the read that does not find the expected value. See
  {ref "sync-objects-what-a-language-supplies"}[What a language supplies]. Declarations:
  {name}`FVM.SyncObjects.QueueOps.loadOf`, {name}`FVM.SyncObjects.QueueOps.PlainSpec`.

: plain thread semantics

  A _thread semantics_ that adds nothing before or around a _machine_ step, and finishes the thread
  with the machine's result. See {ref "pool-layer-a-frame-semantics-as-a-pool-program"}[A frame
  semantics as a pool program]. Declarations: {name}`FVM.Concurrency.ThreadSem.Plain`,
  {name}`FVM.Concurrency.ThreadSem.run_machine`.

: plain triple

  A _triple_ of the program-logic layer, so called beside the _local triple_. It speaks of a run of
  the program alone. See {ref "memory-layer-the-local-triple"}[The local triple]. Declarations:
  {name Std.WP.Triple}`Triple`, {name}`FVM.Memory.LTriple.toTriple`.

: policed access

  The _policy step_ of an _access policy_, then the memory _request_ that its answer selects. See
  {ref "memory-layer-access-policies"}[Access policies]. Declaration:
  {name}`FVM.Memory.LTriple.policed`.

: policy request

  What a language asks of its _access policy_, such as an access. Not a _request_, nor a _pool
  request_. See {ref "memory-layer-access-policies"}[Access policies]. Declaration: the index `Req`
  of {name}`FVM.Memory.Policy`.

: policy state

  The component of the language state against which an _access policy_ judges; never owned. See
  {ref "memory-layer-access-policies"}[Access policies]. Declarations: the type `PS` of
  {name}`FVM.Memory.Policy`, reached by the lens `A` of {name}`FVM.Memory.policyStep`.

: policy step

  An _access policy_'s check as a program: a grant writes the new _policy state_, a refusal changes
  nothing. See {ref "memory-layer-access-policies"}[Access policies]. Declarations:
  {name}`FVM.Memory.policyStep`, {name}`FVM.Memory.LTriple.policy`.

: pool

  Threads run over one shared memory, one _move_ at a time: a loop over the _trace base_. See
  {ref "pool-layer"}[The pool]. Declarations: {name}`FVM.Concurrency.move`,
  {name}`FVM.Concurrency.Reach`, {name}`FVM.Concurrency.run`. Textbook names: the interleaving
  semantics; over a memory that answers each access at once, sequential consistency (SC), and weak
  outcomes for the outcomes it forbids.

: pool adequacy

  Of the _pool logic_: every configuration reached from one that satisfies the _pool invariant_
  satisfies it. Not _adequacy_. See {ref "pool-logic-adequacy-and-safety"}[Adequacy and safety].
  Declaration: {name}`FVM.Concurrency.adequacy`. Textbook name: the adequacy theorem of a program
  logic.

: pool configuration

  The state of a _pool_: the shared memory, the threads, the barriers and the _rendezvous_. Not a
  _configuration_. See {ref "pool-layer-programs-and-pool-configurations"}[Programs and pool
  configurations]. Declarations: {name}`FVM.Concurrency.Cfg`, {name}`FVM.Concurrency.Thr`.

: pool invariant

  Of a _pool specification_, the invariant of a configuration at a ghost state: the memory is well
  formed, only finished threads are joined, the ghost state agrees with the configuration, the ids
  form a _spawn tree_, and a part of the _view_ splits into the _shared resource_, each thread's
  assertion and the ghost state's resources. See {ref "pool-logic-the-pool-invariant"}[The pool
  invariant]. Declarations: {name}`FVM.Concurrency.PInv`, {name}`FVM.Concurrency.PInv.step`.

: pool logic

  The program logic of the _pool_: from _local triples_ of single steps, facts about every
  interleaving. See {ref "pool-logic"}[The pool logic].

: pool program

  What a language gives the _pool_: a _lens_, a thread's step, a _hook_ and an _error classifier_.
  See {ref "pool-layer-programs-and-pool-configurations"}[Programs and pool configurations].
  Declaration: {name}`FVM.Concurrency.Prog`.

: pool request

  A spawn or a _wait_: what a thread's step, by how it ends, asks of the _pool_. Not a _request_.
  See {ref "pool-layer-moves-and-pool-requests"}[Moves and pool requests]. Declarations:
  {name}`FVM.Concurrency.Next`, {name FVM.Concurrency.Next.spawn}`Next.spawn`,
  {name FVM.Concurrency.Next.block}`Next.block`, {name}`FVM.Concurrency.BarReq`,
  {name}`FVM.Concurrency.RdvReq`.

: pool specification

  Each thread's assertion per status and _error assertion_, a _shared resource_, _guarantees_, and a
  triple per step. See {ref "pool-logic-the-pool-specification"}[The pool specification].
  Declarations: {name}`FVM.Concurrency.PSpec`, {name}`FVM.Concurrency.SSpec`.

: pool step

  One step of the pool's run: the scheduler picks a thread that can move, which moves. See
  {ref "pool-layer-scheduling-and-the-run"}[Scheduling and the run]. Declaration:
  {name}`FVM.Concurrency.poolStep`.

: porf-acyclic

  Of a _graph model_: no well-formed _consistent_ graph has a cycle of _program order_,
  _reads-from_ and _causal edges_, so none of program order and reads-from. See
  {ref "graphs-and-models-closed-prefixes-and-the-construction"}[Closed prefixes and the
  construction]. Declarations: {name}`FVM.Concurrency.GraphModel.PorfAcyclic`,
  {name}`FVM.Concurrency.Graph.porfc`.

: position

  What a _base_ holds when a run starts, from which a _result view_ reads the run: nothing over
  `Option`, the events so far over a base that records them. Not a place in code, nor an _index_.
  See {ref "ideas-what-the-machine-layer-adds"}[What the machine layer adds],
  {ref "machine-layer-the-monad-semb-and-its-base"}[The monad `SemB` and its base] and
  {ref "bases"}[The bases]. Declaration: {name}`FVM.ResultView.Pos`.

: possibly infinite graph

  An _execution graph_ whose threads are _partial streams_ of _event labels_. See
  {ref "graphs-and-models-infinite-graphs"}[Infinite graphs]. Declarations:
  {name}`FVM.Concurrency.IG`, {name}`FVM.Concurrency.ConsistentInf`.

: post-UB rule

  Which of _truncation_ and _arbitrary continuation_ follows a _fault_ in the pool's reachability.
  Not a _judge_. See {ref "pool-layer-truncation-and-arbitrary-continuation"}[Truncation and
  arbitrary continuation]. Declarations: {name}`FVM.Concurrency.PostUB`,
  {name}`FVM.Concurrency.PostUB.Reach`.

: prefix-closed

  Of a _graph model_: every _closed prefix_ of a well-formed _consistent_ graph is consistent. See
  {ref "graphs-and-models-closed-prefixes-and-the-construction"}[Closed prefixes and the
  construction]. Declaration: {name}`FVM.Concurrency.GraphModel.PrefixClosed`.

: prefix-reachable

  Of a predicate on _run logs_ and a relation: each accepted log is related to one whose every
  prefix is accepted. See {ref "pool-layer-truncation-and-arbitrary-continuation"}[Truncation and
  arbitrary continuation]. Declarations: {name}`FVM.Concurrency.PrefixReachableBy`,
  {name}`FVM.Concurrency.PrefixReachable`.

: prefixed point

  A candidate `X` with `F X ⊑ X`, for a recursive definition of _body_ `F`. See
  {ref "background-showing-a-loop-is-below-something"}[Showing a loop is below something]. Textbook
  name: prefixed point (some texts swap "pre" and "post").

: prefixed-point rule

  The _least fixpoint_ is below every _prefixed point_: an _upper bound_ of a loop. See
  {ref "background-showing-a-loop-is-below-something"}[Showing a loop is below something].
  Declaration: {name}`FVM.iter_le_of_prefixed`. Textbook name: Park induction.

: primitive

  One of a _frame semantics_' three operations, {name FVM.FrameSem.init}`init`,
  {name FVM.FrameSem.fstep}`fstep` and {name FVM.FrameSem.resume}`resume`, which by rule 2 neither
  call nor loop. See {ref "ideas-calls"}[Calls], {ref "machine-layer-frames-and-primitives"}[Frames
  and primitives] and {ref "machine-layer-three-rules-for-a-frame-semantics"}[Three rules for a
  frame semantics].

: primitives that never diverge

  Of a _frame semantics_ over {name}`FVM.SemT`: each _primitive_'s run ends from every state,
  possibly with an _outcome_, as _adequacy_ needs; over {name FVM.SemM}`SemM`, the same at every
  oracle. See {ref "trace-layer-loop-free-primitives"}[Loop-free primitives] and
  {ref "effects-layer-primitives-that-never-diverge-at-every-oracle"}[Primitives that never diverge
  at every oracle]. Declarations: {name}`FVM.FrameSem.PrimsNoDiv`, {name}`FVM.SemT.NoDiv`,
  {name}`FVM.FrameSem.primsNoDiv_of_triples`, {name}`FVM.FrameSem.PrimsNoDivAll`.

: program order

  Of an _execution graph_: the transitive closure of each thread's order and of the edges at spawns,
  joins and barriers. See {ref "graphs-and-models-program-order-across-threads"}[Program order
  across threads]. Declaration: {name}`FVM.Concurrency.Graph.po`.

: program over requests

  A program each of whose threads, at each control, asks the memory one request and goes on at a
  control computed from the answer, finishes, spawns, joins or waits; it runs over both memories of
  a _binding_. See {ref "bindings-programs-over-requests"}[Programs over requests]. Declarations:
  {name}`FVM.Memory.Binding.RProg`, {name}`FVM.Memory.Binding.Binding.prog`.

: progress

  Of an _activation_: an _event_, its _return_ or the run's end within finitely many steps. Its lack
  is {name}`FVM.TStep.SilentAbove`. See {ref "trace-layer-depths-and-requirements"}[Depths and
  requirements]. Declarations: {name}`FVM.TStep.MakesProgress`,
  {name}`FVM.TStep.MakesProgress.not_silentAbove`.

: progress predicate

  The predicate on pool steps against which an infinite run is read, by default "the step emits an
  event". Not _progress_. See {ref "pool-layer-fairness"}[Fairness]. Declaration:
  {name}`FVM.Concurrency.stepEmits`.

: projection

  Of a _run log_ on a thread: that thread's events, in order. See
  {ref "pool-layer-threads-in-a-run-log"}[Threads in a run log]. Declaration:
  {name}`FVM.Concurrency.projThr`.

: proxy

  Of an access: its method of access, by number. A language with proxies makes two accesses through
  different proxies _apart_; a fence that bridges two proxies orders the accesses through one before
  it with those through the other after it. See
  {ref "graphs-and-models-scopes-places-and-proxies"}[Scopes, places and proxies]. Declarations:
  {name}`FVM.Concurrency.ModeClass.proxy`, {name}`FVM.Concurrency.RE.bridgedBy`.

: pull-back

  Of a model of the _relational language_ along a map of modes: it applies the map before each mode
  filter. See {ref "graph-models"}[Weak memory models] and
  {ref "graphs-and-models-access-modes"}[Access modes]. Declarations:
  {name}`FVM.Concurrency.Cat.comap`, {name}`FVM.Concurrency.Cat.cons_mapMd`.

# Q
%%%
tag := "glossary-q"
number := false
htmlSplit := .never
%%%

: quiet divergence

  Of an _activation_ that owes _progress_: from a state where it is live, it is _quiet forever
  above_ its depth and not _excused_, a _silent divergence_ of it too. See
  {ref "trace-layer-silent-divergence-of-an-activation"}[Silent divergence of an activation].
  Declarations: {name}`FVM.TStep.ActQuietDiv`, {name}`FVM.TStep.ActQuietDiv.actSilentDiv`.

: quiet forever above

  `QuietAbove prog k x`: from `x`, the run is _silent forever above_ `k`, and no state it reaches
  meets `prog`, which picks the steps that the language counts as progress though they emit
  nothing. With no such step, it is silent forever above `k`. See
  {ref "trace-layer-silent-divergence-of-an-activation"}[Silent divergence of an activation].
  Declarations: {name}`FVM.TStep.QuietAbove`, {name}`FVM.TStep.quietAbove_bot_iff`.

: quit

  Of a thread at a _rendezvous_: leaving it for good, at any time; a language usually asks for it at
  the thread's end. The thread then counts as arrived at every _meeting_ it is a member of, and is
  absent from what they gather, and its quit completes each open meeting at which it was the last
  member missing. See
  {ref "pool-layer-the-rendezvous-object"}[The rendezvous object]. Declaration:
  {name}`FVM.Concurrency.Rdv.quit`.

# R
%%%
tag := "glossary-r"
number := false
htmlSplit := .never
%%%

: race

  Two accesses to one location, at least one a write, that do not act together and that an order of
  _happens-before_ leaves unordered. Which order, and which accesses act together, is a binding's
  _race rule_'s; in the clock pass, two overlapping accesses, neither happening before the other,
  that are not both atomic accesses of exactly the same location; for _DRF-SC_, a _data race_ or an
  _apart race_. See {ref "bindings-what-a-race-does"}[What a race does] and
  {ref "races-how-the-pass-works"}[How it works] in Races along a run. Declarations:
  {name}`FVM.Concurrency.Graph.RaceR`, {name}`FVM.Memory.Races.HbRec.races`,
  {name}`FVM.Memory.Races.hbPairs`. Textbook name: data race.

: race rule

  Of a _binding_: what a _race_ does, one parameter with no default: the order races are measured
  with, which two accesses act together, what a _racing read_ reads and the error a race ends a run
  in. _The race rule_ is the one of C11's shape whose racing read reads a value of the language's
  and that makes no race an error. See {ref "bindings-what-a-race-does"}[What a race does] and
  {ref "bindings-the-race-rule"}[The race rule]. Declarations: {name}`FVM.Memory.Binding.RaceRule`,
  {name}`FVM.Memory.Binding.RaceRule.raceVal`.

: racing read

  Under a _race rule_: a read such that two among it and the writes it _may see_ race. See
  {ref "bindings-what-a-race-does"}[What a race does]. Declarations:
  {name}`FVM.Concurrency.Graph.RacyReadR`, {name}`FVM.Concurrency.Graph.RacyRead`.

: rank

  A number per event of a graph that grows along every immediate edge of _program order_, which
  then has no cycle. See {ref "pool-graph-reading-the-graph-off-the-keys"}[Reading the graph off the
  keys]. Declaration: {name}`FVM.Concurrency.Graph.po_acyclic_of_rank`.

: RC11

  A _graph model_ of C11's atomic and plain accesses, with an axiom against cycles of _program
  order_ and _reads-from_, which rules out _thin air_. See
  {ref "graph-models-rc11-and-coherence-only"}[RC11 and coherence-only]. Declaration:
  {name}`FVM.Memory.WeakModels.RC11.cat`. Textbook name: repaired C11.

: re-interleaving

  A _run log_ with the same _projection_ on every thread as another. See
  {ref "pool-layer-threads-in-a-run-log"}[Threads in a run log]. Declaration:
  {name}`FVM.Concurrency.SameThreads`.

: re-labelled oracle

  An oracle per move, at which a move of a re-ordered run draws again what it drew in the run. See
  {ref "pool-layer-re-labelled-oracles"}[Re-labelled oracles]. Declarations:
  {name}`FVM.Concurrency.Prog.KeyRelabel`, {name}`FVM.Concurrency.Prog.KeyRelabelOn`,
  {name}`FVM.Concurrency.Prog.Assembles`.

: read at the counters

  Of a computation: its runs that end move no counter back and depend on the oracles only between
  their start and end counters. See
  {ref "effects-layer-reading-the-oracles-only-at-the-counters"}[Reading the oracles only at the
  counters]. Declarations: {name}`FVM.TickReadAt`, {name}`FVM.TickRead`.

: read determinism

  Of a _memory model_: invariant states with the same _global part_ that agree on a _request_'s
  reads give it the same footprint and _response_. See {ref "memory-layer-the-laws"}[The laws].
  Declaration: {name}`FVM.Memory.ReadDetMemModel`.

: reading a triple back

  Turning a triple into a statement about runs. See
  {ref "logic-layer-reading-a-triple-back"}[Reading a triple back]. Declaration:
  {name}`FVM.wp_stack_eq`. Textbook name: adequacy of the logic.

: reading of a faulting move

  One answer to what a faulting move keeps in the judged run, the same for every faulting move:
  whether its writes stay, and whether the accesses of a move that is _undefined behaviour_ under
  every _oracle_ of its thread stay. Not the _any-behaviour reading_, nor the _reading of the
  excuse_. See {ref "pool-layer-readings-and-the-exact-verdict"}[Readings and the exact verdict].
  Declarations: {name}`FVM.Concurrency.Reading`, {name}`FVM.Concurrency.Judge.reading`.

: reading of the excuse

  Which _exempt_ activations _excuse_ another: {name}`FVM.Excuse.direct`, its direct callee only,
  if each activation answers for its callees' waits; {name}`FVM.Excuse.transitive`, any deeper one,
  if waiting on what may run forever is no fault. See {ref "trace-layer-excuses"}[Excuses].
  Declarations: {name}`FVM.Excuse`, {name}`FVM.Excuse.Covers`.

: reads-from

  Of an _execution graph_: the partial function from a read to its _source write_; a read with none
  is a _sourceless read_. See {ref "graphs-and-models-events-and-graphs"}[Events and graphs].
  Declarations: {name}`FVM.Concurrency.Graph`, {name}`FVM.Concurrency.Sourceless`.

: realise

  Of a state: it meets the _invariant_, has the given _global part_, and its _view_ contains the
  given _owned part_. See {ref "memory-layer-the-induced-action"}[The induced action]. Declaration:
  {name}`FVM.Memory.Realises`.

: record

  What can be owned of a _memory block_ apart from its _cells_, such as its length. See
  {ref "memory-layer-memory-models"}[Memory models]. Declaration:
  {name}`FVM.Memory.MemModel.info?`.

: reducible

  Of a _control-flow graph_: its jumps other than _loop-closing jumps_ form no cycle among the
  blocks reachable from the first. See
  {ref "frontend-kit-natural-loops-and-reducibility"}[Natural loops and reducibility]. Declaration:
  {name}`FVM.FrontendKit.Loops.reducible`. Textbook name: reducible flow graph.

: refinement

  The _target_ refines the _source_ when, from related states at every _environment oracle_, each
  target run _matches_ a source run or one ending in an _outcome_ read as any behaviour. See
  {ref "choice-layer-refinement"}[Refinement] and {ref "machine-layer-time-travel"}[Time travel].
  Declaration: {name}`FVM.SemM.RefinedBy`. Textbook names: refinement (Alive2); backward simulation
  (CompCert).

: region

  Of a progress _requirement_: the states at which the requirement that an _activation_ owes at a
  state still binds, given by a predicate `stay`; by default the whole activation, until it
  returns. A requirement on one loop binds while the activation runs it. See
  {ref "trace-layer-silent-divergence-of-an-activation"}[Silent divergence of an activation].
  Declarations: {name}`FVM.TStep.QuietIn`, {name}`FVM.TStep.ActQuietDivIn`.

: registry of initialised objects

  What a language may keep in its shared memory about the mutexes and condition variables that its
  calls have met: each object's address, its kind and whether it was destroyed. It judges each call
  whose first step the language notes, for the misuses that the object's words cannot show, such
  as a second initialisation.
  See {ref "sync-objects-the-registry-of-initialised-objects"}[The registry of initialised objects].
  Declarations: {name}`FVM.SyncObjects.Registry.note`, {name}`FVM.SyncObjects.noted`.

: regression test

  A test that the code still does what it did, run in every build. Not a _validation_ experiment.
  See {ref "maintaining-tests-and-validation"}[Tests and validation].

: relational language

  The language of _graph models_: axioms over a graph's relations, with difference and complement
  only in _static relations_. See
  {ref "graphs-and-models-models-in-a-relational-language"}[Models in a relational language].
  Declarations: {name}`FVM.Concurrency.Cat`, {name}`FVM.Concurrency.RE`.
  Textbook name: a fragment of the cat language of herd.

: release pattern

  In the races library's clock pass, when a language reads releases so: a release followed, in its
  thread's program order, by atomic writes to its location, through any of which an acquiring read
  synchronises with the release. See {ref "races-what-a-language-supplies"}[What a language
  supplies]. Declaration: {name}`FVM.Memory.Races.HbCfg.relThread`. Textbook name: the PTX memory
  model's release pattern of a release and a later strong write.

: release sequence

  In _RC11_: the writes after a releasing write through which an acquiring read still synchronises
  with it. See {ref "graph-models-rc11-and-coherence-only"}[RC11 and coherence-only]. Declarations:
  {name}`FVM.Memory.WeakModels.RC11.rs11`, {name}`FVM.Memory.WeakModels.RC11.rs20`. Textbook names:
  C11's and C++11's, in RC11's form (`rs11`); C++20's (`rs20`).

: relocatable

  Of a program of the _semantic monad_: its run depends on the _internal oracle_ and _counter_ only
  through the answers it consumes. See
  {ref "choice-layer-the-side-condition-on-the-source"}[The side condition on the source].
  Declarations: {name}`FVM.SemM.Reloc`, {name}`FVM.SemM.not_reloc_readTick`.

: rely

  The relation on a _memory model_'s _global parts_ that bounds how a successful _request_ may move
  them. See {ref "memory-layer-memory-models"}[Memory models] and
  {ref "memory-layer-unknown-code"}[Unknown code]. Declaration: {name}`FVM.Memory.MemModel.GRel`.
  Textbook name: a rely condition (rely-guarantee reasoning).

: rendezvous

  A pool object at which threads meet in _meetings_, each named by its _member list_, and pass
  values: each brings a _payload_ and leaves with the meeting's _gather_. See
  {ref "pool-layer-rendezvous"}[Rendezvous]. Declarations: {name}`FVM.Concurrency.Rdv`,
  {name}`FVM.Concurrency.RdvReq`, {name}`FVM.Concurrency.Cfg.rdvMove`.

: rendezvous protocol

  Of a _rendezvous_, in the _pool logic_, what its creation fixes for the proof: its members by
  thread id, its _meetings_ in one order, each member's and not one in time, with their keys and
  _member lists_, the members that _attend_ each, the _level_ of each meeting, whether the
  rendezvous is strict and keeps _exit order_, and what each attending member hands in with its
  _payload_ and takes out of each meeting, under the _meeting rule_. See
  {ref "pool-logic-rendezvous-and-the-meeting-rule"}[Rendezvous and the meeting rule]. Declaration:
  {name}`FVM.Concurrency.RdvProtocol`.

: replacement

  Of a _pool program_: its step function, with each step that ends in error kind
  {name FVM.Memory.ErrKind.ub}`ub` ended in any way after the same events and language state. See
  {ref "pool-layer-truncation-and-arbitrary-continuation"}[Truncation and arbitrary continuation].
  Declarations: {name}`FVM.Concurrency.Prog.Repl`, {name}`FVM.Concurrency.arb_sound`. Textbook name:
  replacing undefined behaviour by anything.

: replay

  Of oracles up to counters: the oracles answering as they do at the indices less than the counters,
  and zero from there on. See {ref "effects-layer-replaying-a-run"}[Replaying a run]. Declarations:
  {name}`FVM.Orc.replay`, {name}`FVM.TickReadAt.replay`, and for a pool's threads
  {name}`FVM.Concurrency.POrc.replay` ({ref "pool-layer-replaying-a-run"}[Replaying a run]).

: report

  A _judgement after undefined behaviour_ reports undefined behaviour when a run it asks a _model of
  runs_ about has a fault of error kind {name FVM.Memory.ErrKind.ub}`ub` and is _consistent_. See
  {ref "pool-layer-after-undefined-behaviour"}[After undefined behaviour]. Declarations:
  {name}`FVM.Concurrency.PostUB.Reports`, {name}`FVM.Concurrency.ReportsJ`.

: request

  An operation of a _memory model_ with its arguments, which the _handler_ answers. Not a _pool
  request_ or a _policy request_. See {ref "memory-layer-memory-models"}[Memory models] and
  {ref "memory-layer-operations-and-the-handler"}[Operations and the handler].

: request binding

  The _binding_ that the library Bindings gives over generic requests (reads, writes, updates and
  fences), generic in locations, values, modes and the model, for a language that judges accesses
  at their whole locations. It is lawful on whole runs for every model fit for the labels the
  language admits, over a nonempty type of locations, and so is its form under the _race rule_ when
  the model also reads only events. See {ref "bindings-request-bindings"}[Request bindings].
  Declarations: {name}`FVM.Memory.Binding.Request.binding`,
  {name}`FVM.Memory.Binding.Request.bindingRule`.

: requirement

  What a language asks of an _activation_: to make _progress_, or to _return_. It states this by
  predicates on a state and a depth, `owes` and `owesReturn`, beside `exempt`, which instead allows
  an activation to run forever; a progress requirement may bind only a _region_ of the activation.
  See {ref "trace-layer-activations-that-owe-progress"}[Requirements of activations] and
  {ref "trace-layer-depths-and-requirements"}[Depths and requirements].

: resolution of the internal choices

  One _internal oracle_, fixing every _internal choice_ of a run. See
  {ref "ideas-what-the-effects-and-choice-layers-add"}[What the effects and choice layers add].

: resource

  What an assertion of the memory layer holds: each item at a _permission_ with a value, or not at
  all. See {ref "memory-layer-permissions-and-resources"}[Permissions and resources]. Declaration:
  {name}`FVM.Memory.Res`.

: resource algebra

  How _resources_ compose: each item at a fraction, with agreement on the value, for every _memory
  model_. See {ref "memory-layer-the-fixed-resource-algebra"}[The fixed resource algebra].

: respect

  A _labelled run_ respects a graph when its order is a linearization of the graph's _program order_
  and _reads-from_. See {ref "pool-graph-exactness-of-step-checks"}[Exactness of step checks].
  Declaration: {name}`FVM.Concurrency.LabRun.Respects`.

: response

  What the _handler_ gives a _request_ at a state: an answer with a new state, or an _error_. Not an
  _outcome_. See {ref "memory-layer-memory-models"}[Memory models] and
  {ref "memory-layer-operations-and-the-handler"}[Operations and the handler]. Declarations:
  {name FVM.Memory.MemModel.run}`run`, the handler; {name}`FVM.Memory.MemModel.OutcomeAgree` and
  {name}`FVM.Memory.OwnedOutcome`, when two responses agree (the code says outcome for response).

: result

  The value of a run that halts without an _outcome_. Not a {name}`FVM.SemM.Res`, a whole run. See
  {ref "effects-layer-four-effects-in-one-monad"}[Four effects in one monad] and
  {ref "choice-layer-matching-runs"}[Matching runs].

: result view

  A type class on a _base_ that reads whether a run from a _position_ ended, and how. See
  {ref "ideas-what-the-machine-layer-adds"}[What the machine layer adds] and
  {ref "machine-layer-the-monad-semb-and-its-base"}[The monad `SemB` and its base].
  Declarations: {name}`FVM.ResultView`, {name}`FVM.ResultView.Logic`.

: resumption

  The control at which a blocked thread resumes, named by its _wait_. See
  {ref "pool-logic-the-pool-specification"}[The pool specification].

: return

  Of an _activation_: the depth falls under its own, or the run halts with a result that counts. No
  _excuse_ applies. See {ref "trace-layer-activations-that-owe-a-return"}[Activations that owe a
  return]. Declarations: {name}`FVM.TStep.Returns`, {name}`FVM.TStep.ActNoReturn`,
  {name}`FVM.TStep.not_actNoReturn_of_returns`, {name}`FVM.TStep.not_actNoReturn_of_halts`.

: revaluation

  Of a graph under the _race rule_: the graph with each _racing read_ given some value and some
  source; the race rule asks that the model accept one. See
  {ref "bindings-where-coherence-only-and-rc11-agree"}[Where coherence-only and RC11 agree].
  Declarations: {name}`FVM.Concurrency.Graph.RevalAt`, {name}`FVM.Concurrency.Graph.AcyclicReval`.

: reverse post-order

  The numbering of a _control-flow graph_'s blocks in reverse of the order in which a depth-first
  search finishes them. See {ref "frontend-kit-dominators-as-a-certificate"}[Dominators as a
  certificate].

: rolling rule

  The loop of `f` then `g` is `f` followed by the loop of `g` then `f`. See
  {ref "iteration-layer-sequencing-and-moving-code"}[Sequencing and moving code]. Declaration:
  {name}`FVM.iter_dinatural`. Textbook names: dinaturality (Elgot iteration; composition identity of
  iteration theories); rolling rule (fixed-point calculus).

: rule for updates that read no write

  Under _update atomicity_ with _every source joint_: of every _update_ that reads no write, is not
  a _racing read_ and has a _coherence-immediate predecessor_, no other write to its location
  precedes it in _happens-before_ in the graph where every such update reads its predecessor; judged
  on whole runs. See {ref "bindings-drf-sc"}[DRF-SC]. Declaration:
  {name}`FVM.Concurrency.Graph.UpdNoneOk`.

: run

  A run of a program: what it does from a start state, ending with a value, stopping with an
  _outcome_, or never ending. In the _pool_, also a finite or infinite sequence of events, which
  a _model of runs_ judges. See {ref "pool-layer-events-and-runs"}[Events and runs]. Declaration:
  {name}`FVM.Concurrency.Run`.

: run lemma

  The theorem that every thread's events in every log of a run with _silenced threads_ are none or
  accepted by its _automaton with data_, for a _judge_ that judges a faulting move by events of its
  thread only and an invariant of each thread's _own part of an entry_ that the moves follow; with
  _births_, one reading per thread, each thread the run creates tagged by its parent. See
  {ref "pool-layer-each-threads-facts-along-every-judged-run"}[Each thread's facts along every
  judged run]. Declarations: {name}`FVM.Concurrency.RunJ.accepts`,
  {name}`FVM.Concurrency.RunJ.ends_at`, {name}`FVM.Concurrency.ThreadAuto.Follows`,
  {name}`FVM.Concurrency.RunJ.births`. Textbook name: a proof of each thread alone, whose
  interference freedom the own part gives, after Owicki and Gries.

: run log

  The events of a finite run, or of an infinite run's first `n`, in order. Not the _log_ or the
  _access log_. See {ref "pool-layer-events-and-runs"}[Events and runs].

: run of a stream

  The _run_ of a partial stream's _known part_. See {ref "pool-graph-the-run-of-a-stream"}[The run
  of a stream]. Declaration: {name}`FVM.Concurrency.Run.ofStr`.

: RVWMO

  The RISC-V _graph model_, ordering a thread's accesses by annotations, fences, dependencies and
  pairing. See {ref "graph-models-rvwmo-an-ordering-model"}[RVWMO, an ordering model]. Declaration:
  {name}`FVM.Memory.WeakModels.Rvwmo.cat`. Textbook name: the RISC-V weak memory ordering.

# S
%%%
tag := "glossary-s"
number := false
htmlSplit := .never
%%%

: safe run

  Of the machine from a configuration: at every _oracle_, its run never _halts_ with an outcome the
  language counts as bad, has no _quiet divergence_ of an _activation_ that _owes_ progress in the
  _region_ of that requirement under the direct _reading of the excuse_ (by default, no _silent
  divergence_), and every activation that owes a return returns. Not _terminate_: a run that never
  ends may be safe. See {ref "effects-layer-safe-runs"}[Safe runs]. Declarations:
  {name}`FVM.SafeRun`, {name}`FVM.SafeRun.of_wp_total`, {name}`FVM.SafeRun.of_wp`,
  {name}`FVM.SafeRun.of_terminates`.

: safety

  What a triple proves when its _outcome postcondition_ excludes the _class of outcomes_. Not a
  _safety property_. See {ref "choice-layer-safety-along-a-refinement"}[Safety along a refinement]
  and {ref "choice-layer-the-strength-of-a-refinement"}[The strength of a refinement]. Textbook
  name: none exact; wider than a safety property of traces.

: safety along a refinement

  A triple proved on a _source_ gives one of every _target_ that refines it, its postcondition
  carried along the refinement's relations, under side conditions. See
  {ref "choice-layer-safety-along-a-refinement"}[Safety along a refinement]. Declaration:
  {name}`FVM.SemM.triple_of_refines`.

: safety judgement

  Of a program under a _binding_: no run consistent as a whole, with _silenced threads_, has
  undefined behaviour, ends `unsupported`, or raises an error of either kind through a _race_ or a
  _flag_. Not _safety_. Its exact form asks no undefined behaviour under any _reading of a faulting
  move_ instead, and follows from it. See
  {ref "bindings-safety-from-a-proof-of-the-sequential-program"}[Safety from a proof of the
  sequential program] and {ref "bindings-the-exact-safety-judgement"}[The exact safety judgement].
  Declarations: {name}`FVM.Memory.Binding.Binding.Safe`,
  {name}`FVM.Memory.Binding.Binding.safe_of_chain`, {name}`FVM.Memory.Binding.Binding.SafeExact`.

: safety property

  A _model of runs_ that accepts the empty run and every prefix of what it accepts, and an infinite
  run exactly when it accepts all its prefixes. See {ref "pool-layer-models-of-runs"}[Models of
  runs]. Declaration: {name}`FVM.Concurrency.IsSafety`. Textbook name: safety property (Lamport;
  Alpern and Schneider).

: SC

  The _graph model_ that puts all events in one order agreeing with _program order_ and
  _communication_. See {ref "graphs-and-models-sequential-consistency"}[Sequential consistency].
  Declaration: {name}`FVM.Concurrency.SC.cat`. Textbook name: sequential consistency.

: SC modes

  Of a graph: every event whose mode is atomic, releasing or acquiring is sequentially consistent,
  and every other access is plain; with _ordered locations_, _SC or lock modes_. A hypothesis of
  _DRF-SC_. See {ref "bindings-drf-sc"}[DRF-SC]. Declarations:
  {name}`FVM.Concurrency.Graph.ScModes`, {name}`FVM.Concurrency.Graph.LockModes`.

: SC or lock modes

  Of a graph: every event whose mode is atomic, releasing or acquiring is sequentially consistent or
  accesses an _ordered location_. See {ref "bindings-drf-sc"}[DRF-SC]. Declaration:
  {name}`FVM.Concurrency.Graph.LockModes`.

: SC order

  In _RC11_: an order between sequentially consistent accesses and fences, derived from
  _happens-before_ and _communication_. See {ref "graph-models-rc11-and-coherence-only"}[RC11 and
  coherence-only]. Declaration: {name}`FVM.Memory.WeakModels.RC11.psc`. Textbook name: the partial
  SC order `psc`.

: scope

  Of an access: a number `s`, which includes the threads whose _places_ agree with its own thread's
  on their first `s` coordinates; `0`, the default, includes every thread. Two modes are in each
  other's scope when each one's scope includes the other's place, and a language with scopes makes
  two modes out of each other's scope _apart_. See
  {ref "graphs-and-models-scopes-places-and-proxies"}[Scopes, places and proxies]. Declarations:
  {name}`FVM.Concurrency.ModeClass.scope`, {name}`FVM.Concurrency.ModeClass.inScope`,
  {name}`FVM.Concurrency.Scoped`.

: self-test

  A run of a _gate_ on violations planted for it: it must fail on each and pass a clean module. See
  {ref "maintaining-why-the-gates-test-themselves"}[Why the gates test themselves].

: semantic monad

  A reader of the _oracles_ around `SemT`; over the _log base_, its counterpart is
  {name FVM.LogM}`LogM`. See {ref "effects-layer-the-semantic-monad"}[The semantic monad].
  Declaration: {name}`FVM.SemM`.

: `SemB`

  The monad `ExceptT ε (StateT σ B)`, over a _base_ `B`, of the theorems about runs. See
  {ref "ideas-what-the-machine-layer-adds"}[What the machine layer adds] and
  {ref "machine-layer-the-monad-semb-and-its-base"}[The monad `SemB` and its base]. Declaration:
  {name}`FVM.SemB`.

: `SemM`

  The _semantic monad_. See {ref "effects-layer-four-effects-in-one-monad"}[Four effects in one
  monad]. Declaration: {name}`FVM.SemM`.

: `SemT`

  {name}`FVM.SemB` over the _trace base_; with _primitives that never diverge_, its _machine_ is the
  run of an _event step_. See {ref "trace-layer-the-monad-semt"}[The monad `SemT`]. Declaration:
  {name}`FVM.SemT`.

: separating conjunction

  `P ∗ Q`: the _resource_ splits into two composing parts satisfying `P` and `Q`; its unit is
  {name FVM.Memory.MProp.emp}`emp`. See {ref "memory-layer-permissions-and-resources"}[Permissions
  and resources]. Declaration: {name}`FVM.Memory.MProp.sep`. Textbook name: separating conjunction.

: separation tactics

  `sep_frame`, `sep_norm`, `sep_elim` and `sep_entail`, which prove entailments between _assertions_
  by cancelling _atoms_. See {ref "memory-layer-separation-tactics"}[Separation tactics]. Textbook
  name: frame inference, for `sep_frame`.

: sequencing

  A loop whose states split in two parts, the second never leading back to the first, runs the first
  part, then the second. See {ref "iteration-layer-sequencing-and-moving-code"}[Sequencing and
  moving code]. Declarations: {name}`FVM.iter_seq`, {name}`FVM.seqStep`, {name}`FVM.part1`. Textbook
  name: sequential composition.

: sequential memory

  Of a _binding_: the language's own single-threaded memory, answering the requests themselves,
  which the _guessing memory_ of a _lawful_ binding agrees with on one thread. See
  {ref "bindings-what-a-binding-is"}[What a binding is]. Declaration:
  {name FVM.Memory.Binding.Binding.runSeq}`Binding.runSeq`.

: setting

  A parameter of the _frame semantics_, such as a _budget_, that selects a variant of the semantics.
  See {ref "machine-layer-three-rules-for-a-frame-semantics"}[Three rules for a frame semantics].

: settled read

  A read of the _global part_, without a _request_, whose values the _rely_ keeps. See
  {ref "memory-layer-settled-reads-of-the-global-part"}[Settled reads of the global part].
  Declarations: {name}`FVM.Memory.Settled`, {name}`FVM.Memory.readSettled`. Textbook name: none
  exact; a read stable under the rely.

: setup

  The computation that a program runs before its first call, its initialisation, which returns
  that call; it runs at the same _oracles_ as the machine, and an _outcome_ of it ends the run. See
  {ref "effects-layer-the-executable-run"}[The executable run] and
  {ref "effects-layer-proving-termination"}[Proving termination]. Declarations:
  {name}`FVM.Exec.runCall`, {name}`FVM.TerminatesAfter`. Textbook name: initialisation, a program's
  start-up code.

: shared global part

  Of a _lowering_: the new memory's _global part_, an image of the _whole memory_'s. See
  {ref "memory-layer-a-memory-over-the-shared-part"}[A memory over the shared part]. Declaration:
  {name FVM.Memory.Lowering.gsh}`Lowering.gsh`.

: shared invariant

  Of a _lowering_: the new memory's invariant, the clauses of the _whole memory_'s on the _shared
  part_. See {ref "memory-layer-a-memory-over-the-shared-part"}[A memory over the shared part].
  Declaration: {name FVM.Memory.Lowering.SWf}`Lowering.SWf`.

: shared part

  Of a state split for a _lowering_: the part that all threads share, such as a heap. See
  {ref "memory-layer-a-memory-over-the-shared-part"}[A memory over the shared part]. Declaration:
  {name}`FVM.Memory.MemSplit`.

: shared resource

  Of a _pool specification_: a resource that no thread owns, on both sides of every step's triple.
  See {ref "pool-logic-the-shared-resource"}[The shared resource]. Declaration:
  {name FVM.Concurrency.PSpec.S}`PSpec.S`. Textbook name: a resource invariant, of concurrent
  separation logic.

: silenced thread

  A thread whose move ended in a fault of error kind {name FVM.Memory.ErrKind.ub}`ub`, and which
  takes no further move. See {ref "pool-layer-runs-with-silenced-threads"}[Runs with silenced
  threads]. Declarations: {name}`FVM.Concurrency.ReachJ`, {name}`FVM.Concurrency.LetterFirst.run`.

: silent

  Of a step: it emits no _event_. The word has this meaning only. See
  {ref "bases-events-histories-and-streams"}[Events, histories and streams]. Textbook name: an
  internal step, or τ step.

: silent cycle

  A nonempty _stretch_ of _silent_ steps, at a state's depth or more, from that state back to
  itself. See
  {ref "trace-layer-finding-a-silent-cycle"}[Finding a silent cycle]. Declarations:
  {name}`FVM.TStep.actSilentDiv_of_cycle`, {name}`FVM.TStep.detect`. Textbook name: a cycle of τ
  steps, found by Brent's algorithm.

: silent divergence

  A run that never ends and, from some point on, emits nothing: a {name FVM.T.div}`div` of a finite
  list. Of an _activation_ that owes _progress_: from a state where it is live, it is _silent
  forever above_ its depth and not _excused_, a silent divergence of the run too. See
  {ref "bases-four-divergence-postconditions"}[Four divergence postconditions] and
  {ref "trace-layer-silent-divergence-of-an-activation"}[Silent divergence of an activation].
  Declarations: {name}`FVM.TStep.ReachesSilentDiv`, {name}`FVM.TStep.ActSilentDiv`. Textbook name:
  CompCert's behaviour `Diverges`.

: silent forever

  Of a state of an _event step_: the run from it takes infinitely many steps, all _silent_. See
  {ref "trace-layer-event-steps"}[Event steps]. Declaration: {name}`FVM.TStep.SilentForever`.

: silent forever above

  `SilentAbove k x`: from `x`, the run never ends, emits nothing, and stays at _depth_ `k` or more.
  See {ref "trace-layer-depths-and-requirements"}[Depths and requirements]. Declarations:
  {name}`FVM.TStep.SilentAbove`, {name}`FVM.TStep.MakesProgress.not_silentAbove`.

: sink

  Of an event of an _execution graph_: no _reads-from_, _coherence order_, _from-reads_ or _program
  order_ edge leaves it. See {ref "graphs-and-models-extension-by-a-sink"}[Extension by a sink].
  Declaration: {name}`FVM.Concurrency.NewSink`.

: site

  Of a frame in a _GPU kernel_: the place of the call it runs or waits at. See
  {ref "gpu-kit-what-a-language-supplies"}[What a language supplies].

: slot

  A count of a thread's arrivals at a barrier, one per membership, kept only by a proof. In the
  _pool logic_, also the right to arrive at the barrier, held by one thread and passed at a spawn.
  See {ref "pool-layer-uniform-arrivals"}[Uniform arrivals], the module
  {ref "pool-layer-fvmconcurrencybarrieruniformphase"}[`Pool.Barrier.Uniform.Phase`] of the pool,
  and {ref "pool-logic-barriers-and-the-phase-rule"}[Barriers and the phase rule]. Declarations:
  {name}`FVM.Concurrency.Slots`, {name}`FVM.Concurrency.BarAcct`, {name}`FVM.Concurrency.BarSlot`.
  Textbook name: a _ghost_ (auxiliary) variable; in the pool logic, a ghost token.

  Of a _rendezvous_, in the _pool logic_: the right of one member to arrive, named by its thread id
  and held by one thread at a time; only its member arrives with it. See
  {ref "pool-logic-rendezvous-and-the-meeting-rule"}[Rendezvous and the meeting rule]. Declaration:
  {name}`FVM.Concurrency.RSlot`.

: slot state

  Of a _slot_, in the _pool logic_: idle before its holder's next arrival, waiting, arrived at a
  _phase_ and not yet left it, or _pending_, arrived there without waiting and not yet out; a
  dropped slot has none. A rendezvous slot is idle, held by a thread
  with the number of meetings _behind_ it, or waiting, arrived at a _meeting_ with its _payload_ and
  not yet left it; the slot of a member that has _quit_ has none. See
  {ref "pool-logic-barriers-and-the-phase-rule"}[Barriers and the phase rule] and
  {ref "pool-logic-rendezvous-and-the-meeting-rule"}[Rendezvous and the meeting rule].
  Declarations: {name}`FVM.Concurrency.BarSlot`, {name}`FVM.Concurrency.RSlot`.

: small steps

  The configuration after `n` _machine_ steps, or the result if the run ended before. See
  {ref "machine-layer-small-steps"}[Small steps]. Declaration: {name}`FVM.stepN`. Textbook name:
  small-step operational semantics.

: snapshot

  The state at a call's start, as the _ghost_ of its contract; a _frame invariant with linked
  ghosts_ can take one. See {ref "machine-layer-linked-ghosts"}[Linked ghosts].

: sound

  Of a _decoder_, for an _allowed set_: every answer decodes to an allowed value. Not _budget
  soundness_. See {ref "choice-layer-soundness-and-completeness-of-a-decoder"}[Soundness and
  completeness of a decoder]. Declarations: {name}`FVM.decode_spec`, {name}`FVM.allowed_nonempty`.

  Also, of the numbering of a _rendezvous_'s meetings: every _meeting number_ given, of a meeting
  pending or completed, is less than the next one, and no _pending_ arrival is at a completed
  meeting; then no arrival joins a meeting that has completed. See
  {ref "pool-layer-the-rendezvous-object"}[The rendezvous object]. Declarations:
  {name FVM.Concurrency.Rdv.Ok}`Rdv.Ok`, {name FVM.Concurrency.Rdv.meet_fresh}`Rdv.meet_fresh`.

: source

  Of a _refinement_: the program that the _target_ may replace. See
  {ref "choice-layer-matching-runs"}[Matching runs].

: source key

  The key that a read names: the _coherence key_ of its _source write_. Not a _key_. See
  {ref "pool-graph-reading-the-graph-off-the-keys"}[Reading the graph off the keys]. Declaration:
  {name}`FVM.Concurrency.srcOf`.

: source write

  Of a read of an _execution graph_: the write it _reads from_. See
  {ref "graphs-and-models-events-and-graphs"}[Events and graphs]. Declaration:
  {name}`FVM.Concurrency.Graph`.

: sourceless read

  A read of an _execution graph_ with no _source write_. See
  {ref "graphs-and-models-events-and-graphs"}[Events and graphs] and
  {ref "graphs-and-models-the-initial-state"}[The initial state]. Declarations:
  {name}`FVM.Concurrency.Sourceless`, {name}`FVM.Concurrency.Graph.InitVal`.

: spawn tree

  The tree of the ids of threads, barriers and _rendezvous_, in which a thread's `k`-th _creation_
  is its `k`-th child, whatever the interleaving. See {ref "pool-layer-thread-ids"}[Thread ids].
  Declarations: {name}`FVM.Concurrency.Tid`, {name}`FVM.Concurrency.Tid.child`,
  {name}`FVM.Concurrency.Reach.spawns`.

: specification index

  Of a thread, in a _pool specification_: a value, chosen at its spawn, that says which code runs
  there. See {ref "pool-logic-the-pool-specification"}[The pool specification]. Declaration:
  {name FVM.Concurrency.PGhost.ix}`PGhost.ix`.

: specification lemma

  A triple about one command, which `vcgen` applies there; `lvcgen` takes _local triples_ tagged
  `@[lspec]`. See {ref "logic-layer-why-stdwp-and-vcgen"}[Why `Std.WP` and `vcgen`] and
  {ref "memory-layer-the-symbolic-executor"}[The symbolic executor]. Textbook name: a command's rule
  in Hoare logic.

: specification on the owned memory

  A specification whose assertions read only owned resources, from which a _pool specification_ is
  built, with guarantees `True` and stability proved once for all. See
  {ref "pool-logic-specifications-on-the-owned-memory"}[Specifications on the owned memory].
  Declarations: {name}`FVM.Concurrency.SSpec`, {name}`FVM.Concurrency.SSpec.toPSpec`.

: specification over the allowed values

  A triple of a _decoded choice_ whose precondition asks the postcondition of every value in the
  _allowed set_. See {ref "choice-layer-soundness-and-completeness-of-a-decoder"}[Soundness and
  completeness of a decoder]. Declarations: {name}`FVM.decode_spec`, {name}`FVM.chooseLe_spec`,
  {name}`FVM.decode_complete`, {name}`FVM.decode_complete_wp`.

: splice

  Of two _internal oracles_ at an _index_: the first at the indices less than it, the second from it
  on. See {ref "choice-layer-refinement-through-bind"}[Refinement through bind]. Declaration:
  {name}`FVM.SemM.splice`.

: split

  Of a _request_: at every memory, its _handler_'s answer is a write that cannot fail applied to the
  answer of a check that may fail, or the check's error, so that the write can update the memory
  _in place_. See {ref "building-a-language-running-fast"}[Running fast]. Declaration:
  {name}`FVM.Memory.Splits`.

: split model

  A _graph model_ in two parts: one _prefix-closed_, checked at every step, and one checked on the
  whole run. See {ref "graphs-and-models-split-models-and-truncation-exactness"}[Split models and
  truncation-exactness]. Declaration: {name}`FVM.Concurrency.SplitModel`.

: stable

  Of a thread's assertion, under another thread's _guarantee_: it survives the memory changes that
  the guarantee allows. See {ref "pool-logic-guarantees-and-stability"}[Guarantees and stability].
  Declaration: {name FVM.Concurrency.PSpec.stable}`PSpec.stable`. Textbook name: stability, of
  rely-guarantee reasoning.

: stack

  The _machine_'s stack of _suspended frames_, the word's only meaning in the text;
  {name}`FVM.wp_stack_eq` uses it for a monad. See {ref "machine-layer-the-machine"}[The machine].

: stage

  One of the four parts of the _pipeline_: commands, blocks, the fixpoint, verification conditions.
  Not a stage of the _host_ of a _launch_. See {ref "ideas"}[The main ideas].

: stalled

  Of a thread on an infinite _pool_ run: scheduled infinitely often, from some step on it takes no
  step that meets the _progress predicate_. Of the pool: from some step on, no step does. See
  {ref "pool-layer-fairness"}[Fairness]. Declarations: {name}`FVM.Concurrency.ThreadStalled`,
  {name}`FVM.Concurrency.PoolStalled`, {name}`FVM.Concurrency.IsRun.exists_threadStalled`.

: standard axioms

  {name}`propext`, {name}`Classical.choice` and {name}`Quot.sound`, the only axioms that a constant
  of the core, a library, their tests or a validation may depend on. See
  {ref "maintaining-checking-a-contribution"}[Checking a contribution].

: static relation

  In the _relational language_: a Boolean function of two events' names and _event labels_. See
  {ref "graphs-and-models-models-in-a-relational-language"}[Models in a relational language].
  Declaration: {name}`FVM.Concurrency.RE`.

: `Std.WP`

  Lean's library of weakest preconditions and _triples_, with `vcgen`; FVM adds rules for loops,
  control-flow graphs and recursion. See {ref "logic-layer-why-stdwp-and-vcgen"}[Why `Std.WP` and
  `vcgen`].

: steady thread

  Of a thread, in the _pool logic_ with barriers and _rendezvous_ together: one whose index the
  specification names so. It is never blocked on a join, never waits for a _phase_ or a _meeting_,
  and never makes a request that would make it wait there; in exchange, a thread may block on a
  join of it while holding _slots_ that are not over, when it holds the steady thread's _join
  permission_. See {ref "pool-logic-steady-threads"}[Steady threads: a holder blocked on a join].
  Declarations: {name}`FVM.Concurrency.Status.Steady`, {name}`FVM.Concurrency.SteadyOk`,
  {name}`FVM.Concurrency.steadyJn`.

: step

  One run of a loop's _step function_, or one application of an _event step_. See
  {ref "base-layer-a-loop-is-a-step-function"}[A loop is a step function] and
  {ref "trace-layer-event-steps"}[Event steps]. Textbook name: iteration, the leaving step included.

: step check

  The check, at each step of a run _judged in order_, that the graph so far is well formed and
  consistent. See {ref "pool-graph-judging-runs-by-a-graph-model"}[Judging runs by a graph model]
  and {ref "pool-graph-exactness-of-step-checks"}[Exactness of step checks]. Declarations:
  {name}`FVM.Concurrency.LabRun.Stepwise`, {name}`FVM.Concurrency.linExact`,
  {name}`FVM.Concurrency.corresponds`, {name}`FVM.Concurrency.Reach.poolRunGraph_take_iff`.

: step end

  How a thread's step ends: going on at a control, finishing with a result, or making a _pool
  request_. See {ref "pool-layer-moves-and-pool-requests"}[Moves and pool requests]. Declaration:
  {name}`FVM.Concurrency.Next`.

: step function

  A function `S → m (S ⊕ R)` giving one _step_ of a loop: `.inl` goes round again, `.inr` leaves.
  See {ref "base-layer-a-loop-is-a-step-function"}[A loop is a step function]. Textbook name: loop
  body.

: step sequence

  The states that an _event step_ goes through from a start, with each step's _events_. See
  {ref "trace-layer-event-steps"}[Event steps]. Declarations: {name}`FVM.TStep.Star`,
  {name}`FVM.TStep.Halts`, {name}`FVM.TStep.Diverges`. Textbook names: an execution; `Star`, the
  reflexive-transitive closure; `Diverges`, CompCert's `forever`.

: stretch

  `StarAbove k x₀ t u`: a finite run of an _event step_ that stays at _depth_ `k` or more. See
  {ref "trace-layer-the-per-activation-rule"}[The per-activation rule]. Declaration:
  {name}`FVM.TStep.StarAbove`.

: strict

  Of a _barrier_ or a _rendezvous_, fixed at its creation with no default. A strict barrier's
  members must all reach it at one dynamic instance, with one _arrival key_ per _phase_; a strict
  rendezvous faults at a _clash_. At either, a pool stuck with a thread waiting at it is a _barrier
  fault_, undefined behaviour by default. Not _exit order_, which the language chooses apart at
  each creation. See {ref "pool-layer-barriers"}[Barriers],
  {ref "pool-layer-the-barrier-object"}[The barrier object] and
  {ref "pool-layer-the-rendezvous-object"}[The rendezvous object]. Declarations:
  {name FVM.Concurrency.Bar.strict}`Bar.strict`, {name FVM.Concurrency.Rdv.strict}`Rdv.strict`.
  Textbook name: of a barrier, a GPU workgroup barrier; if not strict, a POSIX barrier.

: subnormal number

  Of a binary floating-point format: a finite number smaller in magnitude than the least
  normal one, `2^emin`. Its exponent field is zero and its fraction non-zero, so it has fewer
  significant bits than a normal number, and the subnormal numbers lie `2^minExponent` apart. A
  _flush rule_ may read them as zeros. See {ref "ieee-float-encodings-and-values"}[Encodings and
  values] and {ref "ieee-float-flushing-subnormal-numbers-to-zero"}[Flushing subnormal numbers to
  zero]. Declaration: {name}`FVM.IEEEFloat.isSubnormal`. Textbook name: denormal, or denormalised,
  number.

: summary

  Of the _executable driver_: the value `π x` that it computes from each state `x` before that
  state's step, and gives the _observer_. See {ref "trace-layer-an-executable-driver"}[An executable
  driver]. Declaration: {name}`FVM.Exec.loop`.

: supremum

  The least _upper bound_ of a _chain_, or of a set of assertions. See
  {ref "background-chains-and-the-bottom"}[Chains and the bottom]. Declaration:
  {name Lean.Order.CCPO.csup}`csup`. Textbook name: least upper bound, join, or limit.

: suspended frame

  A _frame_ that has made a call and waits for its result on the _machine_'s _stack_. See
  {ref "ideas-calls"}[Calls] and {ref "machine-layer-frames-and-primitives"}[Frames and primitives].
  Textbook name: continuation frame.

: synchronisation object

  A mutex, a condition variable, a one-time initialisation's guard or a _wait queue_, as a protocol
  over a language's accesses. See {ref "sync-objects"}[Synchronisation objects]. Declarations:
  {name}`FVM.SyncObjects.Mutex.lock`, {name}`FVM.SyncObjects.Cond.wait`,
  {name}`FVM.SyncObjects.Guard.claim`, {name}`FVM.SyncObjects.WaitQueue.wait`. Textbook name: a
  synchronisation primitive.

: synchronise

  In _RC11_: a releasing write synchronises with an acquiring read of it, or of a later write of its
  _release sequence_. See {ref "graph-models-rc11-and-coherence-only"}[RC11 and coherence-only].
  Declaration: {name}`FVM.Memory.WeakModels.RC11.sw`. Textbook name: synchronises-with.

  Also, of a spawn, an arrival at a _barrier_ or a drop from one, or an arrival at a _rendezvous_:
  to order its thread's earlier events before what other threads do next, the thread it starts or
  the threads its phase or _meeting_ releases, in the order the models of runs read, such as a
  graph's _program order_, not in the _run log_. It does when of _drop kind_
  {name FVM.Concurrency.DropKind.sync}`sync`; a _quit_ carries a kind too but orders nothing. See
  {ref "pool-layer-moves-and-pool-requests"}[Moves and pool requests].

: synchronising drop

  A drop from a _barrier_ of _drop kind_ {name FVM.Concurrency.DropKind.sync}`sync`, which
  synchronises as a synchronising arrival does: an arrival at the first phase it counts in, from
  which _program order_ runs to that phase's leaves. A phase whose count an arrival named completes
  on its arrivals, members gone not counting, so no drop precedes its leaves: a drop logged there
  counts first at the next phase whose count was not named. See
  {ref "graphs-and-models-program-order-across-threads"}[Program order across threads] and
  {ref "pool-layer-the-barrier-object"}[The barrier object]. Textbook name: C++'s `arrive_and_drop`.

: system event

  Of an instruction set: an event that accesses no memory, such as a cache or TLB maintenance
  operation or an exception's entry or return; a fence label whose mode has an _event kind_ other
  than explicit. See {ref "graphs-and-models-events-of-an-instruction-set"}[Events of an instruction
  set]. Declarations: {name}`FVM.Concurrency.Lab.isSystem`, {name}`FVM.Concurrency.RE.system`.

: system of local moves

  Moves of threads, each acting on and depending on only its thread and those its events name. See
  {ref "pool-layer-systems-of-local-moves"}[Systems of local moves]. Declarations:
  {name}`FVM.Concurrency.MoveSys`, {name}`FVM.Concurrency.BlockSys`. Textbook name: transitions with
  a valid dependency relation (Godefroid).

# T
%%%
tag := "glossary-t"
number := false
htmlSplit := .never
%%%

: target

  Of a _refinement_: the program that refines the _source_. Not a _jump_'s target. See
  {ref "choice-layer-matching-runs"}[Matching runs].

: tearing

  Of a read over several locations: taking them from different writes. See
  {ref "graphs-and-models-accesses-wider-than-a-location"}[Accesses wider than a location].
  Declaration: {name}`FVM.Concurrency.Graph.NoTear`. Textbook name: a mixed-size read that is not
  single-copy atomic.

: terminate

  Of a _step sequence_: it _halts_ with a result that the language does not count as bad. Of the
  machine from a configuration: its run terminates at every _oracle_. After a _setup_: at every
  oracle, the setup ends with no bad outcome and, if it returns a call, the run from that call, in
  the state the setup reached, terminates at that oracle. Of a pool's run: it terminates at every
  pool oracle, that is, every scheduler and every thread's oracle. Not _halt_: a run that halts with
  a bad _outcome_ halts and does not terminate. See
  {ref "trace-layer-terminating-step-sequences"}[Terminating step sequences],
  {ref "effects-layer-proving-termination"}[Proving termination] and
  {ref "pool-layer-termination-of-pool-runs"}[Termination of pool runs]. Declarations:
  {name}`FVM.TStep.Terminates`, {name}`FVM.Terminates`, {name}`FVM.TerminatesAfter` (after a setup),
  {name}`FVM.Concurrency.PoolTerminates` (a pool's run). Textbook name: termination, without a run
  that goes wrong; of the machine from a call, at every oracle, total correctness with the
  postcondition true and no bad outcome.

: test rule

  Each module has a test module at the _mirrored path_, unless another test module exercises it. See
  {ref "maintaining-what-the-tests-check"}[What the tests check].

: thin air

  A value read "out of thin air" is one that only a cycle of _program order_ and _reads-from_
  produces. _RC11_ rules such values out, _coherence-only_ does not. See
  {ref "graph-models-how-the-models-are-checked"}[How the models are checked] and
  {ref "graph-models-rc11-and-coherence-only"}[RC11 and coherence-only].

: thread

  A program that runs on the same memory as others, its steps interleaved with theirs. See
  {ref "memory-layer-memory-shared-with-other-code"}[Memory shared with other code] and
  {ref "pool-layer-programs-and-pool-configurations"}[Programs and pool configurations].
  Declaration: {name}`FVM.Concurrency.Thr`.

: thread group

  The threads of a _launch_ in one of the groups of one size that its _grid_ is split into. When the
  host creates one barrier per group ({name}`FVM.GpuKit.hostCreate`), the threads of a group share
  that _barrier_, strict or not; over a _geometry_, a thread group is a unit of the level that the
  language takes for thread groups, which may have one barrier, several or none, sit in larger units
  and hold smaller ones. See {ref "gpu-kit"}[GPU kernel launches] and
  {ref "gpu-kit-the-geometry"}[The geometry]. Declarations: {name}`FVM.GpuKit.hostCreate`,
  {name}`FVM.GpuKit.Level`. Textbook name: thread block, or work-group.

: thread history

  A thread's own events so far, in a _pool configuration_. Not a _history_. See
  {ref "pool-layer-programs-and-pool-configurations"}[Programs and pool configurations].
  Declarations: {name FVM.Concurrency.Thr.hist}`Thr.hist`, {name}`FVM.Concurrency.Reach.hist`.

: thread-local check

  A _past-determined_ model that sees only the past of the event's thread. See
  {ref "pool-layer-threads-in-a-run-log"}[Threads in a run log]. Declaration:
  {name}`FVM.Concurrency.ThreadCausal`.

: thread part

  Of a state split for a _lowering_: the part that each thread owns, such as its local variables.
  See {ref "memory-layer-a-memory-over-the-shared-part"}[A memory over the shared part].
  Declaration: {name}`FVM.Memory.MemSplit`.

: thread's state

  The running thread's own state that a _request_ needs, behind a second _lens_. See
  {ref "memory-layer-the-running-threads-state"}[The running thread's state]. Declarations:
  {name}`FVM.Memory.memOpT`, {name}`FVM.Memory.LensDisjoint`.

: thread semantics

  A language's threads as a _pool program_: a step runs one _machine_ step, unless the language
  intercepts the state. See {ref "pool-layer-a-frame-semantics-as-a-pool-program"}[A frame semantics
  as a pool program]. Declarations: {name}`FVM.Concurrency.ThreadSem`,
  {name}`FVM.Concurrency.ThreadSem.ofFrame`.

: thread specification

  Of a _launch_, in the _launch rule_: the language's specification of its thread program alone,
  with its obligations at every control and its _shared resource_, in the combined logic of
  barriers and _rendezvous_, or under the _phase rule_ for a launch with barriers alone. Each thread
  takes its assertions at the index the language gives it, such as its number or role, and the
  threads' start joins it to the host's half of the proof. Not the specification of the whole
  launch, which the rule builds from it. See {ref "gpu-kit-the-launch-rule"}[The launch rule].
  Declarations: {name FVM.GpuKit.SyncLaunchSpec.ts}`SyncLaunchSpec.ts`,
  {name FVM.GpuKit.LaunchSpec.ts}`LaunchSpec.ts`.

: threaded access

  A step that runs the _request_ that a _threaded family_ selects at the _thread's state_, and
  writes back the new one. See {ref "memory-layer-the-running-threads-state"}[The running thread's
  state]. Declaration: {name}`FVM.Memory.memOpT`.

: threaded family

  A function from the _thread's state_ to a _request_ that also answers the new thread's state. See
  {ref "memory-layer-the-running-threads-state"}[The running thread's state].

: time travel

  Under the _any-behaviour reading_, an outcome of the _class of outcomes_ allows every behaviour,
  even one that departs from the run's past. See {ref "machine-layer-time-travel"}[Time travel] and
  {ref "effects-layer-time-travel-at-every-oracle"}[Time travel at every environment oracle].
  Declarations: {name}`FVM.BehAny`, {name}`FVM.SemB.behAny`, {name}`FVM.SemM.behAny`.

: tiny, tininess

  Of a non-zero result of a floating-point operation, for the underflow flag (IEEE 754-2019, §7.5):
  smaller in magnitude than the least normal number, `2^emin`. The standard leaves to the
  implementation when tininess is detected: after rounding, on the value rounded as though the
  exponent range were unbounded, or before rounding, on the exact value; the two differ only on a
  value of magnitude just less than `2^emin` that rounds up to it. Underflow is raised for a result
  that is tiny and inexact. The _flag options_ choose the detection, after rounding by default, and
  the test of a _flush rule_ may name either. See
  {ref "ieee-float-exception-flags-and-the-implementations-options"}[Exception flags and the
  implementation's options]. Declarations: {name}`FVM.IEEEFloat.Tininess`,
  {name FVM.IEEEFloat.Config.tininess}`Config.tininess`.

: token

  In the _lock resource_: a thread's exclusive resource, which it owns while it does not hold the
  lock. See {ref "sync-objects-the-lock-in-the-pool-logic"}[The lock in the pool logic].
  Declaration: {name}`FVM.SyncObjects.Lock.find`. Textbook name: an exclusive token.

: total

  Of a _triple_ or a rule: it asks every run to end (_total correctness_). See
  {ref "background-partial-and-total-correctness"}[Partial and total correctness]. Declarations:
  {name}`FVM.DivPost.total`; {name}`FVM.StepNoDiv` for a step of the _trace base_ that never
  diverges.

: total correctness

  A triple whose _divergence postcondition_ is `False`: every run must also end. See
  {ref "background-partial-and-total-correctness"}[Partial and total correctness].

: trace

  The _events_ of a run, in order: a finite list if it _halted_, else a _partial stream_. See
  {ref "bases-events-histories-and-streams"}[Events, histories and streams] and
  {ref "bases-weakest-preconditions-on-the-trace-base"}[Weakest preconditions on the trace base].
  Declaration: {name}`FVM.T.events`.

: trace base

  The _base_ `T E`: a run _halted_, with its _trace_ and a value, or keeps the stream it emitted.
  See {ref "bases-the-trace-base-t"}[The trace base `T`] and {ref "bases-the-classes-of-t"}[The type
  classes of `T`]. Declaration: {name}`FVM.T`.

: trace extension

  The order of the _trace base_: a run is below another that knows more of its _trace_. See
  {ref "bases-the-trace-base-t"}[The trace base `T`]. Declaration: {name}`FVM.T.Le`. Textbook name:
  on traces without _gaps_, the order of terminated lazy lists.

: transfer

  Moving a triple from the _big step_ to the _machine_ by rewriting with their equality. See
  {ref "machine-layer-contracts-on-the-big-step"}[Contracts on the big step]. Declarations:
  {name}`FVM.transfer_nil`, {name}`FVM.transfer_cons`.

: transformer stack

  The textbook name of a monad built from transformers, which the text avoids. See
  {ref "background-monads-built-from-transformers-that-have-every-instance"}[Monads built from
  transformers that have every instance].

: transformer-style specification

  A _specification lemma_ stated for every postcondition, with a precondition computed from it. See
  {ref "logic-layer-specifications-read-off-an-equation"}[Specifications read off an equation] and
  {ref "effects-layer-contracts-at-a-call-site"}[Contracts at a call site]. Declarations:
  {name}`FVM.triple_of_eq`, {name}`FVM.SemM.spec_of_contract`.

: transport

  The theorem that a request does the same, seen from an _owned part_ that _covers the footprint_,
  at two invariant states with the same _global part_. See
  {ref "memory-layer-read-determinism-and-transport"}[Read determinism and transport]. Declaration:
  {name}`FVM.Memory.transport`.

: triple

  `⦃ P ⦄ x ⦃ Q; E ⦄`: the precondition `P` entails the _weakest precondition_ `wp x Q E`. See
  {ref "background-triples-and-weakest-preconditions"}[Triples and weakest preconditions].
  Declaration: {name Std.WP.Triple}`Triple`. Textbook name: Hoare triple.

: truncation

  The _post-UB rule_ under which the pool stops at a _fault_. See
  {ref "pool-layer-truncation-and-arbitrary-continuation"}[Truncation and arbitrary continuation].
  Declarations: {name FVM.Concurrency.PostUB.stop}`PostUB.stop`,
  {name}`FVM.Concurrency.PostUB.FaultRun`.

: truncation-exact

  Of a _split model_: its step-checked part is _porf-acyclic_ and its whole-run part
  _prefix-closed_. See {ref "graphs-and-models-split-models-and-truncation-exactness"}[Split models
  and truncation-exactness]. Declaration: {name}`FVM.Concurrency.SplitModel.TruncExact`.

: type class

  A Lean `class`, such as {name Lean.Order.CCPO}`CCPO`, {name}`FVM.BindAdm`, {name}`FVM.ResultView`
  or {name}`FVM.HasTicks`, whose instances Lean finds by instance search. Not a _class of outcomes_.
  See {ref "background-what-each-layer-needs"}[What each layer needs] and
  {ref "bases-what-a-base-is"}[What a base is].

# U
%%%
tag := "glossary-u"
number := false
htmlSplit := .never
%%%

: undefined behaviour

  What a run reaches when the _definition of a language_ promises nothing about what it does from
  there, such as a read out of bounds. A language picks the _outcomes_ that are undefined behaviour
  by `isUB`, and the errors by the _error kind_ {name FVM.Memory.ErrKind.ub}`ub`. See
  {ref "ideas-undefined-behaviour"}[Undefined behaviour, from one thread to a pool]. Declarations:
  {name}`FVM.Memory.ErrKind.ub`; {name}`FVM.SemB.ReachesUB` and {name}`FVM.SemM.isUB`, of a run that
  reaches an outcome the language's predicate picks.

: unfolding equation

  The equation of a recursive definition; for a loop, one step, then the exit or the loop again. See
  {ref "base-layer-a-loop-is-a-step-function"}[A loop is a step function] and
  {ref "background-a-loop-as-a-least-fixpoint"}[A loop as a least fixpoint]. Declarations:
  {name}`FVM.iter_unfold`, {name}`FVM.callBig_unfold`. Textbook name: fixpoint equation.

: uniform arrivals

  Of a _pool configuration_: each thread about to arrive at a barrier carries its current phase's
  _arrival key_. See {ref "pool-layer-uniform-arrivals"}[Uniform arrivals]. Declarations:
  {name}`FVM.Concurrency.ArrUniform`, {name}`FVM.Concurrency.no_diverge`.

: uniformity

  A map of states that carries each step of one loop onto a step of another carries the runs. See
  {ref "iteration-layer-when-two-loops-are-equal"}[When two loops are equal]. Declaration:
  {name}`FVM.iter_uniform`. Textbook name: uniformity of Elgot iteration (Plotkin's uniformity
  principle).

: unit

  Of a _level_ of a _launch_'s _geometry_: one of the groups of threads at that level, the _grid_
  at the outermost; each unit of a level holds, along each dimension, the level's extent of units
  of the next level, or of threads at the innermost. A level may give each of its units barriers
  and _rendezvous_ for the unit's threads. Not a _unit in the last place_. See
  {ref "gpu-kit-the-geometry"}[The geometry]. Declarations: {name}`FVM.GpuKit.Level`,
  {name}`FVM.GpuKit.Geometry.unitThreads`.

: unit in the last place

  Of a value, in a binary floating-point format: the weight of the last bit of the format's
  significand at the value's magnitude, the spacing of the format's values there: `2^(e − (p − 1))`
  for a magnitude from `2^e` up to `2^(e + 1)`, `e` at least `emin` and `p` the precision, and
  `2^minExponent` for a magnitude less than `2^emin`. Rounding to nearest moves a value by at most
  half of it. Not a _unit_ of a geometry. See
  {ref "ieee-float-encodings-and-values"}[Encodings and values] and
  {ref "ieee-float-rounding-error"}[How close a rounded value is]. Declarations:
  {name}`Float.Model.Format.targetExponent`, {name}`FVM.IEEEFloat.roundAcc_rne_abs`. Textbook name:
  ulp.

: unknown code

  A program known only as built from _requests_, _settled reads_ and steps _blind to the memory_
  that end on every run; in a lawful model, it keeps the _invariant_ and what the _rely_ keeps. See
  {ref "memory-layer-unknown-code"}[Unknown code]. Declarations: {name}`FVM.Memory.ViaRunOk`,
  {name}`FVM.Memory.ViaRun`, {name}`FVM.Memory.ViaRunT`, {name}`FVM.Memory.ViaRun.keeps`.

: unrolling

  The loop run for at most `k` steps, then the _computable bottom_. See
  {ref "iteration-layer-running-a-loop-with-fuel"}[Running a loop with fuel]. Declaration:
  {name}`FVM.iterFuel`. Textbook names: Kleene approximant; bounded unwinding.

: unordered spawn

  A spawn of _drop kind_ {name FVM.Concurrency.DropKind.unsync}`unsync`: the pool runs it as any
  spawn, but it orders none of the parent's earlier events before the child's, so its graph label
  has no _program order_ edge of its own, only _causal edges_. See
  {ref "pool-layer-moves-and-pool-requests"}[Moves and pool requests].
  Declarations: {name}`FVM.Concurrency.Next.spawn`, {name}`FVM.Concurrency.PoolEv.spawn`,
  {name}`FVM.Concurrency.Lab.spawn`. Textbook name: an asynchronous agent's launch, such as a GPU's
  asynchronous copy.

: unsynchronised drop

  A drop from a _barrier_ that only stops the phase waiting for the member. See
  {ref "pool-layer-the-barrier-object"}[The barrier object]. Declaration:
  {name}`FVM.Concurrency.DropKind.unsync`. Textbook name: a GPU thread's exit or kernel return.

: unsynchronised pair

  Of two arrivals at one _phase_ of a _barrier_, in log order: the later one synchronises with
  nothing. The _barrier pairs_ without them stay acyclic with the three orders of the graph when
  such arrivals are allowed, under conditions on the log. Two such arrivals commute in the _pool_
  when they name one _count_, which the graph's labels do not record. See
  {ref "bindings-from-whole-runs-to-runs-in-order"}[From whole runs to runs in order] and
  {ref "pool-layer-barrier-operations-that-commute"}[Barrier operations that commute].
  Declarations: {name}`FVM.Concurrency.Lab.UnsyncPair`, {name}`FVM.Memory.Binding.Binding.KeptBarU`.

: untorn

  Of an _access mode_, as the language classifies it (by default the atomic modes): under no
  _tearing_, the locations that an access of the mode takes from untorn writes all come from one
  write access, and the byte binding orders a write of the mode alike at all of its locations. See
  {ref "graphs-and-models-accesses-wider-than-a-location"}[Accesses wider than a location].
  Declarations: {name}`FVM.Concurrency.ModeClass.untorn`, {name}`FVM.Concurrency.Graph.NoTear`.

: unwinding assertion

  A _total correctness_ triple of an _unrolling_, which then holds of the loop. See
  {ref "machine-layer-bounded-checks"}[Bounded checks]. Declaration:
  {name}`FVM.SemB.iter_of_iterFuel_total`. Textbook name: unwinding assertion (bounded model
  checking).

: update

  An event that reads a value and writes another. See
  {ref "graphs-and-models-events-and-graphs"}[Events and graphs]. Declaration:
  {name FVM.Concurrency.Lab.upd}`Lab.upd`. Textbook name: an RMW event.

: update atomicity

  No write comes between an _update_'s _source write_ and the update in the _coherence order_. See
  {ref "graphs-and-models-sequential-consistency"}[Sequential consistency]. Declaration:
  {name}`FVM.Concurrency.RE.atomicity`.

: upper bound

  A computation above another, `x ⊑ c`, or above every element of a _chain_. Not a _budget_ or
  _fuel_. See {ref "background-chains-and-the-bottom"}[Chains and the bottom]. Declaration:
  {name}`FVM.BindAdm`, for upper bounds of a loop followed by more code.

# V
%%%
tag := "glossary-v"
number := false
htmlSplit := .never
%%%

: validation

  Checks of a library against an outside reference, by experiments whose recorded results the
  gates check. See {ref "maintaining-tests-and-validation"}[Tests and validation].

: value of a run

  Of an _event step_ from a state, or of a program of the _semantic monad_ at fixed oracles and
  start state: its run, read as one value of the _trace base_. See
  {ref "trace-layer-a-step-sequence-and-its-run"}[A step sequence and its run] and
  {ref "choice-layer-matching-runs"}[Matching runs]. Declarations: {name}`FVM.TStep.run`,
  {name}`FVM.SemM.Res`.

: `vcgen`

  The tactic of `Std.WP` that proves a triple by walking the program, leaving _verification
  conditions_. Not _`lvcgen`_. See
  {ref "background-generating-verification-conditions"}[Generating verification conditions].
  Textbook name: verification-condition generator.

: verification condition

  A plain goal that `vcgen` leaves. See
  {ref "background-generating-verification-conditions"}[Generating verification conditions].
  Textbook name: verification condition (VC).

: view

  Of a state of a _memory model_: every existing item in full, with its value. Not a _result view_
  or a _ghost view_. See {ref "memory-layer-the-view-and-its-parts"}[The view and its parts].
  Declarations: {name}`FVM.Memory.view`, {name}`FVM.Memory.InView`. Textbook name: none exact; the
  authoritative element of an authoritative resource, owned parts its fragments.

# W
%%%
tag := "glossary-w"
number := false
htmlSplit := .never
%%%

: wait

  Why a blocked thread waits, with its _resumption_: a join, a detach, a predicate on the shared
  memory, or a barrier or rendezvous request. See {ref "pool-layer-waits"}[Waits]. Declaration:
  {name}`FVM.Concurrency.Wait`.

: wait queue

  A _synchronisation object_ in which a thread that found a word at the value it expects sleeps
  until a notify wakes it, its wait times out, or, where the rules allow, it wakes spuriously; its
  rules (wake order, spurious wake-ups, _ghost updates_) are parameters. See
  {ref "sync-objects-the-wait-queue"}[The wait queue]. Declarations:
  {name}`FVM.SyncObjects.QueueParams`, {name}`FVM.SyncObjects.WaitQueue.wait`,
  {name}`FVM.SyncObjects.WaitQueue.notify`. Textbook name: a futex, or wait/notify.

: waiter's record

  Of a condition variable: the counter at which its latest waiter's wait began, which that waiter
  withdraws when it wakes spuriously, and an initialisation withdraws too. While the counter still
  equals it, that waiter is blocked or about to block, so a destruction that finds waiters counted
  is undefined behaviour, and so is a wait with another mutex when the counter it began at, or the
  counter read after the record, equals it. See
  {ref "sync-objects-the-condition-variable"}[The condition variable]. Declarations:
  {name}`FVM.SyncObjects.Layout.marked`, {name}`FVM.SyncObjects.Cond.mark`.

: walker

  The tactic `semwalk`, which proves a property of a definition by applying registered rules down
  its body. Not _`lvcgen`_. See {ref "effects-layer-the-closure-kit"}[The closure kit] and
  {ref "effects-layer-the-registry"}[The registry]. Declarations: {name}`FVM.Walk.step`,
  {name}`FVM.Walk.candidates`.

: weakest precondition

  `wp x Q E`: the assertion under which a run of `x` returns a value meeting `Q`, or none meeting
  `E`. See {ref "background-triples-and-weakest-preconditions"}[Triples and weakest preconditions].
  Declaration: {name Std.WP.wp}`wp`. Textbook names: Dijkstra's weakest precondition; weakest
  liberal precondition, with divergence postcondition {name}`True`.

: well-formed thread operations

  Of an _execution graph_: every thread but `0` with an event spawned, none spawned twice and
  thread `0` never, a joined thread spawned and joined once, and _program order_ acyclic, so that no
  barrier phase is left before one of its arrivals in a way that closes a cycle. See
  {ref "graphs-and-models-program-order-across-threads"}[Program order across threads]. Declaration:
  {name}`FVM.Concurrency.Graph.SyncWf`.

: well-formedness checker

  A language's decidable test that a program meets what its semantics assumes. See the front-end
  toolkit's {ref "frontend-kit-a-front-end-and-its-checker"}[What a language supplies] and
  {ref "frontend-kit-what-the-toolkit-guarantees"}[What it guarantees].

: well-founded

  Of a relation: with no infinite descending chain, so that induction along it is valid, as along
  `<` on the natural numbers. See {ref "logic-layer-well-founded-measures"}[Well-founded measures].
  Declaration: {name}`WellFounded`.

: well-founded form

  Of a total rule: its form with a _measure_, or the index of a _ghost measure_, in any type with a
  _well-founded_ relation, whose well-foundedness is the rule's first argument; the suffix `_wf`.
  The rule with a natural number is its case at `<`. See
  {ref "logic-layer-well-founded-measures"}[Well-founded measures]. Declarations:
  {name}`FVM.iter_total_wf`, {name}`FVM.runBM_total_wf`, {name}`FVM.rec_total_wf`,
  {name}`FVM.callBig_rec_total_wf`.

: whole memory

  The memory model of a whole state, from which a _lowering_ builds a memory of its _shared part_.
  See {ref "memory-layer-a-memory-over-the-shared-part"}[A memory over the shared part].

: whole-move re-ordering

  A re-ordering of whole moves that keeps the order of the moves touching each part of the state.
  See {ref "pool-layer-systems-of-local-moves"}[Systems of local moves]. Declarations:
  {name}`FVM.Concurrency.BlockSys`, {name}`FVM.Concurrency.SameBlocks`,
  {name}`FVM.Concurrency.BlockClosed`.

: whole trace

  The _history_ followed by the _trace_ of a run that never ends, a _partial stream_. Not the _final
  history_ of a run that halted. See {ref "bases-weakest-preconditions-on-the-trace-base"}[Weakest
  preconditions on the trace base]. Declaration: {name}`FVM.Str.prepend`.
