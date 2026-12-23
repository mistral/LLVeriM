import FVM.Libraries.Concurrency.PoolGraph.Snoc
import FVM.Libraries.Concurrency.PoolGraph.Exact
import FVM.Libraries.Concurrency.PoolGraph.Reach
import FVM.Libraries.Concurrency.Model.Split
import FVM.Libraries.Concurrency.Pool.PostUB
import FVM.Libraries.Memory.Binding.RaceRule

/-!
# Bindings: what ties a consistency model to a language instance

A language instance answers its threads' memory requests `Q β` with a memory. A *binding* says how a
split consistency model (`SplitModel`; docs: graphs and models, "Split models and
truncation-exactness") judges the runs of a guessing memory, and what the instance's own sequential
memory must agree with:

* **the guessing memory** (`D`, `run`, `init`, `acc`): the memory whose operations carry the oracle
  choices of a request (`Decode`), and the accesses an operation performs (`acc`, the logging
  memory's `MemEvents.accesses`). An access's mode (`AMd`) is the instance's mode (`mode`) with the
  oracle choices the access carries: a read's source, as the coherence key of the write it reads
  from (`rsrc`), and a write's coherence key (`wkey`), in a strictly ordered key type `K`.
* **the judgement of a run** (`graph`, `Cons`, `runModel`). A log is a pool run
  (`Ev E (Access X V AMd)`; docs: pool, "Events and runs"; graphs and models, "The initial state").
  Its graph is the pool graph read off the annotations (`poolGraph`): a memory event labelled by its
  access (`alab`, the mode through `mode`), a `spawn` and a `join` by themselves, a thread's own
  event by the observable label `obs` gives it, or not at all (`plab`); reads-from and coherence
  from the keys. The model's thread of an event is `thr` of its pool thread (the code of its id,
  `Tid.enc`, or a constant for a binding that reads the pool as one thread), and so are the threads
  `spawn` and `join` name. A run is consistent when the graph of **each of its prefixes** is well
  formed and consistent (`Cons`): the run is judged in order, as a memory that checks each step does
  (`FVM.Libraries.Concurrency.PoolGraph.Exact`). That judgement is prefix-closed, so truncation
  after a fault reports what arbitrary continuation does (`Binding.rules_coincide`); for a
  truncation-exact model it loses no consistent graph (`Binding.corresponds`: the consistent graphs
  are those of runs accepted step by step in an order of `po ∪ rf`).
* **the sequential memory** (`runSeq`, `initSeq`): the instance's own single-threaded memory, on
  the requests themselves.
* **the decoder** (`choose`): the oracle choices that keep a partial run consistent with `pre`,
  given the log so far and the requesting thread.
* **the kind of an error** (`kind`; default `Prog.defaultKind`, every error `ub`), **the kinds of
  the pool's own faults** (`poolKinds`, a `PoolKinds`; default `PoolKinds.default`, a join fault
  `ub` whatever its reason), **what a race does** (`rule`, a `RaceRule`,
  `FVM.Libraries.Memory.Binding.RaceRule`; no default, since no rule is neutral across languages),
  **the errors a model's raised flags end a run in** (`flagErr`; default `Binding.defaultFlagErr`,
  none) and **the post-UB rule** (`postUB`, `FVM.Libraries.Concurrency.Pool.PostUB`; default
  `Binding.defaultPostUB`, `arb`): what they do to a program's behaviours is
  `FVM.Libraries.Memory.Binding.Behave`. The value a rule gives a racing read is given through the
  model: a binding judged under a rule has the model under that rule (`Binding.ofRule`), so the
  value and the error a race leads to come from one parameter.

The obligations are a class (`Binding.Lawful`):
* `one_thread`: on the start's thread alone, the sequential memory answers a sequence of requests
  iff the guessing memory answers it with a log that the model accepts (`SeqRun`, `GRun`): the
  behaviours of every program, which only sees the answers; `one_thread_err` the same for errors;
* `err_indep`: a request that fails for one choice fails for every choice, with the same error,
  after a `pre`-consistent log: a failing request logs nothing, so the model cannot judge the
  choice behind it (`Events/Logged`);
* `choose_sound`: a chosen answer keeps a `pre`-consistent log `pre`-consistent;
* `choose_nonempty`: every request of a `pre`-consistent log, by a thread no event of the log has
  joined (`NotJoined`), has a chosen answer (GenMC's extensibility, Kokologiannakis, Raad,
  Vafeiadis, PLDI 2019, Def. 3.5, read on logs);
* these two are about the logs the guessing memory reaches (`GReaches`), as the pool's runs are
  (`FVM.Libraries.Memory.Binding.Pool`, `reaches_of_reach`): a log of accesses the guessing memory
  never makes (a write with no key) may have no consistent continuation;
* `lab_faithful`: the labels of an operation's accesses are the instance's labels of the request it
  decodes, with the answer (`qlab`);
* `choose_onto`: decoder completeness, at the level of labels: every `pre`-consistent next labels
  the instance can give a request with admissible accesses (`PreExt`, `adm`) are the labels of
  some chosen answer, in a state the log reaches (`GReaches`). An instance whose memory ties the
  keys of one request's accesses together (one coherence key for all the bytes of an atomic
  access) says so by its admissibility; its decoder offers fewer coherence orders than the
  model's graphs have, so it judges fewer runs than the model accepts;
* `trunc_exact`: the model is truncation-exact (`SplitModel.TruncExact`), which makes the in-order
  judgement exact. A model with load buffering (a read justified by a later write) has consistent
  graphs no in-order run reaches; binding it needs a whole-run judgement with `arb`, which this
  layer does not provide;
* `wake_ok`: the wake-up test of a waiting thread (`wake`, `Act.await`) holds whenever a chosen
  answer of the request is one the thread waits for, in a state a `pre`-consistent log reaches: a
  test that says no there would leave the thread blocked on a wake-up the memory can give it. The
  default test (always yes) has it by `rfl`, which is the field's default proof.

A run is the pool's and its memory the logging memory, and the run is judged through the pool
graph, whose reads-from and coherence are read off the keys the accesses carry.
-/

namespace FVM.Memory.Binding

open FVM FVM.Concurrency
open FVM.Memory

/-! ## Oracle choices -/

/-- **How the guessing memory's operations carry the oracle choices of a request**: `Ch q` the
choices of request `q`, `dec q c` the operation with those choices, `erase` back to the request. -/
structure Decode (Q Op : Type → Type) where
  /-- the oracle choices a request leaves open (a read's source, a write's coherence key) -/
  Ch : {β : Type} → Q β → Type
  /-- the operation that answers the request with those choices made -/
  dec : {β : Type} → (q : Q β) → Ch q → Op β
  /-- the request an operation answers, its choices forgotten -/
  erase : {β : Type} → Op β → Q β
  /-- forgetting the choices of a decoded request gives the request back -/
  erase_dec : ∀ {β : Type} (q : Q β) (c : Ch q), erase (dec q c) = q

/-- A request with its answer: one entry of what a memory does for a thread. -/
structure ReqAns (Q : Type → Type) : Type 1 where
  /-- the type of the answer -/
  β : Type
  /-- the request -/
  q : Q β
  /-- the value the memory answered it with -/
  v : β

/-- **What a sequential memory does**: from `s`, it answers the requests of `tr` with their
values and ends in `s'`. -/
inductive SeqRunOf {Q : Type → Type} {Err σ : Type}
    (runSeq : {β : Type} → Q β → σ → Except Err (β × σ)) : σ → List (ReqAns Q) → σ → Prop where
  /-- no request: the state stays -/
  | nil (s : σ) : SeqRunOf runSeq s [] s
  /-- the first request answered with its value from `s`, the rest from the state it leaves -/
  | cons {s s' s'' : σ} {β : Type} {q : Q β} {v : β} {tr : List (ReqAns Q)} :
      runSeq q s = .ok (v, s') → SeqRunOf runSeq s' tr s'' → SeqRunOf runSeq s (⟨β, q, v⟩ :: tr) s''

/-- **What a guessing memory does for thread `t`**: from state `m` and log `H`, with some
choices, it answers the requests of `tr` with their values, appending the accesses of each
operation to the log as thread `t`'s memory events, and ends in state `m'` and log `H'`. -/
inductive GRunOf {Q Op : Type → Type} {Err μ E A : Type} (D : Decode Q Op)
    (run : {β : Type} → Op β → μ → Except Err (β × μ))
    (acc : {β : Type} → Op β → μ → β → μ → List A) (t : Tid) :
    μ → List (Ev E A) → List (ReqAns Q) → μ → List (Ev E A) → Prop where
  /-- no request: state and log stay -/
  | nil (m : μ) (H : List (Ev E A)) : GRunOf D run acc t m H [] m H
  /-- the first request answered with its value by its operation for some choices `c`, the
  operation's accesses logged as thread `t`'s, then the rest -/
  | cons {m m' m'' : μ} {H H'' : List (Ev E A)} {β : Type} {q : Q β} (c : D.Ch q) {v : β}
      {tr : List (ReqAns Q)} :
      run (D.dec q c) m = .ok (v, m') →
      GRunOf D run acc t m' (H ++ tagAccs t (acc (D.dec q c) m v m')) tr m'' H'' →
      GRunOf D run acc t m H (⟨β, q, v⟩ :: tr) m'' H''

end FVM.Memory.Binding

namespace FVM.Concurrency

open FVM.Memory.Binding
open FVM.Memory

/-- **The label of a pool event**, its memory events labelled by `alab`, the threads and barriers
a spawn, a join, a failed join, a detach, an arrival, a leave and a drop name read through `thr`; a
spawn, an arrival and a drop with their kind; a failed join or detach by why it failed (`early`
before a creation, `rejoin` after a join or a detach); a thread's own event by the observable label
`obs` gives it. A rendezvous's meeting is labelled as a barrier's phase, the rendezvous in the place
of the barrier: an arrival at meeting `n`, of its kind, as an arrival at phase `n`, and the leave of
the meeting as the leave of that phase, following the drops logged at it (a rendezvous logs none),
so that every graph model and race rule orders a meeting as
it orders a phase (a rendezvous and a barrier never share an id, `Cfg.ObjsOk`). A self-join, a
failed join while another join of its thread is pending (`JoinFail.pending`: what made it fail,
another thread's wait, is no event of the run), a barrier's creation and fault, a test of a barrier
that found its phase open, a barrier's free, a rendezvous's creation and a quit have no label: a
quit names no meeting and orders nothing. A test that found phase `m` completed is labelled as the
leave of phase `m`, as `PoolEv.lab` does, always: a leave has no mode, so a true test synchronises
as a leave does, after every synchronising arrival at the phase, and a language cannot make it
weaker; a language whose test of a phase orders nothing must not report it as a barrier test
(`BarReq.test`). A spawn and an arrival of kind `unsync` and a detach have
a label and no edge of their own. A binding's labelling is this one, on its fields
(`Binding.plab`), so two bindings that agree on them label alike, whatever else they differ in. -/
def PoolEv.labVia {E A Md X V O : Type} (obs : E → Option O) (thr : Tid → Nat)
    (alab : A → Lab Md X V O) : PoolEv E A → Option (Lab Md X V O)
  | .ev e => (obs e).map .obs
  | .mem a => some (alab a)
  | .spawn u kd => some (.spawn (thr u) kd)
  | .join u => some (.join (thr u))
  | .badJoin u .absent => some (.early (thr u))
  | .badJoin u .joined | .badJoin u .detached => some (.rejoin (thr u))
  | .badJoin _ .self | .badJoin _ .pending => none
  | .detach u => some (.detach (thr u))
  | .arrive b n kd _ => some (.arrive (thr b) n kd)
  | .leave b n d => some (.leave (thr b) n d)
  | .drop b n kd => some (.drop (thr b) n kd)
  | .rdv r (.meet n kd) => some (.arrive (thr r) n kd)
  | .rdv r (.gathered n) => some (.leave (thr r) n (some n))
  | .test b _ (some m) d => some (.leave (thr b) m d)
  | .newBar _ | .badBar _ _ | .test _ _ none _ | .free _ | .rdv _ .new | .rdv _ (.quit _) => none

end FVM.Concurrency

namespace FVM.Memory.Binding

open FVM FVM.Concurrency
open FVM.Memory

/-- **What a guessing memory reaches**: `H` is a log it reaches from `init`, every request
answered, ending in state `m`; the pool's own events (a thread's events, `spawn`, `join`) come in
between. -/
inductive GReachesOf {Q Op : Type → Type} {Err μ E A : Type} (D : Decode Q Op)
    (run : {β : Type} → Op β → μ → Except Err (β × μ)) (init : μ)
    (acc : {β : Type} → Op β → μ → β → μ → List A) : List (Ev E A) → μ → Prop where
  /-- the initial state, with the empty log -/
  | nil : GReachesOf D run init acc [] init
  /-- a request of thread `t` answered by its operation for some choices `c`, its accesses logged
  as thread `t`'s -/
  | req {H : List (Ev E A)} {m : μ} (t : Tid) {β : Type} (q : Q β) (c : D.Ch q) {v : β} {m' : μ} :
      GReachesOf D run init acc H m → run (D.dec q c) m = .ok (v, m') →
      GReachesOf D run init acc (H ++ tagAccs t (acc (D.dec q c) m v m')) m'
  /-- a pool event of thread `t` that is no memory event, the state unchanged -/
  | pool {H : List (Ev E A)} {m : μ} (t : Tid) (e : PoolEv E A) :
      GReachesOf D run init acc H m → (∀ a, e ≠ .mem a) →
      GReachesOf D run init acc (H ++ [(t, e)]) m

/-! ## Bindings -/

/-- **FVM's default post-UB rule of a binding** (`Binding.postUB`): arbitrary continuation (`arb`),
the library's meaning of what follows undefined behaviour
(`FVM.Libraries.Concurrency.Pool.PostUB`). The faulting thread may then do anything, which
over-approximates what any language makes of its undefined behaviour; under a binding, truncation
reports the same undefined behaviour (`Binding.rules_coincide`). A binding whose proofs read the
pool's runs as they stop at a fault names `stop`. -/
abbrev Binding.defaultPostUB : PostUB := .arb

/-- **FVM's default errors of a model's raised flags** (`Binding.flagErr`): none, a raised flag
ends no run. It is the reading bindings held before they read the model's flags: their judgement was
the model's consistency alone. Which flag ends a run in which error kind is the language's (a cat
model's flags are its own names, `Cat.FlagErr`), so no other reading is FVM's to give. A binding
whose model raises flags that its language makes errors gives them. -/
abbrev Binding.defaultFlagErr {Md X V O : Type} : Graph Md X V O → ErrKind → Prop :=
  fun _ _ => False

/-- **A binding** of a split model over labels `Lab Md X V O` to a language instance with
requests `Q`, errors `Err`, and a thread's own events `E`. -/
structure Binding (Q : Type → Type) (Err E : Type) (Md X V O : Type) : Type 1 where
  /-- the consistency model -/
  model : SplitModel Md X V O
  /-- the observable label of a thread's own event, if any -/
  obs : E → Option O
  /-- the model's thread of a pool thread: the code of its id (`Tid.enc`, injective), or a
  constant for a binding that reads the pool as one thread -/
  thr : Tid → Nat := Tid.enc
  /-- the guessing memory's operations: requests with their oracle choices made -/
  Op : Type → Type
  /-- the guessing memory's state -/
  μ : Type
  /-- how the operations carry the oracle choices of a request -/
  D : Decode Q Op
  /-- the guessing memory's handler: an operation's answer and post-state, or its error -/
  run : {β : Type} → Op β → μ → Except Err (β × μ)
  /-- the guessing memory's initial state -/
  init : μ
  /-- the access modes of the guessing memory: the instance's mode with the oracle choices the
  access carries -/
  AMd : Type
  /-- the instance's mode of an access mode -/
  mode : AMd → Md
  /-- the coherence keys, strictly ordered: a write's key places it in its location's
  coherence order -/
  K : Type
  /-- the strict order of the keys, which is coherence -/
  [keyLT : LT K]
  /-- keys are compared to find the write a read names -/
  [keyDec : DecidableEq K]
  /-- the source a reading access names: the coherence key of the write it reads from -/
  rsrc : AMd → Option K
  /-- the coherence key of a writing access -/
  wkey : AMd → Option K
  /-- the accesses of an operation run from a state, with its answer and its post-state -/
  acc : {β : Type} → Op β → μ → β → μ → List (Access X V AMd)
  /-- the state of the instance's sequential memory, which answers the requests themselves -/
  σ : Type
  /-- the sequential memory's handler: a request's answer and post-state, or its error -/
  runSeq : {β : Type} → Q β → σ → Except Err (β × σ)
  /-- the sequential memory's initial state -/
  initSeq : σ
  /-- the instance's labels of a request answered with a value: what the accesses of the
  guessing memory's operation must label as (`Lawful.lab_faithful`) -/
  qlab : {β : Type} → Q β → β → List (Lab Md X V O)
  /-- the decoder: given the log so far and the requesting thread, the oracle choices that keep a
  partial run consistent -/
  choose : List (Ev E (Access X V AMd)) → Tid → {β : Type} → (q : Q β) → D.Ch q → Prop
  /-- what a race does (`RaceRule`): the order races are measured with, which accesses act
  together, what a racing read reads and the error a race ends the run in. The value it gives a
  racing read is given through the model: a binding judged under a rule has the model under that
  rule (`Binding.ofRule`, which sets both). Set alone, the rule leaves the model as it is, and a
  racing read gets the model's value whatever the rule's `read` says. **No default**, since no
  rule is neutral across languages: under no race (`RaceRule.none`) a program whose only undefined
  behaviour is a data race, as a language may define it, would be judged safe, and under races as
  undefined behaviour a language whose races are no error (an instruction set, a model that gives
  every racing read a value) would have its programs reported. A binding for a language with no
  race errors names `RaceRule.none`. -/
  rule : RaceRule Md X V O
  /-- **the admissible accesses of one request**: those the instance's memory can log for it, as
  a list (`PreExt`); decoder completeness (`Lawful.choose_onto`) covers these only. Default: every
  list. -/
  adm : List (Access X V AMd) → Prop := fun _ => True
  /-- the kind of an error of the memory (the instance's classifier, as `MemModel.kind`): only an
  error of kind `ub` is undefined behaviour, the others end the run (`Binding.Behaves`). The
  default, every error `ub` (`Prog.defaultKind`, the pool's), reports at least what the instance's
  classifier would. An instance whose memory returns its faults as answers the program handles (an
  instruction set's) reports no error of kind `ub` from its memory, and gives its classifier; the
  theorems over bindings read `kind`, whatever it is. -/
  kind : Err → ErrKind := Prog.defaultKind
  /-- **the kinds of the pool's own faults** (`PoolKinds`, the language's, as `Prog.poolKinds`): a
  join fault, and a barrier fault by its reason, which the pool decides and the memory's classifier
  never sees. A program over requests run over the binding has them (`Binding.prog`), so its
  behaviours read them. Default: the pool's defaults (`PoolKinds.default`), a join fault `ub`
  whatever its reason. A language whose definition makes a bad join a defined error gives its own;
  a theorem that needs a join fault to be `ub` says so in a hypothesis. -/
  poolKinds : PoolKinds := .default
  /-- what a run does after UB (`PostUB`). Default: arbitrary continuation
  (`Binding.defaultPostUB`). -/
  postUB : PostUB := Binding.defaultPostUB
  /-- **the errors the model's raised flags end a run in**, read on the graph of the whole log: a
  check the model reports rather than filters (`Cat.Raises`), mapped to an error kind; for a cat
  model `c` whose flags map to kinds by `fe`, `Cat.FlagErr c fe`. A check that is a path condition
  rather than a pair of unordered accesses goes here, not through `rule`. Default: none
  (`Binding.defaultFlagErr`). -/
  flagErr : Graph Md X V O → ErrKind → Prop := Binding.defaultFlagErr
  /-- **the wake-up test of a waiting thread** (`Act.await`): may request `q`, issued in
  guessing-memory state `m`, be answered with a value `ready` accepts? It must over-approximate what
  the request could answer, or a waiting thread misses its wake-up (`Lawful.wake_ok`). It reads the
  guessing memory's state only, not the log: the bridge's theorems take that state trivial
  (`prog_blind`), where the test is then constant, so a waiting thread is a retry there. A test that
  reads other threads' writes reads the log, which `Prog.Blind.cond` excludes. Default: always yes.
  -/
  wake : {β : Type} → Q β → (β → Bool) → μ → Bool := fun _ _ _ => true

attribute [instance] Binding.keyLT Binding.keyDec

namespace Binding
variable {Q : Type → Type} {Err E Md X V O : Type} (b : Binding Q Err E Md X V O)

/-- **The binding `b` judged under the race rule `r`**: its model under `r`
(`SplitModel.underRule`, the model itself when a racing read gets the model's value) and `r` what a
race does. The model of `b` is the one `r` revalues; everything else is `b`'s. -/
abbrev ofRule (r : RaceRule Md X V O) : Binding Q Err E Md X V O :=
  { b with model := b.model.underRule r, rule := r }

/-- **Under no races a binding judges as before**: the model is unchanged
(`SplitModel.underRule_none`). -/
theorem ofRule_none_model : (b.ofRule RaceRule.none).model = b.model := rfl

/-- the log entries of a binding: pool events whose memory events are accesses -/
abbrev Log := List (Ev E (Access X V b.AMd))

/-- the label of an access, its mode the instance's -/
def alab (a : Access X V b.AMd) : Lab Md X V O := (Access.lab a : Lab b.AMd X V O).mapMd b.mode

/-- the label of a pool event: an access by `alab`, `spawn` and `join` by themselves, the threads
they name read through `thr`, a thread's own event by `obs` (`PoolEv.labVia`) -/
def plab : PoolEv E (Access X V b.AMd) → Option (Lab Md X V O) := PoolEv.labVia b.obs b.thr b.alab

/-- the label of a logged event -/
def lab (e : Ev E (Access X V b.AMd)) : Option (Lab Md X V O) := b.plab e.2

/-- the log with each event at the model's thread of its pool thread -/
def mlog (L : List (Ev E (Access X V b.AMd))) : List (Nat × PoolEv E (Access X V b.AMd)) :=
  L.map fun e => (b.thr e.1, e.2)

variable [DecidableEq X]

/-- **The graph of a log**: the pool graph of its events at the model's threads, over the threads
they use, reads-from and coherence read off the keys the accesses carry. -/
def graph (L : List (Ev E (Access X V b.AMd))) : Graph Md X V O :=
  poolGraph b.plab (PoolEv.src b.rsrc) (PoolEv.key b.wkey) (b.mlog L) (numThr (b.mlog L))

/-- the graph of the log is well formed and consistent under `m` -/
def CG (m : GraphModel Md X V O) (L : List (Ev E (Access X V b.AMd))) : Prop :=
  (b.graph L).Wf ∧ m.cons (b.graph L)

/-- **A consistent log**: the graph of each of its prefixes is well formed and consistent. -/
def Cons (L : List (Ev E (Access X V b.AMd))) : Prop := ∀ n, b.CG b.model.toModel (L.take n)

/-- **A `pre`-consistent log**: the graph of each of its prefixes is well formed and
`pre`-consistent. -/
def Pre (L : List (Ev E (Access X V b.AMd))) : Prop := ∀ n, b.CG b.model.preModel (L.take n)

/-- `ls` are `pre`-consistent next labels of pool thread `t` after the log `L`: some admissible
accesses (`adm`) with those labels, with keys, extend `L` `pre`-consistently. -/
def PreExt (L : List (Ev E (Access X V b.AMd))) (t : Tid) (ls : List (Lab Md X V O)) : Prop :=
  ∃ as : List (Access X V b.AMd), as.map b.alab = ls ∧ b.Pre (L ++ tagAccs t as) ∧ b.adm as

/-- **The judgement of a binding's runs**: a run that ends is consistent when each of its
prefixes has a well-formed consistent graph (`Cons`); a run that does not end, when each of its
finite prefixes has one. -/
def runModel : RunModel (Ev E (Access X V b.AMd))
  | .fin L => b.Cons L
  | .inf s => ∀ n, b.CG b.model.toModel (Run.pre s n)

theorem Cons.pre {L : List (Ev E (Access X V b.AMd))} (h : b.Cons L) : b.Pre L :=
  fun n => ⟨(h n).1, (h n).2.1⟩

/-- Acceptance of every prefix is prefix-closed. -/
theorem prefixClosed_take {A : Type} (C : List A → Prop) : PrefixClosed fun L => ∀ n, C (L.take n) :=
  fun L L' h n => by
    by_cases hn : n ≤ L.length
    · have := h n; rwa [List.take_append_of_le_length hn] at this
    · have := h L.length
      rw [List.take_left] at this
      rwa [List.take_of_length_le (by omega)]

/-- The graph of the empty log has no event, and is well formed. -/
theorem graph_nil_mem (e : Eid) : ¬ (b.graph []).mem e := poolGraph_nil_mem _ _ _ _ e

theorem graph_nil_wf : (b.graph []).Wf := poolGraph_nil_wf _ _ _ _

/-- The in-order judgement is prefix-closed. -/
theorem cons_prefixClosed : PrefixClosed b.Cons := prefixClosed_take _

theorem pre_prefixClosed : PrefixClosed b.Pre := prefixClosed_take _

/-- One more event: `pre`-consistency of the longer log is that of the shorter and of the graph
of the longer. -/
theorem pre_snoc_iff (L : List (Ev E (Access X V b.AMd))) (e : Ev E (Access X V b.AMd)) :
    b.Pre (L ++ [e]) ↔ b.Pre L ∧ b.CG b.model.preModel (L ++ [e]) := by
  refine ⟨fun h => ⟨b.pre_prefixClosed L [e] h, by
    have := h (L.length + 1); rwa [List.take_of_length_le (by simp)] at this⟩,
    fun ⟨h1, h2⟩ n => ?_⟩
  by_cases hn : n ≤ L.length
  · rw [List.take_append_of_le_length hn]; exact h1 n
  · rw [List.take_of_length_le (by simp; omega)]; exact h2

/-- **No event of `L` joins the model's thread of pool thread `t`**: the pool runs no joined
thread (a join waits for the thread to finish). -/
def NotJoined (L : List (Ev E (Access X V b.AMd))) (t : Tid) : Prop :=
  ∀ e ∈ L, b.lab e ≠ some (.join (b.thr t))

/-- The memory events of thread `t`'s operation `o` run from `m`, answering `v` and leaving `m'`. -/
def evs (t : Tid) {β : Type} (o : b.Op β) (m : b.μ) (v : β) (m' : b.μ) :
    List (Ev E (Access X V b.AMd)) :=
  tagAccs t (b.acc o m v m')

/-- `H` is a log the guessing memory reaches from its initial state, every request answered,
ending in state `m` (`GReachesOf`). -/
abbrev GReaches : List (Ev E (Access X V b.AMd)) → b.μ → Prop := GReachesOf b.D b.run b.init b.acc

/-- **What the sequential memory does**: from `s`, it answers the requests of `tr` with their
values and ends in `s'` (`SeqRunOf`). -/
abbrev SeqRun : b.σ → List (ReqAns Q) → b.σ → Prop := SeqRunOf b.runSeq

/-- **What the guessing memory does for thread `t`**: from state `m` and log `H`, with some
choices, it answers the requests of `tr` with their values, ending in state `m'` and log `H'`
(`GRunOf`). -/
abbrev GRun (t : Tid) :
    b.μ → List (Ev E (Access X V b.AMd)) → List (ReqAns Q) → b.μ →
      List (Ev E (Access X V b.AMd)) → Prop := GRunOf b.D b.run b.acc t

/-- **Label fidelity**: the labels of an operation's accesses are the instance's labels of the
request it decodes, answered with the operation's answer. -/
def LabFaithful : Prop :=
  ∀ {β : Type} (q : Q β) (c : b.D.Ch q) (m : b.μ) (v : β) (m' : b.μ),
    b.run (b.D.dec q c) m = .ok (v, m') → (b.acc (b.D.dec q c) m v m').map b.alab = b.qlab q v

/-- **The obligations of a binding** (docs: bindings, "What a binding is"). -/
class Lawful (b : Binding Q Err E Md X V O) : Prop where
  /-- one-thread agreement, on the main thread: the sequential memory answers a sequence of
  requests iff the guessing memory answers it with a consistent log -/
  one_thread : ∀ tr : List (ReqAns Q),
    (∃ s, b.SeqRun b.initSeq tr s) ↔ ∃ m H, b.GRun .root b.init [] tr m H ∧ b.Cons H
  /-- one-thread agreement on errors: after such a sequence, the sequential memory fails a
  request with an error iff the guessing memory does for some choice -/
  one_thread_err : ∀ (tr : List (ReqAns Q)) {β : Type} (q : Q β) (e : Err),
    (∃ s, b.SeqRun b.initSeq tr s ∧ b.runSeq q s = .error e) ↔
      ∃ m H c, b.GRun .root b.init [] tr m H ∧ b.Cons H ∧ b.run (b.D.dec q c) m = .error e
  /-- **errors do not depend on the choice**: after a `pre`-consistent log, a request that fails
  for one choice fails for every choice, with the same error. A failing request logs nothing, so
  no model judges the choice behind it; a fault from a choice no consistent run makes would be
  reported. -/
  err_indep : ∀ (H : List (Ev E (Access X V b.AMd))) (m : b.μ), b.GReaches H m → b.Pre H →
    ∀ {β : Type} (q : Q β) (c c' : b.D.Ch q) (e : Err),
      b.run (b.D.dec q c) m = .error e → b.run (b.D.dec q c') m = .error e
  /-- a chosen answer keeps a `pre`-consistent log the guessing memory reaches `pre`-consistent -/
  choose_sound : ∀ (H : List (Ev E (Access X V b.AMd))) (m : b.μ), b.GReaches H m →
    ∀ (t : Tid) {β : Type} (q : Q β) (c : b.D.Ch q) (v : β) (m' : b.μ), b.Pre H →
    b.choose H t q c → b.run (b.D.dec q c) m = .ok (v, m') →
    b.Pre (H ++ b.evs t (b.D.dec q c) m v m')
  /-- every request of a thread not joined, after a `pre`-consistent log the guessing memory
  reaches, has a chosen answer -/
  choose_nonempty : ∀ (H : List (Ev E (Access X V b.AMd))) (m : b.μ), b.GReaches H m →
    ∀ (t : Tid) {β : Type} (q : Q β), b.Pre H → b.NotJoined H t → ∃ c, b.choose H t q c
  /-- **label fidelity** (`LabFaithful`) -/
  lab_faithful : b.LabFaithful
  /-- **decoder completeness** ("onto"), at the level of labels, in a state the log reaches and
  for a request the memory does not reject there: for every answer whose instance labels are
  `pre`-consistent next labels of the requesting thread with admissible accesses (`PreExt`), some
  chosen answer gives the same labels. The model judges labels only, so two answers with the same
  labels (two addresses an allocation may return, which no access labels) need not both be
  chosen. -/
  choose_onto : ∀ (H : List (Ev E (Access X V b.AMd))) (m : b.μ), b.GReaches H m →
    ∀ (t : Tid) {β : Type} (q : Q β) (v : β),
    (∃ c v' m', b.run (b.D.dec q c) m = .ok (v', m')) → b.PreExt H t (b.qlab q v) →
    ∃ c v' m', b.choose H t q c ∧ b.run (b.D.dec q c) m = .ok (v', m') ∧ b.qlab q v' = b.qlab q v
  /-- the model is truncation-exact: `pre` porf-acyclic and `fin` closed under closed prefixes,
  so the in-order judgement loses no consistent graph (`Binding.corresponds`) -/
  trunc_exact : b.model.TruncExact
  /-- **the wake-up test over-approximates the decoder**: after a `pre`-consistent log the guessing
  memory reaches, in state `m`, a chosen answer of `q` that `ready` accepts makes `wake q ready m`
  hold, so a thread waiting for it (`Act.await`) is woken. Without it, a test that always says no
  is lawful and blocks every waiting thread for good. The default test (`wake`, always yes) has
  it by `rfl`, the default proof. -/
  wake_ok : ∀ (H : List (Ev E (Access X V b.AMd))) (m : b.μ), b.GReaches H m → b.Pre H →
    ∀ (t : Tid) {β : Type} (q : Q β) (ready : β → Bool) (c : b.D.Ch q) (v : β) (m' : b.μ),
    b.choose H t q c → b.run (b.D.dec q c) m = .ok (v, m') → ready v = true →
    b.wake q ready m = true := by intros; rfl

/-! ## Truncation and arbitrary continuation coincide -/

/-- **The judgement of a binding's runs is prefix-reachable**, by the identity: it is
prefix-closed. -/
theorem runModel_prefixReachable : PrefixReachableBy (· = ·) fun L => b.runModel (.fin L) :=
  PrefixReachableBy.eq_iff.mpr b.cons_prefixClosed

/-- **Under a binding, truncation after a fault reports what arbitrary continuation does**, for
every program: the runs are judged in order (`rules_coincide'` with the identity, the pool's runs
with a fault being closed under it). -/
theorem rules_coincide {σ μ ε C R : Type} (p : Prog σ μ ε E C R (Access X V b.AMd)) (po : POrc)
    (k₀ : Cfg σ μ E C R) :
    PostUB.Reports (ε := ε) .stop b.runModel p po k₀ ↔ PostUB.Reports (ε := ε) .arb b.runModel p po k₀ :=
  rules_coincide' b.runModel_prefixReachable ReinterleaveClosed.eq

/-- **The in-order judgement is exact for a lawful binding**, at the level of graphs: among
well-formed graphs over `n` threads, the consistent ones are exactly the graphs of runs accepted
step by step in an order of `po ∪ rf` (`corresponds`, for the truncation-exact model). That every
such order is the order of a pool run is the instance's: a pool runs a step's accesses together.
Which of these graphs the binding's logs have is the decoder's: with the trivial admissibility
(`adm`), every one whose steps the instance's requests label; with another, those whose steps have
admissible accesses (`Lawful.choose_onto`), the others being consistent but never logged. -/
theorem corresponds [h : b.Lawful] (n : Nat) :
    Corresponds n (fun G => G.Wf ∧ b.model.cons G) b.model.cons := by
  haveI := h.trunc_exact.prefixClosed
  haveI : b.model.preModel.PorfAcyclic := h.trunc_exact.porf
  haveI : b.model.toModel.PorfAcyclic := SplitModel.toModel_porfAcyclic
  exact FVM.Concurrency.corresponds b.model.toModel n

/-- **Soundness for safety**: a property of every graph built under `pre` alone holds of the graph
of each consistent log, when `pre` is porf-acyclic (`SplitModel.safety_of_pre`). -/
theorem safety_of_pre [b.model.preModel.PorfAcyclic] (P : Graph Md X V O → Prop)
    (h : ∀ G, Built b.model.preModel G → P G) {L : List (Ev E (Access X V b.AMd))}
    (hL : b.Cons L) : (b.graph L).Wf ∧ b.model.cons (b.graph L) ∧ P (b.graph L) := by
  obtain ⟨hw, hc⟩ := hL L.length
  rw [List.take_length] at hw hc
  exact ⟨hw, hc, SplitModel.safety_of_pre P h _ hw hc⟩

end Binding

end FVM.Memory.Binding

namespace FVM.Concurrency

open FVM.Memory.Binding
open FVM.Memory

/-! ## Truncation-exact models: the log image is prefix-reachable -/

/-- **The log image of a truncation-exact split model is prefix-reachable**: every log some
consistent graph fits has a re-interleaving all of whose prefixes some consistent graph fits
(`logCons_prefixReachable`, through `TruncExact.prefixClosed` and the porf-acyclicity of `pre`).
This is about logs whose reads-from and coherence are left free (`LogCons`); a binding judges its
runs through their keys, in order (`Binding.runModel`). -/
theorem SplitModel.TruncExact.logCons_prefixReachable {Md X V O E : Type}
    {s : SplitModel Md X V O} (h : s.TruncExact) (lab : E → Option (Lab Md X V O))
    (tid : E → Nat) : PrefixReachable tid (LogCons lab tid s.toModel) := by
  haveI := h.prefixClosed
  haveI : s.preModel.PorfAcyclic := h.porf
  haveI : s.toModel.PorfAcyclic := SplitModel.toModel_porfAcyclic
  exact FVM.Concurrency.logCons_prefixReachable s.toModel lab tid

end FVM.Concurrency
