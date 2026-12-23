import FVM.Libraries.Memory.Binding.Basic
import FVM.Libraries.Memory.Binding.Whole
import FVM.Libraries.Memory.Binding.RaceVal
import FVM.Libraries.Concurrency.Model.Extension.OneThread
import FVM.Libraries.Concurrency.Model.Extension.Fit

/-!
# A request binding for any model fit on admissible labels

A library binding over a generic request type: reads, writes, read-modify-write updates and
fences (`Request.Req`), generic in locations `X`, values `V` and modes `Md`, bound to a split model
over `Lab Md X V O` whose memories start at `init : X → V`. The language supplies an
**admissibility test** `ok : Md → Option X → Bool` on a mode and a location (none for a fence): a
label is admissible when its mode and location pass it (`Lab.AdmBy`), a request when every label
it may give does, whatever it reads (`Req.adm`). Both memories end an inadmissible request in the
error `unsup`, so no log holds an inadmissible label and no one-thread run reaches one.

* **requests** (`Req`): `read m x`, answered with the value read; `write m x v`; `update p mt mf x
  f`, one access that reads `a` and writes `f a` when it is `some`, a read alone when it is `none`
  (a compare-and-swap that fails), answered with `a`; `fence m bk`, with an optional **bookkeeping
  write** `bk = some (mb, xb, vb)`: a write of `vb` at `xb` with mode `mb`, logged after the fence in
  the same step, whose coherence order at `xb` orders the fences that make one (an order of fences
  a model encodes at a location the program cannot name, `ModeClass.bookkeeping`);
* **an update's mode depends on the value it reads**: `mt` when `a` passes the test `p`, `mf`
  otherwise (`Req.updMode`), on its label whether it writes or not: an operation that waits for a
  value and synchronises only when it sees it, a compare-and-swap with one mode on success and
  another on failure. `Req.updateConst m x f` is an update with the one mode `m`. The update is
  admissible when both modes are: admissibility is decided before the value is chosen, since a
  request that fails fails for every choice (`Binding.Lawful.err_indep`, the guessing memory's
  error not judged by the model) and on one thread the sequential memory fails exactly when the
  guessing memory can (`Binding.LawfulW.one_thread_err`); a test on the value read would fail for
  some guesses and not others;
* **guessing memory** (`GOp`, `grun`, `gacc`): no state; a read or an update returns the value it
  chooses and names the coherence key of the write it reads from (none: the initial value); a write
  chooses its coherence key; each access's mode (`AM`) carries its source and its key;
* **sequential memory** (`srun`): registers, at `init` first;
* **labels** (`qlab`): a read `rd`, a write `wr`, an update `upd` (or `rd` when it writes nothing),
  a fence `fence` then its bookkeeping write `wr`;
* **the decoder** (`keeps`): the choices that keep the log `pre`-consistent; decoder
  completeness covers the access lists the guessing memory logs (`Canon`).

**What the binding asks of a model** (`SplitModel.FitWOn ok init`, with admissible labels and graphs
`Lab.AdmBy`, `Graph.AdmBy` and the one-thread clause `SeesLatestR`, all beside `SplitModel.FitW` in
`FVM.Libraries.Concurrency.Model.Extension.Fit`): `SplitModel.FitW` restricted to
admissible labels, its one-thread clause covering updates. The whole-run part adds nothing to
`pre` on admissible graphs; `pre` accepts the empty graph; a read or an update from a
coherence-maximal write, a coherence-last write or a fence, admissible, appended to a thread no
event joins of an admissible graph, keeps it `pre`-consistent; and on a one-thread graph `pre`
accepts **whose labels are admissible**, every read and update sees the latest earlier write
(`SeesLatestR`). A model that leaves some one-thread runs nondeterministic (a read through a second
path to memory that may see an older write of its own thread) meets it when the language makes
those accesses inadmissible. Lawfulness on whole runs for every such model:
`FVM.Libraries.Memory.Binding.Request.Lawful` (`Request.binding_lawfulW`), in order for a
truncation-exact one (`Request.binding_lawful`).

**Under the race rule** (`Request.bindingRule`): the settings' rule leaves the model as it is, so a
racing read keeps the model's value. A language whose racing reads take a value of their own binds
the model under the race rule instead (`SplitModel.raceVal`), with that rule as what a race does;
lawful on whole runs for a model fit for the admissible labels that reads only events
(`Request.bindingRule_lawfulW`): one-thread logs have no race, so the rule is the model there, and
extension needs nothing of the model under the rule, whose `pre` accepts every graph.
-/

namespace FVM.Memory.Binding.Request

open FVM FVM.Concurrency FVM.Memory Graph
open FVM.Memory.Binding

variable {X V Md : Type}

/-! ## Requests -/

/-- **The requests**: reads, writes, read-modify-write updates and fences, with a mode. -/
inductive Req (X V Md : Type) : Type → Type where
  /-- read `x` with mode `m`, answered with the value read -/
  | read (m : Md) (x : X) : Req X V Md V
  /-- write `v` to `x` with mode `m` -/
  | write (m : Md) (x : X) (v : V) : Req X V Md Unit
  /-- one access that reads `x` and writes `f a` there when it is `some`, `a` the value read, with
  mode `mt` when `a` passes the test `p` and `mf` otherwise (`Req.updMode`); answered with `a` -/
  | update (p : V → Bool) (mt mf : Md) (x : X) (f : V → Option V) : Req X V Md V
  /-- a fence with mode `m`, followed in the same step by a bookkeeping write `bk = some (mb, xb,
  vb)` (of `vb` at `xb`, mode `mb`) when there is one -/
  | fence (m : Md) (bk : Option (Md × X × V)) : Req X V Md Unit

/-- **The mode of an update that reads `a`**: `mt` when `a` passes the test `p`, `mf` otherwise. -/
abbrev Req.updMode (p : V → Bool) (mt mf : Md) (a : V) : Md := bif p a then mt else mf

/-- **An update with one mode**, `m` whatever it reads. -/
abbrev Req.updateConst (m : Md) (x : X) (f : V → Option V) : Req X V Md V :=
  .update (fun _ => true) m m x f

/-- **An admissible request** under `ok`: its modes and locations pass it (`Lab.AdmBy` for each
label it may give), an update's two modes both, whatever it reads, so that admissibility does not
depend on the value the guessing memory chooses. -/
def Req.adm (ok : Md → Option X → Bool) : {β : Type} → Req X V Md β → Bool
  | _, .read m x | _, .write m x _ => ok m (some x)
  | _, .update _ mt mf x _ => ok mt (some x) && ok mf (some x)
  | _, .fence m none => ok m none
  | _, .fence m (some (mb, xb, _)) => ok m none && ok mb (some xb)

/-- The guessing memory's access modes: the instance's mode, the coherence key of the write a
reading access reads from (none: the initial value), and a writing access's own key. -/
structure AM (Md : Type) where
  /-- the instance's mode -/
  mode : Md
  /-- the source a reading access names, by its key -/
  src : Option Nat
  /-- the coherence key of a writing access -/
  key : Option Nat

/-- **The guessing memory's operations**: requests with their oracle choices made. -/
inductive GOp (X V Md : Type) : Type → Type where
  /-- read `x`, returning `a` from the write of key `s` (none: the initial value) -/
  | read (m : Md) (x : X) (a : V) (s : Option Nat) : GOp X V Md V
  /-- write `v` to `x` at coherence key `k` -/
  | write (m : Md) (x : X) (v : V) (k : Nat) : GOp X V Md Unit
  /-- update `x`, reading `a` from the write of key `s`, writing `f a` (if any) at key `k`, with
  mode `Req.updMode p mt mf a` -/
  | update (p : V → Bool) (mt mf : Md) (x : X) (f : V → Option V) (a : V) (s : Option Nat)
      (k : Nat) : GOp X V Md V
  /-- a fence, its bookkeeping write (if any) at key `k` -/
  | fence (m : Md) (bk : Option (Md × X × V)) (k : Nat) : GOp X V Md Unit

/-- The oracle choices of a request: the value read and its source's key, a write's key. -/
def Req.Ch : {β : Type} → Req X V Md β → Type
  | _, .read .. => V × Option Nat
  | _, .write .. => Nat
  | _, .update .. => V × Option Nat × Nat
  | _, .fence .. => Nat

/-- A request with its choices. -/
def Req.dec : {β : Type} → (q : Req X V Md β) → q.Ch → GOp X V Md β
  | _, .read m x, c => .read m x c.1 c.2
  | _, .write m x v, k => .write m x v k
  | _, .update p mt mf x f, c => .update p mt mf x f c.1 c.2.1 c.2.2
  | _, .fence m bk, k => .fence m bk k

/-- The request of an operation. -/
def GOp.erase : {β : Type} → GOp X V Md β → Req X V Md β
  | _, .read m x _ _ => .read m x
  | _, .write m x v _ => .write m x v
  | _, .update p mt mf x f _ _ _ => .update p mt mf x f
  | _, .fence m bk _ => .fence m bk

/-- The answer an operation gives. -/
def GOp.ans : {β : Type} → GOp X V Md β → β
  | _, .read _ _ a _ => a
  | _, .write .. => ()
  | _, .update _ _ _ _ _ a _ _ => a
  | _, .fence .. => ()

/-- How the guessing memory carries the choices of a request. -/
def decode : Decode (Req X V Md) (GOp X V Md) where
  Ch := Req.Ch
  dec := Req.dec
  erase := GOp.erase
  erase_dec q _ := by cases q <;> rfl

/-- **The guessing memory**: no state; an admissible operation answers its choice, an
inadmissible one fails with `unsup`. -/
def grun {Err : Type} (ok : Md → Option X → Bool) (unsup : Err) {β : Type} (o : GOp X V Md β)
    (_ : Unit) : Except Err (β × Unit) :=
  if o.erase.adm ok then .ok (o.ans, ()) else .error unsup

/-- **The accesses of an operation**, their modes carrying the keys. -/
def gacc : {β : Type} → GOp X V Md β → Unit → β → Unit → List (Access X V (AM Md))
  | _, .read m x a s, _, _, _ => [.read x a ⟨m, s, none⟩]
  | _, .write m x v k, _, _, _ => [.write x v ⟨m, none, some k⟩]
  | _, .update p mt mf x f a s k, _, _, _ =>
    match f a with
    | some w => [.update x a w ⟨Req.updMode p mt mf a, s, some k⟩]
    | none => [.read x a ⟨Req.updMode p mt mf a, s, none⟩]
  | _, .fence m none _, _, _, _ => [.fence ⟨m, none, none⟩]
  | _, .fence m (some (mb, xb, vb)) k, _, _, _ => [.fence ⟨m, none, none⟩, .write xb vb ⟨mb, none, some k⟩]

variable [DecidableEq X]

/-- The registers after a write. -/
def upd (s : X → V) (x : X) (v : V) : X → V := fun y => if y = x then v else s y

/-- **The sequential memory**: registers; an inadmissible request fails with `unsup`. -/
def srun {Err : Type} (ok : Md → Option X → Bool) (unsup : Err) {β : Type} (q : Req X V Md β)
    (s : X → V) : Except Err (β × (X → V)) :=
  if q.adm ok then
    match q with
    | .read _ x => .ok (s x, s)
    | .write _ x v => .ok ((), upd s x v)
    | .update _ _ _ x f => .ok (s x, match f (s x) with | some w => upd s x w | none => s)
    | .fence _ none => .ok ((), s)
    | .fence _ (some (_, xb, vb)) => .ok ((), upd s xb vb)
  else .error unsup

variable {O : Type}

/-- **The labels of a request answered with a value.** -/
def qlab : {β : Type} → Req X V Md β → β → List (Lab Md X V O)
  | _, .read m x, a => [.rd m x a]
  | _, .write m x v, _ => [.wr m x v]
  | _, .update p mt mf x f, a =>
    match f a with
    | some w => [.upd (Req.updMode p mt mf a) x a w]
    | none => [.rd (Req.updMode p mt mf a) x a]
  | _, .fence m none, _ => [.fence m]
  | _, .fence m (some (mb, xb, vb)), _ => [.fence m, .wr mb xb vb]

/-! ## The binding -/

/-- **What the language sets beside the model**: the observable label of a thread's own event,
what a race does, the kind of an error, the kinds of the pool's own faults, the post-UB rule and the
errors a model's flags end a run in (the fields of `Binding` of the same names, with the same
named defaults: what a race does has none). -/
structure Settings (Err E Md X V O : Type) where
  /-- the observable label of a thread's own event, if any -/
  obs : E → Option O
  /-- what a race does (`Binding.rule`); no default, as there: a language with no race errors
  names `RaceRule.none`. The model is not put under it, so its `read` changes no value: a rule
  whose racing reads take a value of their own (`read := .inst _`) needs the model under the rule
  too, which `bindingRule` gives for the race rule (`RaceRule.raceVal`) -/
  rule : RaceRule Md X V O
  /-- the kind of an error (`Binding.kind`). Default: every error `ub` (`Prog.defaultKind`). -/
  kind : Err → ErrKind := Prog.defaultKind
  /-- the kinds of the pool's own faults (`Binding.poolKinds`). Default: the pool's defaults
  (`PoolKinds.default`). -/
  poolKinds : PoolKinds := .default
  /-- what a run does after UB (`Binding.postUB`). Default: arbitrary continuation
  (`Binding.defaultPostUB`). -/
  postUB : PostUB := Binding.defaultPostUB
  /-- the errors the model's raised flags end a run in (`Binding.flagErr`). Default: none
  (`Binding.defaultFlagErr`). -/
  flagErr : Graph Md X V O → ErrKind → Prop := Binding.defaultFlagErr

variable {Err E : Type}

/-- **The accesses the guessing memory logs**: a read names no key of its own, a write a key and
no source, an update a key, a fence neither. Decoder completeness covers these lists only
(`Binding.adm`). A write with no key keeps a log consistent only as the one write at its location,
where any key gives the same graph; the tests show this for the toy language's own binding
(`FVM.Tests.Memory.Binding.ToyLang.pre_keyed_of_keyless`), not for this one. -/
def Canon : Access X V (AM Md) → Prop
  | .read _ _ am => am.key = none
  | .write _ _ am => am.src = none ∧ am.key.isSome = true
  | .update _ _ _ am => am.key.isSome = true
  | .fence am => am.src = none ∧ am.key = none

/-- **The requests bound to the model `sm`** over memories that start at `init`, admissibility
`ok`, an inadmissible request failing with `unsup`, reading pool thread `t` as the model's `thr t`,
with no decoder. -/
abbrev base (sm : SplitModel Md X V O) (ok : Md → Option X → Bool) (init : X → V) (unsup : Err)
    (st : Settings Err E Md X V O) (thr : Tid → Nat) : Binding (Req X V Md) Err E Md X V O where
  model := sm
  obs := st.obs
  thr := thr
  Op := GOp X V Md
  μ := Unit
  D := decode
  run := grun ok unsup
  init := ()
  AMd := AM Md
  mode := AM.mode
  K := Nat
  rsrc := AM.src
  wkey := AM.key
  acc := gacc
  σ := X → V
  runSeq := srun ok unsup
  initSeq := init
  qlab := qlab
  choose _ _ _ _ _ := True
  adm as := ∀ a ∈ as, Canon a
  rule := st.rule
  kind := st.kind
  poolKinds := st.poolKinds
  postUB := st.postUB
  flagErr := st.flagErr

/-- The accesses of a request with a choice. -/
def accOf {β : Type} (q : Req X V Md β) (c : q.Ch) : List (Access X V (AM Md)) :=
  gacc (decode.dec q c) () (decode.dec q c).ans ()

/-- **The decoder**: the choices that keep the log `pre`-consistent; every choice of an
inadmissible request, which both memories fail. -/
def keeps (sm : SplitModel Md X V O) (ok : Md → Option X → Bool) (init : X → V) (unsup : Err)
    (st : Settings Err E Md X V O) (H : List (Ev E (Access X V (AM Md)))) (t : Tid) {β : Type}
    (q : Req X V Md β) (c : q.Ch) : Prop :=
  q.adm ok = true → (base sm ok init unsup st Tid.enc).Pre (H ++ tagAccs t (accOf q c))

/-- **The requests bound to the model `sm` on many threads**, the decoder `keeps`. -/
abbrev binding (sm : SplitModel Md X V O) (ok : Md → Option X → Bool) (init : X → V)
    (unsup : Err) (st : Settings Err E Md X V O) : Binding (Req X V Md) Err E Md X V O :=
  { base sm ok init unsup st Tid.enc with choose := fun H t _ q c => keeps sm ok init unsup st H t q c }

/-- **The requests bound to the model `sm` under the race rule**: racing reads, measured with
RC11's happens-before over `rs`, name no source and carry a label `okv` allows (with `okv` =
`Lab.ReadsVal p`, they read `p`); the model is the model under the rule (`SplitModel.raceVal`) and
the rule replaces `st`'s. Lawful on whole runs for a model fit for the admissible labels that reads
only events (`bindingRule_lawfulW`). -/
abbrev bindingRule [ModeClass Md] (sm : SplitModel Md X V O) (ok : Md → Option X → Bool)
    (init : X → V) (unsup : Err) (st : Settings Err E Md X V O) (rs : RE Md X V O)
    (okv : Lab Md X V O → Prop) : Binding (Req X V Md) Err E Md X V O :=
  binding (sm.raceVal rs okv) ok init unsup { st with rule := RaceRule.raceVal rs okv }

/-- **The statement of lawfulness** (`binding_lawfulW` proves it): for every model fit on whole
runs for the admissible labels, the request binding is lawful under the whole-run judgement. -/
def LawfulWStatement : Prop :=
  ∀ {X V Md O Err E : Type} [DecidableEq X] [Nonempty X] (sm : SplitModel Md X V O)
    (ok : Md → Option X → Bool) (init : X → V) (unsup : Err) (st : Settings Err E Md X V O),
    sm.FitWOn ok init → (binding sm ok init unsup st).LawfulW

end FVM.Memory.Binding.Request
