import VersoManual
import FVM.Core
import FVMManual.Memory.Reference.ErrKind
import FVMManual.Memory.Reference.Model
import FVMManual.Memory.Reference.Sep
import FVMManual.Memory.Reference.SepTactic
import FVMManual.Memory.Reference.Bridge
import FVMManual.Memory.Reference.ProgBare
import FVMManual.Memory.Reference.ProgUnknown
import FVMManual.Memory.Reference.Settled
import FVMManual.Memory.Reference.Prog
import FVMManual.Memory.Reference.ProgTotal
import FVMManual.Memory.Reference.ProgTerm
import FVMManual.Memory.Reference.Integration
import FVMManual.Memory.Reference.ProgPartial
import FVMManual.Memory.Reference.Pres
import FVMManual.Memory.Reference.Thread
import FVMManual.Memory.Reference.Lowering
import FVMManual.Memory.Reference.Policy
import FVMManual.Memory.Reference.VCGen
import FVMManual.Memory.Reference.Measure
import FVMManual.Memory.Reference.Concrete
import FVMManual.Memory.Reference.LoopInv
import FVMManual.Memory.Reference.Body
import FVMManual.Memory.Reference.BodyCall
import FVMManual.Memory.Reference.BodyWalk
import FVMManual.Memory.Reference.InPlace

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

set_option pp.rawOnError true
-- The repository wraps Lean at 100 columns; Verso warns from 60 by default.
set_option verso.code.warnLineLength 100

#doc (Manual) "The memory layer" =>
%%%
tag := "memory-layer"
%%%

A program reads and writes a few cells, but its state holds the whole memory, laid out as its
language defines it. A specification that stated the whole memory would hold in one memory only,
and would be proved again inside every larger one. The memory layer lets a proof speak of those few
cells only.

A language describes its memory once, as a memory model. Its handler answers each request, such as
a read or a write, at a state; for each request, a footprint says what the request may read and
write. A write into one cell, for instance, may read and write that cell and nothing else. The model
proves a few laws that tie the handler's answers to the footprints. From those laws alone, and for
every model that proves them at once, the layer derives locality: a request does what its
specification says to the part of the memory that a program owns, and leaves the rest, the context,
as it was.

A program is a computation of the {ref "effects-layer"}[effects layer]'s semantic monad
{name FVM.SemM}`SemM`, whose state holds the memory; a choice that a model leaves open reaches the
handler as an argument of the request, which the language decodes from an oracle
({ref "choice-layer-decoded-choices"}[choice layer]). The {ref "pool-logic"}[pool logic] proves the
steps of each thread with this layer's triples. What the layer gives a language, part by part:

:::table +header
*
  * part
  * what it gives
*
  * {ref "memory-layer-memory-models"}[Memory models]
  * the type class of a memory model, its error kinds and its laws
*
  * {ref "memory-layer-separation-over-any-memory-model"}[Separation over any memory model]
  * resources and assertions over the memory
*
  * {ref "memory-layer-from-the-laws-to-locality"}[From the laws to locality]
  * what a request does to the part of the memory that a program owns
*
  * {ref "memory-layer-the-program-logic"}[The program logic]
  * requests as commands, and a triple about the owned memory
*
  * {ref "memory-layer-automation"}[Automation]
  * tactics for entailments and for these triples
*
  * {ref "memory-layer-memory-shared-with-other-code"}[Memory shared with other code]
  * what a proof keeps when other code runs on the same memory, and how a language with threads
    shapes its memory
:::

{ref "memory-layer-how-the-parts-fit"}[How the parts fit] gathers the rules that lead from a
model's laws to a program's triple, and the {ref "memory-layer-reference"}[reference] lists every
module.

```lean -show
namespace MemoryLayer.Small

open Std.WP FVM FVM.Memory MemModel MProp
```

# Memory models
%%%
tag := "memory-layer-memory-models"
%%%

A _memory model_ is an instance of the type class {name}`FVM.Memory.MemModel`: a language gives its
memory once, and every theorem of the layer holds for it, under the laws that it proves
({ref "memory-layer-the-laws"}[The laws]). The type class has eight parameters, the model's own
types, in this order:

- `μ`, the memory state;
- `Blk` and `Loc`, the names of _memory blocks_ and of _cells_; each cell lies in one memory block,
  the same in every state;
- `Cell`, the value that a cell holds, and `Info`, the _record_ of a memory block: what can be owned
  of the block apart from its cells, such as its length, or whether it has been freed;
- `Γ`, the _global part_: what a state exposes besides its cells and records, such as the number of
  memory blocks;
- `Op`, the _requests_, indexed by the type of their answer: a request `o : Op β` answers a `β`;
- `Err`, the errors.

A cell or a record may exist or not at a state. The model also gives an _invariant_, a property
that the laws assume of a request's start state, and ask the initial state to have and every
successful request to keep; and a _rely_, a relation that bounds how a successful request may move
the global part. Its fields, by role:

:::table +header
*
  * role
  * the fields
*
  * the handler
  * {name FVM.Memory.MemModel.run}`run`, the _handler_: the _response_ to a request at a state, an
    answer with a new state, or an error; {name FVM.Memory.MemModel.init}`init`, an initial state
*
  * what a state holds
  * {name FVM.Memory.MemModel.cell?}`cell?` and {name FVM.Memory.MemModel.info?}`info?`, a cell's
    content and a memory block's record, if they exist; {name FVM.Memory.MemModel.blkOf}`blkOf`, a
    cell's memory block; {name FVM.Memory.MemModel.glob}`glob`, the global part
*
  * what the laws speak of
  * {name FVM.Memory.MemModel.fp}`fp`, the footprint of a request at a state;
    {name FVM.Memory.MemModel.Wf}`Wf`, the invariant; {name FVM.Memory.MemModel.GRel}`GRel`, the
    rely
*
  * how errors are classified
  * {name FVM.Memory.MemModel.kind}`kind`, the _error classifier_
    ({ref "memory-layer-error-kinds"}[Error kinds])
:::

Cells and records are the _items_ of the memory, owned one by one. The global part is never owned,
and a model may keep there, by choice, what it could put in an item, such as the count from which
each creation takes the new memory block's number. In an item, every creation would write the count,
so a creation would need to own it in full
({ref "memory-layer-permissions-and-resources"}[Permissions and resources]), and only one part of a
program at a time could create memory blocks. In the global part, the count needs no owner, and a
creation may have an empty footprint.

Since nobody owns the global part, any request may move it, but in a lawful model a successful
request from an invariant state moves it only within the rely. So a fact that the rely keeps, such
as "there are at least two memory blocks", survives every such request. A model keeps in the global
part as little as it can ({ref "memory-layer-what-the-laws-cannot-see"}[What the laws cannot see]
says what each addition costs).

A request's _footprint_ has four parts: the cells that it may read and those that it may write
(change or remove), and the same two for records. The laws ask two things of it: every existing
item that the request changes is in a write part, and everything that its response depends on,
apart from the global part, is in a read part. A footprint is given at a state, since what a
request touches may depend on the state: a request that frees a memory block writes the cells that
the block has there.

*The running example.* The chapter's running example is a toy model, the _small memory_. It recurs
in every part, from its handler here to a small language built on it and the tactics. It is no
language's real memory, only small enough to compute with.

Its state is a list of memory blocks, each a list of numbers; a cell is named by its memory block
and its place in it. Its handler fails only on a missing cell:

```lean
abbrev Mem := List (List Nat)

def cell (m : Mem) (l : Nat × Nat) : Option Nat := m[l.1]?.bind (·[l.2]?)

inductive Req : Type → Type where
  | read (l : Nat × Nat) : Req Nat
  | write (l : Nat × Nat) (v : Nat) : Req Unit
  | create (n : Nat) : Req Nat

inductive Fault where
  | noCell

def Req.run : {β : Type} → Req β → Mem → Except Fault (β × Mem)
  | _, .read l, m => match cell m l with
    | some v => .ok (v, m)
    | none => .error .noCell
  | _, .write l v, m => match m[l.1]? with
    | some blk =>
      if l.2 < blk.length then .ok ((), m.set l.1 (blk.set l.2 v)) else .error .noCell
    | none => .error .noCell
  | _, .create n, m => .ok (m.length, m ++ [List.replicate n 0])
```

Each footprint meets the laws' two demands. A read reads its cell, on which its answer
depends. A write writes its cell, and reads it too, since whether it succeeds depends on whether the
cell exists: the write into cell `(0, 1)` succeeds at `[[1, 2]]` and fails at `[[1]]`, two states
with the same number of memory blocks. Its two failures, a missing memory block and a place past the
length, give the same error, so reading the cell is enough, and it reads no record. A creation
reads and writes no existing item: the new memory block's place is the number of memory blocks, the
global part.

```lean
def Req.fp : {β : Type} → Req β → Mem → Footprint Nat (Nat × Nat)
  | _, .read l, _ =>
    { reads := (· = l), wcells := fun _ => False, rrecs := fun _ => False, wrecs := fun _ => False }
  | _, .write l _, _ =>
    { reads := (· = l), wcells := (· = l), rrecs := fun _ => False, wrecs := fun _ => False }
  | _, .create _, _ => Footprint.empty
```

The instance gives the parameters in order: the state; memory blocks named by numbers and cells by
pairs; a number per cell; a memory block's length as its record; the number of memory blocks as the
global part; the requests and the errors. Its fields follow the table:
{name FVM.Memory.MemModel.Wf}`Wf` is `True`, since every list of lists is a state;
{name FVM.Memory.MemModel.GRel}`GRel` lets the number of memory blocks grow; and
{name FVM.Memory.MemModel.kind}`kind` makes its one error undefined behaviour,
{name FVM.Memory.ErrKind.ub}`ub` ({ref "memory-layer-error-kinds"}[Error kinds]):

```lean
instance : MemModel Mem Nat (Nat × Nat) Nat Nat Nat Req Fault where
  blkOf l := l.1
  run := Req.run
  init := []
  cell? := cell
  info? m b := m[b]?.map List.length
  glob m := m.length
  fp := Req.fp
  Wf _ := True
  GRel g g' := g ≤ g'
  kind _ := .ub
```

Three runs of the handler: a write, a read of a missing cell, and a creation of two cells.

```lean
example : (Req.write (0, 1) 7).run [[1, 2], [3]] = .ok ((), [[1, 7], [3]]) := rfl
example : (Req.read (1, 1)).run [[1, 7], [3]] = .error .noCell := rfl
example : (Req.create 2).run [[1, 7], [3]] = .ok (2, [[1, 7], [3], [0, 0]]) := rfl
```

Notice that the failing read gives an error and no new state, and that the creation answers the new
memory block's number, 2, the number of memory blocks before it.

## Operations and the handler
%%%
tag := "memory-layer-operations-and-the-handler"
%%%

The handler is a function: a request at a state has one response. So each choice that the model
leaves open, such as where a nondeterministic creation puts a new memory block, is an argument of
the request, which the language decodes from an oracle ({ref "choice-layer-decoded-choices"}[Decoded
choices]); the handler reads no oracle ({name}`FVM.Memory.MemModel.run`). With a handler that chose
by itself, a request at a state could have several responses, and read determinism, which fixes the
response by what the request reads ({ref "memory-layer-the-laws"}[The laws]), could not hold. A
model may also decide from the global part or from the items read, as the small memory places a new
memory block.

## Error kinds
%%%
tag := "memory-layer-error-kinds"
%%%

Only the language's definition says which errors a program must never reach and which may end a
run. So every error, of a memory model or of a language built on the layer, has one of four _error
kinds_ ({name}`FVM.Memory.ErrKind`), given by an error classifier; the last column says what a
_triple by error kind_ ({ref "memory-layer-error-kinds-in-triples"}[Error kinds in triples]) does
with a run that ends with one:

:::table +header
*
  * error kind
  * what it is
  * in a triple by error kind
*
  * {name FVM.Memory.ErrKind.ub}`ub`
  * undefined behaviour: a run that reaches it may do anything
  * excluded
*
  * {name FVM.Memory.ErrKind.trap}`trap`
  * a defined end of the run other than the normal one, such as an exit
  * may end a run
*
  * {name FVM.Memory.ErrKind.exhausted}`exhausted`
  * a resource failure, such as memory exhausted
  * may end a run
*
  * {name FVM.Memory.ErrKind.unsupported}`unsupported`
  * no claim: a construct outside what the model describes, an ill-formed program that the
    language's definition gives no meaning, or a failure of the model itself
  * excluded
:::

A triple by error kind excludes the runs that end with an error of an excluded kind, and so proves
_safety_ ({ref "choice-layer-safety-along-a-refinement"}[Safety along a refinement]); the two other
kinds are _allowed_ ({name}`FVM.Memory.ErrKind.allowed`).

The two excluded kinds differ in what they blame:

- Undefined behaviour is the program's, as the language's definition specifies it. Where the
  language says so, a semantics may make more runs undefined behaviour than the definition does:
  safety proved against the semantics then still holds against the definition.
- Unsupported is not blamed on the program as undefined behaviour. The semantics makes no claim
  about such a run, so a triple excludes it too.

An ill-formed program is unsupported by default, since a definition usually rejects it rather than
give it a meaning. Some definitions make certain ill-formed programs undefined instead, such as one
with an instruction whose operands share a register they must not share, or one that combines two
mechanisms the definition keeps apart. The language's error classifier then gives such a program's
error the kind {name FVM.Memory.ErrKind.ub}`ub`, as the definition does.

How each layer and the pool read undefined behaviour, from one run to a pool of threads, is told
once in {ref "ideas-undefined-behaviour"}[Undefined behaviour, from one thread to a pool].

## The laws
%%%
tag := "memory-layer-the-laws"
%%%

The laws relate the handler's runs to the footprints, the invariant and the rely. The layer asks
three things of them: a request keeps the context; a specification proved at one state carries to
another; facts hold on the context. Locality needs only the first. So the laws come in three
`Prop`-valued type classes, one per need; a model proves those that its proofs use, and read
determinism builds on the frame laws. The table shows what each type class says and what uses it:

:::table +header
*
  * type class
  * what it says
  * used by
*
  * {name}`FVM.Memory.LawfulMemModel`, the _frame laws_
  * the initial state meets the invariant, and a successful request keeps it; an existing cell or
    record outside the write footprint keeps its value; the global part moves within the rely, a
    preorder
  * locality
*
  * {name}`FVM.Memory.ReadDetMemModel`, _read determinism_
  * two invariant states with the same global part that agree on what a request reads give the
    request the same footprint and the same response
  * {ref "memory-layer-read-determinism-and-transport"}[transport]
*
  * {name}`FVM.Memory.CoherentMemModel`, _coherence_
  * in an invariant state, a cell lies in a memory block that has a record; a request creates a cell
    only in a memory block whose record it writes, or which had none
  * {ref "memory-layer-frame-preservation"}[facts on the context]
:::

The frame laws about a step assume an invariant start and a success. Read determinism compares two
invariant starts and covers errors too: the same response is the same error, or the same answer with
the same effects: the same new global part, values written and items created.

Coherence makes a record stand for its memory block: in an invariant state, a memory block has cells
only if it has a record. The small memory's creation puts its cells in a new memory block, which had
no record.

The footprint gives the frame laws their force: the small memory's write of 7 into cell `(0, 1)`
changes that cell, so a footprint without it would break the frame law on cells at this very run.
Nothing proves the small memory's laws: the chapter computes with it, and states without proof the
facts that need them. The tests prove all three type classes for two other models, the tests' _toy
memory_ and a memory of byte arrays that grow by pages
({ref "memory-layer-fvmmemorymodel"}[reference]).

# Separation over any memory model
%%%
tag := "memory-layer-separation-over-any-memory-model"
%%%

The separation logic of the layer is generic: its resources hold the items of any memory model, and
its assertions are predicates on resources. Nothing in this part uses the laws.

## Permissions and resources
%%%
tag := "memory-layer-permissions-and-resources"
%%%

An item is owned at a _permission_ ({name}`FVM.Memory.Perm`), a fraction in `(0, 1]`. Any fraction
lets its holder read the item; only the full permission lets it write, and it excludes every other
holder. So nobody writes an item while someone holds a fraction of it, and what that holder read
stays true. Without fractions, two owners could not both read a cell and rely on its value. Within
this layer, the owners are the code that a triple specifies and its context.

A _resource_ holds each item at a permission with a value, or not at all. Two resources compose when
no item is held by both, or when both hold it with the same value and permissions that add up to at
most 1, which the composite holds. So two halves of a cell holding 2 compose to its full permission,
and two holders that disagree on the value do not.

An _assertion_ is a predicate on resources. The _separating conjunction_ `P ∗ Q`
({name}`FVM.Memory.MProp.sep`) holds of a resource that splits into two composing parts, one
satisfying `P` and the other `Q`; it is commutative and associative, with a unit that owns nothing.
The assertion `cellPt l p v` ({name}`FVM.Memory.MProp.cellPt`) owns the cell `l` at permission `p`
with value `v`, and nothing else.

## The view and its parts
%%%
tag := "memory-layer-the-view-and-its-parts"
%%%

The _view_ of a state `m`, `view m` ({name}`FVM.Memory.view`), holds every existing item of `m` in
full, with its value. An owned part of a state is a part of its view: `InView c b m`
({name}`FVM.Memory.InView`) says that the _context_ `c` and the _owned part_ `b` compose to the view
of `m`. This relation is the layer's only link between assertions and states, so an owned item
carries the state's value.

The picture for the examples is the state `[[1, 2], [3]]` with the owned part `own01`, which holds
cell `(0, 1)` in full:

:::table +header
*
  * item of the view
  * value
  * held in full by
*
  * cell `(0, 0)`
  * 1
  * the context
*
  * cell `(0, 1)`
  * 2
  * `own01`
*
  * cell `(1, 0)`
  * 3
  * the context
*
  * record of memory block 0
  * 2
  * the context
*
  * record of memory block 1
  * 1
  * the context
:::

Notice that the context holds every item that `own01` does not, so a request that changes only cell
`(0, 1)` leaves the context as it was.

## Coverage and the new owned part
%%%
tag := "memory-layer-coverage-and-the-new-owned-part"
%%%

An owned part `b` _covers_ a footprint `f`, `Covers b f` ({name}`FVM.Memory.Covers`), when it holds
every item that `f` reads, at some permission, and every item that `f` writes, in full: the request
touches only what `b` owns.

After a step from `m` to `m'`, the _new owned part_ `b.after m m'` ({name}`FVM.Memory.Res.after`)
holds each item of `b` read again in `m'`, at the same permission, or not at all if the step removed
it; and every item that the step created, in full. Created items go to the owner, so the context
stays as it was, and a specification can own a new empty memory block through its record. After the
write of 7 into cell `(0, 1)`, `own01` holds 7; after the creation of an empty memory block, it also
holds that memory block's record, the length 0:

```lean -show
def own01 : Res Nat (Nat × Nat) Nat Nat :=
  ⟨fun l => if l = (0, 1) then some (Perm.full, 2) else none, fun _ => none⟩
```

```lean
example : (own01.after (μ := Mem) [[1, 2], [3]] [[1, 7], [3]]).cells (0, 1) =
    some (Perm.full, 7) := rfl
example : (own01.after (μ := Mem) [[1, 2], [3]] [[1, 2], [3], []]).recs 2 =
    some (Perm.full, 0) := rfl
```

Notice that `after` reads the two states, not the request: the new owned part records what the step
did to the owned items, whichever request made it. So two steps with the same effects give the same
new owned part, which transport uses ({ref "memory-layer-read-determinism-and-transport"}[Read
determinism and transport]).

The new owned part respects composition. In the picture, the context and `own01` compose to the view
of `[[1, 2], [3]]`. The write of 7 changes only cell `(0, 1)`, which `own01` holds in full, so the
context composed with the new owned part is the view of `[[1, 7], [3]]`. Frame preservation proves
this for every lawful model ({ref "memory-layer-frame-preservation"}[Frame preservation]).

## The fixed resource algebra
%%%
tag := "memory-layer-the-fixed-resource-algebra"
%%%

Ownership is fixed: each cell and each record is owned at a fraction, with agreement on the value,
and nothing finer. This _resource algebra_, the way resources compose, is the same for every model,
so the view and every theorem about it are too; finer ownership would need a view specific to the
model.

The algebra tells a model where metadata goes: in an item or in the global part, the only parts of
a state that the laws see ({ref "memory-layer-what-the-laws-cannot-see"}[What the laws cannot see]).
Metadata in a memory block's record, such as whether the block has been freed, is read at any
permission and written, by a free, with the full one. A read that also updates its cell's metadata,
such as a count of accesses, writes that cell and needs the full permission; and a store that
changes metadata kept with each cell of a group writes every cell of the group, so needs them all
in full.

# From the laws to locality
%%%
tag := "memory-layer-from-the-laws-to-locality"
%%%

This part proves _locality_ for every lawful model at once: a request's specification may speak of
the owned part and the global part only. The frame laws make a request keep the context, and read
determinism makes its response, seen from the owned part, independent of the context.

## Frame preservation
%%%
tag := "memory-layer-frame-preservation"
%%%

A request that succeeds from an invariant state keeps the context of an owned part that holds in
full each existing item that the request writes: the same context composes with the new owned part
to the new view ({name}`FVM.Memory.frame_preservation_w`). This is the weakest hypothesis, since the
items read need not be held. {name}`FVM.Memory.frame_preservation` asks for coverage instead, a
stronger hypothesis that specifications check anyway. The proof uses only the frame laws on cells
and records.

On the picture, after the write of 7 into cell `(0, 1)`, the context's items still have the values
that `[[1, 7], [3]]` gives them. Had the context held cell `(0, 1)`, its value 2 would disagree with
the new view: a written item must be held in full, which excludes every other holder.

Coherence adds facts on what the context does not own: in an invariant state, nothing in a memory
block that has no record, so nothing in a memory block that a request then creates
({name}`FVM.Memory.frame_none_of_no_record`). The program logic does not need them, since the new
owned part already takes every created item.

## Guarded locality
%%%
tag := "memory-layer-guarded-locality"
%%%

The rule for a request needs what the request does to an owned part, whatever the context. _Guarded
locality_, `LocalG μ o G pre post G' fails` ({name}`FVM.Memory.LocalG`), states it. For a request
`o : Op β` of the model `μ`, its parameters are:

- `G : Γ → Prop`, the _global guard_: what the request needs of the global part when it starts;
- `pre`, an assertion on the owned part when the request starts;
- `post : β → MProp …`, an assertion on the new owned part, given the answer;
- `G' : β → Γ → Γ → Prop`, the _modifies relation_: how the request moves the global part, given the
  answer;
- `fails : Err → Prop`, the errors that the request may raise.

From any invariant state whose global part meets `G`, and whose view is a context composed with an
owned part satisfying `pre`, the request fails with an error that `fails` admits, or succeeds: then
it moves the global part as `G'` says, and the same context composes with a new owned part
satisfying `post`. Locality is _guarded_ because it says nothing where `G` fails. The rely bounds
the moves of every successful request of the model; the guard and the modifies relation are one
request's own condition and move.

The small memory's write, stated: under no guard, from the cell `l` owned in full with any value
`x`, the write never fails, keeps the global part, and leaves the cell holding `w`. The handler
fails on a missing cell, but an owned cell is part of the view, so it exists
({name}`FVM.Memory.Res.cell_of_join`).

```lean
def writeSpec (l : Nat × Nat) (x w : Nat) : Prop :=
  LocalG Mem (Req.write l w) (fun _ => True) (cellPt l Perm.full x)
    (fun _ => cellPt l Perm.full w) (fun _ g g' => g' = g) (fun _ => False)
```

Notice that no context appears, and that `post` and `G'` ignore the answer, `()`.

{name}`FVM.Memory.LocalG.of_spec` removes the quantifier over contexts: guarded locality follows
from a check at each invariant state `m` and owned part `b` of its view that satisfy the guard and
`pre`. The check, {name FVM.Memory.SpecAt}`SpecAt`, asks two things:

- `b` covers the footprint of the request at `m`;
- the request at `m` fails with an error that `fails` admits, or answers `v` with a new state `m'`
  such that `G' v (glob m) (glob m')` holds and the new owned part `b.after m m'` satisfies
  `post v`.

For the write at `[[1, 2], [3]]` with `own01`: `own01` holds cell `(0, 1)` in full, so it covers the
footprint; the write answers at `[[1, 7], [3]]`, keeps two memory blocks, and leaves `own01` holding
7, as `cellPt (0, 1) Perm.full 7` asks. The context drops out because frame preservation supplies
it, so the theorem needs only the frame laws.

## Read determinism and transport
%%%
tag := "memory-layer-read-determinism-and-transport"
%%%

Read determinism makes what a request does to an owned part that covers its footprint independent of
the context, at a given global part. A proof can then check a specification at one well-chosen state
rather than at every state. And code that owns the context, such as the caller or another thread,
needs its _observations of the context_, the requests whose footprint the context covers, such as a
read of cell `(1, 0)` in the picture, to answer the same after this program's request.

Both rest on _transport_ ({name}`FVM.Memory.transport`), which read determinism gives. Take two
invariant states with the same global part whose views both have `b` as a part, and let `b` cover a
request's footprint at the first. Then, seen from `b`, the request does the same at both: it has the
same footprint, and the same error, or the same answer, new global part and new owned part.

Unlike frame preservation, transport needs `b` to hold the items that the request reads, since the
response depends on them. Seen from `own01`,
the write of 7 into cell `(0, 1)` does the same at `[[1, 2], [3]]` and at `[[0, 2], [9]]`: both have
two memory blocks and hold 2 in that cell, and their contexts differ. Two theorems follow:

- {name}`FVM.Memory.LocalG.of_rep`: guarded locality follows from the check
  {name FVM.Memory.SpecAt}`SpecAt` at one representative state for each pair of a global part and
  an owned part that meet the guard and the precondition. The proof chooses that state among the
  invariant states that have both, such as one built from the global part and the owned part alone,
  whose run it can compute; a pair that no invariant state has together needs no check.
- {name}`FVM.Memory.frame_outcome_kept`: an observation of the context keeps its response, as the
  context sees it, across a request whose footprint the owned part covers, when that request
  succeeds from an invariant state and keeps the global part. Frame preservation keeps the items
  that the observation reads; read determinism makes its response depend only on them and on the
  global part. After the
  write into cell `(0, 1)`, a read of cell `(1, 0)` still answers 3.

## What the laws cannot see
%%%
tag := "memory-layer-what-the-laws-cannot-see"
%%%

Apart from the invariant and the footprints, the laws see a state only through its items and its
global part. Read determinism compares states with the same global part, and
{name}`FVM.Memory.frame_outcome_kept` keeps an observation of the context only across a request that
keeps the global part. So the more the global part records, the fewer states and requests these two
facts relate.

At the extreme, when {name FVM.Memory.MemModel.glob}`glob` is injective, two states with the same
global part are the same state. Read determinism then compares each state only with itself, so it
holds of every handler, and transport relates each state only to itself. This is why a model keeps
in the global part as little as it can ({ref "memory-layer-memory-models"}[Memory models]). With a
count of memory blocks there, as in the small memory, a creation needs no owner, but the layer keeps
an observation of the context across no creation; with the set of live memory blocks, across no
free either.

# The program logic
%%%
tag := "memory-layer-the-program-logic"
%%%

A program of a language built on the layer is a computation in the semantic monad `SemM ε σ E`
({name}`FVM.SemM`): it reads oracles, updates the language state `σ`, emits events of type `E`, and
returns a value, ends with an error of type `ε`, or never ends. The memory is one component of `σ`.
This part makes requests commands, and gives a triple that speaks of the owned memory only, for a
program that runs alone; {ref "memory-layer-memory-shared-with-other-code"}[Memory shared with
other code] drops that assumption.

## A lens onto the memory
%%%
tag := "memory-layer-a-lens-onto-the-memory"
%%%

A language keeps other state beside the memory, and the layer should ask nothing new of the monad. A
_lens_ `Lens σ μ` ({name}`FVM.Memory.Lens`) reaches the memory inside the language state: it reads
the memory and replaces it, under the three laws of a lens
({ref "memory-layer-fvmmemoryprogunknown"}[reference]).

The command `memOp L ι o` ({name}`FVM.Memory.memOp`) runs the handler on the memory that the lens
`L` reaches. On success, it writes the new memory back; on error, it maps the memory's error to the
language's errors by `ι`, and leaves the state as it was. It emits no event.

A language around the small memory keeps an accumulator `acc` beside the memory. Its commands `rd`
and `wr` are requests through the lens `L`, with the errors unchanged (`id`), and `swap` exchanges
two cells:

```lean
structure St where
  mem : Mem
  acc : Nat

def L : Lens St Mem :=
  ⟨St.mem, fun m s => { s with mem := m }, fun _ _ => rfl, fun _ => rfl, fun _ _ _ => rfl⟩

def rd (l : Nat × Nat) : SemM Fault St Unit Nat := memOp L id (Req.read l)
def wr (l : Nat × Nat) (v : Nat) : SemM Fault St Unit Unit := memOp L id (Req.write l v)

def swap (l l' : Nat × Nat) : SemM Fault St Unit Unit := do
  let a ← rd l
  let b ← rd l'
  wr l b
  wr l' a
```

On two memory blocks, `swap` exchanges their first cells; when cell `(1, 1)` does not exist, the
second read fails. The run `x.run o s` starts from the oracles `o`, which this language never
reads, and the state `s` ({ref "effects-layer-four-effects-in-one-monad"}[Four effects in one
monad]); a halted run is `.ret l (r, s')`, with its events, its result or error, and its final
state:

```lean
example (o : Orc) :
    (swap (0, 0) (1, 0)).run o ⟨[[1, 2], [3]], 5⟩ = .ret [] (.ok (), ⟨[[3, 2], [1]], 5⟩) := rfl
example (o : Orc) :
    (swap (0, 0) (1, 1)).run o ⟨[[1, 2], [3]], 5⟩ = .ret [] (.error .noCell, ⟨[[1, 2], [3]], 5⟩) :=
  rfl
```

Notice that the failed run ends with the memory and `acc` that it started with: the first read
changed nothing, and the failing read left the state as it was.

## Ownership
%%%
tag := "memory-layer-ownership"
%%%

A state _owns_ an assertion `P`, `own P m` ({name}`FVM.Memory.own`), when some part of its view
satisfies `P`; the rest of the view is the context. In the picture, `[[1, 2], [3]]` owns
`cellPt (0, 1) Perm.full 2` through `own01`. Ownership is _affine_: owning `P ∗ Q` gives owning `P`,
the part that satisfies `Q` joining the context ({name}`FVM.Memory.own_weaken`). So a triple may
forget a part of the memory that it no longer needs.

## The local triple
%%%
tag := "memory-layer-the-local-triple"
%%%

A triple about a program should mention only the cells that it uses, while its caller keeps what it
knows of the rest. The _local triple_ `LTriple L x P Q QE D` ({name}`FVM.Memory.LTriple`) is a
_plain triple_ of the {ref "logic-layer"}[program-logic layer] that holds beside every assertion
`R`: whatever else `R` the start state owns, the end state still owns it. Like every plain triple,
it speaks of a run of the program alone: nothing else runs on the memory between its steps. From an
invariant state that owns `R ∗ P`:

- a return `v` ends in an invariant state that owns `R ∗ Q v`;
- an error `e` ends in an invariant state that owns `R ∗ QE e`;
- a run that never ends satisfies the divergence postcondition `D`.

The precondition and the postcondition may also read the oracles, the language state and the
history. The _error assertion_ `QE` reads the error, the language state and the history, but not the
oracles: it becomes the plain triple's outcome postcondition, to which the monad's reader of oracles
passes no value ({ref "effects-layer-weakest-preconditions-on-semm"}[Weakest preconditions on
`SemM`]). Ranging over every `R` builds in the frame rule ({name}`FVM.Memory.LTriple.frame`). `R`
is kept on errors too, so that an error handler, and a caller that sees the error, still own what
they held beside the failing code.

*From a request to a program.* Three statements take `swap` from its requests to its triple:

1. the write's guarded locality, `writeSpec`;
2. the triple of `wr`, `wrTriple`, from the rule for a request,
   {name}`FVM.Memory.LTriple.memOp`, which lifts guarded locality through the lens to a local
   triple of `memOp L ι o`;
3. the triple of `swap`, `swapTriple`, from the triples of its four commands.

A failing request leaves the state as it was, so for each failure that the guarded locality admits,
the rule for a request asks that the error assertion already hold where the precondition holds; the
write admits none. For a lawful model, this rule, the frame rule and an existential over the old
value give the triple of `wr`:

```lean
def wrTriple (l : Nat × Nat) (w : Nat) : Prop :=
  ∀ (F : MProp Nat (Nat × Nat) Nat Nat) (QE : SEAssn Nat (Nat × Nat) Nat Nat Fault St Unit)
    (D : DivPost Unit),
    LTriple L (wr l w) (fun _ _ _ r => ∃ x, (cellPt l Perm.full x ∗ F) r)
      (fun _ _ _ _ => cellPt l Perm.full w ∗ F) QE D
```

Notice the parameters. `P` ignores the oracles, the state and the history (the three `_`), and `Q`
also the answer, its first argument. The precondition names the owned resource `r`, since its
existential over the old value is a proposition about `r`; the other assertions are separating
conjunctions, assertions already. `QE` and `D` are any, since the write neither fails nor diverges.

`F` does the work of the frame `R` in a form that a tactic can use: `R` is bound inside the local
triple, while `F` is an argument, which `lvcgen`, the tactic that walks a program through its
commands' triples ({ref "memory-layer-the-symbolic-executor"}[The symbolic executor]), sets to the
rest of the owned memory when it applies the triple. The triple
of `swap` needs no `F` for its caller, who keeps the rest through `R`; as a specification for
`lvcgen`, it too would take one:

```lean
def swapTriple (l l' : Nat × Nat) (x y : Nat) : Prop :=
  ∀ (QE : SEAssn Nat (Nat × Nat) Nat Nat Fault St Unit) (D : DivPost Unit),
    LTriple L (swap l l') (fun _ _ _ => cellPt l Perm.full x ∗ cellPt l' Perm.full y)
      (fun _ _ _ _ => cellPt l Perm.full y ∗ cellPt l' Perm.full x) QE D
```

Notice that it speaks of the two cells only, which it returns exchanged. When `l = l'`, two full
permissions on one cell do not compose, so the precondition never holds. The chapter states these
three without proof; the tests prove the same chain for their toy memory
({ref "memory-layer-fvmmemoryvcgen"}[reference]). Of the rules, only those for requests need the
frame laws.

## Loops, graphs and recursion
%%%
tag := "memory-layer-loops-graphs-and-recursion"
%%%

Without rules for fixpoints, the local triple would stop at straight-line code. Three rules carry it
through the fixpoints of the lower layers, each the counterpart of a partial rule of the
{ref "logic-layer"}[program-logic layer]:

- a loop, from a loop invariant that its step keeps ({name}`FVM.Memory.LTriple.iter_inv`;
  {ref "logic-layer-floyd-rules-for-iter"}[Floyd rules for `iter`]);
- a control-flow graph, from a cut map on its jumps ({name}`FVM.Memory.LTriple.runBM`;
  {ref "logic-layer-jumps-as-exceptions"}[Jumps as exceptions]);
- a recursive function, from its body proved with the contract of every call assumed
  ({name}`FVM.Memory.LTriple.rec`; {ref "logic-layer-contracts-of-recursive-functions"}[Contracts
  of recursive functions]).

A call runs with whatever its caller owns beside it, so the induction proves the contract beside
every assertion `R` at once.

These are rules of partial correctness. Each asks the divergence postcondition to be admissible
after the histories that the invariant or the precondition allows: true of the least-defined trace
and kept in the limit of a chain of traces, as fixpoint induction needs
({ref "background-fixpoint-induction"}[Fixpoint induction]). So they cannot prove that a loop ends.

## Total rules
%%%
tag := "memory-layer-total-rules"
%%%

The total rules take a measure instead, as the total rules of the
{ref "logic-layer"}[program-logic layer] do, and hold for any divergence postcondition. That
includes {name FVM.DivPost.total}`DivPost.total`, which rejects every run that never ends and is not
admissible ({ref "background-partial-and-total-correctness"}[Partial and total correctness]):

- a loop, from a loop invariant and a measure on its loop states (the values that `iter` passes
  from one step to the next) that every back edge (a way out of the step that goes round again)
  decreases ({name}`FVM.Memory.LTriple.iter_total`;
  {ref "logic-layer-floyd-rules-for-iter"}[Floyd rules for `iter`]);
- a control-flow graph, from a cut map and a measure on jumps that every jump decreases
  ({name}`FVM.Memory.LTriple.runBM_total`);
- a recursive function, from a measure on calls: its body is proved with the contract assumed only
  for the calls of smaller measure ({name}`FVM.Memory.LTriple.rec_total`).

The back edge's postcondition is the invariant at the new loop state together with a pure fact, that
the measure decreased, so the step's own triple proves the decrease. Fixpoint induction proves only
admissible properties, so each rule is proved instead by well-founded induction on the measure, with
the unfolding equation of the loop or the function ({ref "background-a-loop-as-a-least-fixpoint"}[A
loop as a least fixpoint]). Each holds beside every assertion `R`, as the partial rules do.

*A measure that the memory holds.* Some loops make progress only in the owned memory. A loop that
follows a chain of cells until it meets a mark has the current cell as its loop state, which says
nothing of how far the mark is; and a measure, a function of the loop state so that its decrease is
a plain inequality, cannot read the memory.

A _ghost measure_ is a natural number that indexes the invariant, `Inv s n`, and that the program
never computes: from `Inv s n`, every back edge reaches the invariant at some smaller index `n' < n`
({name}`FVM.Memory.LTriple.iter_total_ghost`). For the chain, `Inv p n` says that the chain from `p`
reaches the mark in `n` owned cells, so `n` decreases at every step while `p` need not.

A graph's cut map is indexed by a ghost in the same way
({name}`FVM.Memory.LTriple.runBM_total_ghost`): every jump reaches the cut map at a smaller index.
That rule starts the graph at a given index; with
{name}`FVM.Memory.LTriple.runBM_total_entry_ghost_wf`, in a well-founded order (`Nat`'s included),
the graph's precondition need only give the cut map at the entry at some index. A recursive function
may index its contract by a ghost as well as by the call
({name}`FVM.Memory.LTriple.rec_total_ghost`): a measure on the call and the ghost together decreases
at every call, the postcondition may read the ghost, and each call picks its callee's ghost, which
may differ from the caller's. A function `f` that counts down a cell, stores the cell less one and
calls itself has the cell's content as its ghost, `g` at its entry and `g - 1` at the call inside,
and its postcondition can say that it returns `g`.

*Measures beyond the natural numbers.* A loop with two phases has no measure in {name}`Nat` when an
outer step resets the inner counter to a value that nothing bounds; its pair of counters still
decreases in the lexicographic order. Every total rule of `FVM.Core.Memory.ProgTotal` that takes a
measure therefore has a well-founded form, as in the program-logic layer
({ref "logic-layer-well-founded-measures"}[Well-founded measures]), such as
{name}`FVM.Memory.LTriple.iter_total_wf`: its measure, or its ghost measure, is a value of any type
with a well-founded relation, and the rules with a {name}`Nat` measure are these forms at the order
of {name}`Nat`.

*Termination.* A total local triple of a call is a total triple of it, so it proves that the call
terminates at every oracle ({name}`FVM.Memory.LTriple.terminates`;
{ref "effects-layer-proving-termination"}[Proving termination]), once its precondition holds of the
start state and its error assertion holds of no outcome that the claim counts as bad. The error
assertion by kind lets a run end with an exhausted resource, which a termination claim counts as
bad, so such a claim takes the error assertion for termination, which excludes that kind too
({ref "memory-layer-error-kinds-in-triples"}[Error kinds in triples]).

## Partial correctness
%%%
tag := "memory-layer-partial-correctness"
%%%

A proof of partial correctness says what holds when a program returns, and nothing of whether it
returns: its divergence postcondition is {name FVM.DivPost.«partial»}`DivPost.partial`, true of
every run that never ends. It needs no measure, so it serves a loop with no bound in sight, such as
a search, or a proof that leaves termination to another argument. The partial rules of
{ref "memory-layer-loops-graphs-and-recursion"}[Loops, graphs and recursion] give it: their
admissibility side condition always holds for `DivPost.partial`, so the loop, graph and recursion
rules have forms without it ({ref "memory-layer-fvmmemoryprogpartial"}[reference]).

*A graph block by block.* The total rules let a large graph be proved one block per lemma, each with
a heartbeat budget of its own ({ref "memory-layer-the-symbolic-executor"}[The symbolic executor]),
and so do the partial rules. A block's contract with no measure goes from the cut map at the
block's jump to a jump into the cut map or a return in the graph's postcondition; `lvcgen` proves it
as it proves a block's contract with a measure, and a rule assembles the blocks. The rule holds for
any divergence postcondition admissible after every history that the cut map allows, such as a
safety condition on the events when the cut map carries a history that meets it.

*Contracts over logical calls.* A recursive function's contract often relates the state at the end
to the state at the call, such as "the call ends with the history it started with": the contract
then takes, beside the function's arguments, a ghost that names the caller's state. The ghost must
be part of what indexes the contracts, since fixpoint induction proves the contracts of all calls at
once, and each call inside the body has a caller's state of its own.
{name}`FVM.Memory.LTriple.rec_ghost` states the contracts over a type of _logical calls_, each the
arguments of a call together with such ghosts; a map takes a logical call to the argument of the
call that it runs. With no ghost, it is the recursion rule of the local triple.

*A program below another.* Fixpoint induction proves a body at a candidate for the function, and
every call that the body makes goes through that candidate
({ref "background-fixpoint-induction"}[Fixpoint induction]). When the function is one case of a
larger fixpoint, such as one that runs any of a program's functions by its name, a callee outside
the family being proved runs at the candidate too, while its contract was proved at the fixpoint
itself. An induction whose step also knows that the candidate is below the fixpoint in the order of
definedness, such as the machine layer's {name}`FVM.callBig_induct_le`, carries that contract down:
a program below another meets every partial triple that the other meets
({name}`FVM.Memory.LTriple.of_le_partial`), since a run of it either never ends or halts as the
other's does. A total triple does not cross the order, since the program below may diverge where the
other returns; the total rules unfold the function itself and need no such step.

## Error kinds in triples
%%%
tag := "memory-layer-error-kinds-in-triples"
%%%

The _error assertion by error kind_, `kindQE κ tp` ({name}`FVM.Memory.kindQE`), reads the error kind
that the language's error classifier `κ : ε → ErrKind` gives an error. It is false on undefined
behaviour and on unsupported errors, true on exhausted resources, and the trap assertion `tp` on
traps. Since no state owns a false assertion, a triple under it proves that no run from its
precondition ends with an excluded error ({name}`FVM.Memory.no_ub`): safety, stated against the
language's definition. Read as a plain triple, it meets the condition on errors under which the
choice layer carries a triple along a refinement
({ref "choice-layer-safety-along-a-refinement"}[Safety along a refinement]). How this reading sits
beside those of the machine and choice layers and of the pool is told in
{ref "ideas-undefined-behaviour"}[Undefined behaviour, from one thread to a pool].

At a request, the language's error kinds must agree with the memory's on the injected errors:
`hκ : ∀ e, κ (ι e) = kind e`. With it, a memory error that ends a run has an allowed error kind
({name}`FVM.Memory.no_ub_mem`). Without it, an injection could turn a memory error of undefined
behaviour into a language error that traps, and a triple would accept undefined behaviour.

*For termination.* A termination claim counts more ends as bad than safety does: an exhausted
resource too, else a loop that allocates on every round would terminate by running out of memory
({ref "effects-layer-proving-termination"}[Proving termination]). The _error assertion for
termination_, `termQE κ tp` ({name}`FVM.Memory.termQE`), is the error assertion by error kind with
exhausted resources false as well. A triple under it proves that a run from its precondition ends
with an error only at a trap ({name}`FVM.Memory.no_badTerm`), and there the triple gives the trap
assertion `tp` ({name}`FVM.Memory.termQE_trap`). With `hκ`, a memory error that ends such a run
has the error kind {name FVM.Memory.ErrKind.trap}`trap` too ({name}`FVM.Memory.no_badTerm_mem`).
The assertion `termQE κ tp` implies `kindQE κ tp`, so a triple under it also proves safety.

The theorem {name}`FVM.Memory.LTriple.terminatesTerm` turns a triple under it into a termination
claim. Its premise is a total local triple of a call under {name FVM.Memory.termQE}`termQE`, whose
precondition holds of the start state at every oracle, for a frame semantics whose primitives never
diverge. Its conclusion is that the call terminates at every oracle, with undefined behaviour,
unsupported errors and exhausted resources counted as bad.

At a request, the rule under {name FVM.Memory.termQE}`termQE` ({name}`FVM.Memory.LTriple.memOpTerm`)
asks the same as the rule under {name FVM.Memory.kindQE}`kindQE`
({name}`FVM.Memory.LTriple.memOpK`), with one change: every failure that the request's specification
admits must be a trap. A request that may exhaust a resource, such as an allocation, admits that
failure, so a proof must show that there is room. It takes a specification of the request whose
global guard is stronger than the request's own and leaves room, so that it can admit no exhaustion.
{name}`FVM.Memory.LocalG.narrow` derives such a specification from the request's own: under the
stronger guard it admits only the failures that both the request's specification and a second
predicate admit, given that every failure the request returns under that guard is one the second
predicate admits.

# Automation
%%%
tag := "memory-layer-automation"
%%%

Tactics take the bookkeeping out of proofs: the separation tactics for entailments between
assertions, and `lvcgen` for local triples. Between them sit the steps that never reach the memory,
whose plain triples become local triples with no specification of their own. The body view proves a
local triple over the whole state with a walk that searches for nothing; and a tactic shows that a
triple applies at a concrete state.

## Separation tactics
%%%
tag := "memory-layer-separation-tactics"
%%%

The separating conjunction is associative and commutative, with a unit, so proving that one
separating conjunction gives another is bookkeeping: put the shared conjuncts, the _atoms_, in the
same order, cancel them, and prove what is left. `sep_entail` does it for an entailment between
assertions, the goal that a consequence rule leaves. It normalises both sides, opens the goal's
existentials as metavariables, cancels the shared atoms with `sep_frame`, which fixes those
metavariables, and leaves pure goals to standard tactics. In an entailment like those that a proof
of `swap` meets, cancelling fixes the existential's value to `x`:

```lean
def swapEntail (l l' : Nat × Nat) (x y : Nat) : Prop :=
  ∀ r : Res Nat (Nat × Nat) Nat Nat, (cellPt l Perm.full x ∗ cellPt l' Perm.full y) r →
    ∃ v, (cellPt l' Perm.full y ∗ cellPt l Perm.full v) r
```

```lean -show
example (l l' : Nat × Nat) (x y : Nat) : swapEntail l l' x y := by
  unfold swapEntail; sep_entail
```

Its proof, once `swapEntail` is unfolded, is the one tactic call `sep_entail`, which the chapter's
build checks. Notice that the atoms come in another order on each side, and that the proof names no
value for `v`.

## Steps that leave the memory alone
%%%
tag := "memory-layer-steps-that-leave-the-memory-alone"
%%%

Most of a language's steps never reach the memory: they decode an argument, compare two values,
update a component of the state beside the memory, or emit an event. Each already has a plain
triple, the one that `vcgen` uses ({ref "logic-layer-why-stdwp-and-vcgen"}[Why `Std.WP` and
`vcgen`]). Rather than give the language a second specification per step, a local triple, the
memory layer lifts the plain ones.

A step _leaves the memory alone_ when every halted run of it, with a value or an error, ends with
the memory it started from: `MemPres L x` ({name}`FVM.Memory.MemPres`). The effects layer's walker,
the tactic that proves a property of a program construct by construct, such as that it keeps a
function of the state, proves it as `Fixes L.get x` ({name}`FVM.Memory.memPres_iff_fixes`;
{ref "effects-layer-keeping-part-of-the-state"}[Keeping part of the state]). So a language registers
with the walker, once per definition that leaves its memory alone, that the definition keeps
`L.get`. The tactic `mem_pres` then proves {name FVM.Memory.MemPres}`MemPres` of a program built
from such definitions with binds, conditionals, error handlers and list loops;
{name FVM.iter}`iter`, {name FVM.runBM}`runBM` and recursive functions it leaves to a proof by hand.

*The lift.* A step that leaves the memory alone passes whatever memory the precondition owns,
unchanged. So a plain triple of the step, stated at every owned part `r`, is a local triple
({name}`FVM.Memory.LTriple.ofPresR`). The one side condition is {name FVM.Memory.MemPres}`MemPres`,
so no law of the memory model is needed.

*A specification that names a smaller program.* A language often specifies a step by the program it
runs, `Triple x (wp y Q E) Q E` at every postcondition `Q` and every exception postcondition `E`:
`x` meets every postcondition that `y` meets
({ref "logic-layer-specifications-read-off-an-equation"}[Specifications read off an equation]). Such
a specification turns a local triple of `y`, which may make requests, into one of `x`
({name}`FVM.Memory.LTriple.ofWP`), with no side condition, not even
{name FVM.Memory.MemPres}`MemPres`: it holds at every postcondition, those with an assertion beside
them included.

*Facts on the state.* The assertion beside a local triple is a resource, which holds no fact on the
state around the memory. In the running example, a precondition that bounds the accumulator,
`s.acc ≤ 10`, is lost at the first request, whose specification says nothing of `acc`. A step that
keeps a function `f` of the state, `Fixes f x`, keeps every fact on it, and
{name}`FVM.Memory.LTriple.keepFact` adds such a fact to both sides of the step's local triple. A
request whose handler returns the memory it ran on, such as a read, keeps the whole state
({name}`FVM.Memory.fixes_memOp`).

## The symbolic executor
%%%
tag := "memory-layer-the-symbolic-executor"
%%%

A proof of a local triple for straight-line code is the same walk every time: take the pure facts of
the precondition as hypotheses, run each request through its specification with the rest of the
owned memory beside it, and close the end against the postcondition. The tactic `lvcgen` does that
walk, with `sep_entail` for the entailments.

Its specifications are local triples tagged `@[lspec]`, keyed on the head constant of their program,
and stated like `wrTriple`, with the assertion beside them as an argument `F`: `lvcgen` sets `F` to
the atoms left over, so that the precondition matches. The specification of `rd l` says that from
the cell `l` holding `x`, with `F` beside it, `rd l` answers `x` and keeps both. On the triple of
`swap`, the walk is:

1. Unfold `swap` one step, to `rd l` followed by the rest, and run `rd l` through its specification,
   with `cellPt l' Perm.full y` as its `F`.
2. Make the equation on the answer, `a = x`, a hypothesis, and substitute it into the rest of the
   program.
3. Run the second read and the first write in the same way.
4. At the last write, prove with `sep_entail` that its postcondition gives the triple's.

The walk also splits `if` and `match`, and ends the program at a raised error `throw e`, where what
holds at that point must give the error assertion at `e`. What `sep_entail` cannot prove at the end
of the program, or in a specification's hypotheses, is left to the caller as a goal. A specification
whose precondition it does not prove in full is skipped without a message, so a mismatch shows as an
unfolded request left to the caller.

*Loops.* The unfolding of a loop holds the loop again, so `lvcgen` runs {name FVM.iter}`iter` and
{name FVM.runBM}`runBM` through the total rules ({ref "memory-layer-total-rules"}[Total rules]),
with the invariant and the measure that the proof gives, keyed by the loop's step (a graph's body):
`lvcgen invariants [step => (I, m)]`. The total rules hold at every divergence postcondition, so the
walk has no admissibility to prove, and a proof that needs only partial correctness still gives a
measure. In `FVM.Tests.Core.Memory.ProgTotal`, the loop `iter (countdown l) k` stores its counter
into the cell `l` and goes round with one less. Its entry, keyed by `countdown l`, gives as the
invariant the cell owned at some value, `fun _ _ _ _ r => ∃ v, cellPt l Perm.full v r`, and as the
measure the counter, `fun k => k`.
The invariant need name only what the loop touches: the rest of what holds goes beside it, through
every round and past the exit. An entry with a third component, `step => (I, m, hwf)`, gives a
measure into a well-founded order with the proof of its well-foundedness, and the loop goes through
the well-founded rule.

*A ghost measure in the walk.* A loop whose counter is kept in a cell has nothing in its loop state
for a measure to read. An entry `step => ghost I` gives instead an invariant `I x n` indexed by a
ghost measure `n`, and no measure ({name}`FVM.Memory.vc_iter_total_ghost_fr`; for a graph,
{name}`FVM.Memory.vc_runBM_total_ghost_fr`). Where the walk enters the loop, and at each back edge,
the index is an existential of what the walk must prove, and `sep_entail` fixes it by the atom it
cancels: the index that the cell holds. It then proves the decrease `n' < n`, or leaves it to the
caller. In `FVM.Tests.Core.Memory.ProgTotalGhost`, a graph counts down the cell `l` and its jump
carries no argument. Its entry is `ghost I`, where `I (.inl j) n` owns `cellPt l Perm.full n`: after
the store of `n - 1`, the walk takes `n - 1` as the new index. An entry `ghost (I, hwf)` takes an
index in a well-founded order, such as the pair of two counters in {name}`FVM.Measure.lexNat`.

The walk fixes the index by unification. In practice it finds it as the argument of an atom that
`sep_entail` cancels, as `n` is in `cellPt l Perm.full n`, or as one side of an equation of the
invariant, as in `∃ i, n = 10 - i ∧ … cellPt l Perm.full i`. An index under a function inside an
atom, as in `cellPt l Perm.full (10 - n)`, is not found unless the cell holds a term of that form.
At the loop's entry, the walk then stops with an error and leaves no goal for the index. At a back
edge, the walk goes on, and a pure solver may fix the index at a value that a fact of the context
happens to fit. With a bound `n ≤ 10` in the invariant, the loop's guard `10 - n < 10` fixes the
new index at `(10 - n).succ`, and the walk leaves the cell's entailment and the decrease at that
index, which are false in general. When no fact fits, the walk leaves the existential as a goal.
To have the walk find such an index, pin it by an equation of the invariant, as above, or let the
cell hold the index itself. A plain measure has no index to find: the walk leaves only its
decrease.

*A measure stated once.* A graph's jumps may carry arguments, such as the values of a language's
variables, and its measure then reads them, by one function of the arguments per label. At a jump
from label `0` to label `1`, the walk leaves a decrease such as `μ (1, ρ') < μ (0, ρ)`, which its
pure solvers do not prove while `μ` stays folded. A measure defined by pattern matching on the jump
and tagged `@[lvcgen_measure]` is rewritten by its own equations in every walk of `lvcgen`, together
with the functions defined by pattern matching that it applies to the arguments, so that the
decrease becomes arithmetic that the walk proves. Elsewhere the measure is irreducible, so that a
solver fails at once on a decrease that the walk leaves, rather than unfold the measure against the
arguments at every attempt; a proof unfolds it by name
({ref "memory-layer-fvmmemorymeasure"}[reference]).

*Specifications given as terms.* A loop that may never end and a recursive function are proved by
hand, and rejoin the walk as specifications given as terms: `lvcgen specs [h]` tries the triple `h`,
such as a hypothesis, before the loop rules and the `@[lspec]` specifications. For a recursive
function, {name FVM.Memory.LTriple.rec_total}`LTriple.rec_total` assumes the contract for the calls
of smaller measure, and `lvcgen specs [ih]` proves the body, where the contract's precondition
carries the decrease for `sep_entail` to prove; `ih` is that assumed contract, the hypothesis the
rule gives the body. With contracts indexed by a ghost
({name}`FVM.Memory.LTriple.rec_total_ghost_wf`), `ih` is quantified over the callee's ghost `g'`,
which the program's call never mentions: the walk fixes `g'` by matching the contract's
precondition against what is owned at the call, such as the cell after the store.

*Facts across a step.* `lvcgen` keeps the facts on the state, such as `s.acc ≤ 10`, through a
_keep lemma_ tagged `@[lkeeps]`: a theorem that a step keeps the state, stated for every function of
the state or for the state itself. For `rd`, that statement is

```lean
def rdKeeps (l : Nat × Nat) : Prop := ∀ {γ : Type} (f : St → γ), FVM.Fixes f (rd l)
```

and the keep lemma is a theorem with the statement written out,
`∀ l {γ} (f : St → γ), FVM.Fixes f (rd l)`: `lvcgen` reads a keep lemma's statement without
unfolding a definition such as `rdKeeps`. Where a keep lemma serves the step, the walk carries past
it the precondition's conjuncts that read only the state, beside the specification's postcondition
({name}`FVM.Memory.vc_spec_bind_keep`).

*Steps stated as plain triples.* When no local triple serves a step, `lvcgen` tries the plain
triples of its head constant tagged `@[lspec_pres]`. One that names a smaller program sends the walk
on through that program, as does one of a step that returns one answer and keeps the state, through
{name Pure.pure}`pure` of that answer, once the precondition gives the guard on the state that the
triple may carry; the others go through the lift where their shape allows it, with
{name FVM.Memory.MemPres}`MemPres` sent to `mem_pres`
({ref "memory-layer-fvmmemoryvcgen"}[reference]).

*Budgets.* A walk that cannot succeed should fail in bounded time. The option
`sep_entail.grindHeartbeats` bounds, by default, what `grind` spends on one pure leaf, left to the
caller when unproved. The option `lvcgen.skipClashing` skips a specification of the step's head
constant with an argument that differs from the step's by a constructor or a literal, such as the
specification of another command of one step function: unification would compare the two programs
bind by bind, at a cost exponential in the number of binds before they differ.

*Large graphs.* A control-flow graph proved in one declaration shares one heartbeat budget among all
its blocks, so a proof may state each block as a lemma of its own, with its own budget, at the
block's contract ({name}`FVM.Memory.BlockTriple`), and assemble the blocks by
{name}`FVM.Memory.LTriple.runBM_total_of`; a cut map that repeats the same facts at every label is
built from its parts ({name}`FVM.Memory.cutOf`). A block whose measure only the memory holds, such
as a counter kept in a cell, is stated at a ghost measure instead
({ref "memory-layer-fvmmemoryprogtotal"}[reference]). Tactics built on `lvcgen` can tag the goals it
leaves ({ref "memory-layer-fvmmemoryvcgen"}[reference]).

## The body view
%%%
tag := "memory-layer-the-body-view"
%%%

`lvcgen` matches, at every step, the atoms of what holds against those of the specification, fixes
the assertion left beside them, and leaves the rest to `sep_entail`. That search makes the walk
general, and its cost grows with the atoms that a program owns and the facts that it has gathered:
a long function over many owned cells pays it at every request. The _body view_ proves such code
without the search. Here the body is the code that a proof walks, a function's or a block's, not
the body of a recursive definition.

A local triple is a plain triple beside every assertion `R`
({ref "memory-layer-the-local-triple"}[The local triple]). A proof can therefore take an arbitrary
`R`, held fixed and abstract, prove the body beside it as a plain triple over the whole state, and
read the local triple back for every `R` at once ({name}`FVM.Memory.LTriple.ofBody`).

*The body's state.* In such a proof, the owned memory is one hypothesis, the _body's state_
`Body L R As Φ s` ({name}`FVM.Memory.Body`): the memory model's invariant holds at the memory that
the lens reaches, `R` and the atoms of the literal list `As` are owned there side by side, and the
facts `Φ` hold of the state. The walk never looks inside it; only the entry and the exit convert it
to and from a local triple's assertions, so no entailment between separating conjunctions arises
along the body.

*Requests as backward rules.* A request that cannot fail keeps its local triple, and
{name}`FVM.Memory.LTriple.bodySpecAt` turns that triple into a plain triple on the body's state that
holds at every postcondition `Q`. Its precondition asks for a body's state whose list holds the
step's atom at a position given in advance, and for `Q` from every body's state whose list holds the
new atom at that position, the other atoms unchanged. Applied backward, such a triple needs no
search: the position names the atom, and a fact that the request's triple asks of the state before
it becomes a goal of its own. Other forms let a request fail, create an atom (an allocation), drop
atoms that the body no longer needs, and hand an atom to a callee's local triple
({ref "memory-layer-fvmmemorybodycall"}[reference]).

*The body walk.* With every step a backward rule, the proof of a block is a deterministic walk, the
_body walk_ ({ref "memory-layer-fvmmemorybodywalk"}[reference]). It steps through the binds,
conditionals and `match`es of the semantic monad and of a block monad over it, applies to each other
step the first specification that matches it (those given to the walk, then the tables
`@[bwalk_spec]` and `@[lspec_pres]`), and leaves what no rule closes as a verification condition. It
normalises no precondition and runs no solver, only the language's literal set on literal
conditions, so a mismatch shows as a named verification condition, or as an error that lists each
candidate specification and why it was skipped, rather than as a search that fails slowly. A
language wraps the walk in a tactic of its own, with the definitions that its blocks unfold and the
facts that decide its literal conditions.

The price is the positions: a proof writes, for each request, where its atom sits in the list,
where `lvcgen` finds the atoms by cancelling them.

## A triple that applies
%%%
tag := "memory-layer-a-triple-that-applies"
%%%

A local triple whose precondition no state meets proves nothing about any run, since `False` implies
every postcondition, so a test of a triple also shows a state that meets its precondition. A triple
_applies_ at a state `s` when its precondition is owned at `s`, at every oracle and history, with no
assertion beside it, in a memory that meets the invariant ({name}`FVM.Memory.Applies`). The run from
`s` then meets the postcondition ({name}`FVM.Memory.Applies.toWp`).

Showing that a triple applies is mostly evaluation. The tactic `concrete_applies` splits the goal
into its side facts: the invariant, each pure fact before the owned resource, and the owned
resource, whole. It closes each by a closer that the language adds, `decide +kernel`, which
evaluates the concrete state's definitions, `True`, `rfl` or a hypothesis, tried in that order; what
no closer proves is left as a goal ({ref "memory-layer-fvmmemoryconcrete"}[reference]).

# Memory shared with other code
%%%
tag := "memory-layer-memory-shared-with-other-code"
%%%

So far, a proof sees every step of the program that it proves, and the local triple assumes that
nothing else runs on the memory. Either may fail, as in a {ref "pool-layer"}[pool] of threads. A
proof may know some code only by its shape, which kinds of steps it is built from and not what they
compute, as for a function that the proof takes as a parameter. And other requests may run on the
same memory between the program's steps: those of another part of the program, or of another
_thread_, a program that runs on the same memory with its steps interleaved with this one's.

The first two sections say what a proof keeps of such code. The last three lay out a language's
state around the memory: the running thread's own state, a memory over the part that threads share,
and checks of the language's own on each access. No later layer or library of FVM uses these three,
and the layer's tests exercise them
({ref "memory-layer-what-the-layer-leaves-open"}[What the layer leaves open]).

## Unknown code
%%%
tag := "memory-layer-unknown-code"
%%%

A step is _blind to the memory_ when, on every run that ends, it neither reads nor changes the
memory: its answer, its events and its effect on the rest of the state are the same whatever the
memory holds, and the memory is left as it was. Formally ({name}`FVM.Memory.MemBlind`), replacing
the memory before such a run only replaces it after; so a blind step
{ref "memory-layer-steps-that-leave-the-memory-alone"}[leaves the memory alone], and does not depend
on it either. An oracle read is blind when the counters that it advances, kept in
the language state, lie outside the memory; a step that copies a cell's content, read straight from
the state, into an event is not.

_Unknown code_ is a program of which a proof knows only how it is built. `ViaRun L ι x`
({name}`FVM.Memory.ViaRun`) says that `x` is built, by binds, loops and error handlers, from
returns, raised errors, requests through the lens, settled reads of the global part, reads whose
value the rely keeps ({ref "memory-layer-settled-reads-of-the-global-part"}[next section]), and
blind steps that end on every run. From that alone, for a lawful model, it keeps the model's
invariant and every fact on the global part that the rely keeps
({name}`FVM.Memory.ViaRun.keeps_inv`), and moves the global part within the rely.
{name FVM.Memory.ViaRun}`ViaRun` is one case of a single inductive, {name}`FVM.Memory.ViaRunOk`,
whose leaves, the requests and the other steps that it admits, are parameters; the threaded form
({ref "memory-layer-the-running-threads-state"}[The running thread's state]) is another case, and
what such code keeps is proved once, on that inductive.

For instance, let `g` be a function that a proof takes as a parameter, known only to be built from
`rd`, `wr` and blind steps, so that `ViaRun L id g` holds. The rely of the small memory never
lowers the number of memory blocks, so {name FVM.Memory.ViaRun.keeps_inv}`ViaRun.keeps_inv` gives
every such `g` the plain triple that
follows, given the frame laws. It mentions no owned memory, and its last argument, the exception
postcondition ({ref "effects-layer-weakest-preconditions-on-semm"}[Weakest preconditions on
`SemM`]), pairs the outcome postcondition with {name FVM.DivPost.«partial»}`DivPost.partial`, which
asks nothing of a run that never ends.

```lean
def keepsTwoBlocks (g : SemM Fault St Unit Unit) : Prop :=
  Triple g (fun _ s _ => Wf (L.get s) ∧ 2 ≤ glob (L.get s))
    (fun _ _ s _ => Wf (L.get s) ∧ 2 ≤ glob (L.get s))
    (fun _ s _ => Wf (L.get s) ∧ 2 ≤ glob (L.get s), DivPost.partial)
```

Notice that it holds whatever `g` computes, on return and on error. Each step of `g` keeps the fact
from any state where it holds, and so does every successful request from an invariant state,
whichever code makes it, so the fact would also survive requests of other code between the steps of
`g`. This layer has no theorem about such interleaved runs, only about a run of `g` alone. The
pool logic uses the same facts step by step: for a lawful model, each step of a thread made of
unknown code that starts from an invariant state and returns a value moves the global part only
within the rely, so the thread may take the rely as its guarantee
({ref "pool-logic-guarantees-and-stability"}[Guarantees and stability]).

*Design.* Unknown code makes no read of the memory outside the handler and settled reads. The laws
describe a request at whatever state it runs in, after any requests of other code; no law describes
any other read of the memory, except a settled read, whose value the rely keeps.

*Limits.* Blindness says nothing of runs that never end, which may emit events that copy the
memory's contents; hence unknown code asks its blind steps to end on every run.

## Settled reads of the global part
%%%
tag := "memory-layer-settled-reads-of-the-global-part"
%%%

A language may read a fact of the global part directly, without a request. Unknown code may make
such a read when it is _settled_ ({name}`FVM.Memory.Settled`): the rely never changes a value that
the read has given. In the small memory, a read that memory block `b` exists is settled, since the
number of memory blocks never decreases; a read of that number is not.

As a program, `readSettled L f e` ({name}`FVM.Memory.readSettled`) answers the value of `f` at the
current global part, or raises `e` while there is none. Once it has a value, it answers the same at
every state that successful requests reach from an invariant state, whichever code makes them
({name}`FVM.Memory.readSettled_steps`).

*Design.* A read with no value raises an error: a later request, of any code, may give it a value,
so code that went on would depend on whether that request had run yet, which no law orders. A read
that is not settled, or that goes on without a value, must be a request.

## The running thread's state
%%%
tag := "memory-layer-the-running-threads-state"
%%%

A request may need state of the running thread, such as the writes that the thread has seen or a
count of its events. That state lives in the language state, behind a second lens `LT : Lens σ τ`,
disjoint from the memory's: writing through either lens leaves what the other reads.

*Design.* Neither other home works. Hidden in the memory state, where no request reads it, the
thread's state would break read determinism as soon as a write recorded it. Kept in the global part,
a count of events would move the global part at every step, so no observation of the context would
survive a step.

A _threaded access_ `memOpT L LT ι f` ({name}`FVM.Memory.memOpT`) takes a _threaded family_
`f : τ → Op (β × τ)`. It reads the thread's state `t`, runs the request `f t` through the memory's
lens, and writes back the new thread's state, which the request answers beside its answer. Its rule,
{name}`FVM.Memory.LTriple.memOpT`, takes one guarded locality per thread's state.

Unknown code says nothing of the thread's state, which a blind step may rewrite.
{name}`FVM.Memory.ViaRunT` is unknown code with a _joint invariant_ `J` on the memory and the
thread's state. It is built, by binds, loops and error handlers, from returns, raised errors,
settled reads, and:

- threaded accesses whose request keeps `J`;
- _bare_ requests, made through the memory's lens without the thread's state, which must keep `J`
  at every thread's state, since they do not read it;
- blind steps that end on every run and leave the thread's state alone.

Such code keeps `J`, with the model's invariant. The second condition is needed because the handler
accepts any thread's state as an argument, not only the one that the thread holds.

For instance, let the thread's state be its id and a count of its events, let a write store the
writer's id and count with its value, and let `J` say that every value that the thread wrote carries
a count smaller than its current one. A threaded write records the current count and raises it, so
it keeps `J`; a bare write made with a fixed thread's state may record a count that is not smaller,
and break `J`. A read changes no memory, so it keeps `J` at every thread's state and may be a bare
request (`FVM.Tests.Core.Memory.Thread`).

## A memory over the shared part
%%%
tag := "memory-layer-a-memory-over-the-shared-part"
%%%

A language's memory may hold a part that every thread shares, such as a heap, and a part that each
thread owns, such as the memory of its local variables. A language with threads may move the part
that each thread owns into the thread's state, behind the second lens, so that its threads share a
memory whose state is the shared part only. That memory needs a memory model with its laws. A
_lowering_ ({name}`FVM.Memory.Lowering`) builds that model from the memory model of the whole
state, the _whole memory_, and proves the new model's laws from the whole memory's.

The whole state is split into a _shared part_ and a _thread part_, here the heap and the local
variables. A lowering runs a request of the new memory as a request of the whole memory at the
state made of the shared part and some thread part, and keeps the new shared part. A request on the
heap alone runs at a fixed thread part, usually the one that the lowering gives, such as no local
variables. A
request that needs the running thread's part carries it as an argument and answers the new one;
such requests, one per thread part, make a threaded family, which a threaded access runs.

The new memory reads its items and its invariant at the state made of the shared part and the
lowering's thread part ({name}`FVM.Memory.Lowering.model`). Its invariant is the _shared
invariant_, the clauses of the whole memory's invariant on the shared part; its global part is the
_shared global part_, the image of the whole memory's under a map that the lowering gives. A
lowering that fits ({name}`FVM.Memory.Lowering.Fits`) makes these readings independent of the
thread part, so the choice of that thread part changes nothing that they see.

The frame laws, read determinism and coherence carry over to the new memory
({name}`FVM.Memory.Lowering.lawful`, with its counterparts) when the whole memory's laws hold at the
shared invariant and the lowering fits. The laws must hold at the shared invariant, not only at the
full one, because a request that carries its thread part runs at a state whose thread part need not
meet the rest of the full invariant: what that rest says of the thread part is the language's to
keep, as a joint invariant. A lowering that fits also makes the whole memory's global part
determine the thread part, which read determinism needs: it fixes the new global part, not the new
thread part that a threaded request answers. The transfers of the frame laws and of read
determinism also take the whole memory's frame laws, only so that the new initial state meets the
new invariant.

## Access policies
%%%
tag := "memory-layer-access-policies"
%%%

A language may judge each access, a step of a program that makes a request, against state of its own
before the handler runs it, such as a budget of writes or which references may still use a memory
block. Its _access policy_ ({name}`FVM.Memory.Policy`) does that around the handler. The _policy
state_ is a component of the language state, reached by a lens, which the rules ask to be disjoint
from the memory's.

*Design.* The policy state lies outside the memory model, which stays as it is, with its laws proved
once. Kept in the memory, the policy state would change the model, and every check that updates it
would be a request that writes, whose laws the model would prove again.

A policy is a deterministic check of a _policy request_ `r`, such as an access, a free, or a call's
entry: from the policy state and a value read from the memory, it gives an error, or a new policy
state and an answer. The _policy step_ ({name}`FVM.Memory.policyStep`) runs the check with the
global part as that value, and writes the new policy state on a grant; a refusal leaves the state
as it was. A _policed access_ is the policy step followed by the memory request that its answer
selects. With a budget of writes as the policy state, a write is granted while the budget is
positive, and spends one unit; at 0, the policed write fails before its request, and changes
neither the budget nor the cell (`FVM.Tests.Core.Memory.Policy`).

Only the memory's items are owned, so in a local triple a fact on the policy state is a pure fact on
the state, and the owned memory passes the policy step unchanged. The rule for a policed access,
{name}`FVM.Memory.LTriple.policed`, takes a precondition that fixes the verdict to a grant, and the
guarded locality of the request that the grant's answer selects. Like every local triple, it speaks
of a run in which nothing else runs between the check and the request.

A language wants its policed accesses to be unknown code, so that a thread made of them may take the
rely as its guarantee. But the policy step reads the global part outside the handler, and not as a
settled read, which unknown code may not do. A policy whose verdict ignores the value read makes the
policy step blind to the memory, so unknown code ({name}`FVM.Memory.ViaRun.ofPolicy`). Any policy
may instead read what it needs through an _observing request_, a memory request such as a read of a
cell, and check at its answer: this _observed step_ is unknown code
({name}`FVM.Memory.ViaRun.observePolicy`). Both ways ask the two lenses to be disjoint and their
writes to commute, as writes to two fields of a record do, since blindness compares a run with the
run from a state whose memory was replaced.

```lean -show
end MemoryLayer.Small
```

# How the parts fit
%%%
tag := "memory-layer-how-the-parts-fit"
%%%

The rules that lead from a model's laws to a program's triple, and from the triple to safety, come
in the order of the chapter:

:::table +header
*
  * from
  * to
  * by
*
  * the frame laws, and a request checked at each state on an owned part that covers its footprint
  * the request's guarded locality, whatever the context
  * {name}`FVM.Memory.LocalG.of_spec`, through {name}`FVM.Memory.frame_preservation_w`
*
  * read determinism, and the check at one representative state
  * the request's guarded locality; observations of the context kept across a request that keeps
    the global part
  * {name}`FVM.Memory.LocalG.of_rep`; {name}`FVM.Memory.frame_outcome_kept`
*
  * a request's guarded locality, a lens, and the frame laws
  * the local triple of the command
  * {name}`FVM.Memory.LTriple.memOp`
*
  * local triples of a program's parts
  * the program's local triple
  * sequencing, the frame rule {name}`FVM.Memory.LTriple.frame`, and the partial or total rules for
    loops, graphs and recursive functions, such as {name}`FVM.Memory.LTriple.iter_total`
*
  * a local triple under the error assertion by error kind
  * safety: no run from the precondition ends with an excluded error
  * {name}`FVM.Memory.no_ub`
*
  * a step that leaves the memory alone, with its plain triple at every owned part; or a
    specification that names a smaller program, with that program's local triple
  * the step's local triple
  * {name}`FVM.Memory.LTriple.ofPresR`; {name}`FVM.Memory.LTriple.ofWP`
:::

The running example climbs the first, third and fourth rows: the write's guarded locality, the
triple of `wr`, then the triple of `swap`. `lvcgen` applies the sixth row and, of the fourth,
sequencing and the total rules for loops and graphs, from the commands' specifications, and leaves
`sep_entail` the entailments between them.

Three more rules serve memory shared with other code:

:::table +header
*
  * from
  * to
  * by
*
  * code known only by how it is built, and the frame laws
  * the model's invariant, and every fact on the global part that the rely keeps, for a divergence
    postcondition admissible where they hold
  * {name}`FVM.Memory.ViaRun.keeps_inv`; with other leaves, any invariant that the leaves keep,
    {name}`FVM.Memory.ViaRunOk.keepsI`
*
  * the whole memory's laws at the shared invariant, its frame laws, and a lowering that fits
  * the laws of the memory over the shared part
  * {name}`FVM.Memory.Lowering.lawful` and its counterparts
*
  * a grant that the precondition fixes, the selected request's guarded locality, disjoint lenses,
    and the frame laws
  * the local triple of a policed access
  * {name}`FVM.Memory.LTriple.policed`
:::

# What the layer leaves open
%%%
tag := "memory-layer-what-the-layer-leaves-open"
%%%

*Interleaved runs.* The layer has no theorem about a run in which other code makes requests between
a program's steps ({ref "memory-layer-unknown-code"}[Unknown code]); the
{ref "pool-logic"}[pool logic] gives those.

*Parts that no later layer uses.* Some parts of the layer serve proofs that no later layer or
library of FVM makes:

- coherence and its facts on the context ({ref "memory-layer-frame-preservation"}[Frame
  preservation]);
- the check at one representative state, and the observations of the context
  ({ref "memory-layer-read-determinism-and-transport"}[Read determinism and transport]);
- the running thread's state, with its threaded accesses and joint invariants
  ({ref "memory-layer-the-running-threads-state"}[The running thread's state]);
- the memory over the shared part, and the transfer of the laws to it
  ({ref "memory-layer-a-memory-over-the-shared-part"}[A memory over the shared part]);
- access policies, their rules and their routes to unknown code
  ({ref "memory-layer-access-policies"}[Access policies]).

# Reference
%%%
tag := "memory-layer-reference"
%%%

Modules `FVM.Core.Memory.*`, gathered by `FVM.Core.Memory`, one section each. Every section lists
its main declarations, then shows the docstrings of the most important ones.

The layer's imports: `ErrKind`, `Model`, `Sep`, `SepTactic`, `Bridge` and `Settled` import no other
layer. The program logic also imports the semantic monad, the decoders, the loop operator, the
rules of the program-logic layer for loops and control-flow graphs, the admissibility of the trace
base, and the effects layer's computations that keep a part of the state (`FVM.Core.Effects.Fixes`);
the tactics import `Lean`.

The tests are `FVM.Tests.Core.Memory.*`: one module per module of the layer, except `Pres`, which
the tests of `ProgTotal` and `VCGen` go through, and `BodyCall`, whose call form the tests of
`Body` state, most of them on the test instance
`FVM.Tests.Core.Memory.Toy`; `FVM.Tests.Core.Memory.VCGenBench`, a benchmark of `lvcgen`;
`FVM.Tests.Core.Memory.Wasm`, a second instance of the memory interface, WebAssembly's linear
memories; and `FVM.Tests.Core.Memory.ProgTotalWF` and `FVM.Tests.Core.Memory.BodyEntry`, second
modules of the tests of `ProgTotal` and `BodyWalk`. The tests of `InPlace` run on an array memory of
their own, whose updates copy the array when it is shared.

{include 2 FVMManual.Memory.Reference.ErrKind}

{include 2 FVMManual.Memory.Reference.Model}

{include 2 FVMManual.Memory.Reference.Sep}

{include 2 FVMManual.Memory.Reference.SepTactic}

{include 2 FVMManual.Memory.Reference.Bridge}

{include 2 FVMManual.Memory.Reference.ProgBare}

{include 2 FVMManual.Memory.Reference.ProgUnknown}

{include 2 FVMManual.Memory.Reference.Settled}

{include 2 FVMManual.Memory.Reference.Prog}

{include 2 FVMManual.Memory.Reference.ProgTotal}

{include 2 FVMManual.Memory.Reference.ProgTerm}

{include 2 FVMManual.Memory.Reference.Integration}

{include 2 FVMManual.Memory.Reference.ProgPartial}

{include 2 FVMManual.Memory.Reference.Pres}

{include 2 FVMManual.Memory.Reference.Thread}

{include 2 FVMManual.Memory.Reference.Lowering}

{include 2 FVMManual.Memory.Reference.Policy}

{include 2 FVMManual.Memory.Reference.VCGen}

{include 2 FVMManual.Memory.Reference.Measure}

{include 2 FVMManual.Memory.Reference.Concrete}

{include 2 FVMManual.Memory.Reference.LoopInv}

{include 2 FVMManual.Memory.Reference.Body}

{include 2 FVMManual.Memory.Reference.BodyCall}

{include 2 FVMManual.Memory.Reference.BodyWalk}

{include 2 FVMManual.Memory.Reference.InPlace}

## Using the memory layer
%%%
tag := "memory-layer-using-the-memory-layer"
%%%

:::table +header
*
  * you have
  * you get
  * how
*
  * a memory state, with its cells, records and global part, and a handler whose open choices are
    arguments of the request
  * a memory model
  * an instance of {name}`FVM.Memory.MemModel`, and proofs of
    {name}`FVM.Memory.LawfulMemModel`; for transport and its corollaries,
    {name}`FVM.Memory.ReadDetMemModel`; for the facts on a context,
    {name}`FVM.Memory.CoherentMemModel`
*
  * a request, and its specification at every state on an owned part that covers its footprint
  * its guarded locality
  * {name}`FVM.Memory.LocalG.of_spec`; from one representative state,
    {name}`FVM.Memory.LocalG.of_rep`
*
  * a language state with the memory as one component, and an injection of the memory's errors
  * requests as commands of the semantic monad
  * a {name FVM.Memory.Lens}`Lens`, and {name}`FVM.Memory.memOp`
*
  * programs made of requests, oracle reads, events, loops, control-flow graphs, recursive
    functions and error handlers
  * local triples, which keep any assertion beside them, on return and on error
  * the rules of {name}`FVM.Memory.LTriple`; `lvcgen` with `@[lspec]` specifications for
    straight-line code and conditionals, and with invariants and measures for loops and graphs
*
  * a loop, a control-flow graph or a recursive function, and a measure that its steps or calls
    decrease
  * a local triple for any divergence postcondition, {name FVM.DivPost.total}`DivPost.total`
    included
  * the total rules of `FVM.Core.Memory.ProgTotal`, such as
    {name}`FVM.Memory.LTriple.iter_total`, or their well-founded forms for a measure into another
    order, such as {name}`FVM.Memory.LTriple.iter_total_wf`; `lvcgen invariants [..]` for loops and
    graphs, with `(I, m, hwf)` for a well-founded order, and `lvcgen specs [ih]` in the body of
    {name}`FVM.Memory.LTriple.rec_total`
*
  * a loop, a control-flow graph or a recursive function that may never end
  * a local triple at {name FVM.DivPost.«partial»}`DivPost.partial`: what holds when it returns
  * the rules of `FVM.Core.Memory.ProgPartial`: {name}`FVM.Memory.LTriple.iter_partial` for a
    loop; {name}`FVM.Memory.LTriple.runBM_partial_of` with a lemma per block at
    {name}`FVM.Memory.BlockTripleP`, proved by `lvcgen`;
    {name}`FVM.Memory.LTriple.rec_partial_ghost` for contracts over logical calls
*
  * an error classifier of the language's errors into error kinds, which agrees with the memory's
    on the injected errors
  * triples that exclude {name FVM.Memory.ErrKind.ub}`ub` and
    {name FVM.Memory.ErrKind.unsupported}`unsupported`: safety against the language's definition,
    carried along a refinement
    ({ref "choice-layer-safety-along-a-refinement"}[Safety along a refinement])
  * {name}`FVM.Memory.kindQE`, {name}`FVM.Memory.LTriple.memOpK`, then {name}`FVM.Memory.no_ub`
    and {name}`FVM.Memory.no_ub_mem`; for termination, {name}`FVM.Memory.termQE`,
    {name}`FVM.Memory.LTriple.memOpTerm`, then {name}`FVM.Memory.LTriple.terminatesTerm`
*
  * a step that never reaches the memory, and its plain triple
  * its local triple, beside any owned memory, with no specification of its own
  * `mem_pres` for {name}`FVM.Memory.MemPres`, then {name}`FVM.Memory.LTriple.ofPresR` or
    {name}`FVM.Memory.LTriple.ofPresWP`; through `lvcgen`, the plain triple tagged `@[lspec_pres]`
*
  * a fact on the state outside the memory, and a step that keeps the state
  * the fact past the step, through `lvcgen`
  * a keep lemma tagged `@[lkeeps]`; by hand, {name}`FVM.Memory.LTriple.keepFact`
*
  * a control-flow graph too large for one declaration, or a cut map mostly the same at every label
  * a lemma per block; a cut map from its parts
  * {name}`FVM.Memory.LTriple.runBM_total_of` at {name}`FVM.Memory.BlockTriple`;
    {name}`FVM.Memory.cutOf`
*
  * a long body over many owned cells, its requests' local triples, and the position of each
    request's atom
  * its local triple, proved over the whole state with no search, what no rule closes left as a
    verification condition
  * {name}`FVM.Memory.LTriple.ofBody` or {name}`FVM.Memory.LTriple.runBM_body`, the forms
    {name}`FVM.Memory.LTriple.bodySpecAt` and those of `FVM.Core.Memory.BodyCall`, and
    {name}`FVM.Memory.BodyWalk.start` in a tactic of the language's
*
  * a triple, and a concrete state that should meet its precondition
  * a check that the triple applies there, and what the run from it then meets
  * {name}`FVM.Memory.Applies`, `concrete_applies`, then {name}`FVM.Memory.Applies.toWp`
*
  * code known only by how it reaches the memory
  * the invariant, the facts on the global part that the rely keeps, and the rely from the start
  * {name}`FVM.Memory.ViaRun`, then {name}`FVM.Memory.ViaRun.keeps` and
    {name}`FVM.Memory.ViaRun.rely`; with chosen leaves, {name}`FVM.Memory.ViaRunOk.keepsI`
*
  * a fact of the global part that an item gets when it is created and keeps for good
  * a read of it outside the handler, in unknown code
  * {name}`FVM.Memory.Settled`, then {name}`FVM.Memory.readSettled`
*
  * a state that the requests need from the running thread
  * threaded accesses, their rule, and the facts that threaded code keeps
  * a second {name FVM.Memory.Lens}`Lens`, disjoint from the memory's; {name}`FVM.Memory.memOpT`,
    {name}`FVM.Memory.LTriple.memOpT`, {name}`FVM.Memory.ViaRunOk.keepsT`,
    {name}`FVM.Memory.ViaRunT.keepsJ`
*
  * a memory model whose state is made of a part that every thread shares and a part that each
    thread owns
  * a memory model over the shared part, with the laws of the whole memory
  * a {name FVM.Memory.MemSplit}`MemSplit` and a {name FVM.Memory.Lowering}`Lowering`; the whole
    memory's {name}`FVM.Memory.LawfulMemModel`, its laws at the shared invariant and
    {name}`FVM.Memory.Lowering.Fits`, then
    {name}`FVM.Memory.Lowering.lawful`, {name}`FVM.Memory.Lowering.readDet`,
    {name}`FVM.Memory.Lowering.coherent`
*
  * a check of the language's own on each access, against state beside the memory
  * the access as a program, its local rule, and unknown code that polices its accesses
  * a {name FVM.Memory.Policy}`Policy` and a lens onto its state, disjoint from the memory's, whose
    writes commute with the memory's; {name}`FVM.Memory.policyStep`,
    {name}`FVM.Memory.LTriple.policed`; {name}`FVM.Memory.ViaRun.ofPolicy` for a policy blind to
    the value read, or {name}`FVM.Memory.ViaRun.observePolicy` through an observing request
*
  * requests that update a memory held in an array or a hash map, each a check that may fail,
    then a write that cannot
  * compiled code that updates the memory in place, while proofs keep the requests
  * {name}`FVM.Memory.Splits` for each such request, then {name}`FVM.Memory.memOp_eq_inPlace` in
    the `@[csimp]` lemma of the language's own access function, and
    {name}`FVM.Memory.memOpT_eq_inPlace` in that of its threaded accesses
    ({ref "building-a-language-running-fast"}[Running fast])
:::
