import VersoManual
import FVM.Core
import FVM.Libraries.Memory.Product

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

set_option pp.rawOnError true
-- The repository wraps Lean at 100 columns; Verso warns from 60 by default.
set_option verso.code.warnLineLength 100

#doc (Manual) "Memory products" =>
%%%
tag := "memory-products"
%%%

A language state may hold a second state beside its memory, such as the state of an operating
system, its descriptors, open files and pipes
({ref "os-the-os-state-as-a-memory"}[The OS state as a memory]). Given a memory model for each,
this library makes the two one memory, so that one program logic reasons about both, and a proof
about one memory holds unchanged beside the other, as long as the program leaves the other memory
as it was. It builds on the core's {ref "memory-layer"}[memory layer]: its lenses, which reach a
memory inside the language state, its memory models and its local triples. It imports no other
library, and the core never imports it. It is _provisional_: it may change in any release of FVM,
without a deprecated alias.

:::table +header
*
  * part
  * what it gives
*
  * What a language supplies
  * two memory models, a lens onto each memory, two facts about the lenses, and that each lifted
    program keeps the other memory
*
  * What it offers
  * one lens onto both memories, the product of the two models, and triples lifted to the pair
*
  * Two toy memories side by side
  * the product at work: requests on either side, and a triple lifted beside the other memory
*
  * What it guarantees
  * the pair's lens laws, the product's laws and the lifts, proved; their use, tested
*
  * Limits
  * provisional; one memory per request, the other memory kept, two models, points-to facts,
    requests at the pair
*
  * How it works
  * why the writes must commute, how the product is built, and how a lift is proved
:::

# What a language supplies
%%%
tag := "memory-products-what-a-language-supplies"
%%%

A language that keeps two memories supplies:

- *a memory model for each memory* ({name}`FVM.Memory.MemModel`); the library's product of the
  two models has a law of memory models ({ref "memory-layer-the-laws"}[The laws]), such as read
  determinism, when both models have it;
- *a lens onto each memory* in its state ({ref "memory-layer-a-lens-onto-the-memory"}[A lens onto
  the memory]);
- *two facts about the lenses*: they are disjoint ({name}`FVM.Memory.LensDisjoint`), so writing
  through either leaves what the other reads, and their writes commute, so writing the first,
  then the second, ends in the same state as the other order. Two fields of a structure meet both
  by computation. Disjointness alone would not do
  ({ref "memory-products-one-lens-onto-two-memories"}[One lens onto two memories]);
- *for each program whose triple it lifts, that the program keeps the other memory*: every halted
  run ends with the other memory it started from
  ({ref "memory-layer-steps-that-leave-the-memory-alone"}[Steps that leave the memory alone]). For
  a program made of one memory's requests, the library gives this request by request
  ({name}`FVM.Memory.MemPres.memOp_disjoint`), and the memory layer's rule for binds
  ({name}`FVM.Memory.MemPres.bind`), that a bind of two programs that keep a memory keeps it,
  carries the fact through a sequence.

Last, the language chooses the product as the memory model of the pair of the two memories'
states, by `open scoped FVM.Memory.Product`; {ref "memory-products-the-product-model"}[The product
model] says why the product is not an instance everywhere.

# What it offers
%%%
tag := "memory-products-what-it-offers"
%%%

:::table +header
*
  * name
  * takes
  * gives
*
  * {name}`FVM.Memory.Lens.pair`
  * two lenses, their disjointness, their commuting writes
  * one lens onto the pair of the two memories: it reads both and writes the first, then the
    second
*
  * {name}`FVM.Memory.Lens.pair_disjoint`
  * a lens disjoint from both components
  * its disjointness from the pair
*
  * {name}`FVM.Memory.MemModel.prod`
  * two memory models
  * the _product_, a memory model over the pair of their states, whose requests are those of
    either model ({name}`FVM.Memory.Product.Op`)
*
  * {name}`FVM.Memory.MProp.inl`, {name}`FVM.Memory.MProp.inr`
  * an assertion about one memory
  * its _reading in the product_, which owns nothing of the other memory; the same for
    assertions that read the state ({name}`FVM.Memory.SAssn.inl`) and for error assertions
    ({name}`FVM.Memory.SEAssn.inl`)
*
  * {name}`FVM.Memory.LTriple.inl`, {name}`FVM.Memory.LTriple.inr`
  * a local triple about one memory, through its lens, and that the program keeps the other memory
  * a local triple about the pair, through the pair's lens, every assertion read in the product
:::

The {ref "memory-products-reference"}[reference] gives the signatures.

# Two toy memories side by side
%%%
tag := "memory-products-two-toy-memories-side-by-side"
%%%

*The example.* The tests take twice the toy memory of the core's tests: blocks of cells,
allocated in order up to a capacity, each with a record of its length, and, among its requests,
ones that allocate a block, store into a cell, and load with a bounds check that traps past the end
of a block. The
language state is the pair of two toy memories, each reached by a lens onto one field, both by their
pair. The example shows the two halves of the library: requests of the product, and a triple lifted
from one memory to the pair. {ref "memory-products-what-it-guarantees"}[What it guarantees] lists
what the tests check of it.

*Requests run on their own side.* The capacity counts blocks. From two empty toy memories of
capacity 1, a request of the first model allocates a block of two cells: block 0 of the first
memory. In the product, the first memory's cell `(0, 1)` holds `0` and the length record of its
block 0 says 2, while the second memory has no cell `(0, 1)`. A second allocation in the first
memory is exhausted: the error is the first side's, of the toy model's kind
{name FVM.Memory.ErrKind.exhausted}`exhausted`. The second memory still allocates its own block 0,
of one cell. From the start, a store to cell `(0, 0)` of the second memory, which has no block yet,
is undefined behaviour of the second side.

*A triple lifted to the pair.* The core's tests prove, for any lens onto a toy memory, a local
triple of a program that stores `5` into an owned cell, then loads past the end of a block whose
record it owns. The load traps, and the error assertion owns the cell, now holding `5`, and the
record. {name}`FVM.Memory.LTriple.inl` lifts this triple, through the first memory's lens, to the
pair. Its hypotheses are met as a language would meet them: the lenses are disjoint and their writes
commute by computation, and the program keeps the second memory, by
{name}`FVM.Memory.MemPres.memOp_disjoint` for each of its two requests and the memory layer's rule
for a bind of two programs that keep a memory.

*The other memory kept.* Framed with a cell of the second memory, the lifted triple keeps that cell
across the trap: the error assertion owns it, unchanged, beside the first memory's cell holding `5`.
Notice that the triple about the first memory was proved once, for any lens, and is used as it is;
the second memory enters only through the frame. {name}`FVM.Memory.LTriple.inr` does the same for
the second memory.

# What it guarantees
%%%
tag := "memory-products-what-it-guarantees"
%%%

Everything the library states is proved:

- *the pair is a lens* ({name}`FVM.Memory.Lens.pair`): its three laws follow from the components'
  laws, their disjointness and their commuting writes; and a lens disjoint from both components is
  disjoint from the pair ({name}`FVM.Memory.Lens.pair_disjoint`);
- *the product has each law that both models have*: the frame laws
  ({name}`FVM.Memory.Product.lawful`), read determinism ({name}`FVM.Memory.Product.readDet`) and the
  coherence of the {ref "memory-layer-the-view-and-its-parts"}[view]
  ({name}`FVM.Memory.Product.coherent`);
- *a triple about one memory is a triple about the pair* ({name}`FVM.Memory.LTriple.inl`,
  {name}`FVM.Memory.LTriple.inr`), for every program that keeps the other memory, beside every
  frame; and the separating conjunction
  ({ref "memory-layer-separation-over-any-memory-model"}[Separation over any memory model]) passes
  through the reading in the product
  ({name}`FVM.Memory.MProp.inl_sep`).

The tests (`FVM.Tests.Memory.Product`) check that these hypotheses can be met and that the product
computes as described. On a tuple of three numbers, the pair's lens onto the outer two fields reads
and writes them and leaves the middle one, whose lens is disjoint from the pair. Instance search
finds the three laws for the product of the toy memory with itself, and evaluated checks run its
requests and read its cells, records, error sides and kinds, as in the example. Both lifts are
applied at a concrete monad, framed with a cell of the other memory.

# Limits
%%%
tag := "memory-products-limits"
%%%

- *Provisional.* The whole library may change in any release, without a deprecated alias.
- *One memory per request.* A request of the product is a request of one model: none reads or
  writes both memories at once. A program that changes both memories in separate parts lifts each
  part, frames it with what the program owns of the other memory, and joins them by the memory
  layer's rules for local triples: frame, consequence and sequencing
  ({name}`FVM.Memory.LTriple.frame`, {name}`FVM.Memory.LTriple.conseq`,
  {name}`FVM.Memory.LTriple.bind`). A part that makes requests of both memories and is not split
  so, such as a loop whose body uses both, is proved at the pair: no rule builds its triple from
  triples about each memory.
- *The other memory kept.* The lifts ask that the program keep the other memory. The library
  proves it for requests of one memory, and the memory layer for steps that never reach a memory.
  For a program that also runs code whose effect on
  the other memory is not known, such as {ref "memory-layer-unknown-code"}[unknown code], that
  fact must be proved apart, or the triple proved at the pair.
- *Two models.* The product pairs two models. More memories would nest pairs; the library gives no
  product of more, and no test builds a nested one.
- *Points-to facts.* A points-to fact of one memory is read in the product through
  {name}`FVM.Memory.MProp.inl`; the library states no equation between this reading and the
  product's own points-to fact of the same cell. So a triple proved at the pair with the
  product's own points-to facts meets a lifted triple only once that equation is proved.
- *Requests at the pair.* A part proved at the pair with the memory layer's rules for requests
  makes the product's requests ({name}`FVM.Memory.Product.Op`) through the pair's lens, and a
  lifted part makes one memory's requests through that memory's lens. The library states no
  equation between the two forms of a request, and no local specification of a product's request
  from its model's: a proof that joins the two forms needs both first.

# How it works
%%%
tag := "memory-products-how-it-works"
%%%

Three steps make two memories one: a lens onto both, a memory model over both, and the lift of a
triple from one memory to both.

## One lens onto two memories
%%%
tag := "memory-products-one-lens-onto-two-memories"
%%%

The program logic reaches its memory through a lens. A language state with two memories has two
lenses, one per component, but the product is a memory model over the pair of the two memories, so
the program logic needs one lens onto the pair. {name}`FVM.Memory.Lens.pair` reads both components
and writes the first, then the second.

The pair is a lens only if the two lenses' writes also commute. The components' laws and their
disjointness give two of the three laws of a lens: reading after a write gives what was written,
and writing what was read changes nothing. They do not give the third, that the last write wins:
writing a pair of values through the pair, then another, should end as writing the other alone.
Disjointness says what each lens reads after the other's write, and nothing of the rest of the
state, which a write may also change. If that change depends on the order in which the two
components are written, the two pair writes may end elsewhere than the later one alone. A state
that records which component was written last, for instance, has disjoint lenses whose writes do
not commute. Commuting
writes rule this out, and two fields of a structure have them.

A language state may hold other components beside the two memories, such as the running thread's
state, each reached by a lens of its own. One disjoint from both memories' lenses is disjoint from
the pair's ({name}`FVM.Memory.Lens.pair_disjoint`), so a result of the memory layer about a lens
disjoint from the memory's applies with the pair's lens as the memory's.

A request through one lens keeps what a disjoint lens reads
({name}`FVM.Memory.MemPres.memOp_disjoint`), since it leaves the state as it was on an error and
writes only through its own lens on success. With the rule for binds, this gives the lifts their
hypothesis for a program made of one memory's requests.

## The product model
%%%
tag := "memory-products-the-product-model"
%%%

{name}`FVM.Memory.MemModel.prod` is a memory model over the pair of two models' states:

- its blocks, cells, contents, records and errors are the sums of the components';
- its global part is the pair of the components' global parts;
- a request is a request of either model ({name}`FVM.Memory.Product.Op`), which runs on its own
  component and keeps the other;
- a footprint names only the request's own model;
- the invariant and the rely hold component by component.

Each law holds of the product when it holds of both models, because a request runs on one
component and keeps the other: the law of the request's own model gives the law on its side, and
the other side is unchanged.

Each error keeps the kind its own model gives it. A memory model classifies its errors into
{ref "memory-layer-error-kinds"}[error kinds], such as a trap or undefined behaviour, which say
whether a program must never reach the error or may end a run with it. The product's errors are a
sum, and it classifies each by its own model's classifier, so the product adds no choice of its
own. The alternative, one error type shared by both models, would classify the errors of both by
one model's classifier.

The product is not an instance for every pair of states, since a language may give a pair of states
a model of its own, with which a global instance would compete. `open scoped FVM.Memory.Product`
makes it an instance, together with its three laws.

## Lifting triples
%%%
tag := "memory-products-lifting-triples"
%%%

A {ref "memory-layer-the-local-triple"}[local triple] about the first memory, through its own
lens, is a local triple about the pair, through the pair's lens, when the program keeps the second
memory ({name}`FVM.Memory.LTriple.inl`). The lifted triple reads each assertion in the product: the
reading holds of a resource of the first memory that satisfies the assertion, placed in the
product, and owns nothing of the second memory. The separating conjunction passes through the
reading, so an assertion about two parts of one memory reads part by part.

The proof asks nothing of the frame. A local triple holds beside every assertion `R`, its frame, and
`R` may speak of both memories. The proof fixes the start state, and with it a resource that
satisfies `R`, which it splits into its parts in each memory. Since the triple about the first
memory holds beside every frame, the proof applies it with the frame that holds of exactly the
first part. The second part passes unchanged: the program keeps the second memory, so the second
memory's view, and the part of it that `R` owns, are as they were.

Two facts about resources carry the proof:

- the view of a pair is the product of the views ({name}`FVM.Memory.view_prod`);
- a part of a product of two resources, such as a pair's view, is the product of its parts in each
  memory ({name}`FVM.Memory.Res.Join.eq_prod`): no owned item of one memory holds a content of the
  other.

# Reference
%%%
tag := "memory-products-reference"
%%%

The library `Memory.Product`, in the group of the {ref "memory-libraries"}[Memory libraries]:
three modules, gathered by the umbrella `FVM.Libraries.Memory.Product`. It imports the core up to
the memory layer. Declarations that extend a type of the core keep its namespace, so that dot
notation reaches them. The product's requests, its helpers and simp lemmas, and the laws' instances
are in `FVM.Memory.Product`.

## `FVM.Libraries.Memory.Product.Pair`
%%%
tag := "memory-products-memoryproductpair"
%%%

One lens onto two disjoint components whose writes commute
({ref "memory-products-one-lens-onto-two-memories"}[One lens onto two memories]).

- Definitions: {name}`FVM.Memory.Lens.pair`.
- Theorems: {name}`FVM.Memory.Lens.pair_get`, {name}`FVM.Memory.Lens.pair_set`,
  {name}`FVM.Memory.Lens.pair_disjoint`, {name}`FVM.Memory.LensDisjoint.symm`,
  {name}`FVM.Memory.MemPres.memOp_disjoint`.

## `FVM.Libraries.Memory.Product.Model`
%%%
tag := "memory-products-memoryproductmodel"
%%%

The product of two memory models and its laws
({ref "memory-products-the-product-model"}[The product model]).

- Definitions: {name}`FVM.Memory.Product.Op`, {name}`FVM.Memory.Product.respond`,
  {name}`FVM.Memory.Footprint.inl`, {name}`FVM.Memory.Footprint.inr`,
  {name}`FVM.Memory.MemModel.prod`.
- Instances, under `open scoped FVM.Memory.Product`: {name}`FVM.Memory.Product.lawful`,
  {name}`FVM.Memory.Product.readDet`, {name}`FVM.Memory.Product.coherent`.
- Theorems: {name}`FVM.Memory.Product.respond_eq_ok`, {name}`FVM.Memory.Product.run_inl_ok`,
  {name}`FVM.Memory.Product.run_inr_ok`, {name}`FVM.Memory.Product.map_inl_inj`,
  {name}`FVM.Memory.Product.map_inr_inj`, and the simp lemmas
  {name}`FVM.Memory.Product.prod_run_inl`, {name}`FVM.Memory.Product.prod_cell_inl`,
  {name}`FVM.Memory.Product.prod_info_inl`, {name}`FVM.Memory.Product.prod_fp_inl`, their `inr`
  forms, {name}`FVM.Memory.Product.prod_glob` and {name}`FVM.Memory.Product.prod_wf`.

## `FVM.Libraries.Memory.Product.Lift`
%%%
tag := "memory-products-memoryproductlift"
%%%

Resources and assertions of one memory placed in the product, the view of a pair, and the lifts
({ref "memory-products-lifting-triples"}[Lifting triples]).

- Definitions: {name}`FVM.Memory.Frag.sum`, {name}`FVM.Memory.Frag.left`,
  {name}`FVM.Memory.Frag.right`, {name}`FVM.Memory.Res.prod`, {name}`FVM.Memory.Res.fst`,
  {name}`FVM.Memory.Res.snd`, {name}`FVM.Memory.Res.inl`, {name}`FVM.Memory.Res.inr`,
  {name}`FVM.Memory.MProp.inl`, {name}`FVM.Memory.MProp.inr`, {name}`FVM.Memory.SAssn.inl`,
  {name}`FVM.Memory.SAssn.inr`, {name}`FVM.Memory.SEAssn.inl`, {name}`FVM.Memory.SEAssn.inr`.
- Theorems: {name}`FVM.Memory.EJoin.map`, {name}`FVM.Memory.EJoin.pick`,
  {name}`FVM.Memory.EJoin.exists_map`, {name}`FVM.Memory.Frag.left_sum`,
  {name}`FVM.Memory.Frag.right_sum`, {name}`FVM.Memory.Frag.sum_emp`,
  {name}`FVM.Memory.Frag.Join.sum`, {name}`FVM.Memory.Frag.Join.left`,
  {name}`FVM.Memory.Frag.Join.right`, {name}`FVM.Memory.Frag.Join.eq_sum`,
  {name}`FVM.Memory.Res.fst_prod`, {name}`FVM.Memory.Res.snd_prod`, {name}`FVM.Memory.Res.prod_emp`,
  {name}`FVM.Memory.Res.Join.prod`, {name}`FVM.Memory.Res.Join.fst`,
  {name}`FVM.Memory.Res.Join.snd`, {name}`FVM.Memory.Res.Join.eq_prod`,
  {name}`FVM.Memory.Res.Join.eq_prod_of_prod`, {name}`FVM.Memory.view_prod`,
  {name}`FVM.Memory.MProp.inl_sep`, {name}`FVM.Memory.MProp.inr_sep`,
  {name}`FVM.Memory.LTriple.inl`, {name}`FVM.Memory.LTriple.inr`.
