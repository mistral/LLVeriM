import VersoManual
import FVM.Libraries.FrontendKit
import FVM.Tests.FrontendKit.Literal

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

set_option pp.rawOnError true
-- The repository wraps Lean at 100 columns; Verso warns from 60 by default.
set_option verso.code.warnLineLength 100

#doc (Manual) "The front-end toolkit" =>
%%%
tag := "frontend-kit"
%%%

A theorem about a program is about one Lean term: the program as the language's definition
represents it. A compiler or an interpreter runs a text instead. Between the two stand the
language's front end, the code that reads the text and builds the program, and a _proof file_, the
Lean file that proves theorems about one program. Part of this work is the same for every language:
naming the exact text a proof is about, finding which blocks every run passes through and which
loops a function has, writing the test a program must pass, handing the tested program to the proof
file, and proving facts about its literal tables fast in the kernel. This library gives those pieces
to every language. It builds on none of the layers of {ref "core"}[the core], and the core does
not import it.

:::table +header
*
  * part
  * what it gives a language
*
  * {ref "frontend-kit-naming-a-program-text"}[Naming a program text]
  * a short fingerprint of a text, so that a proof file can check which text it is about
*
  * {ref "frontend-kit-dominators-as-a-certificate"}[Dominators as a certificate]
  * for each block of a function, the blocks that every run passes through to reach it
*
  * {ref "frontend-kit-natural-loops-and-reducibility"}[Natural loops and reducibility]
  * the loops around a block of a control-flow graph, and whether the graph is reducible
*
  * {ref "frontend-kit-the-checking-monad"}[The checking monad]
  * a way to write the test whose success a proof reads as plain conditions
*
  * {ref "frontend-kit-programs-as-literals"}[Programs as literals]
  * the tested program, handed to the proof file as a term
*
  * {ref "frontend-kit-tables-checked-by-the-kernel"}[Tables checked by the kernel]
  * facts about a literal table, such as distinct keys or a lookup by name, that the kernel checks
    fast
:::

The parts are independent of one another, but for the loops, which take a dominance test that the
dominators can give. The next sections say how a language uses them: what it supplies, with the
chapter's terms, what the toolkit offers, one proof file on a running example, what the toolkit
guarantees and its limits. How it works then shows each part.

```lean -show
namespace FrontendKitChapter
open FVM.FrontendKit
open FVM.Tests.FrontendKit.Literal
```

# What a language supplies
%%%
tag := "frontend-kit-a-front-end-and-its-checker"
%%%

A language's _front end_ is the code that turns a program text into the program that the
language's definition runs. It works in four _front-end steps_, named so to keep them apart from
the _proof-file steps_ of
{ref "frontend-kit-one-proof-file-step-by-step"}[One proof file, step by step]:

1. read the text;
2. build the program, a value of the language's program type;
3. compute the program's certificates;
4. admit the program through the language's _well-formedness checker_, a decidable test that the
   program meets the conditions its semantics assumes.

*The toolkit's terms.* Four terms recur in the chapter; each part's section gives the details.

- A _certificate_ is a fact about the program that untrusted code computes in front-end step 3 and
  the checker tests in front-end step 4. The checker's soundness does not rest on that code, so the
  code needs no proof: a wrong certificate that the checker tests can at worst make it reject a good
  program. The toolkit computes one, the immediate dominators of a function's blocks.
- A label names a block, as in the core's
  {ref "ideas-control-flow-graphs"}[control-flow graphs]. {name}`FVM.FrontendKit.Cfg.build` numbers
  the blocks that a function's entry reaches `0`, `1`, …, so that each block but the entry comes
  after its immediate dominator. These labels need not be the blocks' numbers in the function as
  read, and the dominator certificate is indexed by them.
- The _checking monad_ {name}`FVM.FrontendKit.Check` is the type of a check, which succeeds or fails
  with a message. Lemmas for `simp` turn a success into the conditions that the check tests
  ({ref "frontend-kit-the-checking-monad"}[The checking monad]).
- A _literal_ is a term that spells a value out. The toolkit declares the front end's output in a
  proof file as literals, one per part of the program, and the program built from them
  ({ref "frontend-kit-programs-as-literals"}[Programs as literals]).

*The language's part.* The toolkit helps with front-end steps 3 and 4, and with two needs of a
proof file: to know which text was read, and to receive the program as a term. The language supplies
the rest, the code that calls the toolkit included:

- *The parser and the program type*, for front-end steps 1 and 2; the program type holds the
  program's parts, such as its functions, in an array field.
- *Types without parameters.* {name}`FVM.FrontendKit.defProgram` takes the program type and the part
  type by name and uses each name, with no arguments, as a type, so neither can take a parameter,
  such as a width.
- *A {name}`Repr` instance that prints Lean syntax*, for the part type, every type inside it, and
  the other fields that the command prints: the literal is the print, read back, so the print must
  read back as a term of the same value.
  A derived {name}`Repr` prints a structure as a structure instance, such as
  `{ name := "a", code := [1, 2] }`, which reads back when every field's print does. A print that
  does not parse is refused; one that parses as another value is a risk that
  {ref "frontend-kit-what-the-toolkit-guarantees"}[What it guarantees] lists.
- *The checker and its soundness proof*, for front-end step 4, written with
  {name}`FVM.FrontendKit.Check`.
- *For a literal table that a proof file states facts about*, a Boolean checker of the coded table
  and its soundness theorem, proved once, and for lookups the table's coded literal, which the
  front end prints
  ({ref "frontend-kit-tables-checked-by-the-kernel"}[Tables checked by the kernel]).
- *The test of each certificate*, and the argument that it gives what the certificate claims: for
  the dominators, two tests and an induction
  ({ref "frontend-kit-dominators-as-a-certificate"}[Dominators as a certificate]). The test is sound
  only if it covers every jump that the language's semantics can take, and only the language knows
  those jumps.
- *The certificates, in the program*, since a proof runs the checker on the program alone
  ({ref "frontend-kit-dominators-as-a-certificate"}[Dominators as a certificate] says how their
  labels meet the program's blocks).
- *The tool that runs a text*, its compiler or interpreter, which prints the digest of the text it
  read.
- *A command* that runs the front end while Lean reads a proof file, and declares the program with
  {name}`FVM.FrontendKit.defProgram`.

# What it offers
%%%
tag := "frontend-kit-what-it-offers"
%%%

The table gives the toolkit's definitions, with what each takes and gives. The
{ref "frontend-kit-reference"}[Reference] gives their signatures, and
{ref "frontend-kit-how-it-works"}[How it works] the design of each part. The functions on graphs
read a block's jumps as the list of blocks it may jump to. The loops' functions take a dominance
test, or the jumps it sorts into loop-closing ones and the others; those that search, all but
{name}`FVM.FrontendKit.Loops.backEdges`, also take a fuel, the number of blocks a search may take
from its queue. {ref "frontend-kit-natural-loops-and-reducibility"}[Natural loops and reducibility]
defines loop-closing jumps and reducibility.

:::table +header
*
  * definition
  * takes
  * gives
*
  * {name}`FVM.FrontendKit.sha256Hex`
  * a byte array
  * its SHA-256 digest, as 64 hexadecimal digits
*
  * {name}`FVM.FrontendKit.Cfg.build`
  * a function's jumps, block by block, block `0` the entry
  * a {name}`FVM.FrontendKit.Cfg`: the maps both ways between the blocks that the entry reaches and
    their labels, and each label's immediate dominator and predecessors
*
  * {name}`FVM.FrontendKit.Cfg.dominates`
  * a {name}`FVM.FrontendKit.Cfg` and two labels
  * whether the first is on the second's chain of immediate dominators, the certificate's answer
    to dominance; exact when labels decrease along the chain
*
  * {name}`FVM.FrontendKit.Loops.backEdges`
  * blocks, their jumps, and a dominance test
  * the loop-closing jumps among the blocks' jumps
*
  * {name}`FVM.FrontendKit.Loops.loopsAround`
  * the jumps, a fuel, the loop-closing jumps, and a block
  * the headers of the loops around the block
*
  * {name}`FVM.FrontendKit.Loops.reducible`
  * the first block, the jumps, a fuel, and each block's jumps that close no loop
  * whether the graph is reducible: whether those other jumps form no cycle among the blocks that
    the first reaches within the fuel
*
  * {name}`FVM.FrontendKit.req`
  * a Boolean condition and a message
  * a check that succeeds when the condition holds, and fails with the message otherwise
*
  * {name}`FVM.FrontendKit.allOk`
  * a list and a check of an element
  * a check of every element, which stops at the first error
*
  * {name}`FVM.FrontendKit.Check.at`
  * a position and a check
  * the check, with the position before its error
*
  * {name}`FVM.FrontendKit.fail`
  * a message
  * a check that fails with the message
*
  * {name}`FVM.FrontendKit.defProgram`
  * the caller's name, the program's name and type, the part type, the parts' field and the stem
    of their names, the parts, and how to build the program from the parts' names
  * in the proof file: a reducible literal per part, the program, and a lookup lemma per part; it
    returns the parts' names
*
  * {name}`FVM.FrontendKit.reprTerm`
  * the environment and a value with a {name}`Repr`
  * the value's print, read back as Lean syntax, or the parser's error
*
  * {name}`FVM.FrontendKit.elabRepr`
  * a value with a {name}`Repr`, the type to elaborate it at, and names for the error messages
  * the value as one elaborated term
*
  * {name}`FVM.FrontendKit.stringCode`
  * a string
  * its code: its UTF-8 bytes as a number, different for different strings
*
  * {name}`FVM.FrontendKit.CodedTable.ofList`
  * a table keyed by strings
  * the {name}`FVM.FrontendKit.CodedTable` of the same entries, each key coded
*
  * {name}`FVM.FrontendKit.CodedTable.lookup`
  * a code and a coded table
  * the value of the first entry with that key, as {name}`List.lookup` gives it
*
  * {name}`FVM.FrontendKit.pairwiseB`
  * a Boolean relation and a list
  * whether the relation holds of every two entries, the first before the second
*
  * {name}`FVM.FrontendKit.nodupB`
  * a list of numbers
  * whether no number occurs twice
*
  * {name}`FVM.FrontendKit.memB`
  * a number and a list of numbers
  * whether the number occurs in the list
:::

# One proof file, step by step
%%%
tag := "frontend-kit-one-proof-file-step-by-step"
%%%

One proof file shows the toolkit in use, from the pieces a language supplies to a checked theorem.
It holds a program text and proves theorems about the program, in five _proof-file steps_:

1. *The text.* The proof file holds the text, as the string that the language's command reads, and
   records the digest that the tool printed. A `#guard` on {name}`FVM.FrontendKit.sha256Hex` checks
   that the string has that digest: `#guard` evaluates a Boolean while Lean reads the file, and
   fails the file if it is false.
2. *The program.* While Lean reads the file, the command runs the four front-end steps: it
   reads the text, builds the program, stores in it the certificates that
   {name}`FVM.FrontendKit.Cfg.build` computes, and runs the checker. A rejection is reported with
   its position.
3. *The literal.* The command declares the program with {name}`FVM.FrontendKit.defProgram`: each
   part as a literal, and the program built from the parts' names.
4. *The check as a theorem.* The checker's run in step 2, by compiled code, gives no theorem. A
   proof gets one by running the checker on the literal, certificates included, in the kernel,
   Lean's proof checker
   ({ref "iteration-layer-running-a-loop-with-fuel"}[Running a loop with fuel]):
   `check p = .ok ()` holds by `rfl`.
5. *The conditions.* The language's soundness theorem, proved once for every program with the
   `simp` lemmas of {name}`FVM.FrontendKit.Check`, turns that statement into the conditions its
   semantics assumes.

*What the kernel can run.* In proof-file step 4 the kernel evaluates the checker, and every
function it calls, by unfolding their definitions. A function defined with `partial` is opaque to
the kernel and does not unfold, and `rfl` does not unfold one defined by well-founded recursion
(`termination_by`) either. The toolkit's functions recurse instead on their data or on an explicit
bound, which the kernel unfolds step by step; a checker that does the same, and calls only
functions that do, reduces too.

*A toy front end, the running example.* The library's tests, in the module
`FVM.Tests.FrontendKit.Literal`, define a toy front end, which serves here and again in
{ref "frontend-kit-programs-as-literals"}[Programs as literals]. Its program type
{name FVM.Tests.FrontendKit.Literal.Prog}`Prog` has a title and an array `parts` of
{name FVM.Tests.FrontendKit.Literal.Part}`Part`s, each a name and a list of numbers `code`. The toy
reads no text: its front end's output is a value written in the tests,
{name FVM.Tests.FrontendKit.Literal.demo}`demo`, and its command `toy_def toy` declares that output
as the literal {name FVM.Tests.FrontendKit.Literal.toy}`toy`.

The toy covers proof-file steps 3 to 5: it has no text to name, its command runs no checker, and its
program holds no certificate. Its command turns the title into a term with
{name}`FVM.FrontendKit.reprTerm`, then makes one call of {name}`FVM.FrontendKit.defProgram`, a meta
function: it runs in {name Lean.Elab.Command.CommandElabM}`CommandElabM`, the monad of Lean's
commands. Its parameters, in order:

:::table +header
*
  * parameter
  * type
  * what it is
*
  * `who`
  * `String`
  * the caller's name, for error messages
*
  * `id`
  * `Ident`
  * the program's name, as the command received it
*
  * `progTy`, `partTy`
  * `Name`
  * the full names of the program type and of the part type
*
  * `field`
  * `Name`
  * the parts' field, relative to the program type
*
  * `stem`
  * `String`
  * the stem of the parts' names
*
  * `parts`
  * `Array α`, for a type `α` with a `Repr`
  * the parts that the front end computed
*
  * `body`
  * `Array Ident → CommandElabM Term`
  * from the parts' names, the syntax of the program
:::

It returns the parts' names, the ones `body` received. Here is the toy's command, as the tests
define it:

```lean -keep
open Lean Elab Command in
elab "toy_def " id:ident : command => do
  let some title := (reprTerm (← getEnv) demo.title).toOption | throwError "toy_def: title"
  discard <| defProgram "toy_def" id ``Prog ``Part `parts "p" demo.parts fun ids =>
    `({ title := $title, parts := #[$ids,*] })
```

The two types are written with two backquotes, so that Lean resolves each to its constant's full
name; the field has one, since {name}`FVM.FrontendKit.defProgram` appends it to the program type's
name.

The code that follows shows the program, then a checker that allows at most two numbers in a part
and its soundness theorem, both written here, then proof-file steps 4 and 5 for `toy`. The checker
puts each part's name before its error, with `.at`.

```lean
example : demo =
    { title := "demo",
      parts := #[{ name := "a", code := [1, 2] }, { name := "b", code := [3] }] } := rfl

def checkToy (p : Prog) : Check :=
  allOk p.parts.toList fun pt => (req (pt.code.length ≤ 2) "too long").at pt.name

theorem checkToy_sound (p : Prog) (h : checkToy p = .ok ()) :
    ∀ pt ∈ p.parts.toList, pt.code.length ≤ 2 := by
  simpa [checkToy] using h

-- Proof-file step 4: the kernel runs the checker on the literal.
theorem toy_ok : checkToy toy = .ok () := rfl

-- Proof-file step 5: the soundness theorem gives the conditions.
example : ∀ pt ∈ toy.parts.toList, pt.code.length ≤ 2 :=
  checkToy_sound toy toy_ok
```

Notice that the soundness theorem is proved once, for every program, and that `rfl` runs the
checker on the literal. What stays unproved, for a language with a real text, is that the literal
is what the text says: that is the trust that the next section states.

# What it guarantees
%%%
tag := "frontend-kit-what-the-toolkit-guarantees"
%%%

A theorem about the program rests on pieces of three kinds: proved, tested by the checker, and
trusted.

*Proved.* The language proves its checker sound, so a program that the checker accepts meets the
conditions; the `simp` lemmas of {name}`FVM.FrontendKit.Check` are the toolkit's part in that proof.
The lookup lemmas that {name}`FVM.FrontendKit.defProgram` declares are proved too, by `rfl`, for
each program. The table part's lemmas are proved once, for every table: codes of different strings
differ ({name}`FVM.FrontendKit.stringCode_inj`), a coded lookup gives what the lookup by string
gives ({name}`FVM.FrontendKit.CodedTable.lookup_ofList`), and each Boolean check succeeds exactly
when its proposition holds ({name}`FVM.FrontendKit.nodupB_iff`, {name}`FVM.FrontendKit.memB_iff`,
{name}`FVM.FrontendKit.pairwiseB_iff`). A table's fact rests on them and on the language's soundness
theorem, and `decide +kernel`, which proves it, adds no axiom.

*Tested by the checker.* Wrong immediate dominators at worst make the checker reject a good program,
provided that the language's test covers every jump that its semantics can take and every other
field of the certificate that the checker reads. So {name}`FVM.FrontendKit.Cfg.build` is not proved
correct, by design; its tests, in `FVM.Tests.FrontendKit.Cfg`, compare it with dominance by its
definition. A proof about it can start from provisional equations, which give its loops as plain
functions: {name}`FVM.FrontendKit.Cfg.build_order` and {name}`FVM.FrontendKit.Cfg.build_labelOf`
(the order and the labels of the reverse post-order, {name}`FVM.FrontendKit.labelOfOrder`), and
{name}`FVM.FrontendKit.postorder_eq_fold` (the search as a fold that keeps its `break`). Their
proofs follow how Lean v4.35.0 elaborates the loops, so a toolchain bump may change the proofs.
A front end that renumbers its blocks by `order` and `labelOf` uses them to
build the program, and they are then trusted with it
({ref "frontend-kit-dominators-as-a-certificate"}[Dominators as a certificate] says how to keep that
trust small).

*Trusted.* The rest, each piece in its own way:

- reading and building, renumbering included: a bug can give a well-formed program other than the
  one the text means, and the checker cannot see that;
- the digest that names the text: the library's SHA-256 is tested, not proved, on two of NIST's
  SHA-256 examples and on digests computed independently (`FVM.Tests.FrontendKit.Sha256`), and the
  tool that runs the text is trusted to print the digest of the text it read; the digest pins down
  the text, not its meaning;
- the literal that hands the program over: the term the proof file receives is taken to be the
  front end's output. The kernel could check that only by running the front end, the cost that the
  literal avoids;
- the analysis of loops, which no checker verifies: it is tested on two graphs
  (`FVM.Tests.FrontendKit.Loops`) and on this chapter's, and a language whose semantics reads it, as
  a GPU kernel's arrival keys do ({ref "gpu-kit"}[GPU kernel launches]), trusts it.

*Trusting the round trip.* A print that Lean reads back and type-checks can still be another value.
The tests check the round trip on the toy program only, so a language checks, for its own types:

- that each {name}`Repr` prints every field of the value it is given, not a summary; a derived one
  does when its fields' instances do;
- that no type in the program loses information in its print, as a rounded number would;
- that a test compares the literal with the front end's output on a text, as the toy's tests
  compare {name FVM.Tests.FrontendKit.Literal.toy}`toy` with
  {name FVM.Tests.FrontendKit.Literal.demo}`demo`
  ({ref "frontend-kit-programs-as-literals"}[Programs as literals]).

# Limits
%%%
tag := "frontend-kit-what-the-toolkit-leaves-open"
%%%

- The digest names a text, not a binary built from it.
- No theorem relates the analysis of loops to its docstrings, to natural loops or to reducibility.
  Each of its searches stops after `fuel` blocks taken from its queue: with too little fuel, a
  block of a loop may be missed, and an irreducible graph may be found reducible. Each block is
  queued once, so a fuel of the number of blocks is enough.
- Nothing in the toolkit checks that the `#guard` hashes the string that the command reads, and the
  toy, which has no text, shows no way to do it. A language closes the gap when both read one
  constant: the proof file declares the text as a string constant, the command takes that
  constant's name and reads its value, and the `#guard` hashes the same constant. A command that
  instead declares a copy of the text it read keeps that copy trusted.
- No lemma states the dominance argument once, over a successor relation that a language would
  prove covers its jumps; each language proves it in its soundness proof.
- The `simp` lemmas cover {name}`FVM.FrontendKit.Check`, whose result is {name}`Unit`. A checker
  that also computes a value, such as a type, gets no lemma from the toolkit for that part.
- The toolkit gives no measure of how large a program the kernel can check by `rfl`, or the print
  and re-read can elaborate; its tests use small programs.
- Codes pay only where a string would be compared many times, such as the pairs of a table's keys,
  or lookups in a coded literal. One lookup through {name}`FVM.FrontendKit.CodedTable.ofList`, or
  one membership test on keys that the kernel codes, codes every key it passes and costs as much as
  the string comparisons, or more. The toolkit prints no coded literal; the language's front end
  does.
- Keys are strings. A language whose keys have another type codes them itself, with its own
  injectivity lemma.
- The module `FVM.Libraries.FrontendKit.Table` is provisional: until a language relies on it, a
  release may change it without an alias. So is {name}`FVM.FrontendKit.Check.allOk_flatten`. So
  are the equations of `Cfg.build` and `postorder`
  ({ref "frontend-kit-what-the-toolkit-guarantees"}[What it guarantees]), whose proofs a toolchain
  bump may change.

# How it works
%%%
tag := "frontend-kit-how-it-works"
%%%

A section per part gives as much of its design as a language needs to use the part well: why a
text is named by its digest, why the dominators are a certificate that the checker tests, how the
loops are found, why a checker is written in a monad with `simp` lemmas, why the program
reaches the proof file as literals, and why a table's facts are checked on numbers.

## Naming a program text
%%%
tag := "frontend-kit-naming-a-program-text"
%%%

A theorem is about the program that the front end built from a text, while a compiler or an
interpreter runs a text of its own. The two must be the same text, or the theorem may be about
another version of the program than the one that runs.

The library names a text by its SHA-256 digest. SHA-256, the Secure Hash Algorithm with a 256-bit
digest, is defined by the Secure Hash Standard, FIPS 180-4, of the US National Institute of
Standards and Technology (NIST). Changing a text changes its digest, except with a probability small
enough to ignore. {name}`FVM.FrontendKit.sha256Hex` writes the digest as 64 hexadecimal digits.
Lean's core has no cryptographic hash, so the library writes the standard out.

The digest is of bytes: {name}`FVM.FrontendKit.sha256Hex` takes a byte array, and a proof file
hashes the UTF-8 bytes of its string ({name}`String.toUTF8`). The string must therefore hold exactly
the bytes that the tool read and hashed, a final newline included if the file has one. A tool
written in Lean can call {name}`FVM.FrontendKit.sha256Hex` itself; any correct SHA-256 gives the
same digest.

A proof file checks its text's digest with a `#guard`
({ref "frontend-kit-one-proof-file-step-by-step"}[One proof file, step by step], proof-file step 1).
Here is the guard for the text `abc`:

```lean
#guard FVM.FrontendKit.sha256Hex "abc".toUTF8 ==
  "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"
```

## Dominators as a certificate
%%%
tag := "frontend-kit-dominators-as-a-certificate"
%%%

Many languages scope a value by control flow: a use may read a value only if every run reaching
the use has run the value's definition. SSA form (static single assignment, the intermediate form
of many compilers, where each value has one definition) is the usual example. Checking such
scoping needs, for each block of a function, the blocks that every run passes through to reach
it.

In a function's control-flow graph ({ref "ideas-control-flow-graphs"}[Control-flow graphs]), a
block `a` _dominates_ a block `b` when every path from the entry to `b` passes through `a`; every
block dominates itself. The _immediate dominator_ of a block other than the entry is the closest
of its other dominators: the one that all the others dominate. Following immediate dominators
from a block up to the entry lists exactly the block's dominators.

{name}`FVM.FrontendKit.Cfg.build` takes a function's graph by its successor lists `succ`: `succ[i]`
lists the blocks that block `i` may jump to, and block `0` is the entry, so a language gives every
function at least one block. On an empty graph, {name}`FVM.FrontendKit.Cfg.build` writes an entry
for block `0`, which does not exist, and panics, as its docstring says; in compiled code a panic
prints a message and carries on with a meaningless result. {name}`FVM.FrontendKit.Cfg.build` gives
each block that the entry reaches a label, and returns a {name}`FVM.FrontendKit.Cfg`.

Its arrays are indexed by label, except `labelOf`, which maps a block to its label, `none` for a
block that the entry does not reach. `idom` gives each label its immediate dominator's label, the
entry its own; `preds`, each label's predecessors, is the input from which `idom` is computed, and
{name}`FVM.FrontendKit.Cfg.dominates` takes two labels and reads `idom` alone.

The labels follow _reverse post-order_. A depth-first search from the entry, visiting successors in
their order in `succ`, lists each block once it has finished with the block's successors; the
labels number that list backwards. In this order every block but the entry comes after its
immediate dominator.

The library computes the immediate dominators by iterating towards a fixpoint, an algorithm whose
proof would cost far more than its code. It returns them unproved, as a certificate, and the
language's checker tests two things:

- every label `l` but the entry's has `idom l < l`;
- for every jump, the immediate dominator of its target dominates the block that jumps, by the
  certificate: it lies on that block's chain of immediate dominators.

The first test makes every chain end at the entry, so the certificate is a tree rooted there. Call
the labels on a block's chain, the block itself included, its _ancestors_. The second test makes the
tree sound: on any path from the entry, every ancestor of the last block lies on the path, so every
ancestor of a block dominates it.

The proof is by induction on the path's length. A path without jumps is the entry alone, whose only
ancestor is itself. A longer path ends with a jump from a block `u` to the last block `v`. An
ancestor of `v` is `v` itself, or an ancestor of `v`'s immediate dominator. The second test makes
that immediate dominator an ancestor of `u`, so the ancestor is one of `u`'s, and by induction it
lies on the path up to `u`. So scoping checked against the certificate is checked against dominance.

The tests do not ask that `idom l` be the immediate dominator of `l`. A certificate that is wrong,
or that the bound on the iteration's passes cut short, passes them only if its chains still list
only dominators; otherwise the checker rejects the program.

*Where the certificate lives.* The program carries the certificate, since proof-file step 4 runs
the checker on the program alone; a function can hold its own. The toolkit intends a front end to
number each function's blocks by the labels, in front-end step 3: the block with label `l` is block
`order[l]` of the function as read, and a jump to block `t` becomes a jump to label `labelOf[t]`. A
block that the entry does not reach has no label and leaves the numbered function, so the checker
never sees it. Whether such a block must still be valid is the language's choice: a language whose
definition checks every block, reachable or not, checks the unreachable ones before renumbering.

Renumbering reads `order` and `labelOf`, so these two arrays build the program rather than certify
it: a wrong `labelOf` sends a jump to another block, and the checker, which sees only the numbered
function, cannot tell. They are trusted with reading and building. A front end keeps that trust
small by testing them before it renumbers: that `order[0]` is the entry, that `order` and `labelOf`
are inverse on the labelled blocks, and that every block that a labelled block jumps to has a
label. A language that
keeps its own numbers translates them through `labelOf` in its checker instead, and the checker
must then test the same three things, since the two tests read `idom` alone; so must a checker that
relies on `order` or `preds`.

*Why a stored certificate.* The checker tests the stored certificate rather than calling
{name}`FVM.FrontendKit.Cfg.build` itself. A result of {name}`FVM.FrontendKit.Cfg.build` would need
the same two tests, since it is unproved. Storing it spares the kernel the search and the fixpoint
iteration in proof-file step 4, which then walks one chain per jump.

Every loop of the computation has a bound, from the size of the graph or, for
{name}`FVM.FrontendKit.Cfg.dominates`, from the label it starts at. So the functions are total
without a proof of termination.

*A loop with an exit.* It shows that labels follow the search, not the block numbers. The graph
has an entry `0`, a loop head `1`, a loop body `2` that jumps back to the head, and an exit `3`
that the head leaves to:

```lean
def loopExit : Array (List Nat) := #[[1], [2, 3], [1], []]
def cfgLoop : Cfg := Cfg.build loopExit

-- Labels to blocks, and blocks to labels: the body, block 2, has label 3.
#guard cfgLoop.order == #[0, 1, 3, 2]
#guard cfgLoop.labelOf == #[some 0, some 1, some 3, some 2]
-- Immediate dominators, by label.
#guard cfgLoop.idom == #[0, 0, 1, 1]
-- `dominates` takes labels: the head (1) dominates the body (3) and the exit (2),
-- and the exit (2) does not dominate the body (3).
#guard cfgLoop.dominates 1 3 && cfgLoop.dominates 1 2
#guard !cfgLoop.dominates 2 3
```

Notice that the body gets label `3` and the exit label `2`: the search finishes with the body
first, so the body comes later in the reversed list. Every label but `0` has an immediate dominator
with a smaller label.

*The certificate end to end.* The same graph, as a function of a toy language whose blocks only
jump, follows the certificate from front-end step 3 to the theorem of proof-file step 4; a comment
names the step of each piece. The function holds its blocks' jumps, by label, and its certificate,
and is printed and read back with {name}`FVM.FrontendKit.elabRepr`, so that the kernel runs the
checker on a literal.

```lean
/-- A function of a toy language: each block's jumps, by label, and the certificate. -/
structure Fn where
  jumps : Array (List Nat)
  cert : Cfg
  deriving Repr

-- Front-end step 3: renumber by the labels, and keep the certificate.
def Fn.ofSucc (succ : Array (List Nat)) : Fn :=
  let g := Cfg.build succ
  { jumps := g.order.map fun b => (succ[b]!).map fun t => (g.labelOf[t]!).get!, cert := g }

#guard (Fn.ofSucc loopExit).jumps == #[[1], [3, 2], [], [1]]

-- Front-end step 4: the two tests, block by block.
def checkDom (f : Fn) : Check :=
  allOk (List.range f.jumps.size) fun l => Check.at s!"block {l}" do
    req (l == 0 || f.cert.idom[l]?.getD 0 < l) "immediate dominator not before the block"
    allOk (f.jumps[l]?.getD []) fun t =>
      req (f.cert.dominates (f.cert.idom[t]?.getD 0) l) s!"jump to {t}"

-- The soundness statement that `simp` gives.
theorem checkDom_sound (f : Fn) (h : checkDom f = .ok ()) :
    ∀ l < f.jumps.size, (l = 0 ∨ f.cert.idom[l]?.getD 0 < l) ∧
      ∀ t ∈ f.jumps[l]?.getD [], f.cert.dominates (f.cert.idom[t]?.getD 0) l = true := by
  simpa [checkDom] using h

-- Proof-file step 3, for one function: the output, printed and read back as a literal.
open Lean Elab Term in
elab "loop_fn%" : term =>
  elabRepr "loop_fn%" "the function" (Fn.ofSucc loopExit) (mkConst ``Fn)

def loopFn : Fn := loop_fn%

-- Proof-file step 4: the kernel runs the checker on the literal, certificate included.
theorem loopFn_ok : checkDom loopFn = .ok () := rfl

-- A certificate in which the exit (2) dominates the body (3) is rejected.
#guard checkDom { loopFn with cert := { loopFn.cert with idom := #[0, 0, 1, 2] } }
  matches .error "block 1: jump to 3"
```

Notice two things. The soundness statement is where the language's proof starts: the induction of
this section turns its two conditions into dominance in the numbered function, from label `0`, for
the jumps in `jumps`; the language proves that its semantics enters at label `0` and takes no other
jump. The last guard rejects the wrong certificate at the head's jump to the body: the exit, which
that certificate makes the body's immediate dominator, is not on the head's chain.

## Natural loops and reducibility
%%%
tag := "frontend-kit-natural-loops-and-reducibility"
%%%

Some analyses need a function's loops, not only its dominators. A GPU kernel, for one, names a
thread's arrival at a barrier by the sites of the thread's frames and the iteration counts of the
loops around them ({ref "gpu-kit-counting-iterations"}[Counting iterations]); the counts can tell
every two visits of the call apart only if every way back to its block closes an iteration of a loop
around that block.

A _loop-closing jump_ is a jump whose target dominates the block that jumps
({name}`FVM.FrontendKit.Loops.backEdges`). The _natural loop_ of a block `h` that is the target of
one is `h` with the blocks that reach the source of such a jump into `h` without passing through
`h`; `h` is its _header_. The loops around a block are the natural loops that contain it
({name}`FVM.FrontendKit.Loops.loopsAround`).

A graph is _reducible_ when, without its loop-closing jumps, the blocks reachable from the first
form no cycle: every cycle then runs through a loop-closing jump, into a block that dominates the
cycle, so the cycle lies in that block's natural loop.

{name}`FVM.FrontendKit.Loops.reducible` tests it, given the other jumps: it peels off, round after
round, the blocks that no jump from a remaining block enters, and succeeds when none is left. In a
graph where the first block jumps to blocks `1` and `2`, which jump to each other, neither of the
two dominates the other: no jump closes a loop, the cycle survives the peeling, and the graph is not
reducible.

The functions read a graph through its jumps, over blocks of any type with a Boolean equality. They
take dominance as a test, or as the jumps that it sorts into loop-closing and other ones, so the
dominators of the previous section can serve. Each search is bounded by a fuel, the number of
blocks it may take from its queue. On the previous section's loop with an exit:

```lean
def loopJumps (b : Nat) : List Nat := loopExit[b]?.getD []

/-- Dominance between blocks, read off the labels of `cfgLoop`. -/
def domLoop (a b : Nat) : Bool :=
  match cfgLoop.labelOf[a]?.join, cfgLoop.labelOf[b]?.join with
  | some x, some y => cfgLoop.dominates x y
  | _, _ => false

-- The body (2) jumps back to the head (1), which dominates it: the loop of header 1.
#guard Loops.backEdges [0, 1, 2, 3] loopJumps domLoop == [(2, 1)]
#guard Loops.loopsAround loopJumps 4 [(2, 1)] 2 == [1]
#guard Loops.loopsAround loopJumps 4 [(2, 1)] 3 == []
#guard Loops.reducible 0 loopJumps 4 fun u => (loopJumps u).filter fun v => !domLoop v u
```

Notice that the test of dominance takes blocks while {name}`FVM.FrontendKit.Cfg.dominates` takes
labels, so `domLoop` translates through `labelOf`. The exit, block `3`, is in no loop: it does not
reach the body, the source of the loop-closing jump.

## The checking monad
%%%
tag := "frontend-kit-the-checking-monad"
%%%

A checker has two readers. A programmer whose program is rejected needs a message and a place in
the program. The checker's soundness proof needs the conditions that a success implies, as
propositions. A Boolean test serves the proof but tells the programmer nothing; a checker that
returns messages serves the programmer, but every soundness proof would have to take its monad
apart by hand.

{name}`FVM.FrontendKit.Check` serves both. It is `Except String Unit`: a check succeeds, or fails
with the first error found. A checker is written in `do` notation with these combinators:

- `req b msg` requires a Boolean condition `b`;
- `allOk xs f` checks every element of a list with `f`, and stops at the first error;
- `Check.at pos c` prefixes an error of `c` with its position, so positions nest, outermost first;
- `fail msg` fails with no condition, and `pure ()` succeeds.

Each has a `simp` lemma that says exactly when it succeeds: `req b msg` when `b` holds, a sequence
when both checks do, a positioned check when the check does, `allOk xs f` when `f` succeeds on
every element ({name}`FVM.FrontendKit.Check.allOk_eq_ok`), and `fail msg` never. So `simp` turns the
success of a whole checker into the conjunction of its conditions.

*A check of a list.* The check in the guard stops at the first element that is too big, `7` and
not `9`, and the position prefixes the message. The statement after it is how a soundness proof
reads the same check: its success gives the condition on every element, by `simp` alone.

```lean
#guard (allOk [3, 7, 9] fun x => req (x < 5) s!"{x} is too big").at "list"
  matches .error "list: 7 is too big"

example (xs : List Nat)
    (h : (allOk xs fun x => req (x < 5) s!"{x} is too big").at "list" = .ok ()) :
    ∀ x ∈ xs, x < 5 := by
  simpa using h
```

## Programs as literals
%%%
tag := "frontend-kit-programs-as-literals"
%%%

A theorem about a concrete program needs that program as a Lean term. Stating it about the result
of running the parser on the text would make the kernel run the parser whenever a proof looks
inside the program. Writing the program out by hand would let it drift from the front end's output,
which is the program that an interpreter built from the same code runs.

The library declares the front end's output in the proof file as a literal, a term that spells
the value out. A program here has _parts_, such as its functions, held in an array field of the
program type. Each part becomes its own definition, made _reducible_: Lean unfolds it even at the
cautious setting at which `simp` matches its lemmas. A proof about one part then sees that part's
contents without unfolding the whole program: looking up a part is rewriting by a lemma to the
part's name, and the part unfolds to its literal.

The term comes from printing. Each part is printed with its {name}`Repr` instance, and the print is
read back as Lean syntax and elaborated like a term written by hand. Building the term directly
would need a conversion to Lean terms for every type in a part; printing needs only a {name}`Repr`
that prints Lean syntax, and Lean's elaborator checks the re-read term against the part's type.

*What `defProgram` declares.* Called with the parameters of the table in
{ref "frontend-kit-one-proof-file-step-by-step"}[One proof file, step by step],
{name}`FVM.FrontendKit.defProgram` declares in the current namespace each part as the reducible
definition `id.<stem><i>`, then `id` itself, an ordinary definition whose value is the term that
`body` returned, then one lemma per part, `id.get_<stem><i> : id.<field>[i]? = some id.<stem><i>`,
proved by `rfl`. A part whose print does not parse stops the command with the error
`<who>: cannot re-read <id>.<stem><i>`; a print that parses but does not elaborate as the part
type stops it with Lean's error.

*Fields other than the parts.* `body` gives them. The syntax it returns puts the parts' names, in
order, in the parts' field, which the lookup lemmas, proved by `rfl`, rely on. The other fields'
values become syntax through {name}`FVM.FrontendKit.reprTerm`, which prints a value and parses the
print, as the toy does for its title. A certificate is simplest stored in the part
that it certifies: it then reaches the literal with the part's print, as the certificate of
`loopFn` does in {ref "frontend-kit-dominators-as-a-certificate"}[Dominators as a certificate],
through the {name}`Repr` that {name}`FVM.FrontendKit.Cfg` derives.

*`reprTerm` or `elabRepr`.* A command that calls {name}`FVM.FrontendKit.defProgram` uses
{name}`FVM.FrontendKit.reprTerm` for the syntax of `body`. Code that must produce one term, such as
the tests' term syntax `toy_prog%`, uses {name}`FVM.FrontendKit.elabRepr`, which prints, re-reads
and elaborates the value against a given type in one call, with no parts and no lemmas.

This is meta code, in the module `FVM.Libraries.FrontendKit.Literal`, the library's only one that
imports `Lean`. A language's definition can import `FVM.Libraries.FrontendKit.Check` and
`FVM.Libraries.FrontendKit.Cfg` and leave `FVM.Libraries.FrontendKit.Literal` to the module of its
command.

*The toy front end again.* The command `toy_def toy` of the running example calls
{name}`FVM.FrontendKit.defProgram` with the stem `p`, and declares
{name FVM.Tests.FrontendKit.Literal.toy.p0}`toy.p0`,
{name FVM.Tests.FrontendKit.Literal.toy.p1}`toy.p1`, {name FVM.Tests.FrontendKit.Literal.toy}`toy`,
{name FVM.Tests.FrontendKit.Literal.toy.get_p0}`toy.get_p0` and
{name FVM.Tests.FrontendKit.Literal.toy.get_p1}`toy.get_p1`.

```lean
example : toy.parts[0]? = some toy.p0 := toy.get_p0
example : toy.p1.code = [3] := rfl
example : toy = demo := rfl
```

Notice that the lookup lemma, which the command proves by `rfl`, gives a part by its name, and that
a part's contents follow by `rfl`. The last statement says that the literal is the front end's
output: the tests check it on this toy, and in general it is taken on trust
({ref "frontend-kit-what-the-toolkit-guarantees"}[What it guarantees]).

## Tables checked by the kernel
%%%
tag := "frontend-kit-tables-checked-by-the-kernel"
%%%

A proof file states facts about the tables of its program: no name is declared twice, every name
an entry uses is declared, the value a name is declared with. `decide +kernel` proves such a fact
by running the statement's {name}`Decidable` instance in the kernel, and on a table keyed by
strings the time goes into the keys, not into the proof: the kernel unfolds a string literal to the
list of its characters, and each comparison of two strings encodes both to UTF-8 before comparing
the bytes. A check of distinct keys compares every pair, so a table of a hundred entries takes
seconds.

The toolkit moves the comparisons to numbers, whose comparison is built into the kernel. Each key
is coded once, so that a check of distinct keys encodes each string once and then compares only
numbers. A key's code, {name}`FVM.FrontendKit.stringCode`, is its UTF-8 bytes read as the digits of
a number in base 257, each byte one more than its value so that no digit is 0, and different
strings have different codes ({name}`FVM.FrontendKit.stringCode_inj`). A
language writes the check of its table as a Boolean function of the coded table, built from
Boolean checks on lists, such as {name}`FVM.FrontendKit.nodupB` and {name}`FVM.FrontendKit.memB`,
each with a lemma that says exactly when it succeeds, and, for the two on numbers, a form that
reads the codes back as strings. It proves once that the function's success gives the statement.
Each table's fact is then the soundness theorem applied to `by decide +kernel`: the kernel runs the
function, and the proof needs no `native_decide`, which would add an axiom.

The pattern is that of {ref "frontend-kit-the-checking-monad"}[the checking monad]: a checker run
by the kernel on a literal, its soundness proved once from lemmas that say exactly when each part
succeeds. It differs in two ways: the checker returns a {name}`Bool`, with no message, and it reads
codes rather than strings, so that the kernel compares numbers.

*A table of widths.* A toy language declares variables with a width in bits, and its proof file
needs the names distinct and every width one of 8, 16, 32 and 64. The checker reads the coded
table; its soundness is proved once, for every table, and the kernel runs the checker on this one:

```lean
/-- A made-up table of a toy language: each variable's name and width in bits. -/
def widths : List (String × Nat) :=
  [("count", 32), ("flags", 8), ("total", 64), ("index", 32)]

/-- The statement the proof file needs. -/
def WidthsOk (l : List (String × Nat)) : Prop :=
  (l.map (·.1)).Nodup ∧ ∀ e ∈ l, e.2 ∈ [8, 16, 32, 64]

-- The checker, on the coded table.
def widthsOkB (c : CodedTable Nat) : Bool :=
  nodupB (c.map (·.1)) && c.all fun e => memB e.2 [8, 16, 32, 64]

```

```lean -show
theorem widthsOk_of_widthsOkB (l : List (String × Nat))
    (h : widthsOkB (CodedTable.ofList l) = true) : WidthsOk l := by
  rw [widthsOkB, CodedTable.map_fst_ofList] at h
  simp only [Bool.and_eq_true, nodupB_map_stringCode_iff, List.all_eq_true, CodedTable.ofList,
    List.forall_mem_map, memB_iff] at h
  exact h
```

```lean
-- Its soundness, proved once for every table.
example (l : List (String × Nat)) (h : widthsOkB (CodedTable.ofList l) = true) : WidthsOk l :=
  widthsOk_of_widthsOkB l h

-- Each table's fact: the kernel runs the checker.
example : WidthsOk widths := widthsOk_of_widthsOkB widths (by decide +kernel)

#guard !widthsOkB (CodedTable.ofList (("mask", 12) :: widths))
#guard !widthsOkB (CodedTable.ofList (("count", 16) :: widths))
```

The soundness proof, {name}`FrontendKitChapter.widthsOk_of_widthsOkB`, rewrites the coded keys with
{name}`FVM.FrontendKit.CodedTable.map_fst_ofList` and lets `simp` apply
{name}`FVM.FrontendKit.nodupB_map_stringCode_iff` and {name}`FVM.FrontendKit.memB_iff`. The guards
show the checker rejecting a width of 12 and a name declared twice.

*Lookups in a coded literal.* A lookup by name, {name}`List.lookup`, compares strings too, one per
entry it passes. {name}`FVM.FrontendKit.CodedTable.lookup` looks up a code in a
{name}`FVM.FrontendKit.CodedTable`, a table whose keys are codes, and
{name}`FVM.FrontendKit.CodedTable.lookup_ofList` says that it gives what {name}`List.lookup` gives
on the table before coding. Coding the table in the kernel at each lookup would encode every key
the lookup passes, which saves nothing. So the front end prints the coded table as a literal, the
proof file checks once that it is the coded table, and each lookup then codes the key it looks
up, once, and compares numbers only:

```lean
-- The coded literal, as the front end prints it, checked once.
def widthsCoded : CodedTable Nat :=
  [(512301039406, 32), (507818425106, 8), (477180540457, 64), (529597026589, 32)]

theorem widthsCoded_eq : CodedTable.ofList widths = widthsCoded := by decide +kernel

-- A lookup by name then codes its key once and compares numbers only.
example : widths.lookup "total" = some 64 := by
  rw [← CodedTable.lookup_ofList, widthsCoded_eq]; decide +kernel
```

{name}`FVM.FrontendKit.CodedTable.find?_eq_lookup` gives the same for a search by key in a list of
any entries, each with a string key and a value. On the 118 chemical elements, the tests of
`FVM.Tests.FrontendKit.Table` record the gain, as the kernel's type-checking time of each
statement (Lean v4.35.0, medians of six runs; the method is in that module's docstring): the check
of distinct names falls from 5.1 s to 0.37 s, and a lookup of the last entry from 150 ms to 5 ms
in the coded literal, whose own check takes 0.2 s once.

# Reference
%%%
tag := "frontend-kit-reference"
%%%

The root module `FVM.Libraries.FrontendKit` gathers the library's six modules.
`FVM.Libraries.FrontendKit.Literal` imports `Lean`; the other five import nothing beyond `Init`,
which every Lean file imports. The tests are the modules `FVM.Tests.FrontendKit.*`, in the
namespaces `FVM.Tests.FrontendKit.*`: `#guard`s, `#eval` checks and `example`s, checked when the
tests build.

## `FVM.Libraries.FrontendKit.Sha256`
%%%
tag := "frontend-kit-frontendkitsha256"
%%%

The SHA-256 digest of FIPS 180-4.

- {name}`FVM.FrontendKit.sha256Hex` gives the digest of a byte array as 64 lowercase hexadecimal
  digits, as `shasum -a 256` prints it.
- {name}`FVM.FrontendKit.Sha256.digest` computes the digest's eight words:
  {name}`FVM.FrontendKit.Sha256.pad` pads the message to a multiple of 64 bytes, and
  {name}`FVM.FrontendKit.Sha256.compress` processes one 64-byte block, with the message schedule and
  the 64 rounds over {name}`UInt32`, whose arithmetic is modulo `2^32` as the standard's.
- {name}`FVM.FrontendKit.Sha256.roundK` and {name}`FVM.FrontendKit.Sha256.initH` are the standard's
  constants; {name}`FVM.FrontendKit.Sha256.rotr`, {name}`FVM.FrontendKit.Sha256.word` and
  {name}`FVM.FrontendKit.Sha256.hex8` are helpers.

Tests: `FVM.Tests.FrontendKit.Sha256` checks two of NIST's SHA-256 examples, `abc` and a 448-bit
message, and messages whose expected digests were computed independently, with `shasum -a 256`: the
empty message, an 896-bit message, messages of `a`s at the edges of the padding
(55, 56, 63, 64, 65, 119, 120 and 128 bytes) and bytes over `0x7f`. It also checks the padded length
of every message of up to 129 bytes.

{docstring FVM.FrontendKit.sha256Hex}

{docstring FVM.FrontendKit.Sha256.digest}

{docstring FVM.FrontendKit.Sha256.pad}

{docstring FVM.FrontendKit.Sha256.compress}

## `FVM.Libraries.FrontendKit.Cfg`
%%%
tag := "frontend-kit-frontendkitcfg"
%%%

Reverse post-order and immediate dominators of a graph given by its successor lists.

- {name}`FVM.FrontendKit.Cfg.build` returns a {name}`FVM.FrontendKit.Cfg`, whose fields are `order`
  (label to block), `labelOf` (block to label, `none` for an unreachable block), `idom` (label to
  the label of its immediate dominator, the entry to itself) and `preds` (label to the labels of its
  reachable predecessors, without duplicates).
- {name}`FVM.FrontendKit.postorder` is a depth-first search with an explicit stack that visits the
  successors in order; it stops after at most `2 · (blocks + jumps) + 2` steps.
- {name}`FVM.FrontendKit.dominators` iterates over the labels towards the fixpoint, and stops after
  at most `n + 2` passes for `n` labels. {name}`FVM.FrontendKit.intersect` walks two labels up the
  partial dominator tree, always moving the larger one up, until they meet.
- {name}`FVM.FrontendKit.Cfg.dominates` walks up the chain of immediate dominators from `b`, in at
  most `b + 1` steps.
- {name}`FVM.FrontendKit.Cfg.build_order` and {name}`FVM.FrontendKit.Cfg.build_labelOf`,
  provisional, give `Cfg.build`'s order and labels as the reverse post-order and
  {name}`FVM.FrontendKit.labelOfOrder`; {name}`FVM.FrontendKit.postorder_eq_fold`, provisional,
  gives `postorder` as a fold of {name}`FVM.FrontendKit.postorderStep` over states
  {name}`FVM.FrontendKit.PostorderState`, from {name}`FVM.FrontendKit.postorderInit`. Their proofs
  follow Lean v4.35.0's elaboration of the loops.

Tests: `FVM.Tests.FrontendKit.Cfg` checks hand-made graphs (a straight line, a diamond, the loop
with an exit, an unreachable block, self-loops, an irreducible loop, nested loops) against
their expected numbering, dominators and predecessors. It then checks every graph of up to three
blocks (530 graphs) and a fixed sample of 300 graphs each of five and of six blocks against
dominance by its definition: `a` dominates `b` exactly when removing `a` makes `b` unreachable.
Last, it checks {name}`FVM.FrontendKit.labelOfOrder` on two orders, and proves the diamond's labels
through `postorder_eq_fold` and `Cfg.build_labelOf`.

{docstring FVM.FrontendKit.Cfg}

{docstring FVM.FrontendKit.Cfg.build}

{docstring FVM.FrontendKit.Cfg.dominates}

{docstring FVM.FrontendKit.postorder}

{docstring FVM.FrontendKit.dominators}

{docstring FVM.FrontendKit.intersect}

{docstring FVM.FrontendKit.labelOfOrder}

{docstring FVM.FrontendKit.Cfg.build_order}

{docstring FVM.FrontendKit.Cfg.build_labelOf}

{docstring FVM.FrontendKit.PostorderState}

{docstring FVM.FrontendKit.postorderStep}

{docstring FVM.FrontendKit.postorderInit}

{docstring FVM.FrontendKit.postorder_eq_fold}

## `FVM.Libraries.FrontendKit.Check`
%%%
tag := "frontend-kit-frontendkitcheck"
%%%

The checking monad, its combinators and its `simp` lemmas.

- The combinators are {name}`FVM.FrontendKit.req`, {name}`FVM.FrontendKit.fail`,
  {name}`FVM.FrontendKit.allOk` and {name}`FVM.FrontendKit.Check.at`.
- The `simp` lemmas are {name}`FVM.FrontendKit.Check.pure_eq_ok`,
  {name}`FVM.FrontendKit.Check.req_eq_ok`, {name}`FVM.FrontendKit.Check.fail_ne_ok`,
  {name}`FVM.FrontendKit.Check.bind_eq_ok`, {name}`FVM.FrontendKit.Check.at_eq_ok` and
  {name}`FVM.FrontendKit.Check.allOk_eq_ok`.
- {name}`FVM.FrontendKit.Check.ok?` is a check's Boolean form, and
  {name}`FVM.FrontendKit.Check.ok?_iff` relates the two.
- {name}`FVM.FrontendKit.Check.allOk_flatten`, provisional, splits the check of a flattened list
  into one check per chunk, so that a proof file decides each chunk as a goal of its own.

Tests: `FVM.Tests.FrontendKit.Check` checks that the first error wins, that positions nest outermost
first (`block 1: inst 3: bad`), each `simp` lemma as a soundness proof uses it, and a flattened
list checked chunk by chunk.

{docstring FVM.FrontendKit.Check}

{docstring FVM.FrontendKit.req}

{docstring FVM.FrontendKit.allOk}

{docstring FVM.FrontendKit.Check.at}

{docstring FVM.FrontendKit.Check.allOk_eq_ok}

{docstring FVM.FrontendKit.Check.bind_eq_ok}

{docstring FVM.FrontendKit.Check.ok?_iff}

{docstring FVM.FrontendKit.Check.allOk_flatten}

## `FVM.Libraries.FrontendKit.Literal`
%%%
tag := "frontend-kit-frontendkitliteral"
%%%

Programs as literals of a proof file; meta code.

- {name}`FVM.FrontendKit.defProgram` declares a program with its parts and lookup lemmas;
  {name}`FVM.FrontendKit.elabRepr` elaborates a value as one term.
- {name}`FVM.FrontendKit.reprTerm` reads a value's `Repr` back as Lean syntax.
- {name}`FVM.FrontendKit.addLiteral` declares one reducible literal under the name it is given, with
  no namespace added, and removes the `let`s and `have`s of the elaborated term (structure-instance
  notation inserts them), so that projections of the literal reduce.

Tests: `FVM.Tests.FrontendKit.Literal` defines the toy front end and checks that the parts are
reducible, that the lookup lemmas hold by `rfl`, that a part's contents reduce, also at reducible
transparency, that two programs of the same short name in different namespaces do not collide, and
that a value whose `Repr` is not a term is refused, by {name FVM.FrontendKit.reprTerm}`reprTerm` and
by {name FVM.FrontendKit.elabRepr}`elabRepr` with the error message it documents.

{docstring FVM.FrontendKit.defProgram}

{docstring FVM.FrontendKit.elabRepr}

{docstring FVM.FrontendKit.reprTerm}

{docstring FVM.FrontendKit.addLiteral}

## `FVM.Libraries.FrontendKit.Loops`
%%%
tag := "frontend-kit-frontendkitloops"
%%%

Natural loops and reducibility on a graph given by its jumps, over blocks of any type with a
Boolean equality ({ref "frontend-kit-natural-loops-and-reducibility"}[Natural loops and
reducibility]).

- The loops: {name}`FVM.FrontendKit.Loops.backEdges`, {name}`FVM.FrontendKit.Loops.inLoop`,
  {name}`FVM.FrontendKit.Loops.loopsAround`.
- Reducibility: {name}`FVM.FrontendKit.Loops.reducible`, with
  {name}`FVM.FrontendKit.Loops.peelAcyclic`.
- Helpers: {name}`FVM.FrontendKit.Loops.reachFrom`, a search bounded by its fuel, and
  {name}`FVM.FrontendKit.Loops.dedup`.

Tests: `FVM.Tests.FrontendKit.Loops` checks a reducible graph of one loop, its loop-closing jump and
the loops around two of its blocks, and a graph whose cycle two jumps enter from outside, which is
not reducible.

{docstring FVM.FrontendKit.Loops.backEdges}

{docstring FVM.FrontendKit.Loops.inLoop}

{docstring FVM.FrontendKit.Loops.loopsAround}

{docstring FVM.FrontendKit.Loops.reducible}

{docstring FVM.FrontendKit.Loops.reachFrom}

## `FVM.Libraries.FrontendKit.Table`
%%%
tag := "frontend-kit-frontendkittable"
%%%

Codes of strings, coded tables and Boolean checks on lists, for facts about literal tables that
the kernel checks ({ref "frontend-kit-tables-checked-by-the-kernel"}[Tables checked by the kernel]).
Provisional.

- Codes: {name}`FVM.FrontendKit.stringCode`, from {name}`FVM.FrontendKit.bytesCode`, with
  {name}`FVM.FrontendKit.stringCode_inj` and {name}`FVM.FrontendKit.stringCode_eq_iff`.
- Coded tables: {name}`FVM.FrontendKit.CodedTable`, {name}`FVM.FrontendKit.CodedTable.ofList` and
  {name}`FVM.FrontendKit.CodedTable.lookup`, with {name}`FVM.FrontendKit.CodedTable.lookup_ofList`,
  {name}`FVM.FrontendKit.CodedTable.find?_eq_lookup` and
  {name}`FVM.FrontendKit.CodedTable.map_fst_ofList`.
- Boolean checks: {name}`FVM.FrontendKit.pairwiseB`, {name}`FVM.FrontendKit.nodupB` and
  {name}`FVM.FrontendKit.memB`, with {name}`FVM.FrontendKit.pairwiseB_iff`,
  {name}`FVM.FrontendKit.nodupB_iff`, {name}`FVM.FrontendKit.memB_iff`,
  {name}`FVM.FrontendKit.nodupB_map_stringCode_iff` and
  {name}`FVM.FrontendKit.memB_map_stringCode_iff`.

Tests: `FVM.Tests.FrontendKit.Table` checks codes computed by compiled code and by the kernel,
lookups and checks on the RISC-V integer registers by ABI name and on the chemical elements, and a
checker of a program's labels written in the pattern of
{ref "frontend-kit-tables-checked-by-the-kernel"}[Tables checked by the kernel]; it records the
timings.

{docstring FVM.FrontendKit.stringCode}

{docstring FVM.FrontendKit.CodedTable}

{docstring FVM.FrontendKit.CodedTable.lookup}

{docstring FVM.FrontendKit.CodedTable.lookup_ofList}

{docstring FVM.FrontendKit.CodedTable.find?_eq_lookup}

{docstring FVM.FrontendKit.pairwiseB}

{docstring FVM.FrontendKit.nodupB}

{docstring FVM.FrontendKit.memB}

```lean -show
end FrontendKitChapter
```
