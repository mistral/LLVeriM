import VersoManual
import LLVM2Lean

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

set_option pp.rawOnError true
-- The repository wraps Lean at 100 columns; Verso warns from 60 by default.
set_option verso.code.warnLineLength 100

#doc (Manual) "Reading a module" =>
%%%
tag := "front-end"
%%%

A module reaches LLVM2Lean as text, a `.ll` file, and the semantics runs a Lean value. This chapter
explains the _front end_, which turns the one into the other, and how it decides _well-formedness_.
LangRef `c46feed` gives a meaning to well-formed IR only ("Well-Formedness"). LLVM's parser accepts
more: `%x = add i32 1, %x` parses, though `%x` does not dominate its use, and LLVM's verifier, run
after parsing, rejects it. The semantics also needs less than the text holds: no names to resolve, a
declared type on every value, and no phis, whose value depends on the edge a run came in by. A proof
needs one thing more, the exact text it is about, so that a binary can be built from that text and
no other.

FVM's front-end toolkit sets the pattern this chapter follows: a front end that need not be trusted
for well-formedness, and a decidable checker, proved sound, that gates what it produces
({ref "frontend-kit-a-front-end-and-its-checker" (remote := "fvm")}[FVM's manual, "A front end and
its checker"]). In LLVM2Lean five components read, check or print a module, and each is trusted for
something different.

:::table +header
*
  * component
  * what it does
  * trusted for
  * assured by
*
  * parser
  * reads the text into a raw module, which keeps every flag, attribute, bundle and attachment the
    text writes
  * reading the text as LLVM does
  * a round trip through LLVM's own tools (tested)
*
  * printer
  * prints a raw module as text
  * printing what it is given: half of the round trip, and the text a binary is built from
  * the same round trip (tested)
*
  * verifier rules
  * check, on the raw module, LLVM's rules that the core syntax cannot carry
  * refusing what LLVM's verifier rejects
  * LLVM's own verifier tests (tested)
*
  * elaborator
  * translates the raw module into the core syntax; refuses or drops what has no meaning
  * fidelity to the text, not well-formedness
  * its own tests, and runs compared with an outside reference (tested)
*
  * checker
  * decides scopes and types in the core syntax
  * well-formedness
  * a theorem, under two hypotheses, proved only for a module whose only declarations are
    intrinsics
:::

The checker is the one component proved correct: under two hypotheses about the functions a
module calls outside itself, a run of a checked module never fails one of the semantics' own
consistency checks ({ref "front-end-the-checker-is-sound"}[The checker is sound]). The
hypotheses hold for a module whose only declarations are intrinsics and are not proved for one with
other declarations; the one about the built-ins is false for a module that declares a built-in that
can set `errno`, such as `malloc` or `printf`, so for such a module the theorem says nothing.
Everything else is tested ({ref "fidelity"}[Fidelity]).

# From text to a module
%%%
tag := "front-end-from-text-to-a-module"
%%%

The parser, {name LLVM2Lean.Frontend.parseModule}`parseModule`, is a transcription into Lean of
LLVM 23's lexer and parser (`LLLexer.cpp` and `LLParser.cpp` at the tag `llvmorg-23.1.3`). Its
output, a {name LLVM2Lean.Frontend.Raw.Module}`Raw.Module`, is faithful to the text rather than to
the semantics: names are strings, phis are instructions, a named type is its name, and every flag,
attribute, calling convention, operand bundle and metadata attachment of the source is kept. What
the semantics accepts is decided later, by {name LLVM2Lean.Frontend.elaborate}`elaborate`. Keeping
everything has two uses: the elaborator can refuse a construct by name, and a printer can write
the module back as text, so that LLVM's tools can check the parser.

An unknown word is an error, never skipped. The lexer makes every bare word a token, and the
parser decides where each is legal; a word it does not expect is a parse error at its line. A
parser that skipped an attribute it did not know could lose a condition LLVM imposes; this one
makes every unknown word an error
({ref "front-end-what-the-front-end-refuses"}[What the front end refuses]).

The parser decides what is purely syntactic. It numbers what the text leaves unnamed (parameters,
the entry block, instructions with a result) as LLVM numbers it, so every value and basic block has
a name. It replaces each use `#N` of an attribute group by the group's attributes
({ref "attributes-attributes-without-effect-on-runs"}[Attributes]). It reads a legacy typed pointer
`T*` as `ptr`.

It refuses outright what the raw syntax has no form for: `uselistorder` directives, module
summaries, target extension types, `ptrauth` constants, the Windows exception-handling instructions
(`catchswitch`, `catchpad`, `cleanuppad`, `catchret`, `cleanupret`), the `riscv_vls_cc` calling
convention, and names that are not valid UTF-8
({ref "front-end-identifiers-and-names"}[Identifiers and names]).

## Flags and metadata the parser keeps
%%%
tag := "front-end-flags-and-metadata-the-parser-keeps"
%%%

The parser keeps every poison flag and every metadata payload of the text. The payloads that the
semantics reads on a value are then decoded with the conditions LLVM's verifier puts on them; which
ones it reads is {ref "metadata-what-the-semantics-reads-of-metadata"}[Metadata]'s subject. A
malformed payload is an error, never read as absent. A `!noundef` with operands, for instance, is
invalid IR: LLVM rejects the module, and the front end refuses it, rather than run the load without
the condition. An instruction keeps one attachment per kind, the last written, as LLVM does.

## Checking the parser by round trip
%%%
tag := "front-end-checking-the-parser-by-round-trip"
%%%

No theorem says that the parser reads text as LLVM does: LLVM's parser is C++, and its grammar is
its code. So the parser is tested against LLVM's own reader, with the help of the printer,
{name LLVM2Lean.Frontend.print}`print`, which writes every parsed flag, attribute, metadata
attachment and debug record back as text, in LLVM's spellings.

The test is a round trip: for a module text `t`, the printed text `print (parse t)` must be
accepted by `llvm-as`, and `opt -S` must normalise it and `t` to the same text. A construct that
the parser misreads or loses shows up as a difference. The script
`LLVM2Lean/Tests/Frontend/roundtrip.sh` runs the test on the files it is given. Its negative mode
takes inputs that `llvm-as` rejects, such as the failing cases of LLVM's assembler tests, and
requires a parse error from the parser too.

The round trip has two blind spots. A mistake that the printer undoes, such as two flags swapped
when read and swapped back when printed, passes it; runs compared with an outside reference can
catch it. And it checks parsing only: the whole front end's refusals are compared with LLVM's
verdicts on the negative corpus ({ref "fidelity-the-negative-corpus"}[The negative corpus]).

## The core syntax
%%%
tag := "front-end-the-core-syntax"
%%%

The elaborator's output, a {name LLVM2Lean.IR.Module}`Module` of the core syntax, is what the
semantics runs. Its identifiers are indices: a global variable, a declaration and a definition are
positions in the module's arrays, and a basic block is a position in its function's array, its
_label_, the entry block's being 0. An index is checked once, by the checker, and a proof about a
literal module reduces a lookup by evaluation; a name would need a symbol table at every use.

An operand, {name LLVM2Lean.IR.Opd}`Opd`, is a constant or a local, and a local is a number, its
level, which {ref "front-end-dominator-scoped-environments"}[Dominator-scoped environments]
defines. Every instruction carries the types its semantics needs: an `add` carries its width, a
`load` the type it reads.

A basic block, {name LLVM2Lean.IR.Block}`Block`, has parameters, which replace its phis, a list of
instructions and a terminator, whose edges are _jumps_: a target block and the values passed to its
parameters. It also records two numbers about its place in the dominator tree, which the checker
checks ({ref "front-end-the-dominator-tree-as-a-certificate"}[The dominator tree as a
certificate]). The flags of integer operations, casts, comparisons and `getelementptr` use the same
vocabularies in the raw and the core syntax, so their elaboration is a renaming; the instructions
are {ref "instructions"}[Instructions]' subject.

# Identifiers and names
%%%
tag := "front-end-identifiers-and-names"
%%%

LangRef `c46feed`, "Identifiers", writes a name bare or quoted after its sigil, `%` for a local and
`@` for a global, and the parser reads it as `LLParser` does. A quoted name may hold any byte but
NUL, written `\xx` in hexadecimal; the parser also refuses a name whose bytes are not valid UTF-8,
which LLVM accepts, since a Lean string is UTF-8. A value or basic block that the text leaves
unnamed gets a number, `%1`. LLVM keeps numbers and names apart, so `%1` and the quoted name `%"1"`
are two values, and {name LLVM2Lean.Frontend.Raw.Name}`Raw.Name` keeps them apart too. A string
constant, `c"…"` (LangRef `c46feed`, "String constants"), is an array of bytes, with the same
escapes.

Elaboration removes a local's name: what remains is its level. A global keeps its name, and the
name has work to do: the elaborator recognises an intrinsic by its `llvm.*` name, and the semantics
recognises a _built-in_, a function of the C library that it runs, by the name and prototype of its
declaration. So a global's name must be LLVM's exactly, escapes decoded: `@"malloc"` and `@malloc`
are one function. An `llvm.*` function may only be called (LangRef `c46feed`, "Intrinsic
Functions"): taking its address is invalid IR, as is a call of an undeclared name that extends the
name of an intrinsic that is not overloaded, such as `@llvm.trap.i32`.

# Elaboration
%%%
tag := "front-end-elaboration"
%%%

{name LLVM2Lean.Frontend.elaborate}`elaborate` translates the raw module into the core syntax. It
gives every global its index, elaborates types and constants, and for each function computes the
control-flow graph and the dominator tree, then translates the body one basic block at a time. A
construct that the semantics gives no meaning is refused or dropped by the rule that
{ref "front-end-what-the-front-end-refuses"}[What the front end refuses] gives. Among the
elaborator's options, {name LLVM2Lean.Frontend.Elab.Options}`Elab.Options`, are two proof modes,
which only refuse more: `requireTarget`, under which the text must state its target
({ref "front-end-modules-in-proofs"}[Modules in proofs]), and `noAliasMd`, under which it must carry
no alias metadata. Another admits the GPU target `nvptx64`
({ref "threads-gpu-kernels-in-the-front-end"}[GPU kernels in the front end]).

The elaborator is not trusted for well-formedness: the checker gates its output, so the algorithms
that compute its scoping, a reverse post-order and dominators, need no proof. What the checker
cannot see is whether the module is the one the text describes: a name resolved to the wrong value
of the right type, or a constant folded wrongly, passes it. That fidelity, and the rules the
elaborator checks on the text, such as the phi rule, rest on tests ({ref "fidelity"}[Fidelity]).

*Running example: the `@sum` loop.* The function that follows adds the integers from 0 to `n - 1`.
It recurs in the next two sections and in the checker's certificate: its loop shows a phi becoming
a parameter, a bound read from a dominator, and an edge that goes back.

```lean -show
namespace LLVM2LeanManual.FrontEnd
open LLVM2Lean
```

```lean
def sumSrc : String := "
define i32 @sum(i32 %n) {
entry:
  br label %loop
loop:
  %i = phi i32 [0, %entry], [%i1, %body]
  %acc = phi i32 [0, %entry], [%acc1, %body]
  %c = icmp slt i32 %i, %n
  br i1 %c, label %body, label %exit
body:
  %acc1 = add i32 %acc, %i
  %i1 = add nsw i32 %i, 1
  br label %loop
exit:
  ret i32 %acc
}"
```

The elaborator numbers the reachable basic blocks in reverse post-order. A depth-first walk from the
entry, taking successors in the order written, finishes `body`, `exit`, `loop`, then `entry`;
reversed, `entry` is 0, `loop` 1, `exit` 2 and `body` 3. Every basic block comes after its
immediate dominator.

## Phis as block parameters
%%%
tag := "front-end-phis-as-block-parameters"
%%%

A phi's value is the entry for the edge the run came in by: LangRef `c46feed`, "'phi' Instruction",
deems each entry's use to occur on that edge. All the phis at the head of a basic block take their
values together, so one may read another's old value, as in a swap. The elaborator makes a basic
block's phis its parameters, in order, and each edge a {name LLVM2Lean.IR.Jump}`Jump`: a target and
its arguments, the phi values for that edge. The arguments are read in the source block, before the
jump leaves it, so the phis are parallel by construction, and no edge is split.

LLVM's verifier puts a rule on phis, and the elaborator checks it first, on the whole body. Phis
come first in their basic block, and each phi has one entry for each edge into it, so a basic block
that branches twice to the same target needs two entries. Two entries from the same source block
carry the same value. A jump reads one entry per source block, so a module that broke the rule would
run with one of its values instead of being refused.

"The same value" is decided as LLVM's verifier decides it: locals and globals by name, constants
by their value at the phi's type after folding, so `true` and `i1 1`, or `null` and
`zeroinitializer`, agree: a reading that the closing section lists.

An `invoke`'s edges carry more than phis. Its unwind edge goes to a landing pad, whose first
parameter, in place of the `landingpad` instruction's result, is the exception's payload. Its
normal edge can pass the call's result: when the edge dominates its target, the target gets one
more parameter, after its phis, for the result.

In `@sum`, `loop` takes two parameters of type `i32`, `%i` and `%acc`, in the order of its phis.
The edge from `entry` passes the constants 0 and 0, and the edge from `body` passes `%i1` and
`%acc1`. What to notice: neither edge passes `%n`, which `loop` reads all the same.

## Dominator-scoped environments
%%%
tag := "front-end-dominator-scoped-environments"
%%%

LLVM IR is in static single-assignment (SSA) form: a value is defined once, and a basic block may
read every value defined in the basic blocks that dominate it, however many edges back. The
elaborator lays out, for each basic block, the _value environment_ it runs in: a stack of values in
three parts. First come the values that its ancestors in the dominator tree defined, inherited from
its immediate dominator; their number is the basic block's `inherit`. Then come its parameters, and
then one value per instruction, pushed as it runs: its result, or, for a `void` instruction, one
that no operand reads. A local operand is a _level_, a position counted from the bottom of the
stack. Pushing never shifts a level, so an operand means the same value throughout the basic block.

The checker works on the value environment's static shadow, a _typing context_: the type of each
level, computed from the claimed dominator tree. An entry block inherits nothing, and its parameters
are the function's arguments. In `@sum`:

:::table +header
*
  * basic block
  * idom
  * inherit
  * params
  * levels it adds
  * value environment at its terminator
*
  * 0 `entry`
  * none
  * 0
  * `i32`
  * 0 `%n`
  * `%n`
*
  * 1 `loop`
  * 0
  * 1
  * `i32`, `i32`
  * 1 `%i`, 2 `%acc`, 3 `%c`
  * `%n`, `%i`, `%acc`, `%c`
*
  * 2 `exit`
  * 1
  * 4
  * none
  * none
  * `%n`, `%i`, `%acc`, `%c`
*
  * 3 `body`
  * 1
  * 4
  * none
  * 4 `%acc1`, 5 `%i1`
  * `%n`, `%i`, `%acc`, `%c`, `%acc1`, `%i1`
:::

What to notice: `exit` and `body` inherit the four levels that `loop` ends with, and `%n` is at
level 0 everywhere. The back edge passes `%i1`, at level 5, then `%acc1`, at level 4: the order of
`loop`'s phis, though `body` defined `%acc1` first.

A jump builds the target's value environment with {name LLVM2Lean.IR.Env.jump}`Env.jump`: it keeps
the source's first `inherit` values, a prefix of the source's value environment, since the target's
immediate dominator dominates the source, and pushes the arguments. A value defined in a dominator
is read where it is used, never passed along. The elaborated module shows it (`check` is the checker
as a Boolean):

```lean
def sumModule : IR.Module := (Frontend.elaborateText sumSrc).toOption.getD {}

/-- Each block's claimed immediate dominator, inherited size and parameter types. -/
def scopes (m : IR.Module) : List (Option Nat × Nat × List IR.Ty) :=
  ((m.funcs[0]?.map (·.blocks.toList)).getD []).map fun b => (b.idom, b.inherit, b.params)

/-- The target of block 3's jump and the levels of its arguments. -/
def backEdge (m : IR.Module) : Option (Nat × List (Option Nat)) :=
  let term : Option IR.Term := (m.funcs[0]?.bind (·.blocks[3]?)).map (·.term)
  match term with
  | some (.br j) => some (j.target, j.args.map fun | .loc l => some l | .const _ => none)
  | _ => none

#guard sumModule.check
#guard scopes sumModule ==
  [(none, 0, [.int 32]), (some 0, 1, [.int 32, .int 32]), (some 1, 4, []), (some 1, 4, [])]
#guard backEdge sumModule == some (1, [some 5, some 4])
```

The choice answers three objections. Levels, rather than positions counted from the top, because
every push would shift such a position. Basic blocks that inherit, rather than closed ones that take
every live value as an argument, because closing them needs a liveness analysis in the front end
and makes every live value loop-carried: a loop invariant would have to restate every bound the
loop passes around. A stack rather than a map from names written once, because a basic block entered
again would find the previous iteration's values in the map, and every read would need an argument
that its value was written on this path.

## Constants folded as LLParser folds them
%%%
tag := "front-end-constants-folded-as-llparser-folds-them"
%%%

LLVM's parser folds some constant expressions as it reads them, and LLVM's in-memory module holds
the folded constant, not the text. A constant must mean what that module holds, so the elaborator
folds the same expressions the same way. A fold can lose a flag: the constant expression
`add nsw (i32 2147483647, i32 1)` folds to `i32 -2147483648`, which is defined. What to notice: the
instruction `add nsw` with the same operands gives poison, so reading the text literally would make
the program less defined than LLVM's.

The folds are `LLParser`'s. Poison and `undef` operands propagate, except that `xor undef, undef`
is 0. Most conversions of a null value
give the destination's null value, so `inttoptr (i64 0 to ptr)` is `null`. A conversion of a
conversion becomes one conversion where LLVM's rule for cast pairs allows it, so
`trunc (ptrtoint (ptr @g to i64) to i32)` is `ptrtoint (ptr @g to i32)`. What LLVM 23 does not
fold, such as `ptrtoint` of a global and `inttoptr` of the result, stays an expression; a vector
cast folds lane by lane, and the other vector expressions are refused.

## Floating-point literals
%%%
tag := "front-end-floating-point-literals"
%%%

A value of a floating-point type is its bit pattern ({ref "floating-point"}[Floating point]), so a
literal is elaborated to the bits that `LLParser` gives it: a literal read differently would be a
different program. The conversion uses exact rationals, never the host's floats. A decimal or
hexadecimal-float spelling is rounded to the nearest value of the literal's type, ties to even, and
refused where LLVM refuses it, when it overflows or underflows to zero. The other spellings give
bits directly:

:::table +header
*
  * spelling
  * read as
*
  * `0x` and up to 16 hexadecimal digits
  * a `double`'s bits, narrowed to `float`, `half` or `bfloat` only without loss: a NaN whose
    payload would be lost is refused
*
  * `0xH`, `0xR`, `0xK`, `0xL`
  * the raw bits of a `half`, `bfloat`, `x86_fp80` or `fp128`
*
  * `f0x`
  * the raw bits of the literal's type
*
  * `nan(0xP)`, `snan(0xP)`, with a sign
  * a NaN with the payload `P`
*
  * `inf`, `-inf`, `qnan`, `-qnan`
  * the infinities and the default quiet NaN
*
  * `0xM`
  * refused: `ppc_fp128` is not a type of the semantics
:::

# The checker
%%%
tag := "front-end-the-checker"
%%%

In the core syntax, types are data: a type is a value, and the syntax admits ill-typed programs,
such as an `add` of an `i32` and a pointer. Each instruction declares the type of every operand it
reads, and {name LLVM2Lean.IR.Opd.check}`Opd.check` compares an operand with its declared type: a
local with its level's entry in the typing context, a constant with the type that the constant
claims, if it is well formed. Rules for each kind of instruction relate its declared types to each
other and to its flags.

{name LLVM2Lean.IR.Module.wf}`Module.wf` decides the whole module: every global, declaration and
function, and two rules on the module as a whole, that it uses only its target's address spaces and
has GPU constructs only on the `nvptx64` target. It reports the first error with its position:
function, basic block and instruction. It is written in the checking monad of FVM's front-end
toolkit ({ref "frontend-kit-the-checking-monad" (remote := "fvm")}[FVM's manual, "The checking
monad"]).

The typing is extrinsic, rather than intrinsic, with a Lean type for each LLVM type and no
ill-typed program to write, because LLVM's types are data: `iN` for every `N`, named structures,
and a parser's output with no types checked. An intrinsically typed core would need a dependent
elaborator, and casts between types that are equal only once a width is computed, which proofs
then have to see through. The price of extrinsic typing is that the semantics checks types as it
runs, ending the run in {name LLVM2Lean.IR.Outcome.illFormed}`illFormed` when a check fails, and
a theorem has to say that those checks never fail on a checked module.

## The dominator tree as a certificate
%%%
tag := "front-end-the-dominator-tree-as-a-certificate"
%%%

FVM's front-end toolkit checks a dominator tree rather than trusting the algorithm that computed it
({ref "frontend-kit-dominators-as-a-certificate" (remote := "fvm")}[FVM's manual, "Dominators as a
certificate"]). In LLVM2Lean each basic block claims its immediate dominator, `idom`, and its
`inherit`, and {name LLVM2Lean.IR.Block.certOk}`Block.certOk` checks the claim. The entry block has
no `idom`, and every other one's is a smaller label. So the claimed tree is acyclic, and the typing
context at the end of a basic block, {name LLVM2Lean.IR.Func.endCtx}`Func.endCtx`, its dominator's
end context followed by the types of its own levels, is a function of the label defined by
well-founded recursion. A basic block's `inherit` must be the size of its dominator's end context.

The rest is checked per edge, by {name LLVM2Lean.IR.Block.idomDominates}`Block.idomDominates`: the
target's claimed dominator is an ancestor of the source, or the source itself, in the claimed tree.
Then the target's inherited context is a prefix of the source's context, which is what a jump
needs. In `@sum`, `loop` claims 0, which is `entry` itself and an ancestor of `body` (3, whose
`idom` is 1, whose `idom` is 0): both of `loop`'s predecessors pass.

Any tree that passes is a valid scoping, so the elaborator's dominator algorithm needs no proof, and
the tree need not be the true one. A claimed dominator higher than the true one passes the edge
check, but the basic block then inherits fewer values, and an operand that reads one of the others
is out of scope. A wrong tree can refuse valid IR; it cannot let an operand read a missing value.

# The checker is sound
%%%
tag := "front-end-the-checker-is-sound"
%%%

Typing moved from Lean's type checker to the checker, so a theorem replaces Lean's guarantee. A run
that fails one of the semantics' type or scope checks ends in `illFormed`, of kind `unsupported` in
FVM's classification of errors ({ref "memory-layer-error-kinds" (remote := "fvm")}[FVM's manual,
"Error kinds"]), about which the semantics makes no claim ({ref "semantics-runs-and-outcomes"}[Runs
and outcomes]). A safety claim, the property a proof establishes about a function, rules out
`unsupported` ({ref "progress-the-safety-claims"}[Termination and progress, "The safety claims"]),
so without the theorem every proof would have to rule out `illFormed` itself.

*The static half* says what a checked module guarantees about scopes and types. A value environment
is _typed_ by a context when it holds one value of each of the context's types, in order. In a
checked function every operand an instruction reads is in scope at its declared type, and a checked
jump builds, from a typed value environment, one typed by the target's context
({name LLVM2Lean.IR.jump_typed}`jump_typed`): the certificate makes the target's inherited context a
prefix of the source's, and the arguments have the target's parameter types.

*The dynamic half* follows a run. One lemma per primitive of the machine
({ref "semantics-the-machine"}[The machine]) says that its checks succeed while the value
environments are typed and the state is well formed, consistent with the module where the checks
read it; FVM's frame invariants carry that across calls
({ref "machine-layer-frame-invariants" (remote := "fvm")}[FVM's manual, "Frame invariants"]).
{name LLVM2Lean.IR.Sound.Module.call_not_illFormed}`Module.call_not_illFormed` states the result for
a call, on the big step and on the explicit-stack machine
({ref "semantics-the-explicit-stack-machine"}[The explicit-stack machine]);
{name LLVM2Lean.IR.Sound.Module.run_not_illFormed}`Module.run_not_illFormed` states it for a whole
run, at every oracle.

The checker also checks three facts because soundness needs them, each the condition of one of
the semantics' checks: `dereferenceable`, `dereferenceable_or_null`, `sret` and `byval` only on
pointers; no `range` on an intrinsic's `immarg` argument, which must not be poison; and structure
indices of `getelementptr` that read the same signed and unsigned.

Besides a defined function, arguments of its parameter types and, for a call, a well-formed
starting state, both theorems take two hypotheses about _environment steps_, the steps of the
_environment of external calls_, which runs the functions a module declares without defining them
({ref "calls-external-calls-are-environment-frames"}[External calls are environment frames]): that
the built-ins keep the invariant and never end in `illFormed`
({name LLVM2Lean.IR.Sound.LibcExecOk}`LibcExecOk`), and that an unknown external function's step
keeps it ({name LLVM2Lean.IR.Sound.EnvActOk}`EnvActOk`). Both hold for a module whose only
declarations are intrinsics, and neither is proved for a module with other declarations. The first
is false for a module that declares a built-in that can set `errno`, such as `malloc` or `printf`,
so for such a module the two theorems give nothing. The whole-run theorem is stated for the main
thread.

# What the front end refuses
%%%
tag := "front-end-what-the-front-end-refuses"
%%%

The front end translates a construct as written when the semantics gives it its meaning: the
construct is _modelled_ ({ref "semantics-runs-and-outcomes"}[Runs and outcomes]). Every other
construct is refused, `unsupported` at run time or dropped, by one rule: a construct whose meaning
the semantics cannot give exactly is never given a guessed one. A statement of an unreachable block
may also be skipped, which is not a status.

:::table +header
*
  * what becomes of it
  * when
  * why
*
  * refused
  * invalid IR, which LLVM rejects too; a construct outside the fragment; valid IR whose meaning
    the semantics cannot give exactly
  * no module, so no theorem about a meaning the semantics guessed or a program LLVM would not
    compile
*
  * accepted; `unsupported` at run time
  * accepted, but a run that reaches a doubtful case ends there, such as an observed address of
    an `unnamed_addr` constant
  * most runs never reach the doubtful case, and a refusal would refuse them all
*
  * dropped
  * removed by the elaborator after its checks, because it has no meaning in a run
  * it cannot change a run
*
  * skipped
  * in an unreachable block, a statement that the elaborator cannot translate or cannot place in
    dominance order, and what reads its result
  * the code never runs
:::

Dropping never applies to a construct whose meaning adds undefined behaviour: the program would be
more defined than LLVM's, and a proof of its safety would hold for a program other than the one
compiled. A refusal is static: the front end gives no module, and nothing runs.

What the semantics reads is kept: an attribute it checks, and the value metadata a load or a call
carries ({name LLVM2Lean.IR.ValMd}`ValMd`). An instruction's metadata attachment of a kind that the
front end does not know is refused. An operand bundle attaches conditions or behaviour to a call,
which the core syntax's call has no place for, so every bundle is refused, on a call the front
end would otherwise drop too, but `align`, `nonnull`, `ignore` and `cold` on `llvm.assume`
({ref "attributes-operand-bundles"}[Operand bundles]): the first two become calls, after it, of
intrinsics of the semantics that check them
({name LLVM2Lean.Frontend.Elab.assumeBundleCalls}`assumeBundleCalls`), and the last two, which
promise nothing, are dropped.

## Verifier rules checked on the raw module
%%%
tag := "front-end-verifier-rules-checked-on-the-raw-module"
%%%

The elaborator drops some attributes and keeps others in a form other than the text's, so some of
LLVM's verifier rules could not be checked on its output.
{name LLVM2Lean.Frontend.Elab.verifyModule}`verifyModule` checks them on the raw module, before
elaboration: rules on attributes and their combinations, calling conventions, call sites, aliases,
`byval` sizes, globals, metadata nodes used but not defined, the length of local names, debug
records in a module that also calls `llvm.dbg.declare`, `llvm.dbg.value` or `llvm.dbg.assign`,
and the module flag `require-logical-pointer` (LangRef `c46feed`, "Other Module Flags"), under
which a `getelementptr` or `alloca` instruction is invalid IR and a `getelementptr` constant
expression, which LLVM's verifier lets pass, is refused. Every definition, declaration, call site
and instruction is checked, in unreachable blocks too, and each message ends with LLVM's own,
`(LLVM: …)`. A module that LLVM's verifier rejects is invalid IR, which LangRef gives no meaning,
so a theorem about it would be about no compiled program. These checks are not proved: they are
tested against LLVM's verdicts on its own verifier tests
({ref "fidelity-the-negative-corpus"}[The negative corpus]).

## Refused where the semantics cannot be exact
%%%
tag := "front-end-refused-where-the-semantics-cannot-be-exact"
%%%

Some valid IR is refused because the semantics has no exact meaning for it: where the rule of
{ref "semantics-undefined-behaviour-is-an-outcome"}[Undefined behaviour is an outcome] gives
`unsupported`, the front end refuses some cases statically, and leaves others, such as a call-site
`nofree` on an intrinsic call, to end in `unsupported` when a run reaches them. Among the static
refusals, each with its reason in its own chapter:

- `!absolute_symbol` on a global, which bounds the address of the global's memory block, an address
  the semantics draws as an internal choice
  ({ref "pointers-block-addresses-as-internal-choices"}[Block addresses as internal choices]);
-  a `syncscope("singlethread")` access, ordered only against code on its own thread, in a module
  that may start a thread ({ref "threads-the-machine-as-a-pool-program"}[the thread tests];
  {ref "memory-model-singlethread-accesses-in-threaded-modules"}[`singlethread` accesses in threaded
  modules]);
- a definition under the name and prototype of a library function LLVM recognises, other than
  `malloc`, `calloc`, `strdup` and `strndup`, whose own calls run their body
  ({ref "library-functions-defined-under-a-c-library-name"}[Functions defined under a C library
  name]);
- a module that defines `calloc` where a function may call `malloc` (`X1`), defines `malloc` where
  a call of `realloc` is recognised (`X2`), or defines `strdup` where a call of `strndup` is
  recognised (`X3`), a local definition under one of the four names at a prototype a pass may make
  the library's (`X7`); an alias that gives a local function such a name counts as its definition
  (`X10`): LLVM writes a call to the definition, or the library's attributes onto it
  ({ref "library-functions-defined-under-a-c-library-name"}[Functions defined under a C library
  name]);
- a definition of a library function that a call LLVM writes may reach, where the module also
  calls it, aliases it or uses its address, or the back end calls it at another prototype; a
  runtime function's the back end calls; a `"modular-format"` naming a definition
  ({ref "library-functions-defined-under-a-c-library-name"}[Functions defined under a C library
  name]);
- a module that defines a replaceable C++ allocation function where a call LLVM writes or
  recognises may reach it, or has an alias under another library function's name: `X5`, `X6`,
  `X7`, `X9` and `X10` ({ref "library-functions-defined-under-a-c-library-name"}[Functions
  defined under a C library name]);
- allocator attributes on a definition, a call to one or an indirect call, and `allocalign`
  anywhere ({ref "attributes-attributes-the-semantics-does-not-judge"}[Attributes the semantics does
  not judge]);
- a zeroed variant that `"alloc-variant-zeroed"` names and the module defines
  ({ref "attributes-the-zeroed-variant-of-an-allocator"}[The zeroed variant of an allocator]);
- a module without a data layout that lays out in memory a type on which LangRef's default layout
  and x86-64's differ
  ({ref "modules-modules-without-a-data-layout-or-triple"}[Modules without a data layout or
  triple]).

# What the front end drops
%%%
tag := "front-end-what-the-front-end-drops"
%%%

What has no meaning in a run is dropped by the elaborator, after the checks LLVM makes on it. The
raw module keeps all of it, for the round trip:

- debug records and calls of the `llvm.dbg.*` intrinsics (LangRef `c46feed`, "Debug Records"),
  which describe source variables to a debugger; their metadata operands are checked first;
- `source_filename` (LangRef `c46feed`, "Source Filename"), which names the source file;
- linker and code-generation properties: sections (but whether a global has one, which decides
  its alignment, {ref "modules-global-variables"}[Global variables]), comdats (a member that
  another module's comdat may replace is refused unless it is `linkonce_odr` or `weak_odr`,
  {ref "modules-aliases-ifuncs-and-comdats"}[Aliases, ifuncs and comdats]), visibility, code
  models, the attachments of functions and globals such as `!dbg` and `!prof`, and the attributes
  that only guide code generation or optimisation
  ({ref "attributes-attributes-without-effect-on-runs"}[Attributes without effect on runs]);
- the other metadata kinds without a meaning in a run, which
  {ref "metadata-metadata-the-front-end-drops"}[Metadata] lists.

Use-list order directives, which LangRef also says change nothing, are refused by the parser
rather than dropped: the raw syntax has no form for them, and a refusal is always on the safe side.

Alias metadata (`!tbaa`, `!tbaa.struct`, `!alias.scope`, `!noalias`, the access groups) also
leaves the module,
though it can change a run: breaking it is undefined behaviour, or, for `!tbaa.struct`, leaves a
copy's padding unspecified. The elaborator checks it as LLVM's verifier does and keeps it beside
the module, in the _alias table_, which the interpreter's default run and the safety claim with
alias metadata judge ({ref "metadata-alias-metadata"}[Alias metadata] gives the reasons).
{name LLVM2Lean.Frontend.strip}`strip` removes it from a module `M`; a proof that leaves the table
out is about `strip M`, which removes undefined behaviour and nondeterminism and adds none, and
holds for a binary built from its text ({ref "front-end-the-verified-text"}[The verified text]).

## Unreachable blocks
%%%
tag := "front-end-unreachable-blocks"
%%%

Dominance is undefined in a basic block that the entry does not reach, so the elaborator numbers and
translates only the reachable ones, and drops the others. LLVM's parser and verifier check every
basic block, reachable or not, and a front end that skipped dead code would accept invalid IR that
LLVM rejects. So each statement of an unreachable block that can be placed in dominance order is
checked by the same functions as a reachable one, the elaborator's and the checker's: the check
wraps it in a small function whose entry block defines every value the statement reads. The phi
rule, and the rule that the entry block has no predecessor, are checked on the whole body.

Invalid IR is refused there, and so is a call of an undeclared `llvm.*` name that the front end
does not know, which LLVM rejects unless its own table of intrinsics has it (`undeclaredUnknown`).
Any other statement that uses a construct the semantics does not support is skipped, with every
statement that reads its result; so is a statement that reads its own result or depends on others
in a cycle, which LLVM allows in dead code and a function in dominance order cannot express. A
statement skipped for what it reads is not checked, so invalid IR in it is not refused: the code
never runs.

An unreachable block whose address a `blockaddress` takes keeps its label, with no code
({name LLVM2Lean.IR.Func.deadLabels}`Func.deadLabels`). An `indirectbr` may jump only to a basic
block it lists, and one that a reachable `indirectbr` lists is reachable, so a jump to such a label
is undefined behaviour. A landing pad that no basic block reaches is checked on an `invoke` built
for it, then dropped.

# The verified text
%%%
tag := "front-end-the-verified-text"
%%%

A proof that leaves the alias table out holds for a binary built from `strip M`, and the front end
gives that text and a name for it. For a text `src`, with `M` the raw module the parser reads from
it, the verified text is `print (strip M)`, which `llvm2lean-run --emit-verified` writes, and
{name LLVM2Lean.Frontend.verifiedDigest}`verifiedDigest` `src` is its SHA-256, the name that FVM's
toolkit gives a program text ({ref "frontend-kit-naming-a-program-text" (remote := "fvm")}[FVM's
manual, "Naming a program text"]). A proof file that reads `M` with `ll_def` can check the same
text, written again as a string `src`, against the digest the build recorded, with
`#guard (Frontend.verifiedDigest src).toOption == some "…"`, evaluated when the file is
elaborated. `ll_def` takes a string literal, so nothing checks that the two copies agree; when they
do, the guard ties the theorem to the compiled text. For `@sum` the digest is 64 hexadecimal
digits:

```lean
#guard (Frontend.verifiedDigest sumSrc).toOption.map (·.length) == some 64
```

{name LLVM2Lean.Frontend.buildRecipe}`buildRecipe` says how to build that text. `llc -O2` compiles a
module for the triple and data layout the module states, and only generates code. `clang` replaces
them with the host's unless it is given `--target=x86_64-unknown-linux-gnu`, and it optimises the
module again, so it needs two options under which the inliner and loop versioning add no alias
metadata back: `-mllvm -enable-noalias-to-md-conversion=false` and
`-mllvm -loop-version-annotate-no-alias=false`. The digest checks the text; nothing checks that the
binary was built from it by the recipe, and LLVM's code generation is trusted
({ref "limits"}[Limits]).

# Modules in proofs
%%%
tag := "front-end-modules-in-proofs"
%%%

A proof about a concrete program needs its module as a Lean term. `ll_def name "…"`,
`ll_def_file name "path"`, `ll_module% "…"` and `ll_module_file% "path"` parse, elaborate and check
the text when the Lean file is elaborated ({name LLVM2Lean.IR.elabLL}`elabLL`), and emit the module
directly as a closed kernel term via `Lean.ToExpr` (`LLVM2Lean.Frontend.ToExpr`), without
formatting the IR back into Lean source syntax or re-parsing it. `ll_def_file` and
`ll_module_file%` read the `.ll` file relative to the Lean file directly without embedding its text
as a string literal; all four commands accept an optional `(digest := "…")` pin that checks
{name LLVM2Lean.Frontend.verifiedDigest}`verifiedDigest` on the parsed module before elaboration.
The kernel never runs the parser, and a proof reduces a lookup in the module by evaluation
({ref "frontend-kit-programs-as-literals" (remote := "fvm")}[FVM's manual, "Programs as
literals"]). The term is the front end's whole output: `ll_def` and `ll_def_file` build every field
of the module, from a list (`llDefFields`) that they check against the structure's fields, so the
module a theorem is about is the one the interpreter runs.

The text is elaborated in the proof mode `requireTarget` ({name LLVM2Lean.IR.llOptions}`llOptions`).
A theorem is about the program LLVM compiles, so the text must state its target: a
`target datalayout`, and a `target triple` of x86-64 Linux with the GNU environment. The
elaborator's defaults for a missing layout or triple need not be LLVM's tools'
({ref "modules-modules-without-a-data-layout-or-triple"}[Modules without a data layout or triple]),
and a theorem about the elaborator's reading would say nothing about what LLVM compiles. Alias
metadata, which Clang's optimised output carries, is admitted, and `ll_def` declares the module's
alias table as `name.aa`.

`ll_def` also defines `name.labels_f<i>`, the source label of each basic block of the `i`-th
definition by number. A proof's _cut map_, the invariant it states at each basic block where it
cuts a loop, is keyed on block numbers, which follow the reverse post-order, so the labels say which
basic block each number is
({ref "how-to-verify"}[How to verify a program]; {ref "kits"}[The proof kits]).

# Coverage and readings
%%%
tag := "front-end-coverage-and-readings"
%%%

The table gives the status of each construct of LangRef `c46feed` that this chapter covers, in
the words of {ref "semantics-runs-and-outcomes"}[Runs and outcomes].

:::table +header
*
  * construct
  * status
  * where
*
  * "Well-Formedness": dominance, the verifier's rules
  * modelled: checked on the raw module, by the elaborator and by the checker
  * {ref "front-end-the-checker"}[The checker]
*
  * "Identifiers", "String constants"
  * modelled; names that are not valid UTF-8 refused
  * {ref "front-end-identifiers-and-names"}[Identifiers and names]
*
  * `phi`
  * modelled, as block parameters
  * {ref "front-end-phis-as-block-parameters"}[Phis as block parameters]
*
  * unreachable blocks
  * dropped, after the checks a reachable basic block gets; a statement the semantics does not
    support skipped
  * {ref "front-end-unreachable-blocks"}[Unreachable blocks]
*
  * constant expressions
  * modelled, folded as `LLParser` folds them; the vector forms other than casts refused
  * {ref "front-end-constants-folded-as-llparser-folds-them"}[Constants]
*
  * floating-point literals
  * modelled; `ppc_fp128`'s `0xM` refused
  * {ref "front-end-floating-point-literals"}[Floating-point literals]
*
  * operand bundles
  * `align`, `nonnull` on `llvm.assume` modelled; `ignore`, `cold` dropped; the others refused
  * {ref "front-end-what-the-front-end-refuses"}[What the front end refuses]
*
  * "Debug Records", `llvm.dbg.*`, "Source Filename"
  * dropped, after LLVM's checks
  * {ref "front-end-what-the-front-end-drops"}[What the front end drops]
*
  * "Use-list Order Directives"
  * refused
  * {ref "front-end-what-the-front-end-drops"}[What the front end drops]
:::

One reading is this chapter's own, of a rule that LLVM's verifier adds to LangRef: two entries of a
phi from the same source block "carry the same value" when the verifier would find them equal,
constants compared after folding, so `true` and `i1 1` agree
({ref "front-end-phis-as-block-parameters"}[Phis as block parameters]). The readings that other
chapters rely on, with their reasons, are in {ref "readings"}[Readings of LangRef].
