import VersoManual
import LLVM2Lean

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

set_option pp.rawOnError true
-- The repository wraps Lean at 100 columns; Verso warns from 60 by default.
set_option verso.code.warnLineLength 100

#doc (Manual) "Types and values" =>
%%%
tag := "types-and-values"
%%%

In LLVM IR a value is more than its bits. An instruction may produce _poison_, a value that stands
for an error that has not happened yet: it flows through most instructions, becomes undefined
behaviour only where it reaches an operand that cannot tolerate it, and stops at `freeze` (LangRef
`c46feed`, "Poison Values"). LLVM calls this deferred undefined behaviour (UndefinedBehavior.md at
`c46feed`, "Deferred UB"), and it has an older second form, `undef`, a value that may be different
at each of its uses. This chapter explains how LLVM2Lean represents LLVM's types and values so that
a proof about a program accounts for both.

The central idea is one order on values. Poison is below every value of its type, and a value may
be replaced by any value above it. An operation that respects the order gives a more defined result
on more defined operands, and is undefined behaviour no more often. Where every operation that a
program runs respects it, reading `undef` as poison only adds behaviours, so a proof that the
program has no undefined behaviour under that reading holds whatever values its `undef`s take.

The semantics proves this of the integer operations, integer comparisons and integer conversions,
`select` and the condition of a branch, and, on memory alone, of a load or a store at a scalar
type, `free`, `memcpy` and `memset`; it proves monotonicity alone of the integer intrinsics and of a
vector's lanes. The other operations, floating point, pointers, other memory accesses and calls
among them, have no such proof. `freeze`, which takes the value of a poison leaf from the internal
oracle ({ref "semantics-oracles"}[Oracles]), has a fact of its own, proved on integer leaves only
({ref "types-and-values-freeze"}[Freeze]). The details are in
{ref "types-and-values-refinement-of-values"}[Refinement of values] and
{ref "types-and-values-freeze"}[Freeze].

The chapter first gives the types, then the values that carry poison and the typed operations on
them, then constants. Poison, the order and `undef` follow, in that order, since LLVM2Lean states
`undef` in poison's terms; then `freeze`, the constants that LangRef treats apart, constant
expressions and inline assembly. The instruction chapters ({ref "instructions"}[Instructions])
apply the operations defined here.

# Types
%%%
tag := "types-and-values-types"
%%%

LangRef's type system (LangRef `c46feed`, "Type System") gives each value a type, and LLVM2Lean
represents a type as data, the inductive type {name LLVM2Lean.IR.Ty}`Ty`. Its cases are `void`, the
integer types `iN` for every width `N` from 1 to 2^23 bits, the byte types `bN`, the floating-point
formats, the opaque pointer type `ptr addrspace(N)`, fixed-length vectors, arrays and structures,
packed or not. The type is structural: the front end replaces a named structure type `%T` by its
definition, so the semantics never sees a structure's name.

A type is data, rather than a Lean type indexing the values, because LLVM computes types: a width
comes from the text, a structure's fields from a definition elsewhere in the module, a vector's
length from a literal. An intrinsically typed core would need a dependent elaborator, and every
computed width would become a cast that proofs must carry through. Instead a value has a type by a
decidable check, and {ref "front-end-the-checker"}[the checker] verifies the whole module once,
before any run. What this choice costs in proofs, and how the cost is removed, is in
{ref "types-and-values-dynamic-values-and-typed-operations"}[Dynamic values and typed operations].

The rest of LangRef's types have no values in {ref "semantics-runs-and-outcomes"}[the fragment], the
constructs the semantics gives a meaning to. A function type is the type of a call or of a
declaration, not of a value ({ref "calls"}[Calls]). The front end refuses opaque structure types,
which have no layout; labels and metadata used as values; tokens, `x86_amx`, target extension types
and scalable vectors; and `ppc_fp128`, PowerPC's format, since the semantics' two targets are x86-64
Linux and `nvptx64` ({ref "modules-the-one-supported-target"}[The two targets]). It also refuses an
integer type that the module's data layout aligns differently from the semantics
({ref "modules-the-data-layout"}[The data layout]).

`x86_fp80` is modelled in part: on x86-64 its values are bits, but the front end refuses its
arithmetic ({ref "floating-point"}[Floating point]), and on `nvptx64` it refuses the type.
A pointer type may name only an address space of the module's target
({ref "modules"}[Modules and global values]).

## Types and poison granularity
%%%
tag := "types-and-values-types-and-poison-granularity"
%%%

An integer value of width `N` is a {name LLVM2Lean.IR.PVal}`PVal N`: either `N` defined bits or
poison as a whole. A floating-point value is an integer value of its format's width, its bits
({ref "floating-point-values-are-their-bits"}[Values are their bits]). The other values are built
from these leaves and from pointers: a vector or an aggregate holds one value per element, and a
pointer is poison or not as a whole. Poison therefore sits at the leaves, element by element.
{ref "types-and-values-poison"}[Poison] explains what it does.

The granularity is LangRef's. An aggregate or a vector is well defined when its elements are, and
`freeze` works element by element (LangRef `c46feed`, "Well-Defined Values", "'freeze'
Instruction"), so poison in one lane must not spread to the others. Representing each element with
its own poison does that by construction: an operation that works lane by lane keeps an operand's
poison in its own lane, since each lane's result depends only on that lane's operands.

The byte type `bN` is the one place where poison is finer than a leaf. It is LLVM's type for raw
memory data, whose bits may each be an integer bit, a part of a pointer, or poison (LangRef
`c46feed`, "Byte Type"). LangRef intends it for data that may hold a pointer or another type, or
uninitialised or poison bits, such as a `memcpy` lowered to loads and stores without knowing the
type copied.

A value of a byte type is therefore represented as the memory bytes that would hold it, in memory's
own representation of a byte ({ref "memory"}[Memory]). A byte holds eight data bits with a mask of
their poison bits, one of the eight bytes of a pointer (pointers are 64 bits in every supported
address space; the spaces of 32-bit pointers that a target's data layout lists are refused where
used), or unspecified bits. Such a value keeps everything that memory holds.

## Byte types at whole bytes only
%%%
tag := "types-and-values-byte-types-at-whole-bytes-only"
%%%

Since a value of a byte type is its memory bytes, LLVM2Lean supports `bN` only when `N` is a
multiple of 8. LangRef allows any width from 1 bit to 2^23 bits (LangRef `c46feed`, "Byte Type");
a width that is not a multiple of 8 would need a partial byte, which memory does not have. The
front end refuses a byte type of another width and a vector of byte types.

Some uses of byte values that the front end accepts end a run in `unsupported`
({ref "semantics-runs-and-outcomes"}[Runs and outcomes]):

- a value of a byte type produced by the environment, such as an external function's result;
- a `bitcast` between a byte type and a vector type;
- a `bitcast` of a byte value to an integer, floating-point or pointer type that reads a fragment
  of a pointer whose address the semantics does not give;
- a `bitinsert` off byte boundaries that touches pointer bits, and a `bitextract` off byte
  boundaries over pointer bits whose result is of a byte type or whose pointer's address the
  semantics does not give.

The byte-typed cases are a limit of the representation: a byte holds data bits or one byte of a
pointer, never pointer bits beside data bits.

# Values and their types
%%%
tag := "types-and-values-values-and-their-types"
%%%

An instruction's result is held in the value environment, a store writes a value to memory, and a
call passes values to its callee, all for values of every type. LLVM2Lean therefore has one Lean
type of _dynamic values_, {name LLVM2Lean.IR.Val}`Val`. Its cases are an integer value with its
width, a pointer, a value of a byte type as its bytes, a vector, an aggregate, and `unit`, the
result of an instruction of type `void`. A pointer value is poison, an address with the provenance
that lets it access memory, or an address without provenance; {ref "pointers"}[Pointers] explains
these cases.

A value has a type by the decidable predicate {name LLVM2Lean.IR.Val.hasTy}`Val.hasTy`, not by
construction. The predicate compares an integer's width with the type's, a byte value's number of
bytes, a vector's or an array's length and elements, and a structure's fields one by one. Any
pointer value has every pointer type: the address space comes from the type that the instruction
declares, not from the value. The predicate is a Boolean function, so it evaluates on a concrete
value.

With typing outside the values, a type error shows when an operation runs, not when a value is
built. An operation checks the types it needs, and a failed check ends the run in `illFormed`, the
outcome of a program that is not well typed. The checker rules that outcome out: its soundness
theorem states that the runs of a module it accepts, from arguments of the right types, never end
so, under two hypotheses about the environment's functions, proved only for a module whose only
declarations are intrinsics; one is false for a module that declares a built-in that can set
`errno`, such as `malloc` or `printf`, so for such a module the theorem says nothing
({ref "front-end-the-checker"}[The checker]).

## Dynamic values and typed operations
%%%
tag := "types-and-values-dynamic-values-and-typed-operations"
%%%

Each operation is defined on typed values, `PVal w` for its width `w`, and reads its operands from
dynamic values through a bridge. {name LLVM2Lean.IR.Val.asInt}`Val.asInt w v` gives the integer
value inside `v` when `v` is an integer of width `w`, and ends the run in `illFormed` on another
width or shape. The integer operations are therefore written once, on `PVal w`, without a case for
an operand of the wrong type: a dynamic type is checked where an operand is read, not inside the
operation.

The same code serves scalars and vectors. An instruction on vectors reads the lanes through the
bridge and applies the operation lane by lane; if any lane is undefined behaviour, the whole
instruction is, as LangRef says of a zero lane in a vector divisor (LangRef `c46feed`, "'udiv'
Instruction"). A rule about an operation is thus stated and proved once, on one lane.

Typing outside the values has a cost in proofs. A proof about a function that adds two `i32` values
meets the bridge at each read, and the width check inside it would leave a goal at each read, the
impossible case in which `32` differs from `32`. The simplification lemma
{name LLVM2Lean.IR.Val.asInt_int}`Val.asInt_int` states that reading an integer value at its own
width returns that value, `Val.asInt w (.int w x) = pure x`, so simplification removes the check
before it becomes a goal. A proof that knows each operand as an integer of its width meets no width
check, which is why the semantics did not need intrinsic typing for the sake of proofs.

# Constants
%%%
tag := "types-and-values-constants"
%%%

A constant is written in the text, but its value may depend on the run: the address of a global
exists only once memory is laid out. LLVM2Lean therefore keeps a constant as syntax,
{name LLVM2Lean.IR.Const}`Const`, and evaluates it each time an instruction reads it, in the
semantics' monad, with {name LLVM2Lean.IR.Const.eval}`Const.eval`.

LangRef's simple and complex constants are literals (LangRef `c46feed`, "Simple Constants",
"Complex Constants"): integer constants of any width and byte constants, `true` and `false`, `null`,
`zeroinitializer`, structure, array and vector literals, the strings `c"…"` as arrays of `i8`, and
`splat`, the vector whose lanes are all one constant. `zeroinitializer` of any type has zero bits at
every integer leaf and the null pointer at every pointer leaf. A floating-point literal is
elaborated to the bits that LLVM's parser gives it
({ref "front-end-floating-point-literals"}[Floating-point literals]). `poison` and `undef` have
sections of their own later in this chapter.

The address of a global variable, a function or a declaration (LangRef `c46feed`, "Global Variable
and Function Addresses") is the address of a _block_, the memory allocation that holds it
({ref "memory-blocks"}[Blocks]), not to be confused with a basic block. Where each block lies is an
internal choice of FVM, a value read from the internal oracle
({ref "effects-layer-internal-choices-and-environment-answers" (remote := "fvm")}[FVM's manual,
"Internal choices and environment answers"]), made once when the module is initialised; a constant
reads the addresses so fixed. A theorem about a run quantifies over the oracle, so it holds under
every layout ({ref "pointers-block-addresses-as-internal-choices"}[Block addresses as internal
choices]).

A constant expression is evaluated with the code that the instructions use: the integer operations
of `Val`, the conversions and `getelementptr`. A constant folded from an instruction and the
instruction itself therefore agree by construction, and each operation has one semantics wherever
it occurs. {ref "types-and-values-constant-expressions"}[Constant expressions] says which
expressions the front end keeps.

# Poison
%%%
tag := "types-and-values-poison"
%%%

Poison is a value, not an outcome: an operation that receives poison gives poison, and the run goes
on. Most instructions behave so (LangRef `c46feed`, "Poison Values"), and LLVM2Lean builds them
from lifts. {name LLVM2Lean.IR.PVal.lift2}`PVal.lift2 f` applies `f` to two defined operands and
gives poison when either operand is poison, so an operation built by a lift propagates poison by
construction, whatever `f` computes on defined bits.

Instructions also create poison. A poison-generating flag, such as `nsw` on `add` or `exact` on
`udiv`, makes the result poison when a condition on the defined operands holds, here a signed
overflow or a nonzero remainder. The condition is computed inside the lifted function, whose result
is itself poison or bits, so a flagged instruction still propagates poison from its operands. Every
integer flag has this shape.

Some operand positions do not tolerate poison. LangRef's rule is that "immediate undefined behavior
occurs if a poison value is used as an instruction operand that has any values that trigger
undefined behavior" (LangRef `c46feed`, "Poison Values"). The rule quantifies over the values that
poison may stand for, and LLVM2Lean states it so. A _concretisation_ of a value,
{name LLVM2Lean.IR.PVal.Concr}`PVal.Concr`, is a defined value that may replace it: a defined value
has only itself, poison has every value of its type. An integer division is undefined behaviour,
{name LLVM2Lean.IR.IBinOp.UB}`IBinOp.UB`, when some concretisations of its operands are: a divisor
that may be zero, or, for a signed division or remainder, a dividend that may be the least integer
of its width with a divisor that may be -1.

Two cases follow from the criterion. A poison divisor is undefined behaviour, since it may be zero;
LangRef lists this position. A poison dividend of `sdiv` by -1 is undefined behaviour too, although
LangRef's list does not name it, since the dividend may be the least integer, whose quotient by -1
overflows; the rule is explained with its instruction
({ref "operations-signed-division-of-a-poison-dividend"}[Signed division of a poison dividend]).

The condition of `br`, the value of `switch` and the address of `indirectbr` follow a rule of their
own. Every value of an `i1` is a valid condition, so the criterion alone would make a branch on
poison defined; LangRef states it for each of these instructions instead, and the semantics makes
any poison there undefined behaviour. The check is still antitone in the sense of
{ref "types-and-values-refinement-of-values"}[Refinement of values]: an operand that is poison after
refinement was poison before.

*Example.* Three divisions show that the criterion depends on the values poison may take, not on
poison alone. The checks run the interpreter's test of the criterion, which is proved equivalent to
it, and the operation itself, whose first argument `({} : IFlags)` is the empty set of flags:

```lean -show
namespace LLVM2LeanManual.TypesAndValues
open LLVM2Lean.IR
```

```lean
-- `udiv i32 7, poison`: the divisor may be 0.
#guard IBinOp.udiv.ubDec (.val 7 : PVal 32) .poison
-- `sdiv i32 poison, -1`: the dividend may be the least `i32`.
#guard IBinOp.sdiv.ubDec (.poison : PVal 32) (.val (-1))
-- `sdiv i32 poison, 2`: no value of the dividend is UB; the result is poison.
#guard !IBinOp.sdiv.ubDec (.poison : PVal 32) (.val 2)
#guard IBinOp.sdiv.eval ({} : IFlags) (.poison : PVal 32) (.val 2) == .poison
```

The second and third divisions differ only in the divisor, a defined value in both; what decides
is whether some value of the poison dividend makes the division undefined.

`select` is LLVM's notable exception to the propagation of poison (LangRef `c46feed`, "Poison
Values"; UndefinedBehavior.md at `c46feed`, "Propagation of Poison Through Select"). A poison
condition gives the poison value of the arms' type; otherwise the result is the chosen arm, even
when the other arm is poison. The rule is written once for arms of any type, so a vector or an
aggregate selected as a whole follows it too. The instruction itself, with a vector condition, is
in {ref "conversions-select"}[`select`].

# Refinement of values
%%%
tag := "types-and-values-refinement-of-values"
%%%

Refinement is the order of the chapter's opening. An integer value `a` is _refined_ by `b`, written
`a ⊑ b`, when `b` may replace `a`: `a` is poison, or `a` equals `b`. LangRef gives this freedom:
"It is correct to replace a poison value with an undef value or any value of the type" (LangRef
`c46feed`, "Poison Values"). Poison is at the bottom, and two different defined values are
unrelated.

{name LLVM2Lean.IR.Val.Refines}`Val.Refines` extends the order to dynamic values leaf by leaf.
Integer leaves are related by that order, pointers as poison or equal, and vectors and aggregates
element by element. A value of a byte type is related bit by bit: a poison bit is below any bit, a
pointer fragment or an unspecified byte only below itself, and a data byte is below one of them only
when all its bits are poison.

The order lets the semantics give a less defined value where LangRef leaves a value open, as it
does when it reads `undef` as poison. That is sound for an operation when two facts hold. It is
_monotone_: refining its operands refines its result. Its check for undefined behaviour is
_antitone_: if refined operands are undefined behaviour, so were the original ones. Then the
operation on the less defined value is undefined behaviour whenever it is on the more defined one,
and otherwise gives a less defined result. `freeze` is another case, since it picks one of several
defined values rather than a less defined one; {ref "types-and-values-freeze"}[Freeze] gives its
fact.

Monotonicity comes from the lifts of {ref "types-and-values-poison"}[Poison]. A lifted function is
monotone whatever it computes on defined bits, by one proof for all of them: the only way to refine
an operand is to replace poison, and the lift gives poison for poison. Antitonicity comes from the
criterion over concretisations. Refining a value shrinks its set of concretisations, so a refined
divisor that may be zero was one that may be zero before
({name LLVM2Lean.IR.IBinOp.UB_anti}`IBinOp.UB_anti`).

{name LLVM2Lean.IR.IBinOp.ubDec_or_refines}`IBinOp.ubDec_or_refines` combines the two for one step
of an integer operation. For source operands refined to target operands, either the source step is
undefined behaviour, and then the target may do anything, or neither step is, and the target's
result refines the source's.

*Example.* Two steps, each with a source operand that the target refines:

```lean
-- Source `sdiv i32 poison, 2`, target `sdiv i32 7, 2`: neither step is UB, and the
-- source's result, poison, is refined by the target's, 3.
#guard !IBinOp.sdiv.ubDec (.poison : PVal 32) (.val 2)
#guard !IBinOp.sdiv.ubDec (.val 7 : PVal 32) (.val 2)
#guard decide (PVal.Refines (IBinOp.sdiv.eval ({} : IFlags) (.poison : PVal 32) (.val 2))
  (IBinOp.sdiv.eval ({} : IFlags) (.val 7) (.val 2)))
#guard IBinOp.sdiv.eval ({} : IFlags) (.val 7 : PVal 32) (.val 2) == .val 3
-- Source `udiv i32 7, poison`, target `udiv i32 7, 1`: the source step is UB, so the
-- target's defined step is allowed.
#guard IBinOp.udiv.ubDec (.val 7 : PVal 32) .poison
#guard !IBinOp.udiv.ubDec (.val 7 : PVal 32) (.val 1)
```

In the second step the target is defined where the source is not: refinement lets a target remove
undefined behaviour, never add it.

A statement of the same shape, which also lets both steps end in the same `illFormed`, is proved for
the steps on dynamic values, scalars and vectors alike: integer arithmetic, integer comparisons and
integer conversions, `select` and the condition of a branch. The memory's own operations, a load or
a store at a scalar type, `free`, `memcpy` and `memset`, have it too, under a relation of the two
runs' memories that maps the source's blocks to the target's. For the integer intrinsics and for
the extraction and insertion of a vector's lanes, monotonicity alone is proved. The other
operations, floating point, pointers, other memory accesses and calls among them, have no such
lemma: where a program applies one to a value read from `undef`, the argument of
{ref "types-and-values-undef"}[Undef] has no proof behind it. The statement is preserved by
sequencing, as FVM's refinement is
({ref "choice-layer-refinement-through-bind" (remote := "fvm")}[FVM's manual, "Refinement through
bind"]), so it extends from one operation to a step built from several.

Program refinement builds on this order: it relates the results of a target program's runs to a
source program's by it, extended to pointers into blocks that the two programs number differently
({ref "refinement"}[Refinement]). These two facts make each of the semantics' choices of a less
defined value sound inside such a proof; {ref "types-and-values-freeze"}[Freeze] gives the fact
that does the same for `freeze`'s choices on integer leaves.

# Undef
%%%
tag := "types-and-values-undef"
%%%

`undef` represents any value of its type, and each use of an instruction that depends on it may
observe a different value (UndefinedBehavior.md at `c46feed`, "Undef Values"). LLVM2Lean reads it
as poison, which is below every value it may take. The front end keeps `undef` as a constant of
its own, because LLVM's parser folds constant expressions over `undef` differently from those over
poison: `xor undef, undef` folds to 0, for instance
({ref "front-end-constants-folded-as-llparser-folds-them"}[Constants folded as LLParser folds
them]). The semantics then evaluates `undef` of any type to poison of that type
({name LLVM2Lean.IR.Const.eval_undef}`Const.eval_undef`).

The reading is sound for a proof that a program has no undefined behaviour wherever the operations
respect the order, which the semantics proves for the operations listed in
{ref "types-and-values-refinement-of-values"}[Refinement of values]. On such an operation, poison
is undefined behaviour whenever some value of the `undef` is, and otherwise gives a result refined
by its result on each of those values. A program proved free of undefined behaviour with `undef`
read as poison is therefore free of it, operation by operation for those operations, whatever
values its `undef`s take.

The reading adds behaviours that LLVM does not have, undefined behaviour included. Why LLVM2Lean
chose the reading nonetheless, what it costs, and the evidence are in
{ref "readings-undef-read-as-poison"}[`undef` read as poison].

# Freeze
%%%
tag := "types-and-values-freeze"
%%%

`freeze` stops poison: it returns its operand with every poison leaf replaced by a value of the
leaf's type (LangRef `c46feed`, "'freeze' Instruction"). The value is arbitrary but fixed: every use
of one `freeze`'s result sees the same value, and two `freeze`s may choose differently. LLVM2Lean
draws each replacement from the internal oracle, as an internal choice of FVM. The interpreter runs
at one oracle, and a theorem holds at every oracle, so for every value a `freeze` may give
({ref "effects-layer-the-machine-at-every-oracle" (remote := "fvm")}[FVM's manual, "The machine at
every oracle"]).

The step of `freeze` draws one internal choice per scalar leaf and per byte of a byte value, in
order, and hands the answers to {name LLVM2Lean.IR.Val.freezeWith}`Val.freezeWith` as a _freeze
choice function_ (`FreezeChoice`), from a position and a width to bits. An integer leaf that is
poison takes the answer at its position, truncated to its width. A poison pointer becomes the
address read there, without provenance: LLVM2Lean's reading of LangRef's "non-dereferenceable
pointer" (LangRef `c46feed`, "'freeze' Instruction"; {ref "pointers"}[Pointers]). A value of a byte
type takes one position per byte and replaces only that byte's poison bits, since LangRef freezes
byte values bit by bit. Vectors and aggregates are frozen element by element. The result is well
defined, as LangRef requires (LangRef `c46feed`, "Well-Defined Values"): it has no poison leaf and
no poison bit.

A leaf takes its position whether or not it is poison. The positions that a `freeze` reads therefore
depend only on the shape of its operand, never on which of its leaves are poison:
{name LLVM2Lean.IR.Val.freezeWith_next}`Val.freezeWith_next` states that a `freeze` from position
`k` ends at `k` plus the number of positions it reads, one per scalar leaf and per byte. The reason
is refinement. When a source program freezes a poison value where the target program freezes a
defined one, both read the same positions, so the counters of the two runs' oracles, the next
position each will read, stay in step after the `freeze`
({ref "effects-layer-reading-an-oracle-by-index" (remote := "fvm")}[FVM's manual, "Reading an oracle
by index"]), and a proof can match the two runs step by step.

*Example.* A `freeze` of the vector `<i8 poison, i8 7>` from position 3 reads positions 3 and 4,
although only the first lane is poison. The choice function here answers `100 + k` at position `k`:

```lean
def answers : FreezeChoice := fun k w => BitVec.ofNat w (100 + k)

-- `freeze <2 x i8> <i8 poison, i8 7>`, from position 3: the result, then the next position.
#guard Val.freezeWith answers 3 (.vec [.int 8 .poison, .int 8 (.val 7)])
  == (.vec [.int 8 (.val 103), .int 8 (.val 7)], 5)
```

The defined lane keeps its value 7 and still takes position 4, so the next choice reads 5.

The legal results of a `freeze` form a relation, {name LLVM2Lean.IR.Val.FreezeRel}`Val.FreezeRel`:
a defined leaf unchanged, any value for a poison integer leaf, any address without provenance for a
poison pointer, and any bits in place of a byte's poison bits.
`Val.freezeWith` is sound and complete for it: every choice
function gives a legal result, and every legal result comes from some choice function.

On an integer leaf the relation is antitone: refining the operand only removes legal results, so
whatever the target's `freeze` gives, the source's can give too. On a pointer leaf it is not. A
source's poison pointer freezes only to an address without provenance, while a target's pointer with
provenance is kept as it is, so the two results are unrelated by the order, and a refinement in
which the target has a pointer with provenance where the source has poison cannot be carried through
a `freeze`. For byte values the fact is not proved.

# Special constants
%%%
tag := "types-and-values-special-constants"
%%%

LangRef describes four kinds of constants that concern code, linking and the target rather than
data. `blockaddress(@f, %bb)`, the address of a basic block (LangRef `c46feed`, "Addresses of Basic
Blocks"), is modelled: its value, a _label address_, is what `indirectbr` jumps to
({ref "operations-block-addresses-and-indirectbr"}[Label addresses and `indirectbr`]), and the
semantics gives each such label a memory block of its own, placed like any other. Its bits are not
observable: LangRef lets a label address be passed around, through `ptrtoint` too, as long as its
bits are not inspected; the semantics does not give those bits, so a `ptrtoint` of it ends the run
in `unsupported` ({ref "readings-inspecting-a-label-address"}[Inspecting a label address]).

The other three are refused by the front end. `dso_local_equivalent` and `no_cfi` (LangRef
`c46feed`, "DSO Local Equivalent", "No CFI") name stand-ins for a function: one always defined in
the module's own linkage unit, possibly a stub that calls it, and the function's own body in place
of its entry in a control-flow integrity jump table. Both concern linking and code layout, which
the semantics of a module does not model. Pointer authentication constants, `ptrauth` (LangRef
`c46feed`, "Pointer Authentication Constants"), are signed pointers of targets that authenticate
pointers, which neither of LLVM2Lean's targets does.

# Constant expressions
%%%
tag := "types-and-values-constant-expressions"
%%%

A constant expression applies an instruction to constants (LangRef `c46feed`, "Constant
Expressions"). At `c46feed` the instructions allowed are `trunc`, `ptrtoint`, `ptrtoaddr`,
`inttoptr`, `bitcast`, `addrspacecast`, `getelementptr`, `extractelement`, `insertelement`,
`shufflevector`, `add`, `sub` and `xor`. LLVM's parser folds many of them as it reads the text, and
the module that LLVM runs holds the folded constant, so the front end folds them in the same way
({ref "front-end-constants-folded-as-llparser-folds-them"}[Constants folded as LLParser folds
them]). A fold may drop a flag or turn a poison operand into a defined value, so folding as LLVM
does is part of what the module means.

What the fold leaves is kept as an expression of {name LLVM2Lean.IR.Const}`Const`: an integer
operation, a conversion or a `getelementptr` over constants. It is evaluated with the instructions'
own code ({ref "types-and-values-constants"}[Constants]), so a constant expression and the
instruction it names have one semantics. Two of them carry more than a value. A constant `inttoptr`
looks, in the constant it converts, for the pointer whose address the integer was computed from,
which the pointer it makes may then use ({ref "pointers"}[Pointers]). A constant `getelementptr`
with `inrange(S, E)` limits the accesses through any pointer derived from its result to the bytes at
offsets from `S` up to, not including, `E` from it: the pointers carry that window as a _root_, a
tag a pointer carries, naming what it is based on
({ref "pointers-roots-what-a-pointer-is-based-on"}[Roots: what a pointer is based on]).

The front end refuses a vector `getelementptr`, a vector `add`, `sub` or `xor`, and the constant
`extractelement`, `insertelement` and `shufflevector`. A constant `addrspacecast` between two
spaces of the target changes a pointer's address space as the instruction does, the subject of
{ref "modules-addrspacecast-and-accesses-through-a-space"}[Addrspacecast and accesses through a
space].

# Inline assembler expressions
%%%
tag := "types-and-values-inline-assembler-expressions"
%%%

An inline assembler expression is code in the target's instruction set, called from LLVM IR as a
function (LangRef `c46feed`, "Inline Assembler Expressions"). A semantics of LLVM IR cannot run it,
so the front end refuses a call to one, with one exception: an empty barrier such as
`call void asm sideeffect "", "~{memory}"()`, which GCC's `asm volatile ("" ::: "memory")` compiles
to. Its template is empty, it has no operand and no result, and its constraints, if any, are only
clobbers, so it executes no instruction; the clobbers only stop the optimiser from moving memory
accesses across it.

Such a barrier is accepted with or without `sideeffect`. Without it, the call is dropped. With it,
LLVM treats the call as having effects it cannot see, and LLVM2Lean runs it as the step of the
intrinsic `llvm.sideeffect`. That step emits an event
({ref "bases-events-histories-and-streams" (remote := "fvm")}[FVM's manual, "Events, histories and
streams"]), so a loop around it does not diverge silently, running forever without one
({ref "bases-four-divergence-postconditions" (remote := "fvm")}[FVM's manual, "Four divergence
postconditions"]), which `mustprogress` makes undefined
({ref "progress-loops-that-owe-progress"}[Loops that owe progress]).

A few templates that a compiler emits verbatim are read as calls of a function the semantics
models. A table in the front end lists them: each row reads a template and a constraint string,
and gives the call's types and the callee the call becomes. The front end rewrites each `call` of
a listed template into a direct call of that callee before it reads the module, so the rest of the
semantics sees an ordinary call. Each row is a reading of machine code that nothing checks, so
`llvm2lean-run --assumptions` lists it as the assumption `asm-template:<row>`. There are three rows:

- TinyGo's `setjmp` on x86-64, one exact template and constraint string, becomes a call of
  `llvm2lean.asm.tinygo_setjmp`, a `setjmp` primitive whose register area is the 8 bytes at offset 8
  of the defer frame, where the template stores its resume address;
- TinyGo v0.45.0's `setjmp` on x86-64, whose template also stores `rbp` at offset 16 and no longer
  clobbers it, becomes a call of `llvm2lean.asm.tinygo_setjmp_rbp`, a `setjmp` primitive whose
  register area is the 16 bytes at offset 8 (the resume address and the frame pointer). TinyGo's
  `tinygo_longjmp` is one primitive for both: it reads the first 8 bytes of the area and, where the buffer's block holds them, the 8 more, both
  by the same checked read under the same limits, then the landing compares the bytes the record
  kept with the jump's, so a module of the first template runs as before (`asm-template:tinygo-setjmp` and
  `asm-template:tinygo-setjmp-rbp`);
- x86-64 Linux's `syscall` instruction, in every spelling of its register convention that TinyGo
  and musl emit (the number in `rax`, the arguments in a prefix of `rdi`, `rsi`, `rdx`, `r10`, `r8`
  and `r9`, the result in `rax`, `rcx` and `r11` clobbered), becomes the intrinsic `syscall`, the
  raw entry of the system calls ({ref "library-system-calls-by-number"}[System calls by number]).
  The call must be `sideeffect`, since LLVM may delete or merge it otherwise, and all its operands
  and its result `i64`; whether it clobbers `~{memory}` goes with it
  (`asm-template:syscall`).

A template that no row reads, or a listed one at other types or flags, is still refused.

# Coverage and readings
%%%
tag := "types-and-values-coverage-and-readings"
%%%

The table gives the status of each construct of LangRef's "Type System" and "Constants", and of
the inline assembler expressions, in the status words of
{ref "semantics-runs-and-outcomes"}[Runs and outcomes].

:::table +header
*
  * construct
  * status
*
  * `void`, `iN`, the floating-point formats but `ppc_fp128` and `x86_fp80`, `ptr addrspace(N)`
    in the target's spaces, fixed-length vectors, arrays, structures
  * modelled ({ref "types-and-values-types"}[Types])
*
  * `bN` with `N` a multiple of 8
  * modelled; other widths and vectors of `bN` refused; some uses `unsupported`
    ({ref "types-and-values-byte-types-at-whole-bytes-only"}[Byte types at whole bytes only])
*
  * `x86_fp80`
  * on x86-64, modelled as data, its arithmetic refused ({ref "floating-point"}[Floating point]);
    refused on `nvptx64`
*
  * opaque structures, `label`, `token` and `metadata` as values, `x86_amx`, target extension
    types, scalable vectors, `ppc_fp128`
  * refused
*
  * poison, poison-generating flags, positions where poison is undefined behaviour, `select`'s
    rule, `freeze`
  * modelled
*
  * `undef`
  * modelled as poison, a reading
*
  * simple and complex constants but `none` and metadata nodes, `zeroinitializer`, `splat`,
    addresses of globals and functions
  * modelled
*
  * constant `trunc`, `ptrtoint`, `ptrtoaddr`, `inttoptr`, `bitcast`, `addrspacecast`,
    `getelementptr`; `add`, `sub`, `xor` on integers
  * modelled, folded first as LLVM's parser folds them
*
  * vector `getelementptr`; vector `add`, `sub`, `xor`; constant `extractelement`,
    `insertelement`, `shufflevector`; `none` and metadata nodes as constants
  * refused
*
  * `blockaddress`
  * modelled; a `ptrtoint` of it `unsupported`
*
  * `dso_local_equivalent`, `no_cfi`, `ptrauth`
  * refused
*
  * inline assembler expressions
  * refused, except empty barriers
:::

Some uses of modelled constructs are refused for reasons that belong to other chapters: a
`ptrtoint` or `ptrtoaddr` of a pointer outside address space 0
({ref "modules-addrspacecast-and-accesses-through-a-space"}[Addrspacecast and accesses through a
space]), and an integer type that the data layout aligns differently
({ref "modules-the-data-layout"}[The data layout]).

The chapter's readings of LangRef:

- `undef` is read as poison ({ref "types-and-values-undef"}[Undef]); its reasons and evidence are
  in {ref "readings-undef-read-as-poison"}[`undef` read as poison].
- Poison in an operand is undefined behaviour when some value it may stand for is, which makes a
  poison dividend of `sdiv` by -1 undefined ({ref "types-and-values-poison"}[Poison]).
- `freeze` of a poison pointer gives an address without provenance, LLVM2Lean's reading of
  LangRef's "non-dereferenceable pointer" ({ref "types-and-values-freeze"}[Freeze]).

```lean -show
end LLVM2LeanManual.TypesAndValues
```
