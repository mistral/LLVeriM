import VersoManual
import LLVM2Lean

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

set_option pp.rawOnError true
-- The repository wraps Lean at 100 columns; Verso warns from 60 by default.
set_option verso.code.warnLineLength 100

#doc (Manual) "Terminators and value operations" =>
%%%
tag := "operations"
%%%

LangRef's instruction reference opens with seven groups of instructions that either end a basic
block or compute a value from values: the terminators, the unary, binary and bitwise binary
operations, the byte operations, and the vector and aggregate operations (LangRef `c46feed`,
"Instruction Reference"). For each instruction LangRef says which operands give a result, which
give _poison_, a value that stands for an error not yet observed, and which are undefined behaviour
at once: a zero divisor, a branch on poison, a jump to a label the instruction does not list. This
chapter explains how LLVM2Lean states each of these cases exactly, at every width and for vectors.

The central idea is to keep two things apart. Each integer, vector and aggregate operation is a
total _value function_ on operands that may be poison: it passes poison on, and adds the poison that
its flags and its operands' ranges call for. The few operations that can be undefined, among the
integer ones division and remainder, have besides a _criterion_ of undefined behaviour. It is
LangRef's rule, stated as written: the operation is undefined when some value that a poison operand
may stand for makes it so. The instruction's step checks the criterion first and takes the value
only when the criterion does not hold ({ref "instructions-the-instruction-step"}[The instruction
step]). A vector runs the same table lane by lane, and a branch reads its condition, where poison is
undefined behaviour, then jumps.

The sections follow LangRef's order of the groups. The chapter does not explain poison itself, nor
the order on values under which the operations are monotone: both are the subject of
{ref "types-and-values"}[Types and values]. The floating-point instructions of the unary and
binary groups are listed here, and their rules are those of {ref "floating-point"}[Floating point].

```lean -show
namespace LLVM2LeanManual.Operations
open LLVM2Lean LLVM2Lean.IR LLVM2Lean.Frontend FVM

/-- How a run of `main` in the module `src` ends at the oracles `o`: its integer result, `ub`,
`unsupported`, or `refused` when the front end, its checker included, refuses the module. -/
def runOutcome (src : String) (o : Orc := Orc.zero) : String :=
  match elaborateText src with
  | .error _ => "refused"
  | .ok m =>
    match m.wf, m.funcs.findIdx? (·.name == "main") with
    | .ok (), some f =>
      match runAt {} m f [] o with
      | .ret _ (.ok (.ret (.int _ (.val x))), _) => s!"ret {x.toNat}"
      | .ret _ (.error (.ub _), _) => "ub"
      | .ret _ (.error (.unsupported _), _) => "unsupported"
      | .ret _ _ => "other"
      | .div _ => "diverges"
    | _, _ => "refused"
```

# Terminators
%%%
tag := "operations-terminators"
%%%

A terminator ends its basic block: it chooses the basic block that runs next, or it ends or
suspends the frame ({ref "machine-layer-frame-semantics" (remote := "fvm")}[FVM's frame
semantics]). LLVM2Lean represents the terminators of the fragment by one type,
{name LLVM2Lean.IR.Term}`Term`. A terminator is a step of the frame rather than of an instruction:
the frame's step runs it once the position in the basic block has passed the last instruction. A
jump is one step that binds the target's parameters, which its `phi`s became
({ref "conversions-phi"}[phi]), and enters the target at its first instruction, never in the
middle, as FVM asks of a frame semantics
({ref "semantics-a-jump-enters-its-block-at-the-start"}[A jump enters its basic block at the
start]).

`br` jumps unconditionally, or on an `i1` condition. `switch` looks its `iN` value up in its table
of cases and takes the default target when no case matches (LangRef `c46feed`, "`switch`
Instruction"). Both read their operand through
{name LLVM2Lean.IR.Val.asCond}`Val.asCond`, where a poison operand is undefined behaviour (LangRef
`c46feed`, "`br` Instruction": "If 'cond' is poison or undef, this instruction has undefined
behavior", and the same for the value of a `switch`). A branch is where a program's control depends
on a value, and there is no poison target to jump to, so poison cannot pass on as it does through
arithmetic. `switch` takes one step, however long its table: it is one lookup, not a chain of
comparisons. A table with two equal cases is invalid IR, and the checker refuses it.

LangRef makes a branch on `undef` undefined behaviour too. LLVM2Lean reads every `undef` as poison
({ref "types-and-values-undef"}[Undef]), so a branch on an `undef` operand is undefined behaviour in
both, and one on a value that LLVM makes defined out of an `undef` is undefined behaviour here only
({ref "readings-undef-read-as-poison"}[`undef` read as poison]).

`unreachable` is undefined behaviour. LangRef gives it "no defined semantics" and says that it tells
the optimiser that the point is not reached (LangRef `c46feed`, "`unreachable` Instruction"). A
semantics can only read this as undefined behaviour, the outcome that stands for every behaviour
({ref "choice-layer-outcomes-read-as-any-behaviour" (remote := "fvm")}[FVM's manual, "Outcomes read
as any behaviour"]), since only then may a compiler assume that a run never gets there.

The other terminators end or suspend the frame and belong to {ref "calls"}[Calls]: `ret` ends the
frame with its value, if any ({ref "calls-how-a-frame-ends-return-or-unwind"}[How a frame ends:
return or unwind]), `invoke` calls a function and continues at one of two basic blocks, as the
callee returns or unwinds, and `resume` goes on unwinding. The front end refuses `callbr`, which
jumps out of inline assembly (C's `asm goto`), whose meaning is the target machine's. It also
refuses the instructions of Windows exception handling, `catchswitch`, `catchret` and `cleanupret`,
with the `catchpad` and `cleanuppad` instructions that go with them (LangRef `c46feed`, "`callbr`
Instruction", "`catchswitch` Instruction", "`catchret` Instruction", "`cleanupret` Instruction",
"`catchpad` Instruction", "`cleanuppad` Instruction"). The semantics has two targets, x86-64 Linux
and, in the GPU mode, `nvptx64` ({ref "modules-the-one-supported-target"}[The two targets]), and
it models exceptions through `landingpad` ({ref "calls"}[Calls]).

## Label addresses and `indirectbr`
%%%
tag := "operations-block-addresses-and-indirectbr"
%%%

`indirectbr` jumps through a pointer: its operand holds the address of a basic block of the running
function, and the instruction lists every label that it may reach. The address of a basic block is
the constant `blockaddress(@f, %b)` (LangRef `c46feed`, "Addresses of Basic Blocks"), and this
manual calls it a _label address_. LLVM2Lean gives each label a block of memory of its own, of size
zero. A label address is then a pointer like any other, a block and an offset, and it moves through
memory, `select` and `phi` as pointers do, with no new kind of value. Where the label's block lies
is an internal choice, drawn among the places a layout allows, so a proof holds for every placement
({ref "pointers-block-addresses-as-internal-choices"}[Block addresses as internal choices]).

The step jumps when its operand designates a label of the running function that the list names:
a label address with its label's provenance, or a pointer without provenance at the label's
address. LangRef makes two of the other cases undefined behaviour: a poison or `undef` address, and
a label the list does not name, "otherwise this instruction has undefined behavior", which covers
another function's labels (LangRef `c46feed`, "`indirectbr` Instruction"). LLVM2Lean makes a
pointer that designates no label undefined too, such as a pointer into data or an address where no
label lies; where two blocks of code share the address, the target is not determined, and the run
ends in `unsupported`.

The pointer without provenance is a reading. LangRef requires the address to be "derived from a
blockaddress constant", and lets `ptrtoint` and arithmetic carry it "so long as the original value
is reconstituted before the `indirectbr` instruction". A pointer without provenance is an address
made from an integer or from bits, as `inttoptr` makes one. LLVM's interpreter llubi finds the
target by the address alone, and no pass acts otherwise, so the semantics does the same. The round
trip LangRef describes does not reach the jump, though: the `ptrtoint` that starts it is
`unsupported` ({ref "readings-inspecting-a-label-address"}[Inspecting a label address]).

The list keeps the control-flow graph static, as LLVM's analyses need, and the checker uses it in
the same way: each listed label is an edge of the instruction, checked as an edge of a `switch` is.
The front end drops the code of an unreachable basic block and keeps its label if its address is
taken ({ref "front-end-unreachable-blocks"}[Unreachable blocks]). A jump to such a label is
undefined behaviour as an unlisted one is, since a label that a reachable `indirectbr` lists is
reachable. The front end also refuses an `indirectbr` through a pointer of an address space other
than 0: the labels of both targets have their addresses in space 0, so such a pointer holds none.

A label address has one other defined use: a comparison with null, which it never equals. LangRef
says that it "only has defined behavior when used as an operand to the 'indirectbr' or for
comparisons against null", so LLVM2Lean makes the comparison of a label address with any pointer
other than null undefined behaviour, a poison pointer included
({name LLVM2Lean.IR.labelCmpUB}`labelCmpUB`). So is the comparison of a pointer `getelementptr`
computes from a label address, at any offset into the label's block: LangRef gives it no other
use, and LLVM's optimiser rewrites it to a comparison of the label addresses. LLVM relies on the
rule: it may merge the addresses of unreachable basic blocks into one constant, after which two
different labels compare equal. The comparison of other pointers is explained in
{ref "conversions-comparing-pointers-with-icmp"}[Comparing pointers with icmp].

A label address's bits are not given. LangRef lets `ptrtoint` and arithmetic carry them "as long as
the bits are not inspected", so inspecting them is UB by its list of defined uses, and the
semantics does not follow the bits to what inspects them. A `ptrtoint` or `ptrtoaddr` of a label
address, `llvm.ptrmask` of one, and a load, `bitcast` or `bitextract` of its bytes as an integer
end the run in `unsupported`, the round trip to `indirectbr` included
({ref "readings-inspecting-a-label-address"}[Inspecting a label address]).

*Example.* The list decides. `runOutcome`, the helper that most whole-program examples of this
part use, runs `main` at the oracles it is given, by default the zero oracles
({ref "semantics-oracles"}[Oracles]), and gives `ret n` for an integer result `n` or the name of
the outcome, such as `ub` or `unsupported`; in this chapter, `refused` means that the front end,
its checker included, refuses the module. In this function `%t` is always true, so the run goes to
`%go`, where the `select` picks the address of `%b`; the branch's other edge keeps `%b` reachable
whatever the list says. With `%b` in the list the run returns 2, and without it the jump is
undefined behaviour:

```lean
def ibr (targets : String) : String := s!"
define i32 @main() \{
entry:
  %c = add i32 0, 1
  %t = icmp eq i32 %c, 1
  br i1 %t, label %go, label %b
go:
  %p = select i1 %t, ptr blockaddress(@main, %b), ptr blockaddress(@main, %a)
  indirectbr ptr %p, [{targets}]
a:
  ret i32 1
b:
  ret i32 2
}"
#guard runOutcome (ibr "label %a, label %b") == "ret 2"
#guard runOutcome (ibr "label %a") == "ub"
```

Notice that the module is accepted in both forms, since the list need not name every label whose
address is taken; the undefined behaviour is the run's, when the address meets a list without its
label.

# Unary and binary operations
%%%
tag := "operations-unary-and-binary-operations"
%%%

LangRef's integer binary operations, `add`, `sub`, `mul`, `udiv`, `sdiv`, `urem` and `srem`, and
its bitwise ones, `shl`, `lshr`, `ashr`, `and`, `or` and `xor`, are the cases of one type in
LLVM2Lean, and an instruction carries one of them with a set of flags
({ref "instructions-operation-vocabularies"}[Operation vocabularies]; LangRef `c46feed`, "`add`
Instruction", "`sub` Instruction", "`mul` Instruction"). Four definitions give their
meaning, on integers of one width that may be poison ({ref "types-and-values-poison"}[Poison]):

- the value function {name LLVM2Lean.IR.IBinOp.eval}`IBinOp.eval`, total, which gives poison for a
  poison operand, for a shift amount of the width or more, and when the condition of a flag fails;
- the criterion of undefined behaviour, a proposition that
  {ref "operations-division-and-remainder"}[Division and remainder] states;
- its executable check, {name LLVM2Lean.IR.IBinOp.ubDec}`IBinOp.ubDec`, which the interpreter runs;
- the step, {name LLVM2Lean.IR.IBinOp.run}`IBinOp.run`, which runs the check and takes the value
  only when the check fails.

Keeping the value apart from the undefined behaviour is what keeps the proofs about the table
short. Every value function lifts a function on bits so that it passes poison on, so one lemma
makes them all monotone: a more defined operand gives a more defined result
({ref "types-and-values-refinement-of-values"}[Refinement of values]). Every criterion asks whether
some value the operands may stand for is undefined, so it holds no more often of more defined
operands, by its form. A step that took the value first would have to give `x / 0` a value; here
the value function gives it the total convention of Lean's bit vectors, which the step never
returns.

Three cases at width 8 show poison, a value and undefined behaviour. `add nsw i8 127, 1` overflows
as a signed number, so the `nsw` flag makes it poison; without the flag it wraps to `-128`;
`udiv i8 7, 0` is undefined behaviour:

```lean
-- `PVal 8`: an `i8` that may be poison; `({} : IFlags)` and `{ nsw := true }`: the flags.
#guard IBinOp.add.eval { nsw := true } (.val 127 : PVal 8) (.val 1) == .poison
#guard IBinOp.add.eval ({} : IFlags) (.val 127 : PVal 8) (.val 1) == .val (-128)
#guard IBinOp.udiv.ubDec (.val 7 : PVal 8) (.val 0)
```

Notice that the flag changes the value only, and the division never gets a value: the step stops at
the check.

LangRef's one unary operation, `fneg`, and its floating-point binary operations, `fadd`, `fsub`,
`fmul`, `fdiv` and `frem` (LangRef `c46feed`, "`fneg` Instruction", "`fadd` Instruction", "`fsub`
Instruction", "`fmul` Instruction", "`fdiv` Instruction", "`frem` Instruction"), have the same
shape but one: poison from flags and no immediate undefined
behaviour, but a result chosen among those LangRef allows where it allows several (a NaN's bits),
not one value. `fneg` flips the sign bit; the five others compute the exact result and round it.
Their rules are shared by every floating-point instruction and explained once in
{ref "floating-point-floating-point-instructions"}[Floating-point instructions]; a `contract` flag
lets a multiplication and an addition be fused ({ref "floating-point-contractions"}[Contractions]).

LLVM2Lean runs them on scalars. The front end refuses them on vectors, as it refuses every
floating-point instruction on vectors, and refuses the five binary ones on `x86_fp80`, the x87
unit's format, which neither Lean's model of floating point nor the library it uses describes
({ref "floating-point-formats"}[Formats]). `fneg` on `x86_fp80` only flips a bit, and runs unless
it carries a flag that would need the value.

## Poison and UB of integer operations
%%%
tag := "operations-poison-and-ub-of-integer-operations"
%%%

One table gives, for each integer operation, the conditions under which its result is poison and
those under which it is undefined behaviour. A poison operand gives poison in every row where it is
not undefined behaviour, so the table lists only what defined operands do, and, for division and
remainder, what a poison operand adds. `INT_MIN` is the least signed value of the width, `w` the
width.

:::table +header
*
  * operation
  * poison from a flag
  * other poison
  * immediate undefined behaviour
*
  * `add`, `sub`, `mul`
  * `nsw`: signed overflow; `nuw`: unsigned overflow
  * none
  * none
*
  * `udiv`
  * `exact`: a non-zero remainder
  * none
  * the divisor may be `0`
*
  * `sdiv`
  * `exact`: a non-zero remainder
  * none
  * the divisor may be `0`; or the dividend may be `INT_MIN` and the divisor `-1`
*
  * `urem`
  * no flags
  * none
  * the divisor may be `0`
*
  * `srem`
  * no flags
  * none
  * the divisor may be `0`; or the dividend may be `INT_MIN` and the divisor `-1`
*
  * `shl`
  * `nuw`: shifting the result back does not give `x`; `nsw`: shifting it back arithmetically does
    not give `x`
  * the amount is at least `w`
  * none
*
  * `lshr`, `ashr`
  * `exact`: shifting the result back does not give `x`
  * the amount is at least `w`
  * none
*
  * `or`
  * `disjoint`: both operands have a one in the same position
  * none
  * none
*
  * `and`, `xor`
  * no flags
  * none
  * none
:::

Many instructions that fail give poison rather than undefined behaviour, "in order to facilitate
speculative execution" (LangRef `c46feed`, "Poison Values"): a compiler may then compute an
`add nsw` or a shift before it knows whether the program uses the result. Among the integer
operations, division and remainder are the exceptions, and the next section gives LangRef's rules
for them.

In the code, the two poison columns are one function,
{name LLVM2Lean.IR.IBinOp.poisonCond}`IBinOp.poisonCond`, and the last column, on defined operands,
is {name LLVM2Lean.IR.IBinOp.ubBits}`IBinOp.ubBits`; the criterion of the next section extends it
to poison operands.

The table is what a proof's side conditions come from, so it is checked twice. First against
llubi, LLVM's reference interpreter, at LLVM 23.1.6: every operation with each of its flag sets, on
operands that include the corner values and poison, at widths 1, 8, 32 and 64 on a full grid and at
5 and 128 on a sample. There is no disagreement on a value, on poison or on undefined behaviour;
these cases are part of 19,024 generated ones, comparisons, conversions and vectors included
({ref "fidelity-the-value-tables"}[The value tables]).

Then by proof. The executable check, which LLVM2Lean's own interpreter runs, is equal to the
criterion at every width and for every operation
({name LLVM2Lean.IR.IBinOp.ubDec_iff}`IBinOp.ubDec_iff`). So the last column holds at every width,
not only at the widths tested.

The rows of other instructions live with them:

- `icmp samesign` (operands of different signs), `trunc nuw` and `trunc nsw`, `zext nneg`:
  {ref "conversions-integer-conversions"}[Integer conversions] and
  {ref "conversions-comparisons"}[Comparisons];
- `select` on a poison condition: {ref "types-and-values-poison"}[Poison];
- `llvm.ctlz` and `llvm.cttz` on zero, `llvm.abs` on `INT_MIN`, under their poison flags:
  {ref "intrinsics-integer-intrinsics"}[Integer intrinsics];
- `br` and `switch` on poison: {ref "operations-terminators"}[Terminators];
- vectors: {ref "operations-integer-vectors-lane-by-lane"}[Integer vectors, lane by lane].

The memory instructions have their own table
({ref "instructions-ub-and-poison-of-each-memory-instruction"}[UB and poison of each memory
instruction]).

# Division and remainder
%%%
tag := "operations-division-and-remainder"
%%%

`udiv`, `sdiv`, `urem` and `srem` are LangRef's only integer operations with immediate undefined
behaviour. Division by zero is undefined for all four (LangRef `c46feed`, "`udiv` Instruction",
"`urem` Instruction"), and so is the signed overflow `INT_MIN / -1` for `sdiv` and `srem` (LangRef
`c46feed`, "`sdiv` Instruction", "`srem` Instruction": "Overflow also leads to undefined
behavior"). For `srem` the remainder, `0`, fits; the rule is there because it "lets srem be
implemented using instructions that return both the result of the division and the remainder",
and the quotient of that division does not fit.

An operand may be poison, and LangRef says how to read undefined behaviour then: "immediate
undefined behavior occurs if a poison value is used as an instruction operand that has any values
that trigger undefined behavior" (LangRef `c46feed`, "Poison Values"). LLVM2Lean states this rule
as it is written: {name LLVM2Lean.IR.IBinOp.UB}`IBinOp.UB` holds of an operation and two operands
when some value that the first may stand for and some value that the second may stand for are
undefined on bits, poison standing for every value of its width. Unfolded
({name LLVM2Lean.IR.IBinOp.UB_iff}`IBinOp.UB_iff`), it says: the operation is a division or
remainder and the divisor may be `0`, or the operation is `sdiv` or `srem`, the dividend may be
`INT_MIN` and the divisor may be `-1`.

Two consequences follow without a case of their own. A poison divisor is undefined behaviour for
all four operations, since it may be `0`
({name LLVM2Lean.IR.IBinOp.UB_poison_divisor}`IBinOp.UB_poison_divisor`), as LangRef's list of
operands where poison is undefined says. At width 1, `INT_MIN` and `-1` are the same bit, `1`, so
`sdiv i1 1, 1` is undefined behaviour, while `sdiv i1 0, 1` is `0`. The definition needs no case
for this width, since it compares bits, not numbers.

The flags add poison to a defined result: `udiv exact` is poison when the dividend is not a
multiple of the divisor, and `sdiv exact` when the result "would be rounded", in LangRef's words.
`urem` and `srem` take no flags.

## Signed division of a poison dividend
%%%
tag := "operations-signed-division-of-a-poison-dividend"
%%%

`sdiv` or `srem` with the divisor `-1` and a poison dividend is undefined behaviour; with a defined
divisor other than `0` and `-1`, a poison dividend gives poison. The rule follows from the
criterion of the previous section: a poison dividend may stand for `INT_MIN`, and `INT_MIN / -1`
is undefined. Its first half is a theorem at every width,
{name LLVM2Lean.IR.IBinOp.UB_poison_dividend_neg_one}`IBinOp.UB_poison_dividend_neg_one`.

The rule is easy to miss because the dividend is not on LangRef's list of operands where poison is
undefined behaviour. The list says "this includes (but is not limited to)", and the criterion
before it decides. A semantics that read the list as complete, and let a poison dividend pass on as
poison, would have less undefined behaviour than LLVM. A proof of safety in it would accept a
program whose dividend is poison and whose divisor is `-1`; but an optimiser may replace the poison
by `INT_MIN`, as poison allows, and the program then divides `INT_MIN` by `-1`.

For a proof of safety, more undefined behaviour than LLVM's is the sound direction, since a
program shown free of it is then free of LLVM's too; less is unsound. Alive2, the translation
validator that checks LLVM's optimisations against its own encoding of LangRef, reads the dividend
in the same way, and so does llubi.

Three cases show where the line falls. `srem i8 poison, -1` is undefined, since the dividend may be
`-128`; `srem i8 poison, 3` is poison, since no value of the dividend is undefined; and at width 1,
the divisor `1` is `-1`, so `sdiv i1 poison, 1` is undefined:

```lean
#guard IBinOp.srem.ubDec (.poison : PVal 8) (.val (-1))
#guard !IBinOp.srem.ubDec (.poison : PVal 8) (.val 3)
#guard IBinOp.srem.eval ({} : IFlags) (.poison : PVal 8) (.val 3) == .poison
#guard IBinOp.sdiv.ubDec (.poison : PVal 1) (.val 1)
```

Only the divisor's value separates the first two; what decides is whether some value of the
poison dividend makes the operation undefined.

# Bitwise operations and shifts
%%%
tag := "operations-bitwise-operations-and-shifts"
%%%

A shift reads its amount as an unsigned number, and an amount of at least the width gives poison,
not undefined behaviour (LangRef `c46feed`, "`shl` Instruction", "`lshr` Instruction", "`ashr`
Instruction": "If op2 is (statically or
dynamically) equal to or larger than the number of bits in op1, this instruction returns a poison
value"). {name LLVM2Lean.IR.IBinOp.shiftOOR}`IBinOp.shiftOOR` is that test, and it gives poison
whatever the flags. Poison rather than undefined behaviour lets a compiler compute the shift
before it knows whether the amount is in range, the reason LangRef gives for poison in general.

Each flag of a shift is one equation: shifting the result back does not give the operand.
`shl nuw` is poison when it shifts out a bit that is not zero, that is when `(x << y) >> y`, with a
logical shift back, is not `x`; `shl nsw` when a bit shifted out differs from the result's sign
bit, that is when shifting back arithmetically does not give `x`; `lshr exact` and `ashr exact`
when a bit shifted out is not zero, that is when `(x >> y) << y` is not `x`. The definition
computes these equations, so a flag can be checked against LangRef's words in one line.

Without the `disjoint` flag, `and`, `or` and `xor` give no poison of their own, and none of them
is undefined (LangRef `c46feed`, "`and` Instruction", "`xor` Instruction"). A poison operand
still gives poison: `and i8 poison, 0` is poison, not `0`, although every value of the operand
gives `0`. LangRef's own example says so ("0, but also poison", LangRef `c46feed`, "Poison
Values"), and the rule keeps every operation the same lift of its function on bits
({name LLVM2Lean.IR.IBinOp.bits}`IBinOp.bits`).

`or disjoint` is poison when both operands have a one in the same position. The flag tells a
compiler that no bit is set in both, so that the `or` may be read as an `add`, since no carry can
occur (LangRef `c46feed`, "`or` Instruction"); a program that breaks the promise gets poison, which
the replacement by an `add` refines.

# Byte operations
%%%
tag := "operations-byte-operations"
%%%

LangRef's byte operations work on values of a byte type `bN`, whose bits may each be a bit of an
integer, a bit of a pointer, or poison. `bitextract t, bN src, i32 off` takes the bits `[off, off +
w)` of `src`, where `w` is the width of `t`, and reads them as a `t` "as if by a bitcast";
`bitinsert bN base, t v, i32 off` replaces those bits of `base` by the bits of `v` (LangRef
`c46feed`, "Byte Operations", "`bitextract` Instruction", "`bitinsert` Instruction"). A range
that ends past `N` gives poison, as LangRef says, and so does a poison offset, as a poison operand
does in most instructions. Neither operation is ever undefined behaviour.

LLVM2Lean represents a value of `bN` as its `N / 8` bytes, and a byte of such a value holds eight
data bits, each defined or poison, or one of the eight fragments of a 64-bit pointer, never both
({ref "memory-bytes"}[Bytes]). A range on byte boundaries is a run of whole bytes, so both
operations move bytes as they are, pointer fragments included. The result is then read as a
`bitcast` from a byte type reads it: eight fragments of one pointer, in order, give that pointer,
and an integer gets a pointer's address bits
({ref "conversions-bitcast-and-addrspacecast"}[bitcast and addrspacecast]).

Off byte boundaries, the bits are taken or merged one by one. Bits taken off a pointer's fragment
are its address bits: an integer or floating-point result gets them without the pointer's
provenance, and a pointer result is a pointer without provenance. A pointer keeps its provenance
through a `bitcast` only when all its bits are "from the same pointer and are correctly ordered"
(LangRef `c46feed`, "`bitcast` Instruction"), and bits that start inside a fragment never are.

A result that would hold pointer bits and data bits in one byte cannot be represented, so the run
ends in `unsupported`: a `bitextract` to a byte type whose range off byte boundaries touches a
pointer's fragment, and a `bitinsert` off byte boundaries whose range or inserted value holds one.
LangRef allows such bytes, and this representation does not
({ref "types-and-values-byte-types-at-whole-bytes-only"}[Byte types at whole bytes only]). A
`bitextract` is also `unsupported` where a `bitcast` of the same bytes is, as when it needs the
address bits of a pointer whose address the semantics does not give, such as a label address,
or whose address a running function's `captures` keeps private
({ref "pointers-address-capture-on-definitions"}[Address capture on definitions]).

The front end refuses vector types in both operations, as LangRef's note says they are not
supported yet. No differential test covers the two instructions, since LLVM 23.1.6, the release
whose tools the test runs, does not accept them
({ref "fidelity-the-differential-test"}[The differential test]). The two instructions,
{name LLVM2Lean.IR.bitextractVal}`bitextractVal` and {name LLVM2Lean.IR.bitinsertVal}`bitinsertVal`,
run in the step layer rather than in the value layer, since resolving a fragment's address reads
its block's address in memory.

# Vector operations
%%%
tag := "operations-vector-operations"
%%%

A vector value is a list of lanes, each with its own poison
({ref "types-and-values-values-and-their-types"}[Values and their types]). LangRef's three vector
operations take a vector apart, put an element in, or build a vector from two
(LangRef `c46feed`, "Vector Operations", "`extractelement` Instruction", "`insertelement`
Instruction", "`shufflevector` Instruction"), and none of them is ever undefined behaviour. Their
indices are read as unsigned numbers at whatever width they have.

- `extractelement v, idx` ({name LLVM2Lean.IR.Val.extractElement}`Val.extractElement`) gives the
  lane at `idx`, and a poison element when `idx` is at least the length.
- `insertelement v, e, idx` ({name LLVM2Lean.IR.Val.insertElement}`Val.insertElement`) gives `v`
  with `e` at `idx`, and a poison vector, every lane poison, when `idx` is at least the length.
- `shufflevector v1, v2, mask` ({name LLVM2Lean.IR.Val.shuffle}`Val.shuffle`) gives, for each
  element of the constant mask, the lane it selects in `v1` followed by `v2`, and a poison lane
  where the mask element is `poison` or `undef`. The checker makes sure that every other mask
  element selects a lane.

The out-of-range results are LangRef's ("the result is a poison value"), and the asymmetry is
LangRef's too: the result of `insertelement` is the vector, so the whole vector is poison. A poison
index may stand for any index, out-of-range ones included, so it gives the out-of-range result,
which is also what a poison operand gives in general; llubi agrees on `extractelement`. LangRef
reads an `undef` mask element as `poison`; a lane that the mask takes from an `undef` element of
`v1` or `v2` is `undef` in LangRef, and poison here
({ref "readings-undef-read-as-poison"}[`undef` read as poison]).

At index 5 of a vector of two `i8`s, `extractelement` gives a poison `i8`, and `insertelement` gives
a vector of two poison `i8`s:

```lean
-- `extractLane` and `insertLane` are `Val.extractElement` and `Val.insertElement`
-- once the vector's lanes and the index have been read.
def two : List Val := [.int 8 (.val 1), .int 8 (.val 2)]
#guard Val.extractLane (.int 8) two (.val 5 : PVal 32) == .int 8 .poison
#guard Val.insertLane (.vec 2 (.int 8)) two (.int 8 (.val 9)) (.val 5 : PVal 32)
  == .vec [.int 8 .poison, .int 8 .poison]
```

Notice that the same index gives a poison `i8` from the first and a vector of poison lanes from
the second, since each makes poison the whole value it returns.

The monotonicity of `extractelement` and `insertelement` is proved. That of `shufflevector` is
not stated as a theorem, although it only moves lanes, so a refinement proof that goes through a
`shufflevector` proves that step itself. Scalable vectors, whose length is a multiple of a number
known only at run time, are refused by the front end ({ref "types-and-values-types"}[Types]), and so
are the constant-expression forms of the three operations
({ref "types-and-values-constant-expressions"}[Constant expressions]).

## Integer vectors, lane by lane
%%%
tag := "operations-integer-vectors-lane-by-lane"
%%%

Integer arithmetic on a vector `<n x iN>` runs the table of
{ref "operations-poison-and-ub-of-integer-operations"}[Poison and UB of integer operations] on each
pair of lanes ({name LLVM2Lean.IR.IBinOp.runLanes}`IBinOp.runLanes`). Poison stays in its lane: an
`add nsw` that overflows in one lane, a shift too far, an `or disjoint` whose operands share a one
bit ("only the element containing the bit is poison", LangRef `c46feed`, "`or` Instruction") make
that lane poison and leave the others alone. Undefined behaviour is the one rule that crosses lanes:
the instruction is undefined when any lane is ({name LLVM2Lean.IR.IBinOp.UBLanes}`IBinOp.UBLanes`),
as LangRef's "`udiv` Instruction" says: "For vectors, if any element of the divisor is zero, the
operation has undefined behavior". `icmp`, the integer conversions and `select` with a vector
condition are lane by lane too ({ref "conversions"}[Conversion and other operations]).

Vectors cost no new proof per operation. The order on vectors is pointwise: a vector refines
another of the same length when each lane refines the lane at its position, and
{name LLVM2Lean.IR.ListRel}`ListRel` lifts any relation on lanes to lists in this way. Two lemmas
about it carry a scalar theorem over to lanes: applying a monotone function lane by lane is
monotone, and a predicate that some pair of lanes satisfies is antitone when its scalar form is. So
the vector step refines whenever the scalar step does, from the scalar theorems of the table.

The table's vector rows, at widths 8 and 32 on vectors of two and four lanes, were checked against
llubi with its scalar rows, and each of them also runs as an instruction through the step. A
division with one zero lane is undefined, and a shift with one amount out of range gives poison in
that lane only:

```lean
#guard IBinOp.udiv.ubDecLanes [(.val 6 : PVal 8), .val 6] [.val 3, .val 0]
#guard IBinOp.shl.evalLanes ({} : IFlags) [(.val 1 : PVal 8), .val 1] [.val 1, .val 9]
  == [.val 2, .poison]
```

# Aggregate operations
%%%
tag := "operations-aggregate-operations"
%%%

Aggregate values, structures and arrays, are first-class values in LLVM IR, and LLVM2Lean
represents one as the list of its elements ({ref "types-and-values-values-and-their-types"}[Values
and their types]). `extractvalue agg, i, j, …` reads the element at a path of indices, and
`insertvalue agg, e, i, j, …` replaces it by `e` (LangRef `c46feed`, "Aggregate Operations",
"`extractvalue` Instruction", "`insertvalue` Instruction";
{name LLVM2Lean.IR.Val.extractValue}`Val.extractValue`,
{name LLVM2Lean.IR.Val.insertValue}`Val.insertValue`).

The indices are constants, and LangRef requires them in bounds, array indices included, unlike a
`getelementptr`'s. That is a condition the checker verifies, so a run never meets an index out of
range, and neither operation gives poison or undefined behaviour of its own. They move values as
they are, poison leaves included: a structure with one poison field keeps the other fields defined,
and `extractvalue` of a defined field gives a defined value. As for `shufflevector`, their
monotonicity is not stated as a theorem, although they only move values.

# Coverage and readings
%%%
tag := "operations-coverage-and-readings"
%%%

The constructs of LangRef's groups this chapter covers, with their statuses
({ref "semantics-runs-and-outcomes"}[Runs and outcomes]):

:::table +header
*
  * construct
  * status
*
  * `br`, `switch`, `unreachable`, `indirectbr`
  * modelled
*
  * `ret`, `invoke`, `resume`
  * modelled ({ref "calls"}[Calls])
*
  * `callbr`; `catchswitch`, `catchret`, `cleanupret`, with `catchpad` and `cleanuppad`
  * refused
*
  * `indirectbr` through a pointer of an address space other than 0
  * refused
*
  * integer binary and bitwise operations with all their flags, on scalars and fixed vectors
  * modelled; refused as vector constant expressions
*
  * `fneg`, `fadd`, `fsub`, `fmul`, `fdiv`, `frem`
  * modelled on scalars; refused on vectors, on `x86_fp80` (but `fneg` without flags), and with
    `reassoc`, `arcp`, `afn` or `fast` ({ref "floating-point"}[Floating point])
*
  * `bitextract`, `bitinsert`
  * modelled; refused on vector types; `unsupported` where pointer bits would share a byte with
    data bits, where the address bits of a pointer are not given, or where a running function's
    `captures` keeps them private
*
  * `extractelement`, `insertelement`, `shufflevector` on fixed vectors
  * modelled; refused on scalable vectors and as constant expressions
*
  * `extractvalue`, `insertvalue`
  * modelled
*
  * a label address, or a pointer computed from one, compared with a pointer other than null
  * modelled: undefined behaviour
*
  * `ptrtoint` or `ptrtoaddr` of a label address; its bytes loaded as an integer
  * `unsupported`
:::

The readings of this chapter, where LangRef leaves a choice:

- `undef` read as poison, in branch conditions and in the lanes a shuffle mask selects:
  {ref "readings-undef-read-as-poison"}[`undef` read as poison];
- inspecting a label address: {ref "readings-inspecting-a-label-address"}[Inspecting a label
  address];
- `unreachable` is undefined behaviour: {ref "operations-terminators"}[Terminators];
- a poison dividend of `sdiv` or `srem` by `-1` is undefined behaviour:
  {ref "operations-signed-division-of-a-poison-dividend"}[Signed division of a poison dividend];
- an `indirectbr` through a pointer without provenance goes to the label at its address:
  {ref "operations-block-addresses-and-indirectbr"}[Label addresses and `indirectbr`];
- a poison index or offset gives the result of an index out of range:
  {ref "operations-byte-operations"}[Byte operations] and
  {ref "operations-vector-operations"}[Vector operations].

```lean -show
end LLVM2LeanManual.Operations
```
