import VersoManual
import LLVM2Lean

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

set_option pp.rawOnError true
-- The repository wraps Lean at 100 columns; Verso warns from 60 by default.
set_option verso.code.warnLineLength 100

#doc (Manual) "Floating point" =>
%%%
tag := "floating-point"
%%%

LLVM's Language Reference gives its core floating-point operations the meaning of IEEE 754, the
IEEE's standard for floating-point arithmetic: an operation returns the result of the standard's
operation, correctly rounded, in a fixed default floating-point environment (LangRef `c46feed`,
"Floating-Point Semantics"). Three departures from the standard keep a semantics, which must give
each result to the bit, from calling an IEEE library and stopping there. A result that is not a
number may be any member of a set of NaNs, which differ in their sign, their quiet bit and their
payload. Fast-math flags turn some results into poison, LLVM's value for a result that a program
must not rely on ({ref "types-and-values-poison"}[Poison]), and let the sign of a zero operand flip.
And `contract` lets the compiler fuse a multiplication and an addition, rounding once where the
program rounds twice.

The central idea is that a floating-point value is its bits, and that an operation with several
allowed results returns all of them. The arithmetic is that of FVM's library
{ref "ieee-float" (remote := "fvm")}[IEEE floating point], which computes the standard's operations
to the bit; LLVM2Lean calls it with the mode to nearest, ties to even, unless an operation fixes its
own direction, and drops the exceptions it reports. Where LangRef allows more than one result, the
operation returns the list of them, and the instruction takes one by an _internal choice_, a value
that FVM's machine reads from an oracle rather than computes
({ref "effects-layer-internal-choices-and-environment-answers" (remote := "fvm")}[FVM's manual,
"Internal choices and environment answers"]).

The status words are those of {ref "semantics-runs-and-outcomes"}[Runs and outcomes], and a reading
is the semantics' choice where LangRef is unclear ({ref "readings"}[Readings of LangRef]); the
closing section lists this chapter's.

:::table +header
*
  * section
  * what it gives
*
  * {ref "floating-point-values-are-their-bits"}[Values are their bits] and
    {ref "floating-point-formats"}[Formats]
  * what a floating-point value is, how the arithmetic reaches it, and which formats compute
*
  * {ref "floating-point-the-default-environment"}[The default environment]
  * the one floating-point environment the semantics assumes, and what it refuses for that reason
*
  * {ref "floating-point-operations-and-rounding"}[Operations and rounding]
  * the arithmetic, how the list of allowed results is built, and the steps of the instructions
*
  * {ref "floating-point-nans"}[NaNs]
  * which NaNs a result may be
*
  * {ref "floating-point-fast-math-flags"}[Fast math flags]
  * the flags with a meaning for one instruction, and those the front end refuses
*
  * {ref "floating-point-contractions"}[Contractions]
  * the fused results that `contract` allows
*
  * {ref "floating-point-the-configuration"}[The configuration]
  * the two settings that order the allowed results and decide when a run reads the oracle
:::

Each instruction keeps its own page in {ref "instructions"}[Instructions]; the rules they share
live here, and the specifications proofs use for them are in
{ref "program-logic-floating-point-specifications"}[Floating point specifications].

```lean -show
namespace FloatingPointChapter

open LLVM2Lean LLVM2Lean.IR
```

# Values are their bits
%%%
tag := "floating-point-values-are-their-bits"
%%%

A floating-point value is its bit pattern at its format: a `double`, like an `i64`, is its 64
bits. The format says how to read the bits when
an operation computes; {name}`FTy` lists the six formats the semantics has
({ref "floating-point-formats"}[Formats]). No floating-point value of the semantics is a Lean
`Float`. A literal in the module becomes the bits LLVM's parser gives it
({ref "front-end-floating-point-literals"}[Floating-point literals]).

The reason is that LLVM keeps more than a number. LangRef says that the bits of a floating-point
value "do not mutate arbitrarily": a NaN keeps its sign, its quiet bit and its payload until a
floating-point math operation acts on it (LangRef `c46feed`, "Behavior of Floating-Point NaN
values"). Loads, stores, `select` and `bitcast` move the bits unchanged, and `fneg`, `llvm.fabs`
and `llvm.copysign` "act directly on the underlying bit representation", changing the sign bit
and nothing else. A semantics whose values are numbers must give each of these a case for NaNs;
one whose values are bits makes them exact as they stand. {name}`FP.fneg` flips the top bit of
every format, so `fneg` of a NaN keeps its payload.

The alternative is a value type with one NaN, and Lean's own model of floating point is one.
Lean's core library describes its floats by a model whose _unpacked values_ are a finite number
with its sign, exponent and significand, a zero or an infinity with its sign, and a single NaN,
with neither sign nor payload. A value of that type cannot hold a NaN's payload, so a `bitcast` of
a NaN to an integer could not give LLVM's bits back.

The arithmetic still runs on unpacked values, without losing the payloads. An operation unpacks
its operands' bits, FVM's library computes the standard's result as an unpacked value, and the
result is packed back into bits. When that result is the model's one NaN, LLVM2Lean does not pack
it: it builds the NaNs LangRef allows from the operands' bits, which still hold their signs and
payloads ({ref "floating-point-nans"}[NaNs]). A payload therefore never passes through the model.

# Formats
%%%
tag := "floating-point-formats"
%%%

The semantics has six floating-point formats, LLVM's seven but `ppc_fp128`. A format of FVM's
library is its number of exponent bits and of stored fraction bits, with the leading bit of a
normal number left implicit, as in the standard's binary formats and in Lean's model
({ref "ieee-float-encodings-and-values" (remote := "fvm")}[FVM's manual, "Encodings and
values"]). {name}`FTy.fmt` gives each of LLVM's formats as the library's, and {name}`FTy.arith`
says where the operations compute:

:::table +header
*
  * format
  * width
  * exponent bits
  * fraction bits
  * computes
*
  * `half`
  * 16
  * 5
  * 10
  * yes
*
  * `bfloat`
  * 16
  * 8
  * 7
  * yes
*
  * `float`
  * 32
  * 8
  * 23
  * yes
*
  * `double`
  * 64
  * 11
  * 52
  * yes
*
  * `x86_fp80`
  * 80
  * 15
  * 64, the integer bit stored
  * no
*
  * `fp128`
  * 128
  * 15
  * 112
  * yes
:::

`x86_fp80`, the x87 unit's extended format, stores the leading bit of its significand, so neither
the library nor Lean's model describes it. The front end refuses what would need its value: its
arithmetic, `fcmp`, its conversions, `llvm.fma`, `llvm.fmuladd`, `nofpclass`, `!nofpclass`, and
`fneg` with a value flag, which must tell a NaN, an infinity or a zero from other values. Its
`llvm.sqrt`, rounding, minimum and maximum intrinsics are accepted, and `unsupported` when they
run. Its loads, stores, `bitcast`, plain `fneg`, `llvm.fabs` and `llvm.copysign` move or flip
bits, and run. `ppc_fp128`, PowerPC's pair of `double`s, is not a type
of the semantics at all: neither of its two targets, x86-64 Linux and `nvptx64`, has it
({ref "modules-the-one-supported-target"}[The two targets]).

Floating-point arithmetic on vectors is outside the semantics in the same way. The front end
refuses the arithmetic instructions, `fcmp`, the conversions, `fneg`, `llvm.fma` and
`llvm.fmuladd` on vectors, and the other math intrinsics on vectors are `unsupported` when they
run. `llvm.fabs` and `llvm.copysign` change sign bits, and act on vectors lane by lane.

`bfloat` computes by the standard's rules at its own format, which is a reading. LangRef
`c46feed`, "Floating-Point Semantics", names only `half`, `float`, `double` and `fp128` as
IEEE 754's formats; its "Floating-Point Types" gives `bfloat` the exponent of `float` and a 7-bit
significand, the standard's layout at another width. The standard's rules apply to it as to the
others, and LangRef offers no other.

# The default environment
%%%
tag := "floating-point-the-default-environment"
%%%

The semantics assumes LangRef's default floating-point environment, and refuses code that may run
in another. In that environment traps are disabled, the status flags cannot be observed, results
are rounded to nearest, and subnormals are preserved (LangRef `c46feed`, "Floating-Point
Environment"). LLVM2Lean passes the library the mode to nearest, ties to even, wherever the
floating-point environment's mode applies
({ref "ieee-float-the-rounding-mode" (remote := "fvm")}[FVM's manual, "The rounding mode"]), and
drops the exceptions it reports
({ref "ieee-float-exception-flags-and-the-implementations-options" (remote := "fvm")}[FVM's
manual, "Exception flags and the implementation's options"]), so no operation has a flag
output.

LangRef says that running code where these assumptions fail "typically leads to undefined behavior",
and offers `strictfp`, `denormal_fpenv` and the constrained intrinsics to weaken them. A semantics
with one floating-point environment cannot give those constructs their meaning, so the front end
refuses the constrained intrinsics wherever they appear, and the attributes where they would act, in
a function with _floating-point math_: an arithmetic instruction, `fcmp`, a conversion, an
`atomicrmw fadd` or `fsub`, a floating-point math intrinsic, or a direct call of a `<math.h>`
built-in.

In such a function the front end refuses `strictfp`, a `denormal_fpenv` that is not IEEE's for
every format, and the string attributes `"denormal-fp-math"` and `"denormal-fp-math-f32"` when
they are not IEEE's ({name LLVM2Lean.Frontend.Elab.checkFpScope}`checkFpScope`).

The string attributes are refused rather than read because LLVM itself gives them two meanings.
LLVM 23's text reader keeps them as strings, and `opt` on the text folds a sum of subnormals as the
standard does; through bitcode they become `denormal_fpenv`, and the same sum is flushed to zero.
A semantics that chose one meaning would describe one of LLVM's two programs, and nothing in the
module says which.

A function without floating-point math keeps these attributes, since they cannot act there: the
function computes nothing in floating point, and LLVM's inliner does not move a callee with
floating-point math into a caller of another denormal mode. An external or indirect call of such
a function may still reach a `<math.h>` built-in, so every such call carries the mark
{name}`FnAttrs.fpEnvNonDefault`, and a built-in that it reaches is `unsupported` when it runs
({ref "library-mathematics"}[Mathematics]).

The _named assumption_ `fp-default-env`, which `llvm2lean-run --assumptions` lists, records the
environment assumption for a module that computes in floating point, and for each call of `rint`,
`nearbyint`, `sqrt` or `printf`'s floating-point conversions, whose results depend on the
rounding direction. A named assumption is a fact the semantics takes for granted where the module
cannot show it
({ref "limits-assumptions-about-the-environment"}[Assumptions about the environment]).

`llvm.rint` and `llvm.nearbyint` return what C17's `rint` and `nearbyint` return
(ISO/IEC 9899:2018, 7.12.9.4, 7.12.9.3), rounding to nearest with ties to even, the mode LangRef
assumes (LangRef `c46feed`, "`llvm.rint.*` Intrinsic"). They differ only in the inexact exception
`rint` may raise, which this environment does not observe, so the semantics reads both as
`llvm.roundeven`.

# Operations and rounding
%%%
tag := "floating-point-operations-and-rounding"
%%%

Each floating-point math operation is the library's on the operands' bits, to nearest with ties to
even unless it fixes its own direction. `fadd`, `fsub`, `fmul`, `fdiv`, `llvm.fma` and `llvm.sqrt`
are the standard's arithmetic, fused multiply-add and square root, and the conversions its
conversions, `fptoui` and `fptosi` truncating toward zero. The _rounding intrinsics_ round to an
integral value in their own direction: `llvm.floor` toward −∞, `llvm.ceil` toward +∞, `llvm.trunc`
toward zero, `llvm.round` to nearest with ties away from zero, and `llvm.roundeven`, `llvm.rint` and
`llvm.nearbyint` to nearest with ties to even.

{name}`FBinOp.bits` computes a binary operation as
{ref "floating-point-values-are-their-bits"}[Values are their bits] describes, and {name}`FP.ofCore`
is its last step: it packs a number, or builds LangRef's NaNs over the operands.

The library can be called this way because LangRef promises that an instruction returning a
number "is guaranteed to always return the same bit-identical result on all machines and
optimization levels" (LangRef `c46feed`, "Floating-Point Semantics"). The only freedom left is the
NaN, which the library leaves to the language that calls it
({ref "ieee-float-flagged-values-and-the-nan-a-language-chooses" (remote := "fvm")}[FVM's manual,
"Flagged values and the NaN a language chooses"]).

`frem` is the exception: it is C17's `fmod` (ISO/IEC 9899:2018, 7.12.10.1), the remainder of a
division whose quotient is truncated toward zero, with the dividend's sign (LangRef `c46feed`,
"`frem` Instruction"). The standard's `remainder` takes the nearest quotient instead, so `frem` is
LLVM2Lean's own, computed without rounding, since `fmod`'s result is always representable.

Agreement theorems, proved in FVM's library, relate it to Lean's model: in the mode to nearest,
ties to even, the library's addition, subtraction, multiplication, division, fused multiply-add,
square root, and conversions between formats and from an integer give the same bits as Lean's
model's, once packed (a conversion between formats as Lean's rounding, since Lean has none)
({ref "ieee-float-what-is-proved-and-what-is-tested" (remote := "fvm")}[FVM's manual, "What it
guarantees"]). {name}`FBinOp.bits_core` carries them over: `fadd`, `fsub`, `fmul` and `fdiv` equal
`FP.ofCore` applied to Lean's model's operation, NaN results included, since both sides
build their NaNs from the operands. `llvm.fma`, `llvm.sqrt`, the conversions and the rounding
intrinsics have equations to a computation on Lean's model too.

A proof gains a choice of definitions: it can unfold Lean's model's definition of an operation,
or evaluate it on given operands, rather than the library's. It cannot cite theorems about the
model's arithmetic: at the Lean version the package pins, Lean's core library proves facts about
packing values into bits, and none about adding or multiplying them.

## Floating-point results as choices
%%%
tag := "floating-point-floating-point-results-as-choices"
%%%

An operation's allowed results are a list of bits, its _candidates_, built in four steps:

1. the library's result gives {name}`FP.Res`: one candidate, the bits of a number, or LangRef's
   NaNs, the default first;
2. under the flag `nsz`, the operation is computed again for each sign of each zero operand, and
   the lists are joined, duplicates removed;
3. under `nnan` or `ninf`, a NaN or an infinity among the operands or anywhere in the list empties
   the whole list: the result is poison, not one candidate fewer;
4. the step takes one member with {name}`pick`; the empty list gives poison.

A poison operand also gives the empty list. A contraction does not add to the list: each pattern
offers a list of its own, and internal choices take the instruction's list or one of these
({ref "floating-point-contractions"}[Contractions]).

An operation with several allowed results has to serve two readers: a proof must cover each
result, and a run must give one. A list serves both. A proof quantifies over its members; a run
reads one answer, a natural number, from the internal oracle, and {name}`decCand` decodes it: the
answer modulo the list's length indexes the list, so `0` gives the default, and the empty list
gives poison at every answer.

The decoder is onto the list and lands in it, the two properties FVM asks of a faithful decoder
({ref "choice-layer-decoded-choices" (remote := "fvm")}[FVM's manual, "Decoded choices"]). Landing
in the list makes the semantics sound: every result a run shows is one LangRef allows. Being onto
makes it complete: a theorem that holds at every answer holds for every allowed result
({ref "choice-layer-soundness-and-completeness-of-a-decoder" (remote := "fvm")}[FVM's manual,
"Soundness and completeness of a decoder"]).

When the oracle is read is a setting ({ref "floating-point-the-configuration"}[The
configuration]): under `several`, the default, only where there is a choice: a list of two
members or more, or two computations whose results differ; under `always`, at least once in every
step that builds a list.

## Floating-point instructions
%%%
tag := "floating-point-floating-point-instructions"
%%%

Most floating-point steps share one shape. A step that computes first answers `unsupported` on a
format without arithmetic, a defence, since the front end refuses such code before. It then reads
its operands at the format's width, builds its list of candidates and calls {name}`pick`. A
poison operand gives the empty list, so the result is poison whatever the flags and the other
operands, a NaN included; only a contraction, which reads the product's own operands, may still
give its fused result.

The steps without a choice, `fcmp`, `fptoui`, `fptosi`, and `uitofp` or `sitofp` without `nsz`,
compute their one result directly and never read the oracle; nor do `llvm.fabs` and
`llvm.copysign`, which only change a sign bit.

Each row of the table links the instruction's own page. A _bit_ result moves or flips bits, a
_rounded_ one is rounded once to the format, and an _unrounded_ one is the mathematical result,
which the format always holds. The flag `nneg` on `uitofp` promises a non-negative operand. The last
column says when the step reads the oracle under `several`. Under `always`, every step but those
without a choice reads it, and `llvm.fmuladd` and an instruction with a contraction read again, for
their choice among computations.

:::table +header
*
  * instruction
  * result
  * poison besides a poison operand
  * flags read
  * reads the oracle when
*
  * {ref "operations-unary-and-binary-operations"}[`fadd`, `fsub`, `fmul`, `fdiv`]
  * rounded, or LangRef's NaNs
  * `nnan`, `ninf`
  * `nnan`, `ninf`, `nsz`; `contract` on the first three
  * a NaN, an `nsz` zero that changes the result, a contraction
*
  * {ref "operations-unary-and-binary-operations"}[`frem`]
  * unrounded, or LangRef's NaNs
  * `nnan`, `ninf`
  * `nnan`, `ninf`, `nsz`
  * a NaN, an `nsz` zero that changes the result
*
  * {ref "operations-unary-and-binary-operations"}[`fneg`]
  * bit
  * `nnan`, `ninf`
  * `nnan`, `ninf`, `nsz`
  * `nsz` on a zero
*
  * {ref "conversions-comparisons"}[`fcmp`]
  * unrounded `i1`
  * `nnan`, `ninf`
  * `nnan`, `ninf`
  * never
*
  * {ref "conversions-floating-point-conversions"}[`fptrunc`, `fpext`]
  * rounded (`fpext` unrounded), or LangRef's NaNs
  * `nnan`, `ninf`
  * `nnan`, `ninf`, `nsz`
  * a NaN, `nsz` on a zero
*
  * {ref "conversions-floating-point-conversions"}[`fptoui`, `fptosi`]
  * truncated toward zero
  * a NaN, an infinity, a value out of range
  * none
  * never
*
  * {ref "conversions-floating-point-conversions"}[`uitofp`, `sitofp`]
  * rounded
  * `uitofp nneg` of a negative value, `ninf`
  * `ninf`, `nsz`
  * `nsz` on the input `0`
*
  * {ref "intrinsics-floating-point-intrinsics"}[`llvm.fma`, `llvm.sqrt`]
  * rounded, or LangRef's NaNs
  * none
  * none
  * a NaN
*
  * {ref "intrinsics-floating-point-intrinsics"}[`llvm.fmuladd`]
  * rounded once or twice, or LangRef's NaNs
  * none
  * none
  * a NaN, fused and unfused results that differ
*
  * {ref "intrinsics-floating-point-intrinsics"}[the rounding intrinsics]
  * unrounded, or LangRef's NaNs
  * none
  * none
  * a NaN
*
  * {ref "intrinsics-floating-point-intrinsics"}[`llvm.minnum`, `maxnum`, `minimum`, `maximum`,
    `minimumnum`, `maximumnum`]
  * an operand, or LangRef's NaNs
  * none
  * none
  * two allowed results or more
*
  * {ref "intrinsics-floating-point-intrinsics"}[`llvm.fabs`, `llvm.copysign`]
  * bit
  * none
  * none
  * never
:::

# NaNs
%%%
tag := "floating-point-nans"
%%%

A NaN result is any of the NaNs LangRef allows over the operation's operands. Its sign is either,
and its quiet bit and payload come from one of three cases (LangRef `c46feed`, "Behavior of
Floating-Point NaN values"):

- the quiet bit set and an all-zero payload, LangRef's _preferred NaN_;
- the payload of an operand that is a NaN, quieted: its quiet bit set;
- an operand that is a NaN, as it is: its quiet bit and payload unchanged, so a signalling NaN
  stays signalling.

A fourth case, payloads a target may add, is empty on x86, LangRef says, so the semantics has
none. {name}`FP.nanCands` builds the set; by default its first member is the positive preferred
NaN.

One fixed NaN would be simpler, and would deny what LLVM's own tools do: for `0.0 / 0.0`, x86-64
returns a negative NaN and LLVM's constant folder a positive one, and a proof about either alone
would say nothing of the program the other produces. The whole set covers both, and
{name}`FP.mem_nanRes_iff` states that a NaN result's candidates are this set, whatever their order.
Each is a NaN of the format ({name}`FP.isNaN_of_mem_nanRes`).

The example computes the candidates of an `fadd` and an `fdiv` on `double`. The value of a binary
operation takes the operation, the NaN ordering, the format and the two operands. The NaN
ordering is a setting ({ref "floating-point-the-configuration"}[The configuration]): `preferred`,
the default, puts the positive preferred NaN first, and `propagate` the NaN LLVM's constant folder
computes. The `fadd`'s first operand is the quiet NaN with payload `0x1234`; the `fdiv`, zero by
zero, has no NaN operand:

```lean
def nan1234 : BitVec 64 := 0x7FF8000000001234#64
def oneD : BitVec 64 := 0x3FF0000000000000#64
def zeroD : BitVec 64 := 0x0000000000000000#64

#guard (FBinOp.fadd.bits .preferred .double nan1234 oneD).cands ==
  [0x7FF8000000000000#64, 0xFFF8000000000000#64, 0x7FF8000000001234#64, 0xFFF8000000001234#64]
#guard (FBinOp.fdiv.bits .preferred .double zeroD zeroD).cands ==
  [0x7FF8000000000000#64, 0xFFF8000000000000#64]
#guard (FBinOp.fadd.bits .propagate .double nan1234 oneD).cands ==
  [0x7FF8000000001234#64, 0x7FF8000000000000#64, 0xFFF8000000000000#64, 0xFFF8000000001234#64]
```

Notice that the `fadd` has four candidates, the preferred NaN and the operand's NaN, each with
either sign, and the `fdiv` two, the preferred NaN with either sign. The third line orders the
`fadd`'s candidates as LLVM's constant folder would: the first changes, and the set does not.

Conversions between formats move a NaN's payload. `fpext` and `fptrunc` keep the sign and align
the stored fraction at its top, appending zeros when they widen and dropping the low bits when
they narrow. A signalling NaN whose payload narrows to zero would come out as an infinity, which
is no NaN, so it is dropped from the candidates.

The six minimum and maximum intrinsics return one of their operands, with its bits, or a NaN.
`llvm.minimum` and `llvm.maximum` return a NaN when either operand is one. `llvm.minnum` and
`llvm.maxnum` ignore a quiet NaN beside a number, and may return a NaN or the number for a
signalling one. `llvm.minimumnum` and `llvm.maximumnum` ignore every NaN beside a number. A NaN
result is LangRef's set over both operands
({ref "ieee-float-minimum-maximum-and-their-latitude" (remote := "fvm")}[FVM's manual, "Minimum,
maximum and their latitude"]).

`llvm.minnum` and `llvm.maxnum` treat `-0.0` as less than `+0.0`, as LangRef orders them. LangRef
warns that some back ends do not, and x86-64's does not at LLVM 23.1.6: LLVM's constant folder
and llubi, the interpreter of LLVM IR that serves as the reference, order the zeros as the text
does, while native code may return either zero. The semantics follows the text, so a native run
that takes the minimum or maximum of two zeros may differ from it, by the back end's choice
({ref "readings-signed-zeros-in-llvmminnum-and-llvmmaxnum"}[Signed zeros in `llvm.minnum` and
`llvm.maxnum`]).

The semantics reads no target in floating point, so an `nvptx64` kernel gets the same NaN results,
a reading whose evidence is x86-64's, and the text's order of signed zeros; `x86_fp80` is refused
there as a type, and NVVM's own math intrinsics as intrinsics outside the semantics
({ref "intrinsics-gpu-intrinsics"}[GPU intrinsics]).

# Fast math flags
%%%
tag := "floating-point-fast-math-flags"
%%%

Of LangRef's fast-math flags, the three _value flags_ give one instruction a set of results, and
the semantics models them ({name}`FFlags`). `nnan` makes the result poison when an operand or any
candidate is a NaN, and `ninf` when one is an infinity: the whole result, not one candidate.
`nsz` lets the sign of each zero operand flip, and the candidates are those of every choice of
signs, the operands as written first. On `uitofp` and `sitofp`, whose operand is an integer with
no sign to flip, `nsz` lets the zero that the input `0` gives take either sign.

The other flags are LangRef's _rewrite-based flags_, which "allow expressions, potentially
containing multiple non-consecutive instructions, to be rewritten into alternative instructions"
(LangRef `c46feed`, "Rewrite-based flags"). `reassoc`, `arcp` and `afn` give no set of results for
one instruction: their meaning is a relation between whole expressions, which a step cannot
compute. The front end refuses them, but `arcp` and `afn` on `fcmp`
({ref "floating-point-reassoc-and-fast-on-fcmp"}[below]), and `fast`, which includes them
({name LLVM2Lean.Frontend.Elab.elabFmf}`elabFmf`). A module compiled with `-ffast-math` carries
`fast` on its arithmetic, and is refused.

Two other relaxations are refused: `!fpmath` metadata, which accepts a result within a stated
error, and, in a module with floating-point arithmetic, a loop whose hints let LLVM's vectorizer
reorder floating-point reductions ({ref "metadata-loops-with-vectorize-hints"}[Loops with vectorize
hints], which says what counts).

`contract` is a rewrite flag too, but its rewrites are local, a multiplication and an addition
fused into one multiply-add, and the front end finds the patterns LLVM's back end fuses, so it is
modelled for those ({ref "floating-point-contractions"}[Contractions]).

`nsz` follows LangRef's letter, which speaks of the "input operands", not of the result. The other
reading, that only a zero result may change its sign, gives fewer results where a zero operand
decides more than a sign, as in a division:

```lean
def negZeroD : BitVec 64 := 0x8000000000000000#64

#guard fbinCands .preferred .fdiv { nsz := true } .double oneD negZeroD ==
  [0xFFF0000000000000#64, 0x7FF0000000000000#64]
```

The call gives {name}`fbinCands` the NaN ordering, the operation, the flags, the format and the
operands `1.0` and `-0.0`. Notice that the flag turned one result, `-∞`, into two: the operand's
sign flipped, and with it the sign of the infinity. The other reading would keep `-∞` alone.

`select`, phi and call accept `contract` alone, which marks them as part of an expression that
LLVM may contract. They refuse the value flags, whose poison the semantics does not model on these
instructions. A call of an intrinsic is a call, so `call nnan double @llvm.sqrt.f64(double %x)` is
refused too.

The attribute `nofpclass`, which makes a value of the classes it names poison, is checked with the
other value checks ({ref "attributes-value-checks"}[Value checks]), and `!nofpclass` on a load with
the load's other metadata ({ref "memory-access-metadata-on-a-load"}[Metadata on a load]).

## `reassoc` and `fast` on `fcmp`
%%%
tag := "floating-point-reassoc-and-fast-on-fcmp"
%%%

`fcmp` reads only `nnan` and `ninf`. LangRef says that "the only flags that have any effect on its
semantics are those that allow assumptions to be made about the values of input arguments;
namely `nnan`, `ninf`, and `reassoc`" (LangRef `c46feed`, "`fcmp` Instruction"). `nsz`,
`contract`, `arcp` and `afn` are therefore accepted and dropped. `reassoc`, and `fast`, which
includes it, are refused: LangRef counts `reassoc` among the flags with an effect on `fcmp`, and
says nowhere what the effect is ({name LLVM2Lean.Frontend.Elab.elabFcmpFmf}`elabFcmpFmf`).

# Contractions
%%%
tag := "floating-point-contractions"
%%%

`contract` allows LLVM to fuse a multiplication and an addition into one multiply-add, rounded
once. It is a permission: whether LLVM fuses depends on the target and the passes that run. So an
`fadd`, `fsub` or `fmul` with `contract` that heads a pattern LLVM may fuse has its own result and
one fused result per pattern, and a proof covers each. A fused result is the library's fused
multiply-add under the _join_ of the pattern's value flags, every flag one of its instructions
carries. One internal choice takes the own result, the default, or a fused one
({ref "choice-layer-decoded-choices" (remote := "fvm")}[FVM's manual, "Decoded choices"]); with
several patterns, a second takes the pattern.

The front end finds the patterns on the SSA names and records each on the instruction as a
{name}`Contraction`. A _product_ is an `fmul contract`, of the instruction's format or of a
narrower one under an `fpext contract`, possibly negated, or an `fdiv contract` by a literal whose
inverse is exact and normal (a power of two, such as `2.0`): InstCombine rewrites `x / C` to
`x * (1 / C)` with the `fdiv`'s flags (`InstCombineMulDivRem.cpp:1995-2011` at `llvmorg-23.1.6`),
so the product is `x` times `1 / C`. The patterns are those LLVM's back end fuses, and one it
forms after a middle-end pass has moved a product behind a phi:

- an `fadd` of a product and an addend, in either order, and an `fsub` with a product on either
  side;
- a product chosen by a `select`: the fused result is allowed only where the condition picks the
  product, so the condition guards the contraction;
- a product that reaches a phi along one edge, guarded by a parameter the front end adds to the
  phi's block, true on that edge ({ref "front-end-phis-as-block-parameters"}[Phis as block
  parameters]);
- an `fmul` of `y` and a sum or difference of `x` and `±1.0`, which LLVM's back end rewrites to
  a multiply-add of `±x`, `y` and `±y`, since `(x + 1.0) · y` is `x · y + y` in exact arithmetic.

The front end offers the last without the `ninf` LLVM's back end also asks of one of the
multiply's operands, and the patterns through an `fpext`, which LLVM's back end forms on some
targets but not on x86-64: both are fusions LLVM does not make there, a safe excess: a proof then
covers more results.

LangRef asks for `contract` on every instruction of the expression; LLVM's back end reads it on some
only, and fuses through an `fneg` or a `select` without it. A pattern through an `fneg`, a negating
`fsub` or `fmul`, a `select`, a phi, or the `fadd` or `fsub` of `x ± 1.0` without `contract` is
recorded but not offered, as is a phi pattern whose product's operands the instruction cannot read
as they were on that edge. The module is accepted, and the instruction is `unsupported` where the
pattern's guard holds: following the back end would grant a fusion LangRef forbids, following the
letter would deny one LLVM makes, and `unsupported` claims neither.

A contraction has one guard. A product behind two, a `select` arm or a phi edge below another, as
behind two phis or on a `select` arm over a phi, is recorded but not offered either, and the
instruction is `unsupported` where the outer guard holds. The front end follows a product through
any number of negations, `fpext`s, `select` arms and phi edges, so no pattern is dropped for lying
deep. Below a guard it only asks whether a product lies behind a second `select` or phi, since
whatever lies there is refused, and reads each value once, so the search ends, on a cycle through
phis too ({name LLVM2Lean.Frontend.Elab.secondGuard}`secondGuard`).

A widening `fpext` without `contract` ends the pattern instead, as both LangRef and the back end
read it, so only the separately rounded result is offered. `contract` on `fptrunc` is refused:
under it, LLVM's back end may skip the inner rounding of two `fptrunc`s in a row, or of a
narrowing followed by a widening, which drops a rounding rather than fusing two.

`llvm.fmuladd` makes the same choice explicit: LangRef allows it to be fused or not, and the step
gives both, unfused first. Clang compiles `a * b + c` in C to it by default. With `a = 1 + 2^-30`,
`b = 1 - 2^-30` and `c = -1`, the exact product `1 - 2^-60` rounds to `1.0`. The step's two lists
are {name}`fmaCands` and {name}`mulAddCands`, which take the NaN ordering, the format and the three
operands:

```lean
def aD : BitVec 64 := 0x3FF0000000400000#64
def bD : BitVec 64 := 0x3FEFFFFFFF800000#64
def cD : BitVec 64 := 0xBFF0000000000000#64

#guard fmaCands .preferred .double aD bD cD == [0xBC30000000000000#64]
#guard mulAddCands .preferred .double aD bD cD == [0x0000000000000000#64]
```

Notice that the fused result is `-2^-60` and the unfused one `+0.0`. The program compiled for
baseline x86-64, which has no fused multiply-add instruction, gives the unfused result, and a run
whose oracle answers otherwise gives the fused one: both are behaviours of the module.

## Floating-point contraction across passes
%%%
tag := "floating-point-floating-point-contraction-across-passes"
%%%

Other contractions exist only after a middle-end pass has moved a product next to its addition,
through memory or through a call. Global value numbering (GVN, the pass that merges equal
computations), EarlyCSE and InstCombine forward a value stored to memory to the load that reads it
back; the inliner puts a callee's addition next to the product its caller passes, or a caller's
addition next to the product its callee returns. LLVM's back end then reads the product as an
operand of the `contract` addition and fuses them, as it does the patterns above
(`visitFADDForFMACombine`, `DAGCombiner.cpp:18458-18500` at `llvmorg-23.1.6`). LLVM 23.1.6 at
`-O2` compiles an `fmul contract` stored to an `alloca` and loaded back into an `fadd contract`,
and one returned by a callee into its caller's `fadd contract`, to one x86-64 multiply-add.

The semantics refuses these contractions. The front end does not follow a value through memory or
a call, so it asks of the whole module whether a product, or a sum of `x ± 1.0`, may reach one
(an `fdiv contract` by a literal with an exact normal inverse is a product here, as above):
whether its result, through negations, `fpext`s, `select`s and phis, is an operand of an
instruction other than a floating-point operation, a comparison, a `select`, a phi, a conversion
other than `bitcast` or an intrinsic call: a store, a call, a `ret`, an aggregate or vector, a
`freeze` or a `bitcast` ({name LLVM2Lean.Frontend.Elab.contractCrosses}`contractCrosses`). Where
one may, each operand of an `fadd` or `fsub` with `contract` whose producer the front end cannot
see (loaded, returned by a call, a parameter, frozen, bit-cast, or taken out of an aggregate or a
vector) counts as a refused product, and each
such operand of an `fmul` with `contract` as a refused sum
({name LLVM2Lean.Frontend.Elab.opaqueLeaf}`opaqueLeaf`). The instruction is then `unsupported`
where it runs, as for the refused patterns above: offering only the separately rounded result
would deny a result LLVM gives.

The refusal reaches further than LLVM's fusions. It reads no types but the format of an `fdiv`'s
literal, and does not ask whether the value loaded is a product, nor whether fusing changes the
result, so it refuses modules whose products are exact, where the fused result equals the
separately rounded one. CUDA contracts by default: the kernel `k07_local_const` of the test
corpus stores products of small integers to a local array and sums them through loads, and its
threads end `unsupported` at the first such addition, though both results agree. The exact answer
would offer the fused result wherever the value read is a product, which needs the product's
operands to travel with its value through memory, returns and arguments.

# The configuration
%%%
tag := "floating-point-the-configuration"
%%%

Two settings, {name}`FpCfg`, the field `fp` of the semantics' configuration
({ref "semantics-the-machine"}[The machine]), decide what a run does with the candidates; neither
changes the set of a module's behaviours. One, {name}`NanDefault`, orders a NaN result's
candidates. The other, {name}`FpReads`, says when a result reads the internal oracle. Both are
fixed for the whole run; `llvm2lean-run --nan-default` and `--fp-reads` set them.

:::table +header
*
  * setting
  * values
  * default
  * what it changes
*
  * NaN ordering
  * `preferred`, `propagate`
  * `preferred`
  * which NaN the answer `0` gives: the positive preferred NaN, or the one LLVM's constant folder
    computes when it is a candidate
*
  * reads
  * `several`, `always`
  * `several`
  * whether a result with one candidate reads the oracle
:::

`preferred` is what llubi returns in its deterministic mode, and what Lean's model of floating
point packs for a NaN, so a deterministic run gives the reference's bits. `propagate` reproduces
LLVM's constant folder instead.

`several` reads only when there is a choice. A run in which every operation has one allowed
result then reads nothing, and the differential test, which compares the interpreter's runs with
the references', decides it bit by bit ({ref "fidelity-the-differential-test"}[The differential
test]).

`always` serves refinement proofs ({ref "refinement"}[Refinement]), which show that every behaviour
of a rewritten program, the target, is one of the original's, the source, by matching the target's
oracle reads with the source's. Under `always`, how many times a step reads depends on the
instruction, its flags and its recorded contractions, and on its own earlier answers, never on its
operands' values, so a source and a target of the same shape read at the same positions, as
`freeze`'s always do, for the reason {ref "types-and-values-freeze"}[Freeze] gives; `freeze` has no
`several` mode. Under `several`, a source with a poison operand reads nothing where a target with a
NaN reads once; the proof then needs FVM's congruences that let a refinement insert or drop a read
({ref "choice-layer-refinement-through-bind" (remote := "fvm")}[FVM's manual, "Refinement through
bind"]).

# Coverage and readings
%%%
tag := "floating-point-coverage-and-readings"
%%%

The table gives the status of each floating-point construct.

:::table +header
*
  * construct
  * status
*
  * `fadd`, `fsub`, `fmul`, `fdiv`, `frem`, `fcmp`, `fptrunc`, `fpext`, `fptoui`, `fptosi`,
    `uitofp`, `sitofp` on `half`, `bfloat`, `float`, `double` and `fp128`
  * modelled
*
  * `fneg` on every scalar format, `llvm.fabs`, `llvm.copysign`
  * modelled, as bit operations
*
  * `llvm.fma`, `llvm.fmuladd`, `llvm.sqrt`, `llvm.floor`, `llvm.ceil`, `llvm.trunc`,
    `llvm.round`, `llvm.roundeven`, `llvm.rint`, `llvm.nearbyint`, the six minimum and maximum
    intrinsics, on those formats
  * modelled
*
  * `nnan`, `ninf`, `nsz`; `contract` on the recorded patterns
  * modelled
*
  * `atomicrmw fadd` and `fsub`
  * modelled ({ref "memory-model-atomic-accesses-and-read-modify-writes"}[Atomic accesses and
    read-modify-writes])
*
  * `nofpclass`, `!nofpclass`
  * modelled, but refused on `x86_fp80` and on aggregates
    ({ref "attributes-value-checks"}[Value checks],
    {ref "memory-access-metadata-on-a-load"}[Metadata on a load])
*
  * `reassoc`, `fast`; `arcp` and `afn` but on `fcmp`; value flags on `select`, phi and call;
    `contract` on `fptrunc`
  * refused
*
  * `x86_fp80` arithmetic, `fcmp`, conversions, `fneg` with a value flag, `llvm.fma` and
    `llvm.fmuladd`; `ppc_fp128`; the floating-point instructions, `llvm.fma` and `llvm.fmuladd`
    on vectors
  * refused
*
  * `llvm.sqrt`, the rounding and the minimum and maximum intrinsics on `x86_fp80` or on vectors
  * `unsupported`
*
  * `strictfp`, a `denormal_fpenv`, `"denormal-fp-math"` or `"denormal-fp-math-f32"` other than
    IEEE's, in a function with floating-point math; `!fpmath`
  * refused
*
  * a loop whose hints let LLVM reorder floating-point reductions, in a module with
    floating-point arithmetic
  * refused ({ref "metadata-loops-with-vectorize-hints"}[Loops with vectorize hints])
*
  * the saturating conversions `llvm.fptoui.sat` and `llvm.fptosi.sat`, `llvm.fptrunc.round`,
    the constrained intrinsics, the intrinsics that read or set the floating-point environment,
    `llvm.is.fpclass`
  * refused, as intrinsics outside the semantics
*
  * `atomicrmw` with the other floating-point operations (`fmax` and its family)
  * refused
*
  * a contraction through an `fneg`, a negating `fsub` or `fmul`, a `select`, a phi or
    `x ± 1.0` without `contract`, or through a phi whose product the instruction cannot read,
    where its guard holds; a contraction behind two guards (a `select` arm or a phi edge below
    another), where the outer one holds; a `<math.h>` built-in reached from a function
    whose floating-point environment may not be the default one
  * `unsupported`
*
  * a contraction formed across passes: in a module where a product or a sum of `x ± 1.0` may
    reach memory or a call, an `fadd`, `fsub` or `fmul` with `contract` whose operand is loaded,
    returned by a call or a parameter, also where no fusion can occur
    ({ref "floating-point-floating-point-contraction-across-passes"}[Floating-point contraction
    across passes])
  * `unsupported`
:::

The chapter takes nine readings of LangRef. One has its reasons in
{ref "readings"}[Readings of LangRef]: `llvm.minnum` and `llvm.maxnum` treat `-0.0` as less than
`+0.0`, as the text says and native x86-64 code does not
({ref "readings-signed-zeros-in-llvmminnum-and-llvmmaxnum"}[Signed zeros in `llvm.minnum` and
`llvm.maxnum`]). The other eight have theirs in the section that states them:

- `bfloat` computes by the standard's rules ({ref "floating-point-formats"}[Formats]);
- the denormal string attributes are refused, and `llvm.rint` and `llvm.nearbyint` are
  `llvm.roundeven` ({ref "floating-point-the-default-environment"}[The default environment]);
- x86-64 adds no NaN payloads of its own to a NaN result, and `nvptx64` is read as x86-64
  ({ref "floating-point-nans"}[NaNs]);
- `nsz` flips the operands' zeros, not the result's
  ({ref "floating-point-fast-math-flags"}[Fast math flags]);
- `reassoc` on `fcmp` is refused ({ref "floating-point-reassoc-and-fast-on-fcmp"}[`reassoc` and
  `fast` on `fcmp`]);
- a contraction through an `fneg`, a negating `fsub` or `fmul`, a `select`, a phi or the `fadd`
  or `fsub` of `x ± 1.0` without `contract` is `unsupported`, and `contract` on `fptrunc` is
  refused ({ref "floating-point-contractions"}[Contractions]).

The operations are checked, on tables of operands that include the NaN cases, against `APFloat`,
the floating-point library behind LLVM's constant folder, against llubi, and for the square root
against a reference of its own ({ref "fidelity-the-value-tables"}[The value tables]).

```lean -show
end FloatingPointChapter
```
