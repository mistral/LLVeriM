import VersoManual
import FVM.Core
import FVM.Libraries.IEEEFloat

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

set_option pp.rawOnError true
-- The repository wraps Lean at 100 columns; Verso warns from 60 by default.
set_option verso.code.warnLineLength 100

#doc (Manual) "IEEE floating point" =>
%%%
tag := "ieee-float"
%%%

A language's definition must say what each floating-point operation gives, to the bit: the bits of
its result in the rounding mode that the program selects, and the exceptions that it raises. It must
also leave open what the floating-point standard leaves open, such as the bits of a result that is
not a number. Lean's own model of floating point, {name}`Float.Model`, gives the values, but its
arithmetic rounds only to nearest, ties to even, and it raises no exception.

The library `IEEEFloat` gives a language the standard's binary arithmetic, conversions and
comparisons ({ref "ieee-float-what-a-language-gets"}[What it offers]), exact to the bit, in
each rounding mode and with the exceptions (the values of rounding, the arithmetic and two
conversions proved against Lean's model at roundTiesToEven; the rest tested), and, outside the
standard, a mode that flushes subnormal numbers to zero. Where the standard leaves a result open,
such as which NaN it is, an operation says what happened and the language decides what it gives.
The library serves a language whose machine follows an instruction set, with its rounding modes
and its flags, as well as one that rounds to nearest and ignores the flags.

In Lean's own mode, to nearest with ties to even, the values of rounding, the arithmetic and two
conversions are proved to agree with Lean's, and the error of rounding, division and the square
root is bounded. Independent tests cover most of the rest. The
conversion from a rational, which a front end uses to read literals, has neither: only a few cases
written by hand check it ({ref "ieee-float-what-the-library-leaves-open"}[Limits]).

The standard is IEEE 754-2019, the IEEE's standard for floating-point arithmetic, 2019 edition; the
code cites its clauses as §n. The library builds on none of the layers of the {ref "core"}[core],
FVM's pipeline and the layers that extend it: it imports only `Init`, where Lean's model lives, and
the core does not import it. Its operations are plain Lean functions on bits, with no monad. A
language on FVM imports both, and calls them from the commands of its own monad
({ref "ieee-float-a-languages-addition-from-start-to-end"}[A language's addition, from start to
end]). The chapter's parts:

:::table +header
*
  * part
  * what it gives
*
  * {ref "ieee-float-what-a-language-supplies"}[What a language supplies]
  * the choices left to a language, from its formats to the state that keeps its mode and flags
*
  * {ref "ieee-float-what-a-language-gets"}[What it offers]
  * the operations by family, with their calls and results
*
  * {ref "ieee-float-a-languages-addition-from-start-to-end"}[A language's addition, from start to
    end]
  * one operation of a language wired to the library, from the choices it supplies to a checked
    result, and its place in a language on FVM
*
  * {ref "ieee-float-what-is-proved-and-what-is-tested"}[What it guarantees]
  * the theorems, each with what it says, how close a rounded value is, and the tests, with where
    their expected results come from
*
  * {ref "ieee-float-what-the-library-leaves-open"}[Limits]
  * the operations without an agreement theorem, what the standard has and the library does not,
    and what is tested but not proved
*
  * {ref "ieee-float-how-it-works"}[How it works]
  * rounding in each of the standard's five modes, built from Lean's own rounding, and the
    arithmetic operations, built on the case analysis of Lean's
:::

The {ref "ieee-float-reference"}[reference] lists every module and the tests.

```lean -show
namespace IEEEFloatChapter

open FVM.IEEEFloat
```

# What a language supplies
%%%
tag := "ieee-float-what-a-language-supplies"
%%%

A language supplies what the library leaves to it:

- the format of each of its floating-point types
  ({ref "ieee-float-encodings-and-values"}[Encodings and values]);
- the rounding mode, one of the standard's five
  ({ref "ieee-float-the-rounding-mode"}[The rounding mode]);
- two rules for the exception flags
  ({ref "ieee-float-exception-flags-and-the-implementations-options"}[Exception flags and the
  implementation's options]);
- the bits of a result that is not a number, and the default NaN of each operation
  ({ref "ieee-float-flagged-values-and-the-nan-a-language-chooses"}[Flagged values and the NaN a
  language chooses]);
- which results a minimum or a maximum may give
  ({ref "ieee-float-minimum-maximum-and-their-latitude"}[Minimum, maximum and their latitude]);
- what a conversion to an integer gives when there is no integer to give
  ({ref "ieee-float-the-result-of-a-conversion-to-an-integer"}[The result of a conversion to an
  integer]);
- whether, and how, subnormal numbers are flushed to zero, if the language has such a mode
  ({ref "ieee-float-flushing-subnormal-numbers-to-zero"}[Flushing subnormal numbers to zero]);
- a state that keeps the rounding mode and accrues the flags, if the language has them
  ({ref "ieee-float-a-languages-addition-from-start-to-end"}[A language's addition, from start to
  end]).

## Encodings and values
%%%
tag := "ieee-float-encodings-and-values"
%%%

A floating-point datum has two views. Its _encoding_ is the string of bits that a language stores,
loads and returns: {name}`FVM.IEEEFloat.Bits` `fmt`, the sign bit on top, then the exponent field,
then the fraction field. Its _value_ is the number that the bits stand for, Lean's
{name}`Float.Model.UnpackedFloat`: a NaN (the standard's "not a number"), a signed infinity, a
signed zero, or a signed _finite_ value `m · 2^e`, with `m` positive. As in Lean's model, and unlike
the standard, whose finite numbers include the zeros, a finite value in this chapter is never a
zero. {name}`FVM.IEEEFloat.unpack` decodes an encoding to its value. The operations compute on
values, and a language encodes their results back to bits; how a NaN's bits are chosen has a section
of its own ({ref "ieee-float-flagged-values-and-the-nan-a-language-chooses"}[Flagged values and the
NaN a language chooses]).

Two views are needed because decoding forgets what the standard lets a program see in a NaN. A
NaN's encoding carries a sign and a _payload_, the fraction bits other than the top one. The top
fraction bit is the _quiet bit_: set, the NaN is _quiet_; clear, it is _signalling_, and an
arithmetic operation, a conversion or a comparison on it raises the invalid exception. The value
keeps none of this, so every question about which NaN it is reads the encoding's fields
({name}`FVM.IEEEFloat.isSignaling`), never the value.

A format is Lean's {name}`Float.Model.Format`: its numbers of fraction bits and of exponent bits.
Every operation but the sign operations takes it as a parameter `fmt` (a conversion between formats
takes two, `src` and `dst`). A language may define its own, with at least one fraction bit and two
exponent bits, in the standard's layout: a sign bit, an exponent field whose all-ones value encodes
an infinity or a NaN, and a significand with an implicit leading bit. An 8-bit format with five
exponent bits and two fraction bits fits. One whose all-ones exponent still encodes numbers, with
no infinity, does not: the library would read those numbers as infinities and NaNs
({ref "ieee-float-what-the-library-leaves-open"}[Limits]). The operations and the theorems take any
format in the standard's layout; the tests check the five that the library names:

- binary16, binary32, binary64 and binary128, the standard's binary interchange formats of 16 to
  128 bits;
- bfloat16 ("brain floating point"), a 16-bit format first introduced in Google's DistBelief and
  TensorFlow, the top half of binary32.

A format's fields fix the magnitudes that rounding, tininess and flushing speak of. The standard
names two exponents: `emax`, that of the largest finite numbers, which is the exponent bias, and
`emin = 1 − emax`, that of the least normal ones. Under the least normal magnitude `2^emin`, the
_subnormal numbers_ fill the gap to zero: they are the non-zero multiples of `2^minExponent` of
magnitude less than `2^emin`, with `minExponent` Lean's {name}`Float.Model.Format.minExponent`. The
rest of the chapter uses these names:

:::table +header
*
  * name
  * in the format's fields
  * binary32
*
  * `p`, the precision: the significand's bits, the implicit bit counted
  * the fraction bits plus one, Lean's {name}`Float.Model.Format.mantissaBits`
  * 24
*
  * `emax`, the exponent bias
  * `2^(k − 1) − 1`, with `k` exponent bits
  * 127
*
  * `emin`
  * `1 − emax`
  * −126
*
  * the least normal magnitude
  * `2^emin`
  * `2^-126`
*
  * the least subnormal magnitude, the spacing of the subnormal numbers
  * `2^minExponent`, `minExponent = emin − (p − 1)`
  * `2^-149`
*
  * the largest finite magnitude
  * `(2^p − 1) · 2^(emax + 1 − p)`
  * `(2^24 − 1) · 2^104`
*
  * the _unit in the last place_ at a magnitude `v`: the spacing of the format's numbers there
  * `2^(j − (p − 1))` for `2^j ≤ v < 2^(j + 1)` and `j ≥ emin`; `2^minExponent` for `v < 2^emin`
  * `2^-23` at 1
*
  * the _overflow threshold_, the largest finite magnitude plus half its unit in the last place
  * `2^(emax + 1) − 2^(emax − p)`
  * `2^128 − 2^103`
:::

The standard's ten classes of a datum (a negative subnormal number, a quiet NaN, …) and its sign
operations, which change the sign bit only, are in the Reference.

*A reading aid.* Every computed example of this chapter is binary32, written in hexadecimal, except
the binary64 operands of one conversion.
`0x3F800000` is 1.0: sign 0, exponent field 127 (the bias, so the exponent is 0), fraction 0.
`0x7F800001` is a signalling NaN: exponent field all ones, quiet bit clear, payload 1. Setting its
quiet bit gives the quiet NaN `0x7FC00001`. The quiet NaN `0xFFC12345`, with another sign and
payload, decodes to the same value as `0x7F800001`: Lean's one NaN value.

```lean
#guard expField binary32 0x3F800000#32 == 127 && fracField binary32 0x3F800000#32 == 0
#guard isSignaling binary32 0x7F800001#32
#guard quiet binary32 0x7F800001#32 == 0x7FC00001#32
#guard unpack binary32 0x7F800001#32 == unpack binary32 0xFFC12345#32
```

## The rounding mode
%%%
tag := "ieee-float-the-rounding-mode"
%%%

Every operation that rounds takes the rounding mode as a parameter `rm`. The modes are the
standard's five rounding-direction attributes (§4.3), as constructors of
{name}`FVM.IEEEFloat.RoundingMode`:

- {name FVM.IEEEFloat.RoundingMode.rne}`rne`, roundTiesToEven: to the nearest value, a tie to the
  one with an even significand;
- {name FVM.IEEEFloat.RoundingMode.rna}`rna`, roundTiesToAway: to the nearest value, a tie away from
  zero;
- {name FVM.IEEEFloat.RoundingMode.rtz}`rtz`, roundTowardZero;
- {name FVM.IEEEFloat.RoundingMode.rup}`rup`, roundTowardPositive;
- {name FVM.IEEEFloat.RoundingMode.rdn}`rdn`, roundTowardNegative.

The last three are the _directed_ modes. What a mode changes is in
{ref "ieee-float-rounding-in-every-mode"}[Rounding in every mode].

## Exception flags and the implementation's options
%%%
tag := "ieee-float-exception-flags-and-the-implementations-options"
%%%

An instruction set records the exceptions that each operation raises, and a program can read
them; a language that rounds to nearest and has no flags ignores them. So every operation but the
comparison relation, the sign operations, the classification and the rational value of an encoding
returns, with its result, the standard's five _flags_ (§7) that it raises
({name}`FVM.IEEEFloat.Flags`): invalid, division by zero, overflow, underflow and inexact. They come
from these sources:

- rounding raises overflow, underflow and inexact;
- invalid comes from NaNs and from invalid operations such as `∞ − ∞`
  ({ref "ieee-float-flagged-values-and-the-nan-a-language-chooses"}[next section]), from a
  conversion to an integer that has no integer to give, and from a signalling comparison of a
  NaN ({ref "ieee-float-what-a-language-gets"}[What it offers]);
- division raises division by zero, for a finite number divided by zero.

Flags combine with `|||`, which keeps every flag that either side raises
({name}`FVM.IEEEFloat.Flags.or`), and a language reads one by its field, such as `f.invalid`.

Underflow is raised when the result is _tiny_ and inexact. The standard allows two ways to detect
tininess, and the library defines both:

- _after rounding_: the value, rounded in the mode as though the exponent range were unbounded, is
  non-zero and of magnitude less than `2^emin`, the least normal magnitude
  ({ref "ieee-float-encodings-and-values"}[Encodings and values]);
- _before rounding_: the exact value, as though both the exponent range and the precision were
  unbounded, is non-zero and of magnitude less than `2^emin`.

They differ only on a value of magnitude just less than `2^emin` that, rounded with an unbounded
exponent range, becomes `2^emin`: it is tiny before rounding and not after.

The standard leaves two rules for the flags to the implementation, and implementations differ on
both. They are the fields of the _flag options_ ({name}`FVM.IEEEFloat.Config`):

- {name FVM.IEEEFloat.Config.tininess}`tininess`: how underflow detects tininess, after rounding
  ({name FVM.IEEEFloat.Tininess.afterRounding}`.afterRounding`) or before rounding
  ({name FVM.IEEEFloat.Tininess.beforeRounding}`.beforeRounding`);
- {name FVM.IEEEFloat.Config.fmaZeroInfQNaNInvalid}`fmaZeroInfQNaNInvalid`: whether a fused
  multiply-add `0 · ∞ + c` raises invalid when `c` is a quiet NaN (§7.2(c)).

A choice fixed in the library would be wrong for some language. So the operations whose flags
depend on them take the flag options as a parameter, and a language sets them once. The
defaults, {name FVM.IEEEFloat.Tininess.afterRounding}`.afterRounding` and `true`
({name}`FVM.IEEEFloat.Config.defaultTininess`,
{name}`FVM.IEEEFloat.Config.defaultFmaZeroInfQNaNInvalid`), together
{name}`FVM.IEEEFloat.Config.riscv`, are those of the single-precision floating point of RISC-V (its
F extension), the open instruction set behind the tests
({ref "ieee-float-what-is-proved-and-what-is-tested"}[What it guarantees]).

```lean
example : ({} : FVM.IEEEFloat.Config) = FVM.IEEEFloat.Config.riscv := rfl
example : FVM.IEEEFloat.Config.riscv =
    { tininess := .afterRounding, fmaZeroInfQNaNInvalid := true } := rfl
```

The flag options change flags only, never a value, so the values, and the theorems that they
agree with Lean's, hold for every choice of them.

*Tininess both ways.* The binary32 product of `1 + 2^-23` and the largest subnormal number,
`2^-126 − 2^-149`, is `2^-126 (1 − 2^-46)`, just less than the least normal magnitude `2^-126`; at
roundTiesToEven it gives `2^-126`, inexact. The example reads the flags of this product,
`mul cfg binary32 .rne x y` under the flag options `cfg`, with the default options and with
tininess detected before rounding:

```lean
def productFlags (cfg : FVM.IEEEFloat.Config) : Flags :=
  (mul cfg binary32 .rne 0x3F800001#32 0x007FFFFF#32).flags

#guard productFlags {} == { inexact := true }
#guard productFlags { tininess := .beforeRounding } == { underflow := true, inexact := true }
```

Notice that only underflow differs. Rounded with an unbounded exponent range, the product is
`2^-126`, so it is not tiny after rounding, while its exact value is tiny.

## Flagged values and the NaN a language chooses
%%%
tag := "ieee-float-flagged-values-and-the-nan-a-language-chooses"
%%%

The standard says when a result is a NaN, but it only recommends which payload the NaN carries
(§6.2.3). Languages and instruction sets choose differently: some always give one canonical NaN,
some give the first NaN operand made quiet, and some leave the choice open to the implementation.
A library that fixed one of these would be wrong for the others.

So an arithmetic operation, a conversion to a floating-point format, or a minimum or maximum does
not say which NaN it gives. It returns a _flagged value_ ({name}`FVM.IEEEFloat.Out` `fmt`): its
value, rounded for the format, and the flags that it raises. A NaN value is Lean's
{name Float.Model.UnpackedFloat.notANumber}`.notANumber`, whichever NaN it will be. An arithmetic
operation takes the flag options, the format and the mode before its operands: `add cfg fmt rm x y`.

The language says which NaN in its _NaN policy_ ({name}`FVM.IEEEFloat.NaNPolicy` `fmt α`): a
function from the operands, in order, and a _default NaN_ to a result of a type `α` that the
language picks. The default NaN is the operation's own NaN, which the language computes for each
operation: the canonical NaN, for instance, or, for a conversion between formats, the operand's
payload carried into the new format ({ref "ieee-float-what-a-language-gets"}[What it offers]).
Because it comes with the operands, the policy need not know the operation: one policy serves every
operation of a format.

{name}`FVM.IEEEFloat.Out.resolve` turns a flagged value into the language's result: a number gives
its encoding, and a NaN the policy's answer. It takes, in order, the policy, a function `num`, the
operands, the default NaN and the flagged value. `num` turns a number's encoding into a result of
type `α`, so that a number and a NaN give results of one type: with `α` the encodings, `num` is the
identity. The result leaves the flags out; they stay in the flagged value. A language with one NaN
can call {name}`FVM.IEEEFloat.Out.toBits` instead, which takes that NaN and returns the encoding
with the flags.

With `α` a list of encodings, the policy gives the _candidates_ of a language that leaves the NaN
open, and `num` makes a number's encoding a one-element list. The language draws one candidate with
a decoded choice of the core's {ref "choice-layer-decoded-choices"}[choice layer]: a command that
reads an oracle, the function that resolves a run's choices, and maps the answer to a value. The
candidates are the choice's allowed set, the values that it may take. The running example's
variant shows the draw
({ref "ieee-float-a-languages-addition-from-start-to-end"}[A language's addition, from start to
end]).

The invalid flag of NaNs in a flagged value does not depend on the policy. The library raises it for
a signalling operand, or for a NaN value from operands none of which is a NaN, as for `∞ − ∞` or
`0 / 0`, also when {name FVM.IEEEFloat.ofRat}`ofRat` reads `0/0`; the fused multiply-add adds the
case of its flag option (previous section).

*Two policies on three cases.* The two policies that follow give the canonical NaN `0x7FC00000`,
and the first NaN operand made quiet or else the default NaN. They resolve the sum of a quiet NaN
and 1.0, the sum of a signalling NaN and 1.0, and `0 / 0`, at roundTiesToEven (`.rne`) with the
default flag options `{}`, and with the canonical NaN as the default NaN:

```lean
def canonical : NaNPolicy binary32 (Bits binary32) := fun _ _ => canonicalNaN binary32

def firstQuiet : NaNPolicy binary32 (Bits binary32) := fun ins dflt =>
  match ins.find? (isNaN binary32) with
  | some x => quiet binary32 x
  | none => dflt

def resolved (pol : NaNPolicy binary32 (Bits binary32))
    (op : Bits binary32 → Bits binary32 → Out binary32) (x y : Bits binary32) :
    Bits binary32 × Flags :=
  let o := op x y
  (o.resolve pol id [x, y] (canonicalNaN binary32), o.flags)

def add32 := add {} binary32 .rne
def div32 := div {} binary32 .rne
def onlyInvalid : Flags := { invalid := true }

#guard resolved canonical add32 0xFFC12345#32 0x3F800000#32 == (0x7FC00000#32, {})
#guard resolved firstQuiet add32 0xFFC12345#32 0x3F800000#32 == (0xFFC12345#32, {})
#guard resolved canonical add32 0x7F800001#32 0x3F800000#32 == (0x7FC00000#32, onlyInvalid)
#guard resolved firstQuiet add32 0x7F800001#32 0x3F800000#32 == (0x7FC00001#32, onlyInvalid)
#guard resolved canonical div32 0x00000000#32 0x00000000#32 == (0x7FC00000#32, onlyInvalid)
#guard resolved firstQuiet div32 0x00000000#32 0x00000000#32 == (0x7FC00000#32, onlyInvalid)
```

Notice that each case's flagged value is the same under both policies: only its resolution
differs. The quiet NaN raises nothing and the signalling one raises invalid, under either policy.
`0 / 0` has no NaN operand, so the second policy gives the default NaN, here the canonical NaN too.
A language that leaves the choice open would take both encodings as candidates.

## Minimum, maximum and their latitude
%%%
tag := "ieee-float-minimum-maximum-and-their-latitude"
%%%

The standard's four operations of §9.6 return one of their operands or a NaN, and order −0 before
+0:

- minimum and maximum give a NaN when either operand is a NaN;
- minimumNumber and maximumNumber ignore a NaN beside a number, and give a NaN only when both
  operands are NaNs.

All four raise invalid when an operand is a signalling NaN, and no other flag.

Some languages, and older hardware, follow minNum and maxNum of IEEE 754-2008, the standard's
previous edition. These treat +0 and −0 as equal, so either may be returned, and give a NaN for a
signalling NaN operand. Other languages allow either the 2019 result or the 2008 one. A function
gives one result, so it cannot describe a language that allows several.

A _min/max rule_ ({name}`FVM.IEEEFloat.MinMaxRule`) describes what a language allows, in three
fields:

- {name FVM.IEEEFloat.MinMaxRule.propagate}`propagate`, which has no default: whether a NaN operand
  gives a NaN, as in minimum and maximum, or is ignored beside a number, as in minimumNumber and
  maximumNumber;
- {name FVM.IEEEFloat.MinMaxRule.sNaN}`sNaN`: when NaNs are ignored, what a signalling NaN beside a
  number gives ({name}`FVM.IEEEFloat.SNaNRule`): the number
  ({name FVM.IEEEFloat.SNaNRule.asQuiet}`.asQuiet`, as for a quiet NaN), a NaN
  ({name FVM.IEEEFloat.SNaNRule.nan}`.nan`), or either
  ({name FVM.IEEEFloat.SNaNRule.either}`.either`);
- {name FVM.IEEEFloat.MinMaxRule.zeroEither}`zeroEither`: whether +0 and −0 may give either operand.

The last two default to no latitude: {name FVM.IEEEFloat.SNaNRule.asQuiet}`.asQuiet`, and −0 before
+0. minNum and maxNum are one rule, {name}`FVM.IEEEFloat.MinMaxRule.ieee2008`: NaNs ignored, a
signalling NaN giving a NaN, and either zero.

{name}`FVM.IEEEFloat.minCands` `r fmt x y` lists the candidate flagged values that the rule `r`
allows for the minimum of `x` and `y`, and {name}`FVM.IEEEFloat.maxCands` for the maximum. Each
candidate's value is an operand's or a NaN, as the standard's operations require, and when the 2019
operation's result is among them, it comes first. Every candidate raises the same flags: invalid
when an operand is a signalling NaN.

A language with one result takes the list's one candidate. Under a rule with no latitude that
candidate is the 2019 operation's result, which the library also gives directly
({name}`FVM.IEEEFloat.minimum`, {name}`FVM.IEEEFloat.minimumNumber` and their mirrors for the
maximum). A rule can also allow one result that is not the 2019 one: with NaNs ignored,
`sNaN := .nan` and no latitude for zeros, a signalling NaN beside a number gives a NaN only. The
running example's variant draws among several results
({ref "ieee-float-a-languages-addition-from-start-to-end"}[A language's addition, from start to
end]).

*Candidates under three rules.* The rules of minimum, of minimumNumber (both with no latitude) and
of minNum, each on `min(+0, −0)` and on the minimum of a signalling NaN and 1.0. Each candidate is
shown as its encoding, a NaN as the canonical NaN, and whether it raises invalid:

```lean
def cands (r : MinMaxRule) (x y : Bits binary32) : List (Bits binary32 × Bool) :=
  (minCands r binary32 x y).map fun o =>
    let (b, f) := o.toBits (canonicalNaN binary32)
    (b, f.invalid)

#guard cands { propagate := true } 0x00000000#32 0x80000000#32 == [(0x80000000#32, false)]
#guard cands { propagate := false } 0x00000000#32 0x80000000#32 == [(0x80000000#32, false)]
#guard cands MinMaxRule.ieee2008 0x00000000#32 0x80000000#32 ==
  [(0x80000000#32, false), (0x00000000#32, false)]

#guard cands { propagate := true } 0x7F800001#32 0x3F800000#32 == [(0x7FC00000#32, true)]
#guard cands { propagate := false } 0x7F800001#32 0x3F800000#32 == [(0x3F800000#32, true)]
#guard cands MinMaxRule.ieee2008 0x7F800001#32 0x3F800000#32 == [(0x7FC00000#32, true)]
```

Notice that latitude shows up as more candidates, the 2019 result first: −0 for the zeros, under
minNum too. On the signalling NaN, minNum allows only a NaN where minimumNumber gives 1.0: a rule
can allow another result, not only more.

## The result of a conversion to an integer
%%%
tag := "ieee-float-the-result-of-a-conversion-to-an-integer"
%%%

A conversion to an integer is the call `toInt fmt rm signed w exact x`
({name}`FVM.IEEEFloat.toInt`): the format, the mode, whether the integer is signed, its width `w`,
`exact`, and the operand. With `exact`, an in-range result that rounding changed raises inexact, as
the standard's convertToIntegerExact does. The conversion returns, with the flags, an
{name}`FVM.IEEEFloat.IntRes` `w` rather than an integer:

- {name FVM.IEEEFloat.IntRes.ok}`.ok` `v`: the rounded integer `v`, when it fits in `w` bits;
- {name FVM.IEEEFloat.IntRes.nan}`.nan`: the operand is a NaN;
- {name FVM.IEEEFloat.IntRes.over}`.over` `neg`: the operand is an infinity, or out of range after
  rounding; `neg` is `true` for a value less than the range and `false` for one greater than
  it.

The last two raise invalid. They have no integer of that width to give, and languages map them
differently: to a value they leave undefined, to a saturated value, or to a trap. This is the split
of the NaN policy again: the library says what happened, and the language says what it gives.

*Three conversions.* 123.5, 300.0 and the canonical NaN, each converted toward zero to a signed
8-bit integer, with `exact` off:

```lean
#guard toInt binary32 .rtz true 8 false 0x42F70000#32 == (IntRes.ok 123#8, {})
#guard toInt binary32 .rtz true 8 false 0x43960000#32 == (IntRes.over false, onlyInvalid)
#guard toInt binary32 .rtz true 8 false 0x7FC00000#32 == (IntRes.nan, onlyInvalid)
```

Notice that 123.5 loses its half without the inexact flag, since `exact` is off. 300.0 is greater
than the range, so the Boolean of {name FVM.IEEEFloat.IntRes.over}`.over` is `false`, and a language
that saturates gives 127 for it.

## Flushing subnormal numbers to zero
%%%
tag := "ieee-float-flushing-subnormal-numbers-to-zero"
%%%

The standard's arithmetic underflows gradually: a result of magnitude less than `2^emin` is
rounded among the subnormal numbers (§3.4, §7.5). Some instruction sets have a mode without them,
in which a subnormal operand is read as a zero and a subnormal result is replaced by one: both are
_flushed_. The standard does not define the mode, and the instruction sets that have it differ in
each of its details, so the library fixes none: a language with such a mode states its _flush
rule_ ({name}`FVM.IEEEFloat.Flush`).

*The rule.* A flush rule has seven fields, none with a default, in three groups:

- operands: {name FVM.IEEEFloat.Flush.inputs}`inputs`, whether a subnormal operand is read as a
  zero, and {name FVM.IEEEFloat.Flush.inputSign}`inputSign`, the sign of that zero
  ({name}`FVM.IEEEFloat.FlushSign`): the operand's own, or always +0;
- results: {name FVM.IEEEFloat.Flush.results}`results`, whether results are flushed;
  {name FVM.IEEEFloat.Flush.test}`test`, which ones ({name}`FVM.IEEEFloat.FlushTest`); and
  {name FVM.IEEEFloat.Flush.resultSign}`resultSign`, the sign of the zero that replaces them;
- flags: {name FVM.IEEEFloat.Flush.underflow}`underflow` and
  {name FVM.IEEEFloat.Flush.inexact}`inexact`, the flags that a flushed result raises in place of
  the two that its rounding raised.

A default would give a language that chose otherwise another instruction set's zeros, signs or
flags, with nothing in its definition to show it. The two signs are separate fields because a mode
may read a subnormal operand as the zero of its sign and flush results to +0, or the reverse.

*Which results.* Rounding can carry a value of magnitude just less than `2^emin` up to `2^emin`,
a normal number, or a non-zero value down to zero. For such a value, "a subnormal result" can mean
the rounded result, or the exact one, tiny in one of the standard's two senses
({ref "ieee-float-exception-flags-and-the-implementations-options"}[Exception flags and the
implementation's options]). Instruction sets often say only "subnormal results", and their
implementations differ, so the rule's test picks a reading:
{name FVM.IEEEFloat.FlushTest.subnormal}`.subnormal` flushes a result that rounds to a subnormal
number, and {name FVM.IEEEFloat.FlushTest.tinyAfterRounding}`.tinyAfterRounding` and
{name FVM.IEEEFloat.FlushTest.tinyBeforeRounding}`.tinyBeforeRounding` flush a result that is tiny
after or before rounding.

Two roundings of one exact value just less than `2^emin` can differ, since they round at
different spacings. The format rounds it among the subnormal numbers, `2^minExponent` apart; an
unbounded exponent range keeps `p` bits there, so its numbers are half as far apart. The format
can thus round a value up to `2^emin` that, rounded with an unbounded exponent range, stays less
than `2^emin`: such a value is tiny after rounding, though its result is normal.

A non-zero exact result of magnitude less than `2^emin` is of one of the table's four kinds, and
the tests differ on all but the first; a result of magnitude at least `2^emin` is tiny in neither
sense, and every test keeps it:

:::table +header
*
  * the exact result
  * {name FVM.IEEEFloat.FlushTest.subnormal}`.subnormal`
  * {name FVM.IEEEFloat.FlushTest.tinyAfterRounding}`.tinyAfterRounding`
  * {name FVM.IEEEFloat.FlushTest.tinyBeforeRounding}`.tinyBeforeRounding`
*
  * rounds to a subnormal number
  * flushed
  * flushed
  * flushed
*
  * rounds to `2^emin`, but to less than `2^emin` with an unbounded exponent range
  * kept
  * flushed
  * flushed
*
  * rounds to `2^emin`, with an unbounded exponent range too
  * kept
  * kept
  * flushed
*
  * rounds to zero
  * kept
  * flushed
  * flushed
:::

Each test flushes what the one before it flushes, and more.

*How a tiny test sees tininess.* A tiny test needs the exact result, which the operation's flagged
value has lost, so it reads the underflow flag in its place. A tiny result that rounding changes
raises underflow, by the flag's definition; one that rounding leaves exact is a subnormal number;
and a result that is not tiny does neither. So, with tininess detected after rounding, a result is
tiny after rounding exactly when it is a subnormal number or raises underflow, and likewise before
rounding.

*The operation runs again.* The language's flag options may detect tininess the other way. So
{name}`FVM.IEEEFloat.Flush.result`, which applies a rule to an operation's result, takes the
operation as a function of the flag options, so that it can run it a second time, detecting tininess
the test's way. The options' tininess thus changes only the flags of a kept result, never which
results are flushed: under options that detect tininess before rounding, the after-rounding test
still keeps the table's third kind, which then raises underflow.

*An operation of the language's own.* The flag stands in for the exact result only when it is
that of the result's one rounding, so the operation given to
{name FVM.IEEEFloat.Flush.result}`Flush.result` must round at most once; the rule sees only a
function and cannot check it. An operation that rounds twice, a product and then a sum for
instance, can raise underflow at its first rounding and still give a normal result, which a tiny
test would then flush. The library's arithmetic operations, the fused multiply-add included, and
its conversion between formats each round at most once; a chain of two can round twice.

*The flags of a flushed result.* A kept result is the operation's, with its sign and flags. A
flushed one has the sign that the rule gives it, and the rule's underflow and inexact flags in place
of its rounding's, even when the rounding already gave a zero. The rule sets these two because the
instruction sets that flush differ on which of them they raise, and some raise neither. Rounding
raises no other flag for a result small enough to flush; a flag that does not come from rounding
stays: {name FVM.IEEEFloat.minimumNumber}`minimumNumber` of a signalling NaN and a subnormal number
gives that number with invalid, which stays when the number is flushed
({ref "ieee-float-what-a-language-gets"}[What it offers]).

*Operands read as zero.* An operand read as zero is a zero in every case of the operation: a
subnormal number times an infinity is `0 · ∞`, which is invalid; a division by a subnormal number
divides by zero; and the square root of a negative subnormal number read as −0 is −0, not a NaN.
Flushing never changes a NaN, so a signalling operand raises invalid either way, and a language's
NaN policy receives the same NaN operands.

*Three products and an infinity.* One product of each of the table's first three kinds, in
binary32 at roundTiesToEven, under a rule that flushes operands and results to the zero of their
sign and raises both flags; `fz.mul cfg fmt rm x y` is the product under the rule `fz`
({ref "ieee-float-what-a-language-gets"}[What it offers]). Each line gives the result with nothing
flushed, then under each test in turn:

- `1.5 · 2^-126` times `0.5`, exactly `0.75 · 2^-126`, subnormal;
- `(2^24 − 1) · 2^-86` times `2^-64`, exactly `2^-126 − 2^-150`: 24 bits, so less than `2^-126`
  with an unbounded exponent range, but, at the subnormal numbers' spacing `2^-149`, a tie that
  goes to the even `2^-126`;
- `18631 · 2^-80` times `1801 · 2^-71`, exactly `2^-126 − 2^-151`, since `18631 · 1801 = 2^25 − 1`:
  25 bits, which round to `2^-126` even with an unbounded exponent range.

The last lines multiply the least subnormal magnitude by +∞.

```lean
def flushRule (t : FlushTest) : Flush :=
  { inputs := true, inputSign := .keep, results := true, test := t, resultSign := .keep,
    underflow := true, inexact := true }

def flushMul (fz : Flush) (x y : Bits binary32) : Bits binary32 × Flags :=
  (fz.mul {} binary32 .rne x y).toBits (canonicalNaN binary32)

def underTests (x y : Bits binary32) : List (Bits binary32 × Flags) :=
  [Flush.off, flushRule .subnormal, flushRule .tinyAfterRounding,
    flushRule .tinyBeforeRounding].map (flushMul · x y)

def underflowInexact : Flags := { underflow := true, inexact := true }

#guard underTests 0x00C00000#32 0x3F000000#32 ==
  [(0x00600000#32, {}), (0x00000000#32, underflowInexact),
    (0x00000000#32, underflowInexact), (0x00000000#32, underflowInexact)]
#guard underTests 0x207FFFFF#32 0x1F800000#32 ==
  [(0x00800000#32, underflowInexact), (0x00800000#32, underflowInexact),
    (0x00000000#32, underflowInexact), (0x00000000#32, underflowInexact)]
#guard underTests 0x1E918E00#32 0x21612000#32 ==
  [(0x00800000#32, { inexact := true }), (0x00800000#32, { inexact := true }),
    (0x00800000#32, { inexact := true }), (0x00000000#32, underflowInexact)]

#guard flushMul Flush.off 0x00000001#32 0x7F800000#32 == (0x7F800000#32, {})
#guard flushMul (flushRule .subnormal) 0x00000001#32 0x7F800000#32 ==
  (0x7FC00000#32, onlyInvalid)
```

Notice the staircase: from one test to the next, one more product is flushed. Kept, the second
product raises underflow, since it is tiny after rounding, the default options' detection; the
third raises inexact alone. In the last lines the operand read as zero turns `+∞` into `0 · ∞`,
invalid.

# What it offers
%%%
tag := "ieee-float-what-a-language-gets"
%%%

A language imports the module `FVM.Libraries.IEEEFloat`, whose names are in the namespace
`FVM.IEEEFloat`. The table gives each operation's call, in its parameter order: a flush rule `fz`
then the flag options `cfg`, or `cfg`, or a min/max rule `r`, first when it takes them, then the
format ({ref "ieee-float-encodings-and-values"}[Encodings and values]), the rounding mode `rm`, the
other parameters, and the operands last. The {ref "ieee-float-reference"}[reference] lists the
operations module by module.

:::table +header
*
  * operations
  * call
  * result
*
  * arithmetic (§5.4.1): {name}`FVM.IEEEFloat.add`, {name}`FVM.IEEEFloat.sub`,
    {name}`FVM.IEEEFloat.mul`, {name}`FVM.IEEEFloat.div`, {name}`FVM.IEEEFloat.fma` (`x · y + z`
    rounded once), {name}`FVM.IEEEFloat.sqrt`
  * `add cfg fmt rm x y`, and so for {name FVM.IEEEFloat.sub}`sub`, {name FVM.IEEEFloat.mul}`mul`
    and {name FVM.IEEEFloat.div}`div`; `fma cfg fmt rm x y z`; `sqrt cfg fmt rm x`
  * a flagged value
*
  * conversion between formats ({name}`FVM.IEEEFloat.convert`)
  * `convert cfg src dst rm x`, with `x` of format `src`
  * a flagged value of `dst`
*
  * conversion from an integer ({name}`FVM.IEEEFloat.ofInt`), and from a rational
    ({name}`FVM.IEEEFloat.ofRat`), which a front end uses to read a literal
  * `ofInt cfg fmt rm n`, with `n` an {name}`Int`; `ofRat cfg fmt rm neg n d`, for `±n/d`,
    negative when `neg`
  * a flagged value
*
  * the rational value of an encoding of a zero or a finite value ({name}`FVM.IEEEFloat.toRat?`),
    which a front end uses to print a literal
  * `toRat? fmt x`
  * `some (neg, n, d)`, for `±n/d` with `d` a power of two, or `none` for an infinity or a NaN
*
  * rounding to an integral value of the same format ({name}`FVM.IEEEFloat.roundToIntegral`)
  * `roundToIntegral fmt rm exact x`; with `exact`, a changed value raises inexact
  * a flagged value
*
  * conversion to an integer ({name}`FVM.IEEEFloat.toInt`)
  * `toInt fmt rm signed w exact x`
  * an {name}`FVM.IEEEFloat.IntRes` `w` and the flags
*
  * comparison ({name}`FVM.IEEEFloat.compare`)
  * `compare fmt x y`
  * a relation, or `none` when unordered; no flags
*
  * the predicates {name}`FVM.IEEEFloat.eq`, {name}`FVM.IEEEFloat.lt` and {name}`FVM.IEEEFloat.le`
  * `lt fmt signaling x y`, and so for the other two
  * a Boolean and the flags
*
  * {name}`FVM.IEEEFloat.minimum`, {name}`FVM.IEEEFloat.maximum`,
    {name}`FVM.IEEEFloat.minimumNumber`, {name}`FVM.IEEEFloat.maximumNumber`; under a min/max rule,
    {name}`FVM.IEEEFloat.minCands` and {name}`FVM.IEEEFloat.maxCands`
  * `minimum fmt x y`, and so for the other three; `minCands r fmt x y`, and so for
    {name FVM.IEEEFloat.maxCands}`maxCands`
  * a flagged value; a list of them
*
  * the sign operations {name}`FVM.IEEEFloat.neg`, {name}`FVM.IEEEFloat.abs`,
    {name}`FVM.IEEEFloat.copySign`
  * `neg x`, `abs x`, `copySign x y`
  * an encoding of the same width
*
  * the arithmetic and the conversion between formats under a flush rule `fz`
    ({name}`FVM.IEEEFloat.Flush.add` and its siblings); any operation that rounds at most once,
    through {name}`FVM.IEEEFloat.Flush.result`
  * `fz.add cfg fmt rm x y`, and so for `sub`, `mul`, `div`, `fma`, `sqrt`; `fzSrc.convert fzDst
    cfg src dst rm x`; `fz.result cfg fmt op`, with `op` a function of the flag options
  * a flagged value
*
  * flushing an encoding to the zero of its sign ({name}`FVM.IEEEFloat.flushToZero`); whether one
    of the operands is subnormal ({name}`FVM.IEEEFloat.subnormalInput`)
  * `flushToZero fmt x`; `subnormalInput fmt xs`, with `xs` a list of operands
  * an encoding; a Boolean
:::

```lean -show
section Calls
variable (cfg : FVM.IEEEFloat.Config) (fmt src dst : Float.Model.Format) (rm : RoundingMode)
  (x y z : Bits fmt)
  (xs : Bits src) (i : Int) (b exact signed signaling : Bool) (n d w : Nat) (r : MinMaxRule)
example : Out fmt := add cfg fmt rm x y
example : Out fmt := sub cfg fmt rm x y
example : Out fmt := mul cfg fmt rm x y
example : Out fmt := div cfg fmt rm x y
example : Out fmt := fma cfg fmt rm x y z
example : Out fmt := sqrt cfg fmt rm x
example : Out dst := convert cfg src dst rm xs
example : Out fmt := ofInt cfg fmt rm i
example : Out fmt := ofRat cfg fmt rm b n d
example : Option (Bool × Nat × Nat) := toRat? fmt x
example : Out fmt := roundToIntegral fmt rm exact x
example : IntRes w × Flags := toInt fmt rm signed w exact x
example : Option Ordering := compare fmt x y
example : Bool × Flags := eq fmt signaling x y
example : Bool × Flags := lt fmt signaling x y
example : Bool × Flags := le fmt signaling x y
example : Out fmt := minimum fmt x y
example : Out fmt := maximum fmt x y
example : Out fmt := minimumNumber fmt x y
example : Out fmt := maximumNumber fmt x y
example : List (Out fmt) := minCands r fmt x y
example : List (Out fmt) := maxCands r fmt x y
example : Bits fmt := FVM.IEEEFloat.neg x
example : Bits fmt := FVM.IEEEFloat.abs x
example : Bits fmt := copySign x y
variable (fz fzSrc fzDst : Flush) (op : FVM.IEEEFloat.Config → Out fmt)
example : Out fmt := fz.add cfg fmt rm x y
example : Out dst := fzSrc.convert fzDst cfg src dst rm xs
example : Out fmt := fz.result cfg fmt op
example : Bits fmt := flushToZero fmt x
example : Bool := subnormalInput fmt [x, y]
end Calls
```

*Conversions between formats.* {name}`FVM.IEEEFloat.convert` returns a flagged value of `dst`, so
the policy that resolves its NaN is one of `dst`, and {name}`FVM.IEEEFloat.Out.resolve` takes the
operands as encodings of `dst`: the source operand, of `src`, cannot be one of them. A language that
carries the operand's NaN into the new format passes no operand and builds the default NaN itself,
from the operand's fields; the library has no function for that. The example narrows binary64 to
binary32, keeping a NaN's sign and the top bits of its payload, with
{name}`FVM.IEEEFloat.Out.toBits`, which gives that one NaN for every NaN result:

```lean
def narrowNaN (x : Bits binary64) : Bits binary32 :=
  let top : Bits binary32 := (fracField binary64 x >>> 29).setWidth 32
  quiet binary32 (copySign (infinity binary32 false ||| top) ((x >>> 32).setWidth 32))

def toSingle (x : Bits binary64) : Bits binary32 × Flags :=
  (convert {} binary64 binary32 .rne x).toBits (narrowNaN x)

#guard toSingle 0xFFF8000020000000#64 == (0xFFC00001#32, {})
#guard toSingle 0x7FF4000020000000#64 == (0x7FE00001#32, onlyInvalid)
#guard toSingle 0x3FF0000000000000#64 == (0x3F800000#32, {})
```

Notice that the quiet NaN keeps its sign and the top of its payload, that the signalling one comes
back quiet with the invalid flag, and that 1.0 ignores the default NaN.

*Comparisons.* {name}`FVM.IEEEFloat.compare` gives the relation alone and raises no flag: less,
equal, greater, or `none`, unordered, when an operand is a NaN, with +0 and −0 equal. The predicates
take their kind, `signaling`, after the format. The two kinds differ only in the invalid flag: the
signalling kind raises it for every NaN operand, the quiet kind for a signalling NaN only. The flags
do not depend on the operands' order, so `x > y` is `lt fmt signaling y x` and `x ≥ y` is
`le fmt signaling y x`. `x ≠ y` is the negation of the Boolean of {name}`FVM.IEEEFloat.eq`, true
when the operands are unordered, as in the standard's NotEqual predicates.

*Under a flush rule.* `fz.add cfg fmt rm x y` is {name FVM.IEEEFloat.add}`add` on the operands as
the rule `fz` reads them, its result flushed ({name}`FVM.IEEEFloat.Flush.add`), and so for the
other arithmetic operations ({ref "ieee-float-flushing-subnormal-numbers-to-zero"}[Flushing
subnormal numbers to zero]). The conversion takes two rules, the source format's for its operand
and the destination's for its result, since a rule may depend on the format.
{name}`FVM.IEEEFloat.Flush.off` flushes nothing.

Any other operation that rounds at most once goes through the two steps that these combine.
`fz.input fmt x` is the operand `x` as the rule reads it ({name}`FVM.IEEEFloat.Flush.input`), and
`fz.result cfg fmt op` is the flagged value of `op`, the operation as a function of the flag
options, with the rule applied to it. The example applies
{name FVM.IEEEFloat.minimumNumber}`minimumNumber`, which does not round and takes no flag options,
to a signalling NaN and the least subnormal number: with nothing flushed, under the rule of
{ref "ieee-float-flushing-subnormal-numbers-to-zero"}[Flushing subnormal numbers to zero]'s
example, and under that rule with operands kept:

```lean
def minUnder (fz : Flush) (x y : Bits binary32) : Bits binary32 × Flags :=
  (fz.result {} binary32 fun _ =>
    minimumNumber binary32 (fz.input binary32 x) (fz.input binary32 y)).toBits
    (canonicalNaN binary32)

#guard minUnder Flush.off 0x7F800001#32 0x00000001#32 == (0x00000001#32, onlyInvalid)
#guard minUnder (flushRule .subnormal) 0x7F800001#32 0x00000001#32 == (0x00000000#32, onlyInvalid)
#guard minUnder { flushRule .subnormal with inputs := false } 0x7F800001#32 0x00000001#32 ==
  (0x00000000#32, { invalid := true, underflow := true, inexact := true })
```

Notice that the example's rule reads the number as +0, so it flushes no result, and that, with
operands kept, it flushes the number itself, keeping invalid beside the rule's two flags. Under a
rule that flushes operands, {name}`FVM.IEEEFloat.subnormalInput` tells whether one was read as a
zero, for an instruction set that records that in a flag of its own; the standard has no such flag.

# A language's addition, from start to end
%%%
tag := "ieee-float-a-languages-addition-from-start-to-end"
%%%

*The running example: a language's addition.* A language whose machine follows an instruction set
keeps the rounding mode and the accrued flags in its state. Its addition reads the mode from the
state, adds with the language's flag options, resolves a NaN with its NaN policy, and adds the flags
to those accrued. The example wires it to the library in binary32, with the default flag options and
the policy `canonical` of
{ref "ieee-float-flagged-values-and-the-nan-a-language-chooses"}[Flagged values and the NaN a
language chooses]. Its first sum reappears in
{ref "ieee-float-rounding-in-every-mode"}[Rounding in every mode], where it is computed in each
mode. The end of this section places it in a language on FVM, and gives a variant that leaves the
NaN open.

Two additions run from a state in roundTowardPositive (`.rup`). The first is a tie: `1 + 2^-24`
lies exactly halfway between 1 and the next binary32 value, `1 + 2^-23`, and `0x33800000` is
`2^-24`. The second adds a signalling NaN and 1.0.

```lean
structure FpState where
  mode : RoundingMode
  accrued : Flags

def fadd (s : FpState) (x y : Bits binary32) : Bits binary32 × FpState :=
  let o := add {} binary32 s.mode x y
  (o.resolve canonical id [x, y] (canonicalNaN binary32),
    { s with accrued := s.accrued ||| o.flags })

def twoAdds : Bits binary32 × Bits binary32 × Flags :=
  let (a, s₁) := fadd { mode := .rup, accrued := {} } 0x3F800000#32 0x33800000#32
  let (b, s₂) := fadd s₁ 0x7F800001#32 0x3F800000#32
  (a, b, s₂.accrued)

def invalidInexact : Flags := { invalid := true, inexact := true }

#guard twoAdds == (0x3F800001#32, 0x7FC00000#32, invalidInexact)
```

Notice that the first addition takes its mode from the state and rounds up, and that the second
gives the canonical NaN. The state accrues the flag of each, as an instruction set's flag register
does.

*Where the addition sits.* `fadd` is a plain function, as the library's operations are. A language
on FVM holds the floating-point state in its own state, and calls `fadd` from the command of its
addition, in its monad. In the semantic monad `SemM ε σ E` ({name}`FVM.SemM`) of the
{ref "effects-layer"}[effects layer], `ε` is the language's outcomes, the ways a run stops without a
result, `σ` its state and `E` its events
({ref "effects-layer-four-effects-in-one-monad"}[Four effects in one monad]). With a state that is
the `FpState` alone, the command is one call of {name}`modifyGet`, which reads the state and writes
it back:

```lean
example {ε E : Type} (x y : Bits binary32) : FVM.SemM ε FpState E (Bits binary32) :=
  modifyGet (fadd · x y)
```

*A variant with an open NaN.* A language may instead let the NaN of a sum be any NaN operand made
quiet, or the canonical NaN. Its policy gives that list of candidates, and its addition draws one
with {name}`FVM.decode`, whose decoder `drawFrom` maps an oracle's answer to a candidate. The list
is never empty, so every answer lands in it, and an answer `i` less than its length gives the
candidate at index `i`, so each candidate is drawn under some oracle
({ref "choice-layer-soundness-and-completeness-of-a-decoder"}[Soundness and completeness of a
decoder]). A minimum under a rule with latitude is drawn the same way: each candidate of
{name}`FVM.IEEEFloat.minCands` resolves to a list, the lists are joined, and one draw picks the
result.

The code keeps roundTiesToEven and leaves out the floating-point state. The draw reads the oracle
of internal choices, `.int`, at a counter that the state keeps and that the draw advances
({name}`FVM.HasTicks`, {ref "effects-layer-reading-an-oracle-by-index"}[Reading an oracle by
index]). So a language that draws keeps the counters in its state beside its `FpState`. `ε` and
`E` play no part in the draw.

```lean
def anyNaN : NaNPolicy binary32 (List (Bits binary32)) := fun ins dflt =>
  (ins.filter (isNaN binary32)).map (quiet binary32) ++ [dflt]

def resolveAll (x y : Bits binary32) (o : Out binary32) : List (Bits binary32) :=
  o.resolve anyNaN (fun b => [b]) [x, y] (canonicalNaN binary32)

def addAll (x y : Bits binary32) := resolveAll x y (add {} binary32 .rne x y)

def minAll (r : MinMaxRule) (x y : Bits binary32) :=
  (minCands r binary32 x y).flatMap (resolveAll x y)

def drawFrom (cs : List (Bits binary32)) (a : Nat) : Bits binary32 :=
  cs.getD (a % cs.length) (canonicalNaN binary32)

#guard addAll 0x7F800001#32 0xFFC12345#32 == [0x7FC00001#32, 0xFFC12345#32, 0x7FC00000#32]
#guard addAll 0x3F800000#32 0x3F800000#32 == [0x40000000#32]
#guard drawFrom (addAll 0x7F800001#32 0xFFC12345#32) 4 == 0xFFC12345#32
#guard minAll { propagate := false, sNaN := .either } 0x7F800001#32 0x3F800000#32 ==
  [0x3F800000#32, 0x7FC00001#32, 0x7FC00000#32]

example {ε σ E : Type} [FVM.HasTicks σ] (x y : Bits binary32) :
    FVM.SemM ε σ E (Bits binary32) :=
  FVM.decode .int (drawFrom (addAll x y))
```

Notice that a sum with two NaN operands has three candidates and a sum of numbers one, and that the
answer 4 draws the second. The minimum, under a rule that allows either result for a signalling
NaN, has the number first, then the policy's NaNs.

# What it guarantees
%%%
tag := "ieee-float-what-is-proved-and-what-is-tested"
%%%

At roundTiesToEven, the library proves that its rounding, its six arithmetic operations and its
conversions between formats and from an integer agree with Lean's model, for every format and every
choice of the flag options. Lean has no conversion between formats, so that one is compared with
Lean's rounding. At the same mode, it bounds how far a rounded result lies from the exact value
({ref "ieee-float-rounding-error"}[How close a rounded value is]). Tests, and a validation against
tables that a script independent of the library computes, stand in for a proof for most of the rest
({ref "ieee-float-what-the-library-leaves-open"}[Limits] lists what is not proved).

Two values _agree_ in a format ({name}`FVM.IEEEFloat.Agree`) when they are both NaNs, or both
numbers with the same encoding. Agreement is weaker than equality of values, on purpose. Lean keeps
a value too large for the format finite, for its encoder to turn into an infinity. The library
returns the infinity itself, since in another mode the same value can give the largest finite value
instead. The two then differ as values and agree on the encoding, which is what a program sees.

The theorems on the arithmetic are stated on values: {name}`FVM.IEEEFloat.addU` is addition on
values, which {name}`FVM.IEEEFloat.add` runs on its decoded operands
({ref "ieee-float-the-operations"}[The operations]). The value of {name FVM.IEEEFloat.add}`add` is
thus that of {name FVM.IEEEFloat.addU}`addU`, and {name}`FVM.IEEEFloat.addU_rne` reads on encodings:

```lean
example (cfg : FVM.IEEEFloat.Config) (fmt : Float.Model.Format) (x y : Bits fmt) :
    Agree fmt (add cfg fmt .rne x y).val
      (Float.Model.UnpackedFloat.add fmt (unpack fmt x) (unpack fmt y)) :=
  addU_rne cfg fmt (unpack fmt x) (unpack fmt y)
```

Comparison is Lean's comparison by definition, so it needs no theorem.

For minimum and maximum, four theorems, each with a mirror for the maximum, say that the lists of
candidates mean what they should. One of them relates two rules: a rule _allows_ the results of
another ({name}`FVM.IEEEFloat.MinMaxRule.Allows`) when it treats NaN operands alike and has at least
the other's latitude for signalling NaNs and zeros. The library's theorems at a glance, the terms
of the rows on rounding error explained in
{ref "ieee-float-rounding-error"}[How close a rounded value is]:

:::table +header
*
  * theorems
  * what they say
*
  * {name}`FVM.IEEEFloat.rne_increment`
  * at roundTiesToEven, the increment, the step of rounding that depends on the mode
    ({ref "ieee-float-rounding-in-every-mode"}[Rounding in every mode]), is Lean's
*
  * {name}`FVM.IEEEFloat.round_rne`
  * at roundTiesToEven, rounding agrees with Lean's
*
  * {name}`FVM.IEEEFloat.addU_rne`, {name}`FVM.IEEEFloat.subU_rne`, {name}`FVM.IEEEFloat.mulU_rne`,
    {name}`FVM.IEEEFloat.divU_rne`, {name}`FVM.IEEEFloat.fmaU_rne`, {name}`FVM.IEEEFloat.sqrtU_rne`
  * at roundTiesToEven, each arithmetic value agrees with Lean's
*
  * {name}`FVM.IEEEFloat.convertU_rne`, {name}`FVM.IEEEFloat.ofInt_rne`
  * at roundTiesToEven, conversion between formats agrees with Lean's rounding, and conversion
    from an integer with Lean's
*
  * {name}`FVM.IEEEFloat.roundToInteger_rtz`
  * rounding to an integer toward zero is Lean's own rounding to an integer
*
  * {name}`FVM.IEEEFloat.roundAcc_rne_spec`, {name}`FVM.IEEEFloat.divCore_spec`,
    {name}`FVM.IEEEFloat.sqrtCore_spec`
  * at roundTiesToEven, rounding a cut that only drops bits to a finite value moves the value it
    describes by at most half a unit in its last place; Lean's division and square root give cuts
    that only drop bits and describe the exact quotient and, on squares, the exact root
*
  * {name}`FVM.IEEEFloat.roundAcc_rne_normal`, {name}`FVM.IEEEFloat.round_rne_normal`,
    {name}`FVM.IEEEFloat.normalize_rne_normal`, {name}`FVM.IEEEFloat.div_rne_normal`,
    {name}`FVM.IEEEFloat.sqrt_rne_normal`, {name}`FVM.IEEEFloat.round_rne_subnormal`,
    {name}`FVM.IEEEFloat.div_rne_subnormal`
  * at roundTiesToEven, a finite result lies within `2^-p` of the exact value, relatively, for a
    magnitude of at least `2^emin`, and within `2^minExponent / 2` for a smaller one; the square
    root's bound holds on squares
*
  * {name}`FVM.IEEEFloat.sqrt_rne_normal_of_finite`
  * the square root's bound holds for every positive finite operand in a format whose `emax` is at
    least `p`, as in the library's five
*
  * {name}`FVM.IEEEFloat.roundAcc_decoded`, {name}`FVM.IEEEFloat.unpack_pack_finite`,
    {name}`FVM.IEEEFloat.div_toRat?`, {name}`FVM.IEEEFloat.sqrt_toRat?`
  * in every mode, a finite value rounded from a cut that only drops bits is in decoded form, which
    encoding then decoding keeps: a finite quotient or square root reads back from its encoding as
    its value
*
  * {name}`FVM.IEEEFloat.roundAcc_rne_zero`, {name}`FVM.IEEEFloat.roundAcc_rne_overflow`,
    {name}`FVM.IEEEFloat.div_rne_finite`, {name}`FVM.IEEEFloat.sqrt_rne_finite`
  * at roundTiesToEven, a zero comes only from a magnitude at most `2^minExponent / 2` and an
    infinity only from one at least the overflow threshold
    ({name}`FVM.IEEEFloat.overflowThreshold`): a quotient whose magnitude lies strictly between
    them is finite, and so is the square root of every positive finite operand
*
  * {name}`FVM.IEEEFloat.roundAcc_rne_exact`, {name}`FVM.IEEEFloat.round_rne_exact`,
    {name}`FVM.IEEEFloat.div_rne_exact`, {name}`FVM.IEEEFloat.sqrt_rne_exact`
  * at roundTiesToEven, rounding a value of the format returns it, so an exact quotient or root
    that the format represents is what division or the square root gives (provisional)
*
  * {name}`FVM.IEEEFloat.minCands_propagate`, {name}`FVM.IEEEFloat.minCands_number`
  * with no latitude, the candidates are the 2019 operation alone
*
  * {name}`FVM.IEEEFloat.minCands_subset`
  * a rule that allows the results of another keeps every candidate of the other
*
  * {name}`FVM.IEEEFloat.val_of_mem_minCands`
  * every candidate's value is an operand's or a NaN
*
  * {name}`FVM.IEEEFloat.flushToZero_flushToZero`, {name}`FVM.IEEEFloat.msb_flushToZero`,
    {name}`FVM.IEEEFloat.flushToZero_neg`, {name}`FVM.IEEEFloat.Flush.input_input`
  * flushing an encoding is idempotent, keeps its sign and commutes with negation; reading an
    operand under a flush rule is idempotent, and is flushing the encoding when the rule flushes
    operands to the zero of their sign ({name}`FVM.IEEEFloat.Flush.input_eq_flushToZero`)
*
  * {name}`FVM.IEEEFloat.Flush.result_of_finite`, {name}`FVM.IEEEFloat.Flush.input_of_finite`,
    {name}`FVM.IEEEFloat.Flush.div_of_finite`, {name}`FVM.IEEEFloat.Flush.sqrt_of_finite`
  * a finite result under a flush rule was not flushed, nor were the finite operands of a quotient
    or the operand of a square root, so the rounding-error bounds hold for it
*
  * {name}`FVM.IEEEFloat.Flush.result_off`, {name}`FVM.IEEEFloat.Flush.input_off`,
    {name}`FVM.IEEEFloat.Flush.add_off` and its siblings
  * the rule that flushes nothing leaves operands and operations as they are
:::

The tests and the library's validation cover most of what the proofs do not. Their expected
results come from three sources, each independent of the library:

- the standard, as `FVM/Validations/IEEEFloat/scripts/gen.py` models it on exact rationals, through
  5,946 cases: the six arithmetic operations, the conversions between formats and with integers
  and rounding to an integral value, in every mode and the five formats, and the three predicates,
  quiet and signalling, in the five formats (quiet `eq` in all but `binary128`), with the five
  flags and a NaN result checked only as a NaN. They use the default flag options, and some cases
  near the least normal magnitude detect tininess before rounding. These recorded cases are the
  library's validation ({ref "maintaining-tests-and-validation"}[Tests and validation]), which
  every build checks again;
- hand-worked cases, with RISC-V's choices as Berkeley SoftFloat, release 3e, makes them: the
  software implementation of the standard that the emulator of sail-riscv, the third source, runs
  in its build for RISC-V. SoftFloat itself is not run: each expected result was worked out from
  the standard and, where the standard leaves it open, from the source of SoftFloat's RISC-V
  specialization, which gives the canonical NaN as every NaN result and conversions to integers
  that saturate. These tests call, as RISC-V's floating-point interface does, with its
  rounding-mode field and its accrued flags, on `binary32` values, the arithmetic operations but
  subtraction, the conversion from `binary64` and those to and from 32-bit integers, rounding to
  an integral value, and the predicates `lt` and `eq`; the first source covers subtraction and
  `le`;
- sail-riscv, the formal model of RISC-V: the single-precision forms of its four minimum and
  maximum instructions, transcribed bit by bit on 32-bit operands, without the register accesses
  (their NaN-boxing, and Zfinx's integer registers), on every pair of a grid of 26 values.

None of these references models flushing to zero, so its tests take the result that the standard
gives the operation, and apply the rule's fields to it by hand. The tests of the rounding-error
bounds instantiate the theorems on edge values.

{ref "credits-ieee-floating-point"}[Credits] gives the versions, and the
{ref "ieee-float-reference"}[reference] the test and validation modules.

## How close a rounded value is
%%%
tag := "ieee-float-rounding-error"
%%%

*The bounds.* Agreement says which bits a result has, not how far it lies from the exact value. At
roundTiesToEven, the library bounds that distance on Lean's {name}`Rat`, for every format, with `p`,
`emin`, `minExponent`, the unit in the last place and the overflow threshold as in
{ref "ieee-float-encodings-and-values"}[Encodings and values]. The bounds speak of magnitudes: `v`
is the exact value's and `r` that of a finite result, which has the exact value's sign. When `v` is
at least `2^emin`, `v − v / 2^p ≤ r ≤ v + v / 2^p`: rounding to nearest moves `v` by at most half a
unit in its last place, and that unit is at most `v / 2^(p − 1)` when `v` is normal.

For a smaller `v`, the format's values are the subnormal numbers, `2^minExponent` apart at every
magnitude, so the relative bound fails, and the library gives the absolute one,
`v − 2^minExponent / 2 ≤ r ≤ v + 2^minExponent / 2`. The theorems write `2^emin` in the format's
fields, as `2^(p − 1 + minExponent)`.

*Where the bounds come from: cuts.* Rounding starts from a _cut_ of the exact value: a
significand `m` at an exponent `e`, the value's bits down to some position, with the _accuracy_ of
the bits dropped past it: zero, or less than, exactly or more than half a unit of `m`'s last bit
({ref "ieee-float-rounding-in-every-mode"}[Rounding in every mode]). A cut _describes_ a value
that is `m · 2^e` plus dropped bits of that accuracy ({name}`FVM.IEEEFloat.Describes`). It _only
drops bits_ when rounding it only drops bits: its last position is at the format's last place at
its magnitude, or finer. {name}`FVM.IEEEFloat.roundAcc_rne_spec` bounds the rounding of such a cut
by half a unit in the last place of the value it describes; both bounds follow from it.

An operation inherits the bound once the cut it rounds is shown to describe its exact result and to
only drop bits. The sum, difference, product, fused multiply-add and the conversions between formats
and from an integer round their exact value `m · 2^e` itself, an exact cut, so nothing is left to
show; rounding one whose significand is a signed integer, as a sum's is, is _normalizing_ it. The
exact quotient and root are in general not of that form: division and the square root round the cuts
of Lean's {name}`Float.Model.UnpackedFloat.divCore` and {name}`Float.Model.UnpackedFloat.sqrtCore`,
which the library proves to only drop bits and to describe the exact quotient and, compared on
squares since a root is in general irrational, the exact root.

*On encodings.* A language states its results on encodings, and so do the theorems on division and
the square root: they read the operands' values with {name}`FVM.IEEEFloat.unpack` and the result's
from the operation's value, and assume the result finite: an overflow gives an infinity and no
bound, and a zero has its own threshold (*When the result is finite*). Division bounds the result by
the exact quotient of the operands' magnitudes and gives it the quotient's sign
({name}`FVM.IEEEFloat.div_rne_normal`). The operations whose exact value is its own cut have no such
theorem ({ref "ieee-float-what-the-library-leaves-open"}[Limits]).

The square root of a positive `x` is bounded on squares, `(1 − 2^-p)² · x ≤ r² ≤ (1 + 2^-p)² · x`,
for a root of at least `2^emin` ({name}`FVM.IEEEFloat.sqrt_rne_normal`). Every positive finite
operand has such a root when the root of the least subnormal magnitude is at least `2^emin`, that
is, when `emax` is at least `p` ({name}`FVM.IEEEFloat.sqrt_rne_normal_of_finite`): in the
library's five formats and the 8-bit format of
{ref "ieee-float-encodings-and-values"}[Encodings and values], but not in a format with two
exponent bits.

*The quotient 1/3.* In binary32, 1/3 rounds to `11184811 · 2^-25`. In the example, each
hypothesis of {name FVM.IEEEFloat.div_rne_normal}`div_rne_normal` is checked by evaluation:
`0x3F800000` and `0x40400000` decode to `8388608 · 2^-23`, or 1, and `12582912 · 2^-22`, or 3
(`hx`, `hy`); the quotient's value is `11184811 · 2^-25` (`hr`); 1/3 is at least `2^emin` (`hn`);
and the significands are positive (`h₁`, `h₂`, `hm`), as in every finite value:

```lean
example := FVM.IEEEFloat.div_rne_normal (cfg := {}) (fmt := FVM.IEEEFloat.binary32)
  (x := 0x3F800000#32) (y := 0x40400000#32)
  (s₁ := .positive) (m₁ := 8388608) (e₁ := -23) (h₁ := by decide)
  (s₂ := .positive) (m₂ := 12582912) (e₂ := -22) (h₂ := by decide)
  (s := .positive) (m := 11184811) (e := -25) (hm := by decide)
  (hx := rfl) (hy := rfl) (hr := rfl) (hn := by decide +kernel)
```

Notice the conclusion, `s = s₁ / s₂ ∧ Q − Q / 2^p ≤ r ∧ r ≤ Q + Q / 2^p`, with
`Q = m₁ · 2^e₁ / (m₂ · 2^e₂)` and `r = m · 2^e`: the result has the quotient's sign and lies within
`(1/3) / 2^24` of 1/3. It is in fact `2^-25 / 3` away.

*Reading the result back.* The bounds are proved on the operation's value, but a program reads
bits, so a language needs the bits to give that value back. They do for a finite quotient or
square root, in every mode. Rounding a cut that only drops bits leaves a finite value in _decoded
form_ ({name}`FVM.IEEEFloat.Decoded`): a significand of `p` bits with its top bit set, or a
smaller one at the exponent `minExponent`, within the format's range, as
{name FVM.IEEEFloat.unpack}`unpack` writes every finite value. Encoding then decoding keeps that
form, so the result reads back through {name}`FVM.IEEEFloat.toRat?` as its value
({name}`FVM.IEEEFloat.div_toRat?`, {name}`FVM.IEEEFloat.sqrt_toRat?`), whatever bits the language
gives a NaN result.

The form belongs to the pair of significand and exponent, not to the rational: `2^23 · 2^-23` and
`2^24 · 2^-24` are both 1, but in binary32 only the first comes back unchanged from encoding then
decoding.

*When the result is finite.* At roundTiesToEven, a result is a zero only when the exact value's
magnitude is at most `2^minExponent / 2`, half the least subnormal magnitude, and an infinity only
when it is at least the overflow threshold ({name}`FVM.IEEEFloat.overflowThreshold`). Each
threshold is a midpoint that rounds to its even neighbour, zero or `2^(emax + 1)`.

So a quotient whose magnitude lies strictly between the two thresholds is finite, of the quotient's
sign ({name}`FVM.IEEEFloat.div_rne_finite`), and a language discharges the hypothesis of finiteness
from the operands' values. The largest finite value divided by one is finite: the quotient is the
largest finite magnitude itself, which a hypothesis that the quotient lies strictly under that
magnitude would exclude, but which lies strictly under the overflow threshold. The square root of a
positive finite operand is always finite ({name}`FVM.IEEEFloat.sqrt_rne_finite`): the operand lies
between `2^minExponent` and the largest finite magnitude, which exceeds one, so its root lies
strictly between the two thresholds.

*Under a flush rule.* A rule replaces operands and results by zeros, so a finite result under a
rule was not flushed ({name}`FVM.IEEEFloat.Flush.result_of_finite`), nor were the operands of
such a quotient or square root, which a zero would have made a zero, an infinity or a NaN. The
bounds on division and the square root thus hold under any rule
({name}`FVM.IEEEFloat.Flush.div_of_finite`, {name}`FVM.IEEEFloat.Flush.sqrt_of_finite`).

# Limits
%%%
tag := "ieee-float-what-the-library-leaves-open"
%%%

The previous section relates rounding, the arithmetic, two conversions and comparison to Lean's.
The other operations have no agreement theorem:

- Lean's model has no rounding to an integral value, so there is nothing to agree with;
- Lean's minimum and maximum ({name}`Min.min` and {name}`Max.max` on {name}`Float.Model`) are none
  of the standard's four operations: with a NaN operand they return the second operand, and of two
  zeros the first. No theorem relates them;
- Lean's negation and absolute value decode and encode again, so a NaN comes back as the canonical
  NaN; the standard's sign operations change the sign bit only, NaNs included, so the library's
  differ from Lean's on NaNs;
- Lean's conversion to an integer sends a NaN to 0 and clamps a value out of range, choices that
  the library leaves to the language; only the rounding step compares, and toward zero it is
  Lean's ({name}`FVM.IEEEFloat.roundToInteger_rtz`);
- Lean reads decimal literals and the library reads rationals ({name}`FVM.IEEEFloat.ofRat`), and no
  theorem relates the two.

The library also leaves these open:

- Some of the standard's operations are not given: remainder, nextUp and nextDown, scaleB and logB,
  totalOrder, the minimum and maximum of magnitudes, the decimal formats, and alternate exception
  handling.
- A format in another layout than the standard's, such as one whose all-ones exponent encodes
  numbers, has no codec: decoding, the classes and overflow read the standard's layout.
- Two roundings outside the standard's five modes are not given. Round-to-odd, roundTowardZero
  with the lowest bit of its encoding set when it is inexact, a language builds on the library.
  Stochastic rounding, up or down by random bits added to the dropped ones, needs the dropped bits,
  which rounding does not expose; in a conversion, a language reads them from the operand.
- A conversion to an integer that gives the rounded integer modulo `2^w` when it is out of range
  is not given: {name}`FVM.IEEEFloat.toInt` has no integer to give there, and a language takes it
  from {name}`FVM.IEEEFloat.roundToInteger` on the decoded operand.
- A minimum or a maximum that picks an operand by its position, such as the second one beside a
  NaN or for zeros of opposite signs, or that raises invalid for a quiet NaN, is no min/max rule: a
  language builds it from {name}`FVM.IEEEFloat.compare`, {name}`FVM.IEEEFloat.isNaN` and
  {name}`FVM.IEEEFloat.isZero`.
- The rounding-error bounds on encodings cover division and the square root only. The sum,
  difference, product, fused multiply-add and the conversions between formats and from an integer
  round their exact value, so a language derives their bounds by unfolding the operation's cases
  down to {name}`FVM.IEEEFloat.round_rne_normal`, {name}`FVM.IEEEFloat.normalize_rne_normal` or
  {name}`FVM.IEEEFloat.roundAcc_rne_normal`, or to their subnormal forms
  ({ref "ieee-float-rounding-error"}[How close a rounded value is]).

Besides the theorems of {ref "ieee-float-what-is-proved-and-what-is-tested"}[What it guarantees] and
the lemmas they rest on, one fact is proved: {name FVM.IEEEFloat.toRat?}`toRat?` reads an encoding
of a finite value as that value ({name}`FVM.IEEEFloat.toRat?_of_unpack`). The rest is tested, not
proved:

- that the values in the modes other than roundTiesToEven are the standard's, and the flags in
  every mode;
- the values of rounding to an integral value, of the conversion to an integer and of minimum and
  maximum;
- the values and flags under a flush rule that those theorems do not fix;
  {name FVM.IEEEFloat.Flush.result}`Flush.result` does not check that the operation it is given
  rounds at most once ({ref "ieee-float-flushing-subnormal-numbers-to-zero"}[Flushing subnormal
  numbers to zero]);
- the conversion from a rational, {name}`FVM.IEEEFloat.ofRat`, which no reference validates either:
  only a few cases written by hand check it, among them six binary32 encodings that
  {name FVM.IEEEFloat.ofRat}`ofRat`, at roundTiesToEven, gives back from the values that
  {name FVM.IEEEFloat.toRat?}`toRat?` reads from them.

# How it works
%%%
tag := "ieee-float-how-it-works"
%%%

Two parts of the design matter to a user: how rounding works in every mode, which says what a mode
changes, and how each arithmetic operation repeats the case analysis of Lean's own, on which the
proofs of agreement rest. The rest is in the Reference.

## Rounding in every mode
%%%
tag := "ieee-float-rounding-in-every-mode"
%%%

A program may select how results are rounded, so a language needs each operation's result in each
of the standard's modes. Lean's model rounds to nearest, ties to even, only, apart from its
conversion to an integer. Its pieces, though, already carry what every mode needs.

Rounding a number to a format keeps its significand down to the format's last position: its first
`p` bits for a normal result, `p` being the precision (24 for binary32), and fewer for a subnormal
one. Lean computes the significand _truncated_ at that position, and the _accuracy_ of the dropped
part: exact, or less than, exactly or more than half a unit of the last kept bit. From these two
pieces, the mode decides one thing about the significand: whether to add one to it. This
_increment_ is the step of rounding the significand that depends on the mode.

{name}`FVM.IEEEFloat.roundsUp` decides the increment from the mode, the sign, the truncated
significand (its parity, for a tie at roundTiesToEven) and the accuracy. {name}`FVM.IEEEFloat.round`
runs Lean's truncation, adds the increment, and normalises again when the increment carries into a
new bit.

Building on Lean's truncation keeps the link to Lean's values; rounding from scratch would
duplicate Lean's normalisation and lose it. Since the significand depends on the mode only through
the increment, the proof that roundTiesToEven gives Lean's encodings comes down to one lemma about
the increment, and a check that an overflow encodes alike
({ref "ieee-float-what-is-proved-and-what-is-tested"}[What it guarantees]).

The mode has three more effects:

- a value that _overflows_ (rounded in the mode as though the exponent range were unbounded, it
  exceeds the largest finite magnitude of the format) becomes an infinity under the two modes to
  nearest, and under a directed mode that rounds away from zero for its sign; it becomes the largest
  finite value of that sign under the other directed modes (§7.4);
- an exact zero sum of two operands of opposite signs is −0 under roundTowardNegative, and +0
  under every other mode (§6.3);
- tininess detected after rounding, the default way
  ({ref "ieee-float-exception-flags-and-the-implementations-options"}[Exception flags and the
  implementation's options]), rounds in the mode, so the underflow flag depends on it.

*The increment at a tie.* The running example's first sum, the tie `1 + 2^-24`
({ref "ieee-float-a-languages-addition-from-start-to-end"}[A language's addition, from start to
end]), is computed in each mode, then its negation in the two directed modes that depend on the
sign. {name}`FVM.IEEEFloat.Out.toBits` encodes each flagged value, with the canonical quiet NaN
`0x7FC00000` for a NaN:

```lean
def sum (rm : RoundingMode) (x y : Bits binary32) : Bits binary32 × Flags :=
  (add {} binary32 rm x y).toBits (canonicalNaN binary32)

def onlyInexact : Flags := { inexact := true }

#guard sum .rne 0x3F800000#32 0x33800000#32 == (0x3F800000#32, onlyInexact)
#guard sum .rtz 0x3F800000#32 0x33800000#32 == (0x3F800000#32, onlyInexact)
#guard sum .rdn 0x3F800000#32 0x33800000#32 == (0x3F800000#32, onlyInexact)
#guard sum .rup 0x3F800000#32 0x33800000#32 == (0x3F800001#32, onlyInexact)
#guard sum .rna 0x3F800000#32 0x33800000#32 == (0x3F800001#32, onlyInexact)
#guard sum .rdn 0xBF800000#32 0xB3800000#32 == (0xBF800001#32, onlyInexact)
#guard sum .rup 0xBF800000#32 0xB3800000#32 == (0xBF800000#32, onlyInexact)
```

Notice that the truncated significand and the accuracy, exactly half, are the same in every run;
only the increment differs. At roundTiesToEven the truncated significand of 1.0 is already even, so
it stays. On the negative sum, roundTowardNegative adds one, which moves away from zero, and
roundTowardPositive does not. Every run raises the inexact exception and nothing else.

## The operations
%%%
tag := "ieee-float-the-operations"
%%%

Every arithmetic operation is built the same way. It decodes its operands, computes the value with
the case analysis of Lean's own operation, rounds in the mode, and adds the invalid flag of NaNs.
Addition shows the shape:

```lean
example (cfg : FVM.IEEEFloat.Config) (fmt : Float.Model.Format) (rm : RoundingMode)
    (x y : Bits fmt) :
    add cfg fmt rm x y = .ofOp fmt [x, y] (addU cfg fmt rm (unpack fmt x) (unpack fmt y)) := rfl
```

{name}`FVM.IEEEFloat.addU` repeats the case analysis of Lean's addition on Lean's values, with the
library's rounding in the mode in place of Lean's, and gives the value with the flags of rounding.
{name}`FVM.IEEEFloat.Out.ofOp` makes a flagged value of them and adds the invalid flag of NaNs,
which has one definition for every arithmetic operation ({name}`FVM.IEEEFloat.nanFlags`).
{name}`FVM.IEEEFloat.Out.ofOp` takes the operands' encodings, not only their values, because a value
has no quiet bit: whether an operand is a signalling NaN can only be read from its encoding.
Following Lean's cases makes each proof of agreement with Lean a match of case against case. The
conversion from an integer is built alike. Lean has no conversion between formats, so
{name}`FVM.IEEEFloat.convertU` rounds the value with the library's rounding, and
{name}`FVM.IEEEFloat.convert` raises the invalid flag of a signalling operand itself.

```lean -show
end IEEEFloatChapter
```

# Reference
%%%
tag := "ieee-float-reference"
%%%

Modules `FVM.Libraries.IEEEFloat.*`, gathered by `FVM.Libraries.IEEEFloat`, one section each in
import order. Every section lists its main declarations and the tests and validation that cover
them, then shows the docstrings of the most important ones.

The tests, gathered by `FVM.Tests.IEEEFloat`:

- `FVM.Tests.IEEEFloat.Codec`: the formats' widths, canonical NaNs and infinities, every class in
  binary32 and one or two in each other format, the sign operations on NaNs, and what the generated
  cases of `FVM.Validations.IEEEFloat.Ref` leave out: the conversions with rationals, a result under
  a NaN policy, and conversion to an integer without the inexact flag;
- `FVM.Tests.IEEEFloat.Riscv`: the arithmetic but subtraction, the conversions between formats and
  with integers, rounding to an integral value and the predicates `lt` and `eq`, under the
  floating-point interface of RISC-V, an open instruction set: its rounding-mode field, its accrued
  flags, the canonical NaN as every NaN result, and conversions to integers that saturate;
- `FVM.Tests.IEEEFloat.MinMax`: minimum and maximum on hand cases, against the same instruction
  set's formal model on a grid, and the min/max rules;
- `FVM.Tests.IEEEFloat.Flush`: flush rules on the subnormal edge cases of every format, the special
  cases that an operand read as zero reaches, the three tests on values that rounding carries over
  `2^emin` under both tininess options, a conversion under a source and a destination rule, and
  the bounds of a finite quotient and square root under a rule;
- `FVM.Tests.IEEEFloat.Error`: the rounding-error bounds instantiated on edge values of `binary32`
  and `binary16`, every hypothesis decided, and checked by evaluation on the results;
- `FVM.Tests.IEEEFloat.Decoded`: encoding then decoding the least subnormal, least normal and
  largest finite values, and a value that is not in decoded form; quotients and square roots read
  back from their encodings; the square root of the least subnormal value, in the normal range.
- `FVM.Tests.IEEEFloat.Exact`: rounding a value of `binary32` that the format represents: 3,
  from cuts in and not in decoded form, of either sign; one, a power of two, which the error
  bounds alone do not settle; the least subnormal value; the exact quotient 3/2 and the exact
  square root of 4.

The validation, gathered by `FVM.Validations.IEEEFloat`:

- `FVM.Validations.IEEEFloat.Ref`: the generated cases, evaluated by
  `FVM.Validations.IEEEFloat.Harness`; the script `FVM/Validations/IEEEFloat/scripts/gen.py`
  generates them, and its docstring gives the format of their lines and how to regenerate them.

## `FVM.Libraries.IEEEFloat.Format`
%%%
tag := "ieee-float-ieeefloatformat"
%%%

The formats ({ref "ieee-float-encodings-and-values"}[Encodings and values]).

- {name}`FVM.IEEEFloat.Bits`; {name}`FVM.IEEEFloat.binary16`, {name}`FVM.IEEEFloat.bfloat16`,
  {name}`FVM.IEEEFloat.binary32`, {name}`FVM.IEEEFloat.binary64`, {name}`FVM.IEEEFloat.binary128`.

Tests: `FVM.Tests.IEEEFloat.Codec` checks each format's width.

{docstring FVM.IEEEFloat.Bits}

## `FVM.Libraries.IEEEFloat.Codec`
%%%
tag := "ieee-float-ieeefloatcodec"
%%%

Decoding, encoding, the fields and the special encodings
({ref "ieee-float-encodings-and-values"}[Encodings and values]).

- {name}`FVM.IEEEFloat.unpack`, {name}`FVM.IEEEFloat.pack`;
- the fields: {name}`FVM.IEEEFloat.expField`, {name}`FVM.IEEEFloat.fracField`,
  {name}`FVM.IEEEFloat.signMask`, {name}`FVM.IEEEFloat.quietMask`, {name}`FVM.IEEEFloat.quiet`;
- the special encodings: {name}`FVM.IEEEFloat.canonicalNaN`, {name}`FVM.IEEEFloat.infinity`.

Tests: `FVM.Tests.IEEEFloat.Codec` checks the canonical NaN of every format, and infinities.

{docstring FVM.IEEEFloat.unpack}

{docstring FVM.IEEEFloat.pack}

{docstring FVM.IEEEFloat.quiet}

## `FVM.Libraries.IEEEFloat.Class`
%%%
tag := "ieee-float-ieeefloatclass"
%%%

The classes of IEEE 754-2019 §5.7.2 and the sign operations of §5.5.1, which change the sign bit
only, NaNs included, and raise nothing.

- the predicates: {name}`FVM.IEEEFloat.isNaN`, {name}`FVM.IEEEFloat.isSignaling`,
  {name}`FVM.IEEEFloat.isInf`, {name}`FVM.IEEEFloat.isZero`, {name}`FVM.IEEEFloat.isSubnormal`,
  {name}`FVM.IEEEFloat.isNormal`;
- the classes: {name}`FVM.IEEEFloat.Class`, {name}`FVM.IEEEFloat.classify`,
  {name}`FVM.IEEEFloat.Class.idx`; {name}`FVM.IEEEFloat.unpack_of_isNaN`;
- the sign operations: {name}`FVM.IEEEFloat.neg`, {name}`FVM.IEEEFloat.abs`,
  {name}`FVM.IEEEFloat.copySign`; {name}`FVM.IEEEFloat.neg_neg`.

Tests: `FVM.Tests.IEEEFloat.Codec` classifies one datum of each class in binary32, also by the
predicates, and data of several classes in the other formats, and applies the sign operations to
NaNs.

{docstring FVM.IEEEFloat.isSignaling}

{docstring FVM.IEEEFloat.classify}

## `FVM.Libraries.IEEEFloat.Round`
%%%
tag := "ieee-float-ieeefloatround"
%%%

The rounding modes, rounding, the flags and the flag options
({ref "ieee-float-the-rounding-mode"}[The rounding mode],
{ref "ieee-float-rounding-in-every-mode"}[Rounding in every mode],
{ref "ieee-float-exception-flags-and-the-implementations-options"}[Exception flags and the
implementation's options]).

- the modes and rounding: {name}`FVM.IEEEFloat.RoundingMode`, {name}`FVM.IEEEFloat.roundsUp`,
  {name}`FVM.IEEEFloat.round`, {name}`FVM.IEEEFloat.roundAcc`, {name}`FVM.IEEEFloat.normalize`,
  {name}`FVM.IEEEFloat.isExact`;
- the effects of the mode: {name}`FVM.IEEEFloat.overflows`, {name}`FVM.IEEEFloat.overflowValue`,
  {name}`FVM.IEEEFloat.maxFinite`, {name}`FVM.IEEEFloat.zeroSign`;
- the flags and the flag options: {name}`FVM.IEEEFloat.Flags`, {name}`FVM.IEEEFloat.Flags.or`,
  {name}`FVM.IEEEFloat.Config`, {name}`FVM.IEEEFloat.Config.riscv`, {name}`FVM.IEEEFloat.Tininess`,
  {name}`FVM.IEEEFloat.Config.tiny`,
  {name}`FVM.IEEEFloat.tinyAfterRounding`, {name}`FVM.IEEEFloat.tinyBeforeRounding`,
  {name}`FVM.IEEEFloat.Config.tiny_default`.

Tests: `FVM.Tests.IEEEFloat.Riscv` checks a tie in every mode, exact zero sums, overflow by mode and
sign, and underflow on both sides of tininess, detected after and before rounding. Validation:
`FVM.Validations.IEEEFloat.Ref` rounds in every mode and every format, and near the least normal
magnitude with tininess detected before rounding.

{docstring FVM.IEEEFloat.roundsUp}

{docstring FVM.IEEEFloat.roundAcc}

{docstring FVM.IEEEFloat.Config}

## `FVM.Libraries.IEEEFloat.Out`
%%%
tag := "ieee-float-ieeefloatout"
%%%

Flagged values and NaN policies
({ref "ieee-float-flagged-values-and-the-nan-a-language-chooses"}[Flagged values and the NaN a
language chooses]).

- {name}`FVM.IEEEFloat.Out`, {name}`FVM.IEEEFloat.NaNPolicy`, {name}`FVM.IEEEFloat.Out.resolve`,
  {name}`FVM.IEEEFloat.Out.toBits`;
- the invalid flag of NaNs: {name}`FVM.IEEEFloat.nanFlags`, {name}`FVM.IEEEFloat.Out.ofOp`.

Tests: `FVM.Tests.IEEEFloat.Riscv` resolves every NaN result to the canonical NaN with
{name FVM.IEEEFloat.Out.toBits}`Out.toBits`; `FVM.Tests.IEEEFloat.Codec` resolves three sums with
{name FVM.IEEEFloat.Out.resolve}`Out.resolve`, under a policy that returns the first NaN operand
made quiet, else the operation's default NaN: a sum with a NaN operand, an invalid sum and a sum of
two numbers. Validation: `FVM.Validations.IEEEFloat.Ref` checks a NaN result only as a NaN.

{docstring FVM.IEEEFloat.Out}

{docstring FVM.IEEEFloat.NaNPolicy}

{docstring FVM.IEEEFloat.nanFlags}

## `FVM.Libraries.IEEEFloat.Arith`
%%%
tag := "ieee-float-ieeefloatarith"
%%%

The arithmetic operations ({ref "ieee-float-the-operations"}[The operations]).

- on encodings: {name}`FVM.IEEEFloat.add`, {name}`FVM.IEEEFloat.sub`, {name}`FVM.IEEEFloat.mul`,
  {name}`FVM.IEEEFloat.div`, {name}`FVM.IEEEFloat.fma`, {name}`FVM.IEEEFloat.sqrt`;
- on values, with the flags of rounding: {name}`FVM.IEEEFloat.addU`, {name}`FVM.IEEEFloat.subU`,
  {name}`FVM.IEEEFloat.mulU`, {name}`FVM.IEEEFloat.divU`, {name}`FVM.IEEEFloat.fmaU`,
  {name}`FVM.IEEEFloat.sqrtU`;
- {name}`FVM.IEEEFloat.divAt` and {name}`FVM.IEEEFloat.sqrtAt`, a quotient and a root cut at a
  chosen position, with the extra bits that tininess needs; {name}`FVM.IEEEFloat.zeroTimesInf`.

Tests: `FVM.Tests.IEEEFloat.Riscv` checks invalid, division by zero and the fused multiply-add's
flag option. Validation: `FVM.Validations.IEEEFloat.Ref` runs every operation in every mode.

{docstring FVM.IEEEFloat.add}

{docstring FVM.IEEEFloat.fma}

## `FVM.Libraries.IEEEFloat.Convert`
%%%
tag := "ieee-float-ieeefloatconvert"
%%%

The conversions ({ref "ieee-float-what-a-language-gets"}[What it offers],
{ref "ieee-float-the-operations"}[The operations]; for integers,
{ref "ieee-float-the-result-of-a-conversion-to-an-integer"}[The result of a conversion to an
integer]).

- between formats: {name}`FVM.IEEEFloat.convert`, {name}`FVM.IEEEFloat.convertU`;
- to an integral value: {name}`FVM.IEEEFloat.roundToIntegral`,
  {name}`FVM.IEEEFloat.roundToIntegralU`;
- to and from integers: {name}`FVM.IEEEFloat.IntRes`, {name}`FVM.IEEEFloat.toInt`,
  {name}`FVM.IEEEFloat.roundToInteger`, {name}`FVM.IEEEFloat.ofInt`;
- rationals, for literals: {name}`FVM.IEEEFloat.ofRat`, with its helper
  {name}`FVM.IEEEFloat.ofNatSigned`, and {name}`FVM.IEEEFloat.toRat?`.

Tests: `FVM.Tests.IEEEFloat.Riscv` checks the conversions between formats, to an integral value, and
to and from integers, those to integers with saturation. `FVM.Tests.IEEEFloat.Codec` checks the
conversions with rationals on a few binary32 cases written by hand, among them six encodings read
back to themselves, and conversion to an integer without the inexact flag. Validation:
`FVM.Validations.IEEEFloat.Ref` checks the conversions between formats, to an integral value, and to
and from integers.

{docstring FVM.IEEEFloat.IntRes}

{docstring FVM.IEEEFloat.toInt}

## `FVM.Libraries.IEEEFloat.Compare`
%%%
tag := "ieee-float-ieeefloatcompare"
%%%

The comparisons ({ref "ieee-float-what-a-language-gets"}[What it offers]).

- {name}`FVM.IEEEFloat.compare`, {name}`FVM.IEEEFloat.compareFlags`; the predicates
  {name}`FVM.IEEEFloat.eq`, {name}`FVM.IEEEFloat.lt`, {name}`FVM.IEEEFloat.le`.

Tests: `FVM.Tests.IEEEFloat.Riscv` checks the invalid flag of a quiet NaN in each kind of predicate.
Validation: `FVM.Validations.IEEEFloat.Ref` checks the three predicates, quiet and signalling.

{docstring FVM.IEEEFloat.compare}

## `FVM.Libraries.IEEEFloat.MinMax`
%%%
tag := "ieee-float-ieeefloatminmax"
%%%

Minimum, maximum and the min/max rules
({ref "ieee-float-minimum-maximum-and-their-latitude"}[Minimum, maximum and their latitude]), and
their theorems ({ref "ieee-float-what-is-proved-and-what-is-tested"}[What it guarantees]).

- the order: {name}`FVM.IEEEFloat.below`, {name}`FVM.IEEEFloat.lesser`,
  {name}`FVM.IEEEFloat.greater`;
- the operations: {name}`FVM.IEEEFloat.minimum`, {name}`FVM.IEEEFloat.maximum`,
  {name}`FVM.IEEEFloat.minimumNumber`, {name}`FVM.IEEEFloat.maximumNumber`,
  {name}`FVM.IEEEFloat.pickOut`, {name}`FVM.IEEEFloat.propagatePick`,
  {name}`FVM.IEEEFloat.numberPick`;
- the rules: {name}`FVM.IEEEFloat.MinMaxRule`, {name}`FVM.IEEEFloat.MinMaxRule.ieee2008`,
  {name}`FVM.IEEEFloat.MinMaxRule.Allows`, {name}`FVM.IEEEFloat.SNaNRule`;
- the candidates: {name}`FVM.IEEEFloat.minMaxPicks`, {name}`FVM.IEEEFloat.minCands`,
  {name}`FVM.IEEEFloat.maxCands`;
- the theorems: {name}`FVM.IEEEFloat.minCands_propagate`, {name}`FVM.IEEEFloat.minCands_number`,
  {name}`FVM.IEEEFloat.minCands_subset`, {name}`FVM.IEEEFloat.val_of_mem_minCands`, and their
  mirrors for the maximum.

Tests: `FVM.Tests.IEEEFloat.MinMax`.

{docstring FVM.IEEEFloat.MinMaxRule}

{docstring FVM.IEEEFloat.minCands}

{docstring FVM.IEEEFloat.minCands_subset}

## `FVM.Libraries.IEEEFloat.Agree`
%%%
tag := "ieee-float-ieeefloatagree"
%%%

Agreement with Lean's model at roundTiesToEven
({ref "ieee-float-what-is-proved-and-what-is-tested"}[What it guarantees]).

- {name}`FVM.IEEEFloat.Agree`, {name}`FVM.IEEEFloat.Agree.refl`, {name}`FVM.IEEEFloat.Agree.symm`,
  {name}`FVM.IEEEFloat.Agree.trans`;
- the increment and rounding: {name}`FVM.IEEEFloat.rne_increment`,
  {name}`FVM.IEEEFloat.roundAcc_rne`, {name}`FVM.IEEEFloat.round_rne`,
  {name}`FVM.IEEEFloat.normalize_rne`;
- the operations: {name}`FVM.IEEEFloat.addU_rne`, {name}`FVM.IEEEFloat.subU_rne`,
  {name}`FVM.IEEEFloat.mulU_rne`, {name}`FVM.IEEEFloat.divU_rne`, {name}`FVM.IEEEFloat.fmaU_rne`,
  {name}`FVM.IEEEFloat.sqrtU_rne`, {name}`FVM.IEEEFloat.convertU_rne`,
  {name}`FVM.IEEEFloat.ofInt_rne`;
- toward zero: {name}`FVM.IEEEFloat.roundsUp_rtz`, {name}`FVM.IEEEFloat.roundToInteger_rtz`.

Tests: none of its own; its theorems are the check.

{docstring FVM.IEEEFloat.Agree}

{docstring FVM.IEEEFloat.rne_increment}

## `FVM.Libraries.IEEEFloat.Flush`
%%%
tag := "ieee-float-ieeefloatflush"
%%%

Flushing subnormal operands and results to zero under a language's rule
({ref "ieee-float-flushing-subnormal-numbers-to-zero"}[Flushing subnormal numbers to zero]).

- encodings: {name}`FVM.IEEEFloat.zeroOfSign`, {name}`FVM.IEEEFloat.flushToZero`;
- the rule: {name}`FVM.IEEEFloat.Flush`, {name}`FVM.IEEEFloat.Flush.off`,
  {name}`FVM.IEEEFloat.FlushTest`, {name}`FVM.IEEEFloat.FlushTest.holds`,
  {name}`FVM.IEEEFloat.FlushSign`;
- applying it: {name}`FVM.IEEEFloat.Flush.input`, {name}`FVM.IEEEFloat.Flush.result`,
  {name}`FVM.IEEEFloat.subnormalInput`, {name}`FVM.IEEEFloat.signOfU`,
  {name}`FVM.IEEEFloat.isSubnormalU`;
- the operations: {name}`FVM.IEEEFloat.Flush.add`, {name}`FVM.IEEEFloat.Flush.sub`,
  {name}`FVM.IEEEFloat.Flush.mul`, {name}`FVM.IEEEFloat.Flush.div`, {name}`FVM.IEEEFloat.Flush.fma`,
  {name}`FVM.IEEEFloat.Flush.sqrt`, {name}`FVM.IEEEFloat.Flush.convert`;
- the theorems: {name}`FVM.IEEEFloat.flushToZero_flushToZero`,
  {name}`FVM.IEEEFloat.msb_flushToZero`, {name}`FVM.IEEEFloat.flushToZero_neg`,
  {name}`FVM.IEEEFloat.flushToZero_of_not_isSubnormal`,
  {name}`FVM.IEEEFloat.flushToZero_eq_or_isZero`, {name}`FVM.IEEEFloat.Flush.input_input`,
  {name}`FVM.IEEEFloat.Flush.input_eq_flushToZero`, {name}`FVM.IEEEFloat.Flush.result_off`,
  {name}`FVM.IEEEFloat.Flush.add_off`, {name}`FVM.IEEEFloat.Flush.sub_off`,
  {name}`FVM.IEEEFloat.Flush.mul_off`, {name}`FVM.IEEEFloat.Flush.div_off`,
  {name}`FVM.IEEEFloat.Flush.fma_off`, {name}`FVM.IEEEFloat.Flush.sqrt_off`,
  {name}`FVM.IEEEFloat.Flush.convert_off`;
- a result that is not flushed: {name}`FVM.IEEEFloat.unpack_of_isZero`,
  {name}`FVM.IEEEFloat.Flush.input_eq_or_zero`, {name}`FVM.IEEEFloat.Flush.result_eq_or_zero`,
  {name}`FVM.IEEEFloat.Flush.result_of_finite`, {name}`FVM.IEEEFloat.Flush.input_of_finite`,
  {name}`FVM.IEEEFloat.Flush.div_of_finite`, {name}`FVM.IEEEFloat.Flush.sqrt_of_finite`.

Tests: `FVM.Tests.IEEEFloat.Flush`.

{docstring FVM.IEEEFloat.Flush}

{docstring FVM.IEEEFloat.FlushTest}

{docstring FVM.IEEEFloat.Flush.result}

{docstring FVM.IEEEFloat.Flush.convert}

{docstring FVM.IEEEFloat.Flush.div_of_finite}

## `FVM.Libraries.IEEEFloat.Error`
%%%
tag := "ieee-float-ieeefloaterror"
%%%

The rounding error at roundTiesToEven ({ref "ieee-float-rounding-error"}[How close a rounded value
is]).

- cuts: {name}`FVM.IEEEFloat.Describes`, {name}`FVM.IEEEFloat.DescribesSq`,
  {name}`FVM.IEEEFloat.divCore_spec`, {name}`FVM.IEEEFloat.sqrtCore_spec`;
- the core bounds: {name}`FVM.IEEEFloat.roundAcc_rne_spec`, {name}`FVM.IEEEFloat.roundAcc_rne_abs`,
  {name}`FVM.IEEEFloat.roundAcc_rne_rel`, {name}`FVM.IEEEFloat.roundAcc_rne_normal`,
  {name}`FVM.IEEEFloat.roundAcc_rne_subnormal`, {name}`FVM.IEEEFloat.roundAcc_rne_sign`;
- zero and overflow: {name}`FVM.IEEEFloat.maxMagnitude`, {name}`FVM.IEEEFloat.one_lt_maxMagnitude`,
  {name}`FVM.IEEEFloat.overflowThreshold`, {name}`FVM.IEEEFloat.maxMagnitude_lt_overflowThreshold`,
  {name}`FVM.IEEEFloat.roundAcc_rne_cases`, {name}`FVM.IEEEFloat.roundAcc_rne_zero`,
  {name}`FVM.IEEEFloat.roundAcc_rne_overflow`, {name}`FVM.IEEEFloat.div_rne_val`,
  {name}`FVM.IEEEFloat.div_rne_zero`, {name}`FVM.IEEEFloat.div_rne_overflow`,
  {name}`FVM.IEEEFloat.div_rne_finite`, {name}`FVM.IEEEFloat.sqrt_rne_val`,
  {name}`FVM.IEEEFloat.sqrt_rne_zero`, {name}`FVM.IEEEFloat.sqrt_rne_overflow`;
- the operations: {name}`FVM.IEEEFloat.round_rne_normal`, {name}`FVM.IEEEFloat.round_rne_subnormal`,
  {name}`FVM.IEEEFloat.normalize_rne_normal`, {name}`FVM.IEEEFloat.normalize_rne_subnormal`,
  {name}`FVM.IEEEFloat.div_rne_normal`, {name}`FVM.IEEEFloat.div_rne_subnormal`,
  {name}`FVM.IEEEFloat.sqrt_rne_normal`.

Tests: `FVM.Tests.IEEEFloat.Error`.

{docstring FVM.IEEEFloat.Describes}

{docstring FVM.IEEEFloat.roundAcc_rne_spec}

{docstring FVM.IEEEFloat.div_rne_normal}

{docstring FVM.IEEEFloat.sqrt_rne_normal}

{docstring FVM.IEEEFloat.maxMagnitude}

{docstring FVM.IEEEFloat.overflowThreshold}

{docstring FVM.IEEEFloat.roundAcc_rne_zero}

{docstring FVM.IEEEFloat.roundAcc_rne_overflow}

{docstring FVM.IEEEFloat.div_rne_finite}

## `FVM.Libraries.IEEEFloat.Decoded`
%%%
tag := "ieee-float-ieeefloatdecoded"
%%%

Rounded values and their encodings ({ref "ieee-float-rounding-error"}[How close a rounded value
is]).

- the values: {name}`FVM.IEEEFloat.Decoded`, {name}`FVM.IEEEFloat.unpack_decoded`;
- encoding then decoding: {name}`FVM.IEEEFloat.unpack_pack_finite`,
  {name}`FVM.IEEEFloat.unpack_pack_zero`, {name}`FVM.IEEEFloat.unpack_pack_infinity`,
  {name}`FVM.IEEEFloat.Out.unpack_toBits`;
- rounding gives values in decoded form: {name}`FVM.IEEEFloat.roundAcc_decoded`,
  {name}`FVM.IEEEFloat.round_decoded`, {name}`FVM.IEEEFloat.normalize_decoded`,
  {name}`FVM.IEEEFloat.div_decoded`, {name}`FVM.IEEEFloat.sqrt_decoded`,
  {name}`FVM.IEEEFloat.decoded_maxFinite`;
- on encodings: {name}`FVM.IEEEFloat.toRat?_of_unpack`, {name}`FVM.IEEEFloat.div_toRat?`,
  {name}`FVM.IEEEFloat.sqrt_toRat?`, {name}`FVM.IEEEFloat.two_zpow_minExponent_le`,
  {name}`FVM.IEEEFloat.sqrt_rne_normal_of_finite`;
- finite results: {name}`FVM.IEEEFloat.le_maxMagnitude`, {name}`FVM.IEEEFloat.sqrt_rne_finite`.

Tests: `FVM.Tests.IEEEFloat.Decoded`.

{docstring FVM.IEEEFloat.Decoded}

{docstring FVM.IEEEFloat.unpack_pack_finite}

{docstring FVM.IEEEFloat.roundAcc_decoded}

{docstring FVM.IEEEFloat.div_toRat?}

{docstring FVM.IEEEFloat.sqrt_rne_normal_of_finite}

{docstring FVM.IEEEFloat.sqrt_rne_finite}

## `FVM.Libraries.IEEEFloat.Exact`
%%%
tag := "ieee-float-ieeefloatexact"
%%%

Rounding a value of the format at roundTiesToEven returns it
({ref "ieee-float-what-is-proved-and-what-is-tested"}[What it guarantees]). Provisional: the module,
and the four lemmas of `FVM.Libraries.IEEEFloat.Error` listed below, entered without a language
that uses them, and may change in any release of FVM.

- a value at its last place: {name}`FVM.IEEEFloat.targetExponent_decoded`,
  {name}`FVM.IEEEFloat.overflows_decoded`;
- rounding returns it: {name}`FVM.IEEEFloat.roundAcc_rne_exact`,
  {name}`FVM.IEEEFloat.round_rne_exact`, {name}`FVM.IEEEFloat.normalize_rne_exact`;
- the operations: {name}`FVM.IEEEFloat.div_rne_exact`, {name}`FVM.IEEEFloat.sqrt_rne_exact`;
- the four lemmas of `FVM.Libraries.IEEEFloat.Error` they use:
  {name}`FVM.IEEEFloat.Describes.exact_of_multiple`,
  {name}`FVM.IEEEFloat.Describes.significand_pos`,
  {name}`FVM.IEEEFloat.totalExponent_eq_of_describes` and
  {name}`FVM.IEEEFloat.DescribesSq.describes`.

Tests: `FVM.Tests.IEEEFloat.Exact`.

{docstring FVM.IEEEFloat.roundAcc_rne_exact}

{docstring FVM.IEEEFloat.div_rne_exact}
