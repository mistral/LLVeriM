import VersoManual
import LLVM2Lean

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

set_option pp.rawOnError true
-- The repository wraps Lean at 100 columns; Verso warns from 60 by default.
set_option verso.code.warnLineLength 100

#doc (Manual) "Intrinsic functions" =>
%%%
tag := "intrinsics"
%%%

LLVM's intrinsic functions are the operations LLVM adds to its language without adding
instructions: functions named `llvm.*`, such as `llvm.memcpy`, `llvm.umax` or `llvm.assume`, that a
module calls but never defines. LangRef `c46feed`, "Intrinsic Functions", describes hundreds of
them, most overloaded on their operand types, each with a page of rules of its own, and every
release of LLVM adds more. A semantics cannot give all of them a meaning, and it must not guess
one: a proof about a module whose meaning is a guess proves nothing about the module LLVM compiles.

LLVM2Lean's answer is a closed list. The front end maps an `llvm.*` name to one constructor of a
fixed enumeration, reading the name as LLVM does, and refuses a module that calls a name outside the
list. Each constructor has a rule written from its LangRef page, and the rules share one shape: a
call of an intrinsic runs inside its caller, on arguments already evaluated, and returns a value or
ends the run, for instance in undefined behaviour or a trap. Integer intrinsics are functions of
their operands' bits, poison only where an operand makes it or LangRef names a condition;
floating-point ones are operations of the floating-point chapter; memory ones copy bytes, with
LangRef's undefined behaviour.

The chapter first explains how a name becomes an intrinsic and how a call of one runs. It then
takes the intrinsics in LangRef's order: the code generator and standard C library groups, the
integer intrinsics (the library's integer members, bit manipulation, overflow and saturation), the
floating-point ones, and the general group, then the GPU intrinsics. A group whose subject has a
chapter of its own is explained there: variable arguments in {ref "calls"}[Calls], lifetime
markers in {ref "memory"}[Memory].

```lean -show
namespace LLVM2Lean.Frontend.Elab
```

# How an intrinsic is recognised
%%%
tag := "intrinsics-how-an-intrinsic-is-recognised"
%%%

An intrinsic of the semantics is a constructor of {name LLVM2Lean.IR.Intrinsic}`Intrinsic`. While
elaborating a module, the front end looks up each `llvm.*` name a call uses in its table of
intrinsics, whether or not the module declares it, since LLVM's parser itself declares an intrinsic
that a module calls undeclared. A name in the table makes the call's callee the intrinsic, and the
call keeps its function type, which gives an overloaded intrinsic its types. One function,
{name LLVM2Lean.IR.Intrinsic.exec}`Intrinsic.exec`, runs every intrinsic from its constructor, its
arguments and that function type, under the run's configuration, as a library function runs.

The list is closed because an intrinsic is LLVM's own operation, whose rules LLVM's optimiser
applies to the code around a call. Run as a call to an outside function, whose behaviour the
environment supplies, an unknown intrinsic would get answers that LLVM never gives it. A closed list
also makes what the semantics claims a finite set, each rule checked against its page of LangRef, or
of LLVM's NVPTX guide for the GPU intrinsics.

*Refused or `unsupported` at run time.* An intrinsic, or a case of one, is modelled, refused by
the front end, `unsupported` at run time or dropped by the front end, four of the five statuses of
{ref "semantics-runs-and-outcomes"}[Runs and outcomes]. A name outside the table that the front
end neither drops nor rewrites (below) has no rule at all, so a reachable call of it is refused,
and so is a call of a form the semantics does not model, such as an old or renamed declaration, a
pointer of another address space, or `fma` on a vector. Inside a modelled intrinsic, a case is
`unsupported` where its answer depends on what the semantics does not fix: a value the target
decides, an address the semantics leaves open, a token no longer live. Many cases the front end
could already see are `unsupported` as well: `llvm.returnaddress` and `llvm.objectsize` on every
call, `sqrt` on a vector, a call-site attribute the semantics does not model. Which of the two such
a case gets is the code's choice, case by case: `llvm.frameaddress` is refused while
`llvm.returnaddress` is `unsupported`, and `fma` on a vector is refused while `sqrt` on one is
`unsupported`.

LangRef reserves the `llvm.` prefix: "you cannot define the body of intrinsic functions", and "it
is illegal to take the address of an intrinsic function". The front end refuses as invalid IR a
definition named `llvm.*`, which would run the module's own body where LLVM runs the intrinsic, and
the address of any `llvm.*` function, declared or not, known or not, unreachable code included, as
LLVM's verifier rejects it (`ModCtx.addr`).

A call's function type must be one of the intrinsic's signatures,
{name LLVM2Lean.IR.Intrinsic.sigOk}`Intrinsic.sigOk`, and its immediate arguments, the operands
that LLVM requires to be constants (`immarg`), must be literals. The run relies on these checks: a
theorem shows that on a call that passes them, `Intrinsic.exec` never finds its arguments
ill-formed, returns a value of the return type, and keeps the invariant every state of a run
satisfies.

Some names outside the table are accepted. Calls of the debugger's `llvm.dbg.*` intrinsics and of
`llvm.donothing` are dropped, and so are calls of `llvm.prefetch`, once their operands are checked
as LLVM's verifier checks them, since "Prefetches have no effect on the behavior of the program"
(LangRef `c46feed`, "`llvm.prefetch`"; {ref "front-end-what-the-front-end-drops"}[What the front end
drops]). Such a call with an operand bundle is refused, since dropping it would drop the bundle
({ref "attributes-operand-bundles"}[Operand bundles]). A module that has both debug records
(`#dbg_value(…)` and the like) and calls of `llvm.dbg.declare`, `llvm.dbg.value` or
`llvm.dbg.assign` is invalid IR: LLVM's parser reads one format per module. A call of
`llvm.is.constant.<type>` is rewritten into a `freeze`
({ref "intrinsics-general-intrinsics"}[General intrinsics]).

The front end refuses a module in which a reachable call uses any other `llvm.*` name. In a basic
block that no path from the function's entry reaches, a call of a declared one, such as an
intrinsic LLVM knows and the semantics does not model, `llvm.sin.f64`, is skipped instead, since
that code never runs ({ref "front-end-unreachable-blocks"}[Unreachable blocks]). An undeclared one
is not skipped: LLVM's parser declares it only if its table has the name.
A name that it rejects, such as `@llvm.trap.i32`
({ref "intrinsics-intrinsic-names-and-overloads"}[next section]), is invalid IR, and the front end
refuses the module for a name it cannot tell about. A declaration of such a name alone is accepted,
as an unused declaration of any function is.

## Intrinsic names and overloads
%%%
tag := "intrinsics-intrinsic-names-and-overloads"
%%%

An intrinsic's name is a base name, followed, for an overloaded intrinsic, by a suffix that LLVM
mangles from the overloaded types, each after a period. `llvm.umax.i32` is `llvm.umax` on `i32`;
`llvm.memcpy.p0.p0.i64` is `llvm.memcpy` on two pointers of address space 0 and an `i64` length.
{name LLVM2Lean.Frontend.Elab.intrinsicOf?}`intrinsicOf?` reads a name as LLVM's own lookup does:
the longest base name in its table that the name starts with, and a suffix only after the base of an
overloaded intrinsic. It also requires the suffix to be type manglings, which LLVM does not.

Both rules decide which intrinsic a name is, so a looser reading would change the meaning of a
call. Base names extend one another: `llvm.memcpy.inline` is another intrinsic than `llvm.memcpy`,
with a rule of its own in LangRef, and the longest match keeps it apart. A suffix after an
intrinsic that is not overloaded is not read at all: `llvm.trap` takes no types, so
`@llvm.trap.i32` is not `llvm.trap`. Four names through `intrinsicOf?`, `none` for a refusal:

```lean
def intrinsicNamed? (name : String) : Option IR.Intrinsic :=
  match intrinsicOf? name with
  | .ok i => i
  | .error _ => none

#guard intrinsicNamed? "llvm.umax.i32" == some .umax
#guard intrinsicNamed? "llvm.memcpy.inline.p0.p0.i64" == some .memcpyInline
#guard intrinsicNamed? "llvm.trap" == some .trap
#guard intrinsicNamed? "llvm.trap.i32" == none
```

The second name is not `llvm.memcpy` with a suffix: the longest base wins. The last two share a
base name, and only the bare one is `llvm.trap`. Two kinds of names fail here.
LLVM itself rejects some: its parser does not know an undeclared `@llvm.trap.i32` ("unknown
intrinsic"), so the module is invalid IR, and the front end refuses it as such, in unreachable code
too. Others, such as `llvm.sin.f64`, are names LLVM accepts and the semantics does not model; the
front end refuses a reachable call of them, and so of a declared `@llvm.trap.i32`, which LLVM
accepts as an unknown function.

The base name decides the intrinsic; the suffix gives only its types, and whether those are the
call's is a second check, {name LLVM2Lean.Frontend.Elab.checkIntrinsicCall}`checkIntrinsicCall`,
which follows LLVM's parser and verifier. LLVM's parser declares an undeclared intrinsic at the
type of each call, so its suffix need not match: `@llvm.scmp.i32` called at type `i2 (i32, i32)`,
whose own name would be `llvm.scmp.i2.i32`, is `llvm.scmp` at that type. A declared intrinsic must
be called at its declaration's type, or LLVM's verifier rejects the call, and the front end refuses
it as invalid IR.

LLVM's reader also repairs two kinds of declarations before verifying them: it renames one whose
name is not its type's mangling, and upgrades one with an older release's signature, such as
`llvm.memcpy` with an alignment argument. The front end does neither: it refuses a call of such a
declaration rather than guess the repair. A name overloaded on a pointer of an address space other
than 0 is refused too: the semantics' signatures take pointers of space 0 only.

## An intrinsic runs in its caller's frame
%%%
tag := "intrinsics-an-intrinsic-runs-in-its-callers-frame"
%%%

A call of an intrinsic is not an activation
({ref "instructions-the-instruction-step"}[The instruction step]). For any other callee,
{name LLVM2Lean.IR.beginCall}`beginCall`, which starts a call's step, resolves a call target, and
the callee runs in a frame of its own, or as an _environment frame_, through which the environment
answers a call to a function outside the module
({ref "effects-layer-environment-frames" (remote := "fvm")}[FVM's manual, "Environment frames"];
{ref "calls-a-call"}[A call]). For an intrinsic, `beginCall` runs `Intrinsic.exec` inline, and its
result is the value of the call's step: no frame is pushed.

The call runs in the caller because LLVM implements an intrinsic there, as inline code or as a call
it emits itself, and several intrinsics act on the caller's own _memory frame_, the stack blocks
its activation holds ({ref "memory-frame-ownership-in-one-record"}[Memory frames]).
`llvm.stacksave` registers a block in it, and `llvm.stackrestore` ends the blocks registered after
that one ({ref "intrinsics-code-generator-intrinsics"}[Code generator intrinsics]).
`llvm.va_start` fills a `va_list` with the caller's argument areas, which its first run makes in
that memory frame ({ref "calls-variable-arguments"}[Variable arguments]). Run as activations of
their own, these would act on another memory frame than their caller's.

A `tail` or `musttail` call of an intrinsic that accesses memory through its pointers hides the
caller's `alloca`s, variable argument areas and `byval` copies while the intrinsic runs, and an
access to a hidden block is judged as in any tail call ({ref "calls-tail-calls"}[Tail calls]).

The call is checked against its call site's attributes only: LLVM's intrinsic table gives an
intrinsic no ABI attribute to match them against. Clang puts almost none on an intrinsic call, and
the semantics models few. An ABI attribute, which the intrinsic cannot match, makes the call
`unsupported`, before its arguments are checked if it is `byval` or `sret`, which change what the
checks read, and after them otherwise. So does an argument attribute the semantics does not model
(`readonly`, `writeonly`, `readnone`, `nofree`, a `captures` that limits provenance,
`initializes`), after the arguments' checks. Both come before the intrinsic runs, so its own
undefined behaviour is not judged: they are among a few exceptions to the order of
{ref "semantics-refusals-come-after-decided-ub"}[Refusals come after decided UB], listed there.

The other refusals wait for the run, so that the intrinsic's own undefined behaviour comes first:
an attribute that would limit a callee's own effects (`memory(...)`, `nofree`, `speculatable`), a
return attribute the semantics does not model, and `writable`, which the semantics models at a call
by writing the argument's memory before the callee runs.

In proofs, an intrinsic call is a step of its caller, so it must keep what the caller's running
frame keeps from step to step: {name LLVM2Lean.IR.CallKept.intrinsic_fnKept}`intrinsic_fnKept`
proves it of every intrinsic ({ref "program-logic-what-a-call-keeps"}[What a call keeps]). All
intrinsics but three keep more, what a whole call keeps from its start to its return: the memory
frames, each with the blocks it holds, and the stack bytes in use, though bytes may be written and
blocks may move between alive and dead. `stacksave` and `stackrestore` change the innermost memory
frame's blocks, and `va_start` makes its argument areas in it.

# Code generator intrinsics
%%%
tag := "intrinsics-code-generator-intrinsics"
%%%

LangRef's code generator intrinsics "expose special features that may only be implemented with code
generator support": among them frame and return addresses, registers, and cycle and profiling
counters. Most of their results are the target's, and the semantics leaves them out. It models the
one pair that LangRef defines without the target: `llvm.stacksave` remembers "the current state of
the function stack", and `llvm.stackrestore`, given that value, "effectively restores the state of
the stack", popping every `alloca` made since.

The saved state is a block. `stacksave` registers a fresh block of size zero in the caller's
memory frame and returns a pointer to it, so the token travels through memory and through casts as
any pointer does, and its address is chosen as any block's
({ref "memory-allocation-and-addresses"}[Allocation and addresses]).

`stackrestore` ends every block of that memory frame allocated after the token. They become dead,
as the blocks of a function that returns do: the state of an `alloca` outside its lifetime
({ref "memory-lifetime"}[Lifetime]), not freed as by `free`. Their bytes go back to the stack budget
({ref "memory-the-stack-budget"}[The stack budget]). A token that is poison, has no provenance, or
is not a live token of the current memory frame, such as another memory frame's or one an earlier
restore cut back, makes the call `unsupported`: LangRef says what restoring a saved value does, and
gives no rule for any other operand.

`llvm.returnaddress` is in the table, and every call of it is `unsupported`: its result is "a
target-specific value indicating the return address", and any answer would be a claim about one
target. `llvm.prefetch` is dropped. The group's other members, such as `llvm.frameaddress`, are
refused by the front end.

# Standard C library intrinsics
%%%
tag := "intrinsics-standard-c-library-intrinsics"
%%%

LangRef's group of standard C/C++ library intrinsics gathers LLVM's versions of functions of the C
library: the memory functions `memcpy`, `memmove` and `memset`, integer functions such as `abs`
and `smax`, and mathematical ones such as `sqrt`, `fma` and `floor`. This section explains the
memory members; the others share their rules' shape with the
{ref "intrinsics-integer-intrinsics"}[integer] and
{ref "intrinsics-floating-point-intrinsics"}[floating-point] intrinsics, and are explained there.

`llvm.memcpy` and `llvm.memmove` copy `len` bytes from a source to a destination, and `llvm.memset`
writes one byte value `len` times. A copy moves bytes, not values: each byte keeps what memory
holds for it, a fragment of a pointer with its provenance, or poison bits
({ref "memory-bytes"}[Bytes]). This matters because modules copy structures with `memcpy`: a copy
through values of some type would lose a pointer's provenance, or make a whole value poison because
one byte of padding is.

The undefined behaviour is LangRef's. "If `<len>` is not a well-defined value, the behavior is
undefined"; at a nonzero length both pointers must be well-defined, and the copy accesses both
ranges as a `load` and a `store` would
({ref "instructions-ub-and-poison-of-each-memory-instruction"}[UB and poison of each memory
instruction]); and `memcpy`'s ranges "must either be equal or non-overlapping", so two ranges that
overlap from different addresses are undefined behaviour. `memmove` is the copy that allows them. A
zero length is a no-op whatever the pointers, "modulo the behavior of attributes attached to the
arguments".

*The order of the checks* decides the outcome of a call with several faults. A call answers
`unsupported` only after the undefined behaviour it decides by itself
({ref "semantics-refusals-come-after-decided-ub"}[Refusals come after decided UB]), the
interpreter's cap at the end of this section included. It reads its length first. A
pointer made from an integer is then resolved to a block as for any access
({ref "pointers-resolving-a-pointer-made-from-an-integer"}[Resolving a pointer made from an
integer]). The source is read and the destination written under the limits that the `memory(...)`
attributes of the functions active on the stack set ({ref "attributes-the-effect-check"}[The effect
check]), and only then are the bytes copied, with the copy's own undefined behaviour.

*`llvm.memcpy.inline`* is an intrinsic of its own, since LangRef gives its ranges another rule. They
"are not allowed to overlap", and the same page calls its behaviour "equivalent to the behavior of
`llvm.memcpy.*`", which allows equal ranges. Ranges that overlap from different addresses are
undefined behaviour under both sentences. Equal ranges are defined, as LLVM reads them, its
optimiser erasing a copy onto itself as a no-op
({ref "readings-llvmmemcpyinline-and-overlapping-ranges"}[the reading]). Read so, its rule is
`memcpy`'s. LangRef says that `llvm.memset.inline` differs from `memset` only in the code generated,
so it is `memset`.

*Volatile copies.* With its `isvolatile` operand set, a call is a volatile operation, whose
"detailed access behavior is not very cleanly specified". The semantics reads it as a target may
compile it, as accesses of any width, which no operation of the module observes, so it runs the
plain operation after a `sideeffect` event, the mark of an interaction with the environment
({ref "memory-volatile-accesses"}[Volatile accesses]). Once the checks pass, the environment may
end the run with a trap: "Volatile operations are permitted to trap" (LangRef `c46feed`, "Volatile
Memory Accesses").

Where the effect is the target's, a volatile call is `unsupported` once its decided undefined
behaviour is checked. One case is an operand outside the module's memory: volatile operations "may
use addresses which do not point to memory (like MMIO registers)". The other is a function on the
stack whose `memory(...)` excludes inaccessible memory: whether the target's accesses touch such
memory is the target's to say.

The interpreter, `llvm2lean-run`, adds one limit that proofs do not have: a call longer than a cap
of its own is `unsupported`. The cap comes after every check that decides undefined behaviour, in
the order above, so a long call through an invalid pointer, a long `memcpy` with overlapping
ranges, and one a `memory(...)` forbids are undefined behaviour there too
({name LLVM2Lean.IR.Intrinsic.exec}`Intrinsic.exec`).

# Integer intrinsics
%%%
tag := "intrinsics-integer-intrinsics"
%%%

Every integer intrinsic is a function of its operands' bits, extended to values that may be
poison and applied lane by lane to vectors. Each family is written once on defined operands, as
the bits LangRef gives or poison under a condition LangRef names, then lifted: a poison operand
makes the result poison. No integer intrinsic has undefined behaviour of its own. The unary family
is {name LLVM2Lean.IR.IUnIntr.eval}`IUnIntr.eval`, and the binary, funnel-shift and overflow
families have the same form.

The single shape is chosen for proofs. Each rule is one line to check against its LangRef page,
and the lift's own lemma gives every family its monotonicity: an operand with less poison never
gives a result with more, which refinement relies on
({ref "types-and-values-refinement-of-values"}[Refinement of values]).

Most named conditions are poison flags. `llvm.ctlz` and `llvm.cttz` take an `is_zero_poison` flag
and `llvm.abs` an `is_int_min_poison` flag, immediate arguments, so the rule takes each as a
`Bool`, read from the literal the checker requires. Counting the leading zeros of an `i32` zero,
without and with the flag:

```lean
def ctlzOfZero (isZeroPoison : Bool) : Option Nat :=
  match (IR.IUnIntr.ctlz isZeroPoison).eval (IR.PVal.val (0 : BitVec 32)) with
  | .val x => some x.toNat
  | .poison => none

#guard ctlzOfZero false == some 32
#guard ctlzOfZero true == none
```

The flag turns a defined answer, the width, into poison, never into undefined behaviour. Undefined
behaviour can come only later, where the module uses the poison as no poison may be used.

The standard C library's integer members follow the same shape. `llvm.abs` gives the magnitude, and
`INT_MIN` for `INT_MIN` without its flag; `llvm.smax`, `llvm.smin`, `llvm.umax` and `llvm.umin`
choose an operand by a signed or unsigned order. `llvm.scmp` and `llvm.ucmp` compare their operands
into `-1`, `0` or `1` in a result of at least two bits, wider or narrower than the operands, and
create no poison of their own.

## Bit manipulation
%%%
tag := "intrinsics-bit-manipulation"
%%%

LangRef's bit manipulation intrinsics rearrange or count bits. The semantics models seven of them:

- `llvm.bitreverse` moves bit `M` to bit `N-M-1`;
- `llvm.bswap` reverses the bytes; LangRef allows it on widths that are a multiple of 16 only, a
  condition on the call's type, checked with its signature;
- `llvm.ctpop` counts the ones;
- `llvm.ctlz` and `llvm.cttz` count the leading and the trailing zeros, the width for zero, poison
  for zero under `is_zero_poison`;
- `llvm.fshl` and `llvm.fshr` concatenate two operands, shift the pair by the third modulo the
  width, and keep the high or the low half; they make no poison beyond their operands'.

The group's other members, `llvm.clmul`, `llvm.pext` and `llvm.pdep`, are refused by the front
end.

## Arithmetic with overflow and saturation
%%%
tag := "intrinsics-arithmetic-with-overflow-and-saturation"
%%%

The six `with.overflow` intrinsics, signed and unsigned addition, subtraction and multiplication,
return a structure: the wrapped result, as the instruction without flags gives it, and an `i1` that
is `1` when the exact result does not fit. A poison operand makes both fields poison, as it makes
the result of an instruction poison ({ref "types-and-values-poison"}[Poison]).

The six saturating intrinsics, `llvm.sadd.sat`, `llvm.uadd.sat`, `llvm.ssub.sat`, `llvm.usub.sat`,
`llvm.sshl.sat` and `llvm.ushl.sat`, compute the exact result, an unbounded integer, and clamp it to
the type's signed or unsigned range. The two shifts are poison when the shift amount is at least the
width, as LangRef says: the named condition that is not a flag. The others make no poison beyond
their operands'.

# Floating-point intrinsics
%%%
tag := "intrinsics-floating-point-intrinsics"
%%%

The floating-point intrinsics take their rules from {ref "floating-point"}[Floating point]. Two
are operations on the sign bit, exact on every encoding, NaNs included, on any format and on
vectors: `llvm.fabs` clears it and `llvm.copysign` copies it from its second operand
({ref "floating-point-values-are-their-bits"}[Values are their bits]). The others are that
chapter's operations, which round or choose a NaN
({ref "floating-point-floating-point-instructions"}[Floating-point instructions];
{ref "floating-point-nans"}[NaNs]):

- `llvm.fma`, IEEE 754's fused multiply-add, and `llvm.fmuladd`, `a * b + c` fused or not, which
  the semantics leaves as an internal choice, so a proof covers both results;
- `llvm.sqrt`, the square root;
- `llvm.floor`, `llvm.ceil`, `llvm.trunc`, `llvm.round` and `llvm.roundeven`, rounding to an
  integral value; `llvm.rint` and `llvm.nearbyint` are `roundeven`, since the default
  floating-point environment rounds to nearest, ties to even
  ({ref "floating-point-the-default-environment"}[The default environment]);
- `llvm.minnum`, `llvm.maxnum`, `llvm.minimum`, `llvm.maximum`, `llvm.minimumnum` and
  `llvm.maximumnum`, an operand or a NaN; `minnum` and `maxnum` treat `-0` as less than `+0`
  ({ref "readings-signed-zeros-in-llvmminnum-and-llvmmaxnum"}[the reading]).

These operations run on scalars of every format but `x86_fp80`, whose arithmetic the semantics does
not model. LLVM also types them on vectors and on `x86_fp80`: the front end refuses a call of `fma`
or `fmuladd` on either, while a call of `sqrt`, the rounding family or the minimum and maximum
family on them is accepted and is `unsupported` when it runs.

# General intrinsics
%%%
tag := "intrinsics-general-intrinsics"
%%%

Of LangRef's general intrinsics, the semantics models hints, checks, events and two operations on
pointers.

*`llvm.assume(i1 %cond)`* lets the optimiser assume `%cond`; LangRef makes a violated condition
undefined behaviour, and the semantics a false or poison one: the call is an obligation, not a
hypothesis. An assumption read as a hypothesis would let a module prove anything about itself; read
as an obligation, a proof that the module has no undefined behaviour must show the condition at the
call. Its operand bundles `"align"` and `"nonnull"` are obligations too, checked as calls of their
own ({ref "attributes-operand-bundles"}[Operand bundles]). A bundle whose answer depends on a
reading LangRef leaves open, or on a block the heap does not know, is `unsupported`, after every
bundle's undefined behaviour ({ref "attributes-llvmassume-bundles-with-poison-operands"}[the
bundles' poison operands]).

*`llvm.is.constant`* is folded by LLVM before code generation: `true` for a constant manifest at
compile time, `false` for the address of a global, and "the result also intentionally depends on the
result of optimization passes", so a parameter may fold to `true` once its function is inlined. The
front end writes each call of `llvm.is.constant.<type>` as a `freeze`, which turns poison into some
value ({ref "types-and-values-freeze"}[freeze]): `freeze i1 true` for a manifest constant, a literal
or an expression of literals, `freeze i1 false` for a global's address and an expression built on
one, such as the sum of two globals' addresses, and `freeze i1 poison` for
a value that is not a constant and for a constant expression that contains the difference of two
addresses at constant offsets from one global, which LLVM's folding may reduce to a literal: that
`freeze` may give either answer, so a proof covers both. A call with an operand bundle is refused,
and so is one whose operand is a vector operation on a global that the front end cannot evaluate,
such as an `extractelement` at an index that is not a literal.

*`llvm.ptrmask(ptr %p, i64 %mask)`* clears the bits of `%p`'s address outside `%mask`. It is a
`getelementptr` by `(addr & mask) - addr`: the result keeps `%p`'s provenance, and the address is
read as a `ptrtoaddr` reads it, without exposing that provenance
({ref "conversions-pointers-and-integers"}[Pointers and integers]): LangRef says that the intrinsic
"only captures the pointer argument through the return value". A pointer whose address the
semantics leaves open makes the call `unsupported`, such as one into an `unnamed_addr` global,
which LLVM may merge with an equal constant.

The result's offset comes from the address, so its alignment may exceed what the block's alignment
shows: after clang's `__builtin_align_down(p, 64)` in a block aligned to 16, the address is a
multiple of 64 on every layout. The call records that fact on its result as an anchor, which the
`align` bundle of `llvm.assume`, `llvm.load.relative` and a volatile access outside the module's
memory accept, as the access check does: an access it aligns beyond the block's alignment is defined
({ref "memory-access-one-alignment-rule-over-every-layout"}[One alignment rule over every layout]).

A mask is no capture, as LLVM's capture tracking reads it: the uses of its result are judged
instead. While a function runs, a mask that reads the address of a pointer based on one of its
parameters whose `captures` keeps the address private, and records no anchor, makes the call
`unsupported`, since no later read could see what it read. While the offset lies
between 0 and the block's size, the address is below the address bound `2^47` on every layout, so
the mask reads it when it clears a bit worth the block's alignment or more and below `2^47`: such
a bit belongs to the block's base address, which the result's offset would carry
({ref "pointers-address-capture-on-definitions"}[Address capture on definitions]). A mask that only
strips a tag from the top bits, such as `0x0000FFFFFFFFFFFF`, reads nothing, and the call is
defined. Past the block a carry may reach any bit, so any bit the mask clears at or above the
block's alignment reads the address.

*`llvm.load.relative(ptr %p, iN %off)`* loads the `i32` at `%p + %off` and adds it, sign-extended,
to `%p`, a lookup in a table of relative offsets; LangRef does not say how the `i32` is widened.
The load has a load's undefined behaviour.

After the load, two cases are `unsupported`: an address that is not 4-aligned, since LangRef states
no alignment but LLVM lowers the call to an aligned load; and a `%p` with provenance, since LLVM
folds the result to the object the table entry was computed from, which the semantics cannot
identify. A pointer made from an integer gets the address as its result, and a poison table entry
gives poison whatever the pointer.

*The rest.* `llvm.expect` returns its first operand, the other being a hint. `llvm.trap` ends the
run with a trap, the kind of error for a defined end of the run other than the normal one
({ref "memory-layer-error-kinds" (remote := "fvm")}[FVM's manual, "Error kinds"]). `llvm.sideeffect`
emits a `sideeffect` event into the run's trace
({ref "bases-events-and-the-trace-base" (remote := "fvm")}[FVM's manual, "Events and the trace
base"]). `llvm.experimental.noalias.scope.decl`, which LangRef files in another group, does nothing
when it runs: its scope is metadata (LangRef `c46feed`, "`llvm.experimental.noalias.scope.decl`";
{ref "metadata-alias-metadata"}[Alias metadata]).
`llvm.objectsize` is in the table and `unsupported` on every call. The group's other members, such
as `llvm.threadlocal.address` and `llvm.expect.with.probability`, are refused.

# GPU intrinsics
%%%
tag := "intrinsics-gpu-intrinsics"
%%%

The _GPU mode_ is an option of the front end for modules of the `nvptx64` target, kernels compiled
for NVIDIA's GPUs ({ref "threads-gpu-kernels-in-the-front-end"}[GPU kernels in the front end]). In
it, the front end reads a second table: three families of NVPTX intrinsics, by their exact names,
none of them overloaded. LangRef does not describe them; their source is LLVM's guide to the NVPTX
back end, `NVPTXUsage.rst` at `llvmorg-23.1.3`. Launches and barriers are the subject of
{ref "threads"}[Threads].

- `llvm.nvvm.read.ptx.sreg.<r>.<d>`, for the registers `tid`, `ntid`, `ctaid`, `nctaid` and the
  dimensions `x`, `y`, `z`, reads the running thread's place in its launch: its index, its thread
  group's size, its thread group's index, the grid's size. Outside a launch it is `unsupported`.
- `llvm.nvvm.barrier.cta.sync.aligned.all`, what Clang emits for `__syncthreads()`, is the thread
  group's barrier. Waiting at it is a step of the launch, which lets a thread pass once its thread
  group has arrived ({ref "threads-barriers"}[Barriers]); the call then returns. Outside a launch,
  or before the launch has let the thread pass, it is `unsupported`, so that no path runs a barrier
  without its synchronisation.
- `llvm.nvvm.isspacep.<space>`, for `global`, `shared`, `const` and `local`, tells whether a
  generic pointer points into that space: its block's space, or, for a block of space 0, local for
  an `alloca` and global otherwise. It is `unsupported` for the null pointer, an address without
  provenance, a pointer outside its block, and a block that lies in no window of the generic
  space, such as a function, a `byval` copy or a label.

Every other `llvm.nvvm.*` name is refused by the front end, with its reason: the barrier's older
names, which LLVM upgrades and the front end does not; its other forms, whose semantics differs;
the PTX fences, outside LangRef's memory model; the warp collectives, since warps are not modelled;
any other name, as not one of the semantics'. Outside the GPU mode, NVPTX intrinsics are refused,
and AMDGPU ones always are.

# Coverage and readings
%%%
tag := "intrinsics-coverage-and-readings"
%%%

Each of LangRef's groups gets the statuses of
{ref "semantics-runs-and-outcomes"}[Runs and outcomes]. The front end's messages call a refused name
"unsupported intrinsic"; that is a refusal, not the run-time outcome.
{ref "coverage-the-table"}[Coverage] gathers these rows.

:::table +header
*
  * LangRef group
  * status
*
  * Variable Argument Handling
  * modelled ({ref "calls-variable-arguments"}[Variable arguments])
*
  * Accurate Garbage Collection
  * refused
*
  * Code Generator
  * `stacksave`, `stackrestore` modelled; `returnaddress` `unsupported` when it runs; `prefetch`
    dropped; the others refused
*
  * Standard C/C++ Library
  * the memory, integer and floating-point members of the earlier sections modelled, some cases
    `unsupported` when they run; the others, such as `llvm.sin`, `llvm.pow` and `llvm.lrint`,
    refused
*
  * Bit Manipulation
  * seven modelled; `clmul`, `pext`, `pdep` refused
*
  * Arithmetic with Overflow; Saturation Arithmetic
  * modelled
*
  * Specialized Arithmetic
  * `fmuladd` modelled; the others refused
*
  * Fixed Point Arithmetic; Hardware-Loop
  * refused
*
  * the vector groups, from Vector Reduction to Matrix, Vector Predication, the Masked Vector
    groups, Speculative Load
  * refused; the integer intrinsics run lane by lane on vectors
*
  * Saturating floating-point to integer conversions; Floating-Point Conversion; Constrained
    Floating-Point; Constrained libm-equivalent; Floating Point Environment Manipulation;
    Floating-Point Test
  * refused ({ref "floating-point"}[Floating point]), except
    `llvm.experimental.noalias.scope.decl`, which LangRef files at the end of Constrained
    libm-equivalent and which is modelled ({ref "intrinsics-general-intrinsics"}[General
    intrinsics])
*
  * Convergence
  * refused ({ref "threads"}[Threads])
*
  * Debugger
  * dropped ({ref "front-end-what-the-front-end-drops"}[What the front end drops]); all but
    `llvm.dbg.label` refused as invalid IR beside debug records
*
  * Exception Handling
  * `eh.typeid.for` modelled ({ref "calls-exceptions"}[Exceptions]); the others refused
*
  * Pointer Authentication; Trampoline
  * refused
*
  * Memory Use Markers
  * `lifetime.start`, `lifetime.end` modelled
    ({ref "memory-llvmlifetimestart-and-llvmlifetimeend"}[Lifetime]); the others refused
*
  * General
  * the members of General intrinsics modelled, `donothing` dropped, `objectsize` `unsupported`
    when it runs; the others refused
*
  * Stack Map; Element Wise Atomic Memory; Objective-C ARC Runtime; Preserving Debug Information
  * refused
*
  * NVPTX (not in LangRef)
  * three families modelled in the GPU mode; the others refused; AMDGPU refused
:::

The run-time `unsupported` cases, each explained in its section, are these, besides the refusals
every memory access shares and those of the variable-argument intrinsics
({ref "calls-variable-arguments"}[Variable arguments]): `llvm.returnaddress` and `llvm.objectsize`;
`stackrestore` of a value that is not a live token of the memory frame; `lifetime.start` on an
`alloca` that `stackrestore` ended
({ref "memory-llvmlifetimestart-and-llvmlifetimeend"}[Lifetime]); volatile memory intrinsics whose
effect is the target's, and copies longer than the interpreter's cap; `sqrt`, the rounding family
and the minimum and maximum family on vectors and `x86_fp80`; an `assume` bundle whose answer
depends on an open reading or on a block the heap does not know; `ptrmask` of a pointer whose
address the semantics leaves open, or that reads, recording no anchor, an address a `captures`
clause keeps private;
`load.relative` at a misaligned address or from a pointer with provenance; the GPU cases; and the
call-site attributes that
{ref "intrinsics-an-intrinsic-runs-in-its-callers-frame"}[An intrinsic runs in its caller's frame]
lists.

Three readings of this chapter have a section of their own in {ref "readings"}[Readings]:
`llvm.memcpy.inline`'s equal ranges
({ref "readings-llvmmemcpyinline-and-overlapping-ranges"}[`llvm.memcpy.inline` and overlapping
ranges]), the order of signed zeros in `minnum` and `maxnum`
({ref "readings-signed-zeros-in-llvmminnum-and-llvmmaxnum"}[Signed zeros in `llvm.minnum` and
`llvm.maxnum`]), and a read of the caller's blocks during a `tail` intrinsic
({ref "readings-tail"}[tail]). The others are explained where their rule is:

- a volatile copy is the plain one after an event
  ({ref "intrinsics-standard-c-library-intrinsics"}[Standard C library intrinsics]);
- `llvm.stackrestore` of anything but a live token is `unsupported`
  ({ref "intrinsics-code-generator-intrinsics"}[Code generator intrinsics]);
- `llvm.is.constant` is a `freeze`, and `llvm.load.relative` is `unsupported` where LLVM's
  lowering or folding decides its result ({ref "intrinsics-general-intrinsics"}[General
  intrinsics]);
- `llvm.rint` and `llvm.nearbyint` are `roundeven`
  ({ref "floating-point-the-default-environment"}[The default environment]).

```lean -show
end LLVM2Lean.Frontend.Elab
```
