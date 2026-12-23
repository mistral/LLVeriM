import VersoManual
import LLVM2Lean

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

set_option pp.rawOnError true
-- The repository wraps Lean at 100 columns; Verso warns from 60 by default.
set_option verso.code.warnLineLength 100

#doc (Manual) "Conversion and other operations" =>
%%%
tag := "conversions"
%%%

LangRef, LLVM's Language Reference at the commit `c46feed` that the semantics implements, gathers
the instructions of this chapter under two headings, "Conversion Operations" and "Other
Operations". The conversions change how bits are read: an integer made narrower or wider, a
floating-point value moved to another format or to an integer, a pointer read as an integer and an
integer as a pointer, and `bitcast`, which reads the same bits at another type. The other
operations pick or compare values: `icmp` and `fcmp` compare, `phi` takes the value of the edge
the run came by, `select` chooses by a condition, and `freeze` fixes a value that is not
determined.

Most of these instructions compute a value from values and touch no state. Their rules are the
rules of values: poison passes through, each flag adds its own case of poison, and a vector is
computed lane by lane ({ref "types-and-values-poison"}[Poison]). A conversion left in a constant
expression, after the folds LLVM's parser makes, runs the same code as the instruction, so the two
agree by construction.

The part with substance is where a pointer meets an integer. LangRef makes `ptrtoint` and the
comparison of pointers read a pointer's address, so the semantics gives every block of memory an
address when it allocates the block, and a proof covers every placement of the blocks
({ref "pointers-block-addresses-as-internal-choices"}[Block addresses as internal choices]).

Each construct is modelled, refused by the front end, its {ref "front-end-the-checker"}[checker]
included, or `unsupported` at run time, and a run may end in undefined behaviour (UB), in the words
of {ref "semantics-runs-and-outcomes"}[Runs and outcomes]. Where LangRef is unclear or silent, the
semantics' choice is a reading ({ref "readings"}[Readings]). The sections follow LangRef's order.

# Integer conversions
%%%
tag := "conversions-integer-conversions"
%%%

`trunc` keeps the low bits of its operand, `zext` fills the new high bits with zeros and `sext`
with copies of the sign bit (LangRef `c46feed`, "'trunc .. to' Instruction", "'zext .. to'
Instruction", "'sext .. to' Instruction"). LLVM2Lean writes each as a function on defined bits
and a condition under which the result is poison,
{name LLVM2Lean.IR.CastOp.poisonCond}`CastOp.poisonCond`. A poison operand gives a poison result,
and a vector is converted lane by lane, each lane on its own
({name LLVM2Lean.IR.Val.cast}`Val.cast`), so a poison lane leaves its neighbours defined.

The conditions are those of the three flags LLVM may attach, and each is a round trip:

- `trunc nuw` is poison when a truncated bit is non-zero, that is, when zero-extending the result
  back does not give the operand;
- `trunc nsw` is poison when a truncated bit differs from the result's sign bit, that is, when
  sign-extending the result back does not give the operand;
- `zext nneg` is poison when the operand is negative, its top bit set.

`sext` takes no flag. The round trip is what the flag promises: `trunc nuw` that the value fits
in the narrower width as an unsigned number, `trunc nsw` that it fits as a signed one, and
`zext nneg` that zero and sign extension agree. An optimiser that relies on the promise rewrites
the program as if it held, and the poison is what makes the rewrite correct when it does not.

The predicate is written once, on defined bits, and extended in one place to values that may be
poison: a poison operand gives poison, and defined bits go to the predicate. Monotonicity is then
one proof for all three conversions ({name LLVM2Lean.IR.CastOp.eval_mono}`CastOp.eval_mono`): a
more defined operand gives a more defined result
({ref "types-and-values-refinement-of-values"}[Refinement of values]). So a conversion stays sound
when an optimiser makes its operand more defined, with no proof per opcode.

A flag on a conversion that does not take it, `nneg` on a `trunc` or any flag on `sext`, is
invalid IR, and the checker refuses the module.

# Floating-point conversions
%%%
tag := "conversions-floating-point-conversions"
%%%

The six floating-point conversions move a value from one format to another, or between a format
and an integer type (LangRef `c46feed`, "'fptrunc .. to' Instruction", "'fpext .. to' Instruction",
"'fptoui .. to' Instruction", "'fptosi .. to' Instruction", "'uitofp .. to' Instruction",
"'sitofp .. to' Instruction"). A floating-point value is the integer value of its bits
({ref "floating-point-values-are-their-bits"}[Values are their bits]), so these instructions
compute bits from bits, under the rules that every floating-point instruction shares: a result
that LangRef leaves open is a list of candidates, one of which the run takes
({ref "floating-point-floating-point-results-as-choices"}[Floating-point results as choices]),
and a poison operand gives poison before any flag is read. What each instruction adds is
LangRef's text for it:

- `fptrunc` rounds to nearest, ties to even, the rounding of the default floating-point
  environment, and `fpext` is exact. A NaN operand gives one of the NaNs LangRef allows
  ({ref "floating-point-nans"}[NaNs]). Both take the value flags
  ({ref "floating-point-fast-math-flags"}[Fast math flags]): `nnan` makes the result poison when
  the operand or the result is a NaN, `ninf` when either is an infinity, and `nsz` makes the sign
  of a zero operand a choice.
- `fptoui` and `fptosi` round toward zero ({name LLVM2Lean.IR.FP.fptoi}`FP.fptoi`), and give
  poison for a NaN, an infinity, or a value that does not fit in the integer type once rounded
  ("If the value cannot fit in `ty2`, the result is a poison value"). They take no fast-math flag,
  and the front end refuses one.
- `uitofp` and `sitofp` round to nearest, ties to even, and zero gives `+0`. `uitofp nneg` is
  poison on a negative operand, as `zext nneg` is; `ninf` makes the result poison when it is an
  infinity, which a wide integer in a narrow format can give; and under `nsz` a zero operand
  gives both zeros as candidates, since for LangRef "the sign bit of the result is
  non-deterministic".

One function computes all six, {name LLVM2Lean.IR.fcastVal}`fcastVal`.

The front end refuses these instructions on vectors, as it refuses every floating-point
instruction on vectors, and from or to `x86_fp80`, whose arithmetic the semantics does not model.
It refuses the rewrite flags `reassoc`, `arcp`, `afn` and `fast` on them, as on the arithmetic, and
`contract` on `fptrunc`, because LLVM may then drop the `fptrunc`'s rounding
({ref "floating-point-contractions"}[Contractions]). And a floating-point conversion as a constant
is refused: LangRef at `c46feed` has no such constant expression.

# Pointers and integers
%%%
tag := "conversions-pointers-and-integers"
%%%

A pointer has two parts, in LangRef's terms: its address, a 64-bit integer, and its provenance,
the right to access some memory. A pointer with provenance is a block, one object of memory, and
an offset into it; its address is the block's base address plus the offset
({ref "pointers-provenance-and-address"}[Provenance and address]). The base is chosen when the
block is allocated, as an internal choice ({ref "semantics-oracles"}[Oracles]). An answer that is
an admissible address for the block (not null, aligned, the block ending before the target's
address bound and, for a block that starts alive, clear of every live block) is the base; any
other answer falls back to a default, the bump pointer, one past the newest block, rounded up to
the block's alignment and to 16, when that address is admissible
({ref "pointers-block-addresses-as-internal-choices"}[Block addresses as internal choices]).

A pointer without provenance, which `inttoptr` makes, is an address alone. Past the UB its address
alone decides, a use of it reaches the block that holds the address if the program exposed that
block's address before the cast and the block also holds the cast's address; it is UB where blocks
of the module contain the address but none that holds it was exposed by then, and `unsupported`
otherwise ({ref "pointers-resolving-a-pointer-made-from-an-integer"}[Resolving a pointer made from
an integer]).

LangRef defines `ptrtoint` on addresses, so the semantics needs them: Clang's `sizeof` and
`offsetof` idiom, a `ptrtoint` of a `getelementptr` from null, and pointer differences read them,
and symbolic addresses would have no integer to return.

`ptrtoint` gives the pointer's address, truncated or zero-extended to the result's width (LangRef
`c46feed`, "'ptrtoint .. to' Instruction"; {name LLVM2Lean.IR.PPtr.toInt}`PPtr.toInt`).
`ptrtoaddr` gives only the address bits of a pointer, at the width of addresses (LangRef
`c46feed`, "'ptrtoaddr .. to' Instruction"). The semantics has two targets, x86-64 Linux by
default and nvptx64 only in the GPU mode ({ref "modules-the-one-supported-target"}[The two
targets]), and on both a pointer has no bits besides its 64-bit address
({ref "modules-address-spaces-of-a-target"}[Address spaces of a target]). So `ptrtoaddr` gives the
bits of `ptrtoint`, and its result must be `i64`. The other way, `inttoptr` makes a pointer without
provenance at the zero-extended or truncated address (LangRef `c46feed`, "'inttoptr .. to'
Instruction"; {ref "pointers-inttoptr-an-address-without-provenance"}[`inttoptr`: an address
without provenance]).

The result of `ptrtoint` or `ptrtoaddr` is poison for a poison pointer, and for one that carries
an `inrange` window. A constant `getelementptr inrange(S, E)` gives its result the offsets from
`S` to `E` around it, outside of which an access "has undefined behavior", while the result of a
`ptrtoint` of a pointer derived from it "is undefined" ("'getelementptr' Instruction"): an
undefined value, not UB. The semantics reads that value as poison, as it reads `undef`
({ref "readings-undef-read-as-poison"}[`undef` read as poison]).

The two reads differ in what they let escape. LangRef's `ptrtoint` "captures address and
provenance", its `ptrtoaddr` only the address (the terms are defined under "Pointer Capture").
Code given the integer of a `ptrtoint` may thus access the block, so in LLVM2Lean `ptrtoint` makes
the block escape: the environment, the code outside the module, may access it from then on
({ref "calls-escape-what-the-environment-can-reach"}[Escape]). The escape also _exposes_ the
block: a later `inttoptr` result has no provenance, but a use of it at an address the block holds
reaches the block, as LLVM's alias analysis and llubi read it
({ref "readings-no-provenance-from-integers"}[No provenance from integers]); for a stack or heap
block that use is `unsupported` unless every definition of the module is `optnone`, since LLVM's
passes move the casts across the exposure
({ref "pointers-resolving-a-pointer-made-from-an-integer"}[Resolving a pointer made from an
integer]). `ptrtoaddr` exposes nothing.

`ptrtoint` and `ptrtoaddr` end the run in `unsupported` on three kinds of pointer, where the
semantics makes no claim:

- a label address, made by `blockaddress`: LangRef lets a program pass its bits around but makes
  inspecting them UB, and the semantics does not follow the bits to what inspects them
  ({ref "readings-inspecting-a-label-address"}[Inspecting a label address]);
- a pointer into an `unnamed_addr` constant or function, which LLVM may merge with an equal one or
  duplicate, so that it has no single address
  ({ref "pointers-addresses-a-program-cannot-observe"}[Addresses a program cannot observe]);
- a pointer based on a parameter of a function whose
  {ref "glossary-a" (remote := "fvm")}[activation] is still running, when the parameter's
  `captures` allows none of its address. The attribute promises that the function's behaviour does
  not depend on the address, and LLVM's passes act on a broken promise, but one run cannot tell
  whether the behaviour depends on it; the promise ends when the call returns
  ({ref "pointers-address-capture-on-definitions"}[Address capture on definitions]).

The front end refuses `ptrtoint` and `ptrtoaddr` of a pointer outside address space 0: the layout
numbers the addresses of space 0 only, and an address in another space belongs to that space's
numbering. It also refuses `inttoptr` carrying `!dereferenceable`, `!dereferenceable_or_null` or
`!nofreeobj`, metadata whose promise the syntax does not keep ({ref "metadata"}[Metadata]).

```lean -show
namespace LLVM2LeanManual.Conversions
open LLVM2Lean LLVM2Lean.IR LLVM2Lean.Frontend FVM

/-- Run the function `fn` of the module `src` with no arguments at the oracle `o`: what it returns
or how the run ends; `none` if the module is refused or the run does not end. -/
def run? (src fn : String) (o : Orc := Orc.zero) : Option (Except Outcome Ret) :=
  match elaborateText src with
  | .error _ => none
  | .ok m =>
    match m.wf, m.funcs.findIdx? (·.name == fn) with
    | .ok (), some f =>
      match runAt {} m f [] o with
      | .ret _ (r, _) => some r
      | .div _ => none
    | _, _ => none

/-- The value the function `fn` of `src` returns at the oracle `o`, if it returns. -/
def ret? (src fn : String) (o : Orc := Orc.zero) : Option Val :=
  match run? src fn o with
  | some (.ok (.ret v)) => some v
  | _ => none

/-- The integer the function `fn` of `src` returns at the oracle `o`, if it returns a defined
one. -/
def int? (src fn : String) (o : Orc := Orc.zero) : Option Nat :=
  match ret? src fn o with
  | some (.int _ (.val x)) => some x.toNat
  | _ => none

/-- The oracle whose `i`-th internal choice answers `f i`. -/
def orc (f : Nat → Nat) : Orc := { int := f, env := fun _ => 0 }

/-- The oracle that answers `n` to every internal choice. -/
def every (n : Nat) : Orc := orc fun _ => n
```

The checks run whole modules, given as text, with four helpers. `ret? src f o` runs the function
`f` of the module `src` with no arguments at the oracles `o`, the zero oracles when `o` is left out,
and gives the value it returns. `int?` gives that value as a natural number. `orc f` gives the
oracles whose `i`-th internal choice answers `f i`, and `every n` answers `n` to every choice. The
zero oracles answer 0, never admissible, so each block takes the bump pointer and the first, `@g`
here, lies at 16; at `every 4096`, `@g` lies at 4096. Only one of the three conversions depends on
the layout:

```lean
def addrSrc : String := "
@g = global i32 0
define i64 @sizeof3() {
  %p = getelementptr i32, ptr null, i64 3
  %a = ptrtoint ptr %p to i64
  ret i64 %a
}
define i64 @roundTrip() {
  %p = inttoptr i64 16 to ptr
  %a = ptrtoint ptr %p to i64
  ret i64 %a
}
define i64 @addrOfG() {
  %a = ptrtoint ptr @g to i64
  ret i64 %a
}"
#guard int? addrSrc "sizeof3" == some 12 && int? addrSrc "sizeof3" (every 4096) == some 12
#guard int? addrSrc "roundTrip" == some 16 && int? addrSrc "roundTrip" (every 4096) == some 16
#guard int? addrSrc "addrOfG" == some 16 && int? addrSrc "addrOfG" (every 4096) == some 4096
```

The null block is at address 0 under every layout, so `sizeof3` gives 12, three `i32`s, at every
oracle, and the round trip through `inttoptr` gives back its integer. Only `ptrtoint @g` reads a
block the oracle placed.

# `bitcast` and `addrspacecast`
%%%
tag := "conversions-bitcast-and-addrspacecast"
%%%

`bitcast` reads a value's bits at another type of the same size, and LangRef defines it as a
store followed by a load: the value is converted "as if the value had been stored to memory and
read back" (LangRef `c46feed`, "'bitcast .. to' Instruction"). Between integers, floating-point
values, pointers and vectors of them, a pointer is unchanged and every other value is
reinterpreted bit for bit: lanes are laid out little-endian, lane 0 in the lowest bits, and the
result is cut into lanes of the new type. LLVM2Lean's poison is per lane
({ref "types-and-values-types-and-poison-granularity"}[Types and poison granularity]), so a result
lane is poison when any of its bits comes from a poison lane of the source.

A byte type `bN` holds raw bits, which may be fragments of a pointer, and `bitcast` from or to it
has rules of its own ({name LLVM2Lean.IR.bitcastVal}`bitcastVal`). The result is poison when a
source bit is poison; otherwise:

- to a byte type, it is the bytes a `store` of the value would write, a pointer's fragments
  included ({ref "memory-encoding-values-as-bytes"}[Encoding values as bytes]);
- from a byte type to `iN` or a floating-point type, it is the bits, where a pointer fragment
  gives the bits of its pointer's address without exposing it: the address is read, but the block
  does not escape, as when an integer load reads pointer bytes
  ({ref "memory-pointer-bytes-read-as-an-integer"}[Pointer bytes read as an integer]). LangRef
  says so: the provenance is "stripped without being exposed";
- from a byte type to a pointer, it is the pointer itself when the bytes are its eight fragments
  in order, and otherwise an address without provenance, as a pointer load of the same bytes
  gives ({ref "memory-pointer-bytes-read-as-an-integer"}[Pointer bytes read as an integer]).

Where these rules read an address, the run ends in `unsupported` when the semantics does not give
the address: that of an `unnamed_addr` constant or function, a label address, a pointer with an
`inrange` window, or a pointer stored in another space. For an integer or floating-point result,
and for a pointer made of fragments out of order, it also ends there when a running function's
`captures` keeps the address private. A
`bitcast` between a byte type and a vector type is `unsupported` as well
({ref "types-and-values-byte-types-at-whole-bytes-only"}[Byte types at whole bytes only]).

`bitextract` and `bitinsert`, which read and write a range of bits of a byte value, convert by the
same rules ({ref "operations-byte-operations"}[Byte operations]). Reusing memory's rules is
LangRef's definition taken literally: the encoding a `store` writes and the bits an integer load
reads from pointer fragments are the same functions here, so a `bitcast` cannot disagree with
them.

`addrspacecast` moves a pointer to another address space (LangRef `c46feed`, "'addrspacecast ..
to' Instruction"); its home is
{ref "modules-addrspacecast-and-accesses-through-a-space"}[`addrspacecast` and accesses through a
space]. A space reaches the blocks that an access through it may address: space 0 every block,
another space only the blocks allocated in it. Where the destination space reaches the pointer's
block, the cast keeps the block and the offset, and `nonnull` makes a null source poison. LangRef
leaves every other result to the target, so the run ends in `unsupported` there, never claiming
LangRef's poison for a cast the target does not support. A constant `addrspacecast` runs the
same rule through {name LLVM2Lean.IR.castVal}`castVal`, as every constant cast does. Only nvptx64
has a second space: an x86-64 module has no `addrspacecast`.

# Comparisons
%%%
tag := "conversions-comparisons"
%%%

`icmp` on integers applies its predicate to the defined bits of the two operands: the `u`
predicates read them as unsigned numbers, the `s` predicates as two's complement, and `eq` and
`ne` compare the bits (LangRef `c46feed`, "'icmp' Instruction"). A poison operand gives poison,
and a vector is compared lane by lane, into a vector of `i1`. The flag `samesign` makes the
result poison when the operands' top bits differ
({name LLVM2Lean.IR.ICmpPred.evalBits}`ICmpPred.evalBits`).
As for the conversions, the predicate and the flag's poison are one function on defined bits,
extended in one place, and one lemma makes `icmp` monotone for every predicate
({ref "types-and-values-refinement-of-values"}[Refinement of values]).

`fcmp` compares floating-point values by IEEE 754's rules (LangRef `c46feed`, "'fcmp'
Instruction"), with poison under `nnan` and `ninf`;
its rules are the floating-point chapter's
({ref "floating-point-floating-point-instructions"}[Floating-point instructions]), and so is
what becomes of `reassoc` and `fast` on it
({ref "floating-point-reassoc-and-fast-on-fcmp"}[`reassoc` and `fast` on `fcmp`]).

## Comparing pointers with `icmp`
%%%
tag := "conversions-comparing-pointers-with-icmp"
%%%

`icmp` on two pointers compares their addresses as integers, as it would compare their
`ptrtoaddr` (LangRef `c46feed`, "'icmp' Instruction"). The addresses are those of the previous
section: base address plus offset, or the address of a pointer without provenance. So `icmp`
compares pointers into different blocks, and a pointer with null, with no special case
({name LLVM2Lean.IR.ptrIcmp}`ptrIcmp`). The result is poison when either pointer is poison, and
when a pointer carries an `inrange` window that does not hold both pointers: LangRef defines the
comparisons of such a pointer only inside its window.

`samesign` reads the top bits of the two 64-bit addresses. Every address of a block is less than
the target's address bound, `2 ^ 47`, so a pointer inside its block, or one past its end, has its
top bit clear ({ref "pointers-the-address-bound-247"}[The address bound]). Against null or a small
address such as `inttoptr i64 5`, `samesign` therefore never gives poison by sign; against
`inttoptr i64 -1`, whose top bit is set, it does.

Two comparisons do not read addresses:

- a label address, or a pointer `getelementptr` computes from one, compared with any pointer but
  null is UB, by LangRef's rule for `blockaddress`
  ({ref "operations-block-addresses-and-indirectbr"}[Label addresses and `indirectbr`]);
- a pointer into an `unnamed_addr` constant or function compared with any pointer but null is
  `unsupported`, since LangRef lets such a constant be merged or duplicated and warns that
  comparing it is unsound ("Global Variables";
  {ref "pointers-addresses-a-program-cannot-observe"}[Addresses a program cannot observe]).

While a function runs, a comparison that reads the address of a pointer based on one of its
parameters whose `captures` allows none of it is `unsupported`, unless no placement of the block can
change the answer, as for a null check of a pointer inside its block
({ref "pointers-address-capture-on-definitions"}[Address capture on definitions]).

How two blocks are ordered is an internal choice that changes with the oracle, so a theorem that
holds for every oracle cannot depend on it. What a proof may use, the order within one block and
the two results across blocks, is stated in
{ref "pointers-what-a-proof-can-use-about-addresses"}[What a proof can use about addresses]. Two
`alloca`s compared with `icmp ult` show both results. The zero oracles place the second block
after the first; the oracles `orc fun i => 2 ^ 20 - 4096 * i` answer each choice 4096 less than
the one before, so each new block lies at a lower address:

```lean
def orderSrc : String := "
define i1 @order() {
  %p = alloca i32
  %q = alloca i32
  %c = icmp ult ptr %p, %q
  ret i1 %c
}"
#guard int? orderSrc "order" == some 1
#guard int? orderSrc "order" (orc fun i => 2 ^ 20 - 4096 * i) == some 0
```

Both runs are runs of the same program, and a proof about it sees both.

Functions are blocks too, of size zero and read-only, and blocks of size zero may share an
address, as LangRef allows for allocations of zero bytes
({ref "modules-globals-functions-and-labels-as-blocks"}[Globals, functions and labels as blocks]).
So `icmp eq` of two functions depends on the layout. LLVM 23.1.6's `opt` folds it to `false`, and
`every 4096` places both functions at 4096:

```lean
def fnSrc : String := "
define void @f() {
  ret void
}
define void @g() {
  ret void
}
define i1 @same() {
  %c = icmp eq ptr @f, @g
  ret i1 %c
}"
#guard int? fnSrc "same" == some 0 && int? fnSrc "same" (every 4096) == some 1
```

A proof about `@same` sees both results, LLVM's `false` among them.

Pointers outside address space 0 are refused here too, for the reason `ptrtoint`'s are, and the
checker refuses `samesign` on vectors of pointers.

# `phi`
%%%
tag := "conversions-phi"
%%%

LangRef's `phi` takes "the value specified by the pair corresponding to the predecessor basic block
that executed just prior to the current block" (LangRef `c46feed`, "'phi' Instruction"). In
LLVM2Lean a `phi` is not an instruction at run time. The front end turns the phis of a basic block
into its parameters, and each branch to it into a jump that passes the arguments
({ref "front-end-phis-as-block-parameters"}[Phis as block parameters]). Taking an edge reads the
jump's arguments in the value environment of the basic block being left and binds them as the
target's parameters ({name LLVM2Lean.IR.takeJump}`takeJump`). Three consequences follow:

- All phis of a basic block take their values at once, from the values of the basic block being
  left: no phi reads the new value of another, so no edge needs splitting and no copies need
  ordering.
- A phi whose incoming value is poison is poison, never UB, since an argument is only read.
- On the normal edge of an `invoke`, an argument may read the call's result, which the jump sees
  though the basic block being left does not bind it.

A `phi` takes fast-math flags when its type is a floating-point one. `contract` alone is accepted:
on a `phi` it only marks the value as part of an expression LLVM may contract
({ref "floating-point-contractions"}[Contractions]). Every other flag is refused. The value flags
`nnan`, `ninf` and `nsz` would make the result poison, or its sign a choice, which the semantics
models on the arithmetic and on `fptrunc`, `fpext`, `uitofp` and `sitofp` but not on `phi`,
`select` or a call.

# `select`
%%%
tag := "conversions-select"
%%%

`select` takes three shapes (LangRef `c46feed`, "'select' Instruction"). An `i1` condition picks
one of the two arms whole, whatever its first-class type, vectors and structures included. A
vector of `i1` picks lane by lane between two vectors of the same length. A poison condition gives
poison of the arms' type, the whole value for an `i1` condition and the lane for a vector one
({name LLVM2Lean.IR.Val.select}`Val.select`). The arm that is not chosen does not make the result
poison, even when it is poison: that rule is the value layer's
({ref "types-and-values-poison"}[Poison]). An `undef` condition is poison here, as every `undef`
is ({ref "readings-undef-read-as-poison"}[`undef` read as poison]), where LangRef lets each use
of the result pick either arm.

The rule on the unchosen arm is what lets `select` replace a branch. LLVM turns `if (c) x = a;
else x = b;` into a `select`, which evaluates both arms; were the unchosen arm's poison to
propagate, the rewrite would add poison the branch did not have. As on `phi`, `contract` alone is
accepted, and every other flag is refused.

The two shapes of condition differ only in how much of the result a poison condition takes. With
the arms `<1, 2>` and `<3, 4>`, the condition `<true, poison>` gives `<1, poison>`, and the
condition `poison` gives `<poison, poison>`:

```lean
def selectSrc : String := "
define <2 x i8> @byLane() {
  %r = select <2 x i1> <i1 true, i1 poison>, <2 x i8> <i8 1, i8 2>, <2 x i8> <i8 3, i8 4>
  ret <2 x i8> %r
}
define <2 x i8> @whole() {
  %r = select i1 poison, <2 x i8> <i8 1, i8 2>, <2 x i8> <i8 3, i8 4>
  ret <2 x i8> %r
}"
#guard ret? selectSrc "byLane" == some (.vec [.int 8 (.val 1), .int 8 .poison])
#guard ret? selectSrc "whole" == some (.vec [.int 8 .poison, .int 8 .poison])
```

Notice that a poison lane of the condition poisons one lane of the result only.

# The other operations
%%%
tag := "conversions-the-other-operations"
%%%

`freeze` draws one internal choice per scalar leaf of its operand (LangRef `c46feed`, "'freeze'
Instruction"); a poison leaf is replaced by its answer and a defined leaf is kept. Its rule is the
value layer's ({ref "types-and-values-freeze"}[`freeze`]). The front end also uses `freeze` for
`llvm.is.constant(x)`, which asks whether LLVM's optimiser made `x` a constant: a manifest
constant, such as a literal, gives `freeze i1 true`, and a value computed at run time
`freeze i1 poison`, whose result, true or false, is an internal choice; the other constants are in
{ref "intrinsics-general-intrinsics"}[General intrinsics].

LangRef lists `call`, `va_arg` and `landingpad` among the other operations too, and their home is
{ref "calls"}[Calls]. The front end refuses `va_arg`, which Clang does not emit: it lowers the C
macro to loads through the `va_list`. It also refuses `catchpad` and `cleanuppad`, the
instructions of Windows exception handling.

The instructions of this chapter that compute a value run as the cases `cast`, `fcast`, `icmp`,
`fcmp`, `select` and `freeze` of {name LLVM2Lean.IR.Inst.exec}`Inst.exec`, the function that runs
an instruction that neither calls nor allocates ({ref "semantics-the-machine"}[The machine]).

# Coverage and readings
%%%
tag := "conversions-coverage-and-readings"
%%%

The table gives the status of each instruction of LangRef's two groups.

:::table +header
*
  * construct
  * status
*
  * `trunc` (`nuw`, `nsw`), `zext` (`nneg`), `sext`, on integers and vectors of integers
  * modelled
*
  * `fptrunc`, `fpext`, `fptoui`, `fptosi`, `uitofp` (`nneg`), `sitofp`, on `half`, `bfloat`,
    `float`, `double` and `fp128`; `nnan`, `ninf` and `nsz` on all but `fptoui` and `fptosi`
  * modelled
*
  * the same on vectors, or from or to `x86_fp80`; `reassoc`, `arcp`, `afn` and `fast`; any flag on
    `fptoui` and `fptosi`; `contract` on `fptrunc`; as constants
  * refused
*
  * `ptrtoint`, `ptrtoaddr` in address space 0
  * modelled, poison on a pointer with an `inrange` window; `unsupported` on a label address, an
    `unnamed_addr` constant or function, or an address a running function's `captures` restricts
*
  * `ptrtoint`, `ptrtoaddr` outside address space 0
  * refused
*
  * `inttoptr`
  * modelled: an address without provenance
*
  * `inttoptr` with `!dereferenceable`, `!dereferenceable_or_null` or `!nofreeobj`
  * refused
*
  * `bitcast`
  * modelled; `unsupported` between a byte type and a vector, and on a pointer fragment whose
    address the semantics does not give or a running function's `captures` restricts
*
  * `addrspacecast` (`nonnull`), also as a constant
  * modelled; `unsupported` where the result is the target's
*
  * `icmp` (`samesign`) on integers and on pointers of address space 0
  * modelled; label addresses, `unnamed_addr` constants or functions, and addresses a running
    function's `captures` restricts as in
    {ref "conversions-comparing-pointers-with-icmp"}[Comparing pointers with `icmp`]
*
  * `icmp` on pointers outside address space 0; `samesign` on vectors of pointers
  * refused
*
  * `fcmp`
  * modelled ({ref "floating-point"}[Floating point])
*
  * `phi`, `select`, `freeze`
  * modelled; fast-math flags other than `contract` on `phi` and `select` refused
*
  * `call`, `landingpad`
  * modelled ({ref "calls"}[Calls])
*
  * `va_arg`, `catchpad`, `cleanuppad`
  * refused ({ref "calls"}[Calls])
:::

Three readings of this chapter have a section of their own in {ref "readings"}[Readings]: an
integer gives no provenance to the pointer `inttoptr` makes
({ref "readings-no-provenance-from-integers"}[No provenance from integers]), a conversion of a label
address is `unsupported` ({ref "readings-inspecting-a-label-address"}[Inspecting a label
address]), and `undef` is read as poison ({ref "readings-undef-read-as-poison"}[`undef` read as
poison]). Five more are stated with their reasons in this chapter:

- `ptrtoaddr` gives the bits of `ptrtoint` ({ref "conversions-pointers-and-integers"}[Pointers
  and integers]);
- the `ptrtoint` or `ptrtoaddr` of a pointer with an `inrange` window, and a comparison of such a
  pointer outside its window, are poison, LangRef's undefined value read as `undef` is
  ({ref "conversions-pointers-and-integers"}[Pointers and integers],
  {ref "conversions-comparing-pointers-with-icmp"}[Comparing pointers with `icmp`]);
- the addresses of spaces other than 0 are not read, by a conversion or a comparison
  ({ref "conversions-pointers-and-integers"}[Pointers and integers]);
- an address that a running function's `captures` restricts, made an integer or compared, is
  `unsupported`
  ({ref "pointers-address-capture-on-definitions"}[Pointers, "Address capture on definitions"]);
- fast-math flags other than `contract` on `phi` and `select` are refused
  ({ref "conversions-phi"}[`phi`], {ref "conversions-select"}[`select`]).

The cases of `addrspacecast` that are `unsupported` are a reading of
{ref "modules-addrspacecast-and-accesses-through-a-space"}[`addrspacecast` and accesses through a
space].

```lean -show
end LLVM2LeanManual.Conversions
```
