import VersoManual
import LLVM2Lean

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

set_option pp.rawOnError true
-- The repository wraps Lean at 100 columns; Verso warns from 60 by default.
set_option verso.code.warnLineLength 100

#doc (Manual) "Pointers" =>
%%%
tag := "pointers"
%%%

LangRef allows a load or a store only through a
pointer "associated with" the memory it touches, and passes that association from pointer to
pointer along "based on" (LangRef c46feed, "Pointer Aliasing Rules"); yet it also lets a program
read a pointer's address as an integer, compare addresses, and turn an integer back into a
pointer. A semantics must say what a pointer carries besides its address, where each object lies,
and what a pointer made from an integer may access. LangRef's "Pointer Capture" adds attributes
that take rights away from the copies of an argument once a call has ended.

LLVM2Lean's answer is that a pointer's right to access memory is the block it points into, and that
addresses are a choice. An access through a pointer with provenance is judged on its block, not on
its address. Each block's address is chosen when the block is allocated, and a safety theorem holds
wherever the blocks lie. An integer carries no right to access: a pointer made from one gets back
only a block whose address the program had exposed when it made the pointer, as LLVM reads LangRef.

The ends of a run and the statuses of a construct are those of
{ref "semantics-runs-and-outcomes"}[Runs and outcomes]. Where LangRef is unclear, the semantics'
choice is a _reading_, given with its reason in {ref "readings"}[Readings of LangRef].

The sections follow LangRef's two headings. How memory holds blocks and bytes is in
{ref "memory"}[Memory], and the conversions between pointers and integers in
{ref "conversions-pointers-and-integers"}[Conversions].

# Provenance and address
%%%
tag := "pointers-provenance-and-address"
%%%

LangRef's "Pointer Capture" names two components of a pointer: its _address_, an integer (64 bits
on both targets), and its _provenance_, the right to access some memory. LLVM2Lean keeps
them apart. A pointer with provenance, {name LLVM2Lean.IR.Ptr}`Ptr`, is a block, an offset into
it, and the roots it is based on (next section); a block is one object of memory, and the null
pointer is block 0 ({ref "memory-blocks"}[Blocks]). The pointer does not store its address: the
address is its block's base address plus its offset, modulo `2^64`
({name LLVM2Lean.IR.Mem.addrOf}`Mem.addrOf`).

A pointer value, {name LLVM2Lean.IR.PPtr}`PPtr`, is one of three things: a pointer with provenance;
an _address without provenance_, which `inttoptr` makes (a load of data bytes and a `freeze` of a
poison pointer make one too) and which may carry the pointer its integer came from and what its
cast saw ({ref "pointers-resolving-a-pointer-made-from-an-integer"}[Resolving]); or poison
({ref "types-and-values-poison"}[Poison]).

The split keeps apart two pointers that have one address. An access through a pointer with
provenance is judged on its block: its bounds, its lifetime, its alignment. The address is read by
the operations that observe it (`ptrtoint`, `ptrtoaddr`, `llvm.ptrmask`, the comparisons, an integer
read of a pointer's bytes), by the `nonnull` and `align` attributes and metadata, whose poison is
decided on the run's address, and by two rules about overlapping addresses: a copy whose ranges
overlap, and a load from a dead block whose addresses another block took. Without the split, the
pointer one past the end of a block, whose address may be the next block's base, would reach that
block, which LangRef forbids: it is not based on it.

*Example.* The interpreter answers every choice with 0 (the source of answers is the _oracle_,
{ref "semantics-oracles"}[Oracles]), which places blocks one after another at addresses aligned to
16 ({ref "pointers-block-addresses-as-internal-choices"}[Block addresses]), so two `alloca`s of 16
bytes lie side by side. A hidden helper, `runF`, used again later, runs one function of a module as
the interpreter does and returns `ret n`, `ub`, `unsupported` or `refused`.

```lean -show
namespace LLVM2LeanManual.Pointers
open LLVM2Lean LLVM2Lean.IR LLVM2Lean.Frontend FVM

def runF (src fn : String) : String :=
  match elaborateText src with
  | .error _ => "refused"
  | .ok m =>
    match m.wf, m.funcs.findIdx? (·.name == fn) with
    | .ok (), some f =>
      match runAt {} m f [] with
      | .ret _ (.ok (.ret (.int _ (.val x))), _) => s!"ret {x.toNat}"
      | .ret _ (.error (.ub _), _) => "ub"
      | .ret _ (.error (.unsupported _), _) => "unsupported"
      | .ret _ _ => "other"
      | .div _ => "diverges"
    | _, _ => "refused"
```

```lean
def adjacent : String := "
define i32 @f() {
  %a = alloca [16 x i8], align 16
  %b = alloca [16 x i8], align 16
  %end = getelementptr i8, ptr %a, i64 16
  store i8 1, ptr %b
  %same = icmp eq ptr %end, %b
  %r = zext i1 %same to i32
  ret i32 %r
}
define i32 @g() {
  %a = alloca [16 x i8], align 16
  %b = alloca [16 x i8], align 16
  %end = getelementptr i8, ptr %a, i64 16
  store i8 1, ptr %end
  ret i32 0
}"

#guard runF adjacent "f" == "ret 1"
#guard runF adjacent "g" == "ub"
```

The store through `%b` is defined and the two addresses are equal, yet the same store through
`%end` is UB: one address, two provenances.

# The aliasing rules
%%%
tag := "pointers-the-aliasing-rules"
%%%

LangRef defines a memory access only through a pointer associated with the address range it
touches. With the block in the pointer, the association is a check at each access: a pointer with
provenance may touch its own block, within its bounds and lifetime, and no other
({name LLVM2Lean.IR.Mem.deref}`Mem.deref` passes the pointer to the block check). Decided from
the pointer alone, the answer needs no table of address ranges and is the same at every
placement. LangRef's list of what is associated with what becomes:

- a global's address and an allocation's result point into their own block
  ({ref "modules-global-variables"}[Global variables], {ref "memory-blocks"}[Blocks]);
- the null pointer of address space 0 is block 0, which holds no byte, so a load or a store
  through it is UB;
- `undef` is read as poison ({ref "types-and-values-undef"}[Undef]), and an access through a
  poison pointer is UB;
- an integer turned into a pointer, 0 included, is an address without provenance
  ({ref "pointers-inttoptr-an-address-without-provenance"}[`inttoptr`]);
- a pointer from outside the module is one that the _environment_, the code outside the module,
  whose calls the semantics answers from an oracle, hands back
  ({ref "calls-external-calls-are-environment-frames"}[Calls]).

"Based on" passes along `getelementptr`, lane by lane for a vector of pointers, and along
`bitcast`: both keep the block and the roots, so the relation is transitive by construction;
`inttoptr` has {ref "pointers-resolving-a-pointer-made-from-an-integer"}[a section of its own].

"LLVM IR does not associate types with memory", LangRef adds: memory holds bytes, and an access of
any type reads them. Type-based alias analysis (TBAA), the optimisation that assumes accesses of
unrelated C types do not overlap, is no rule of the semantics: the metadata a compiler attaches for
it is dropped from the module the semantics runs, and read only by the alias judgement
({ref "metadata-alias-metadata"}[Alias metadata]).

## Roots: what a pointer is based on
%%%
tag := "pointers-roots-what-a-pointer-is-based-on"
%%%

Some rules concern the pointers based on one value rather than a whole block. A `readonly`
parameter forbids writes through the pointers based on the argument, while the object may still be
written through another pointer (LangRef c46feed, "Parameter Attributes"); a check on the block
would judge both. So a pointer also carries _roots_, {name LLVM2Lean.IR.Root}`Root`, tags of four
kinds, the first three naming what it is based on:

- `arg act i keep`: parameter `i` of the {ref "glossary-a" (remote := "fvm")}[activation] `act` of
  a defined function; `keep` is what the root still allows once that activation has ended
  ({ref "pointers-capture"}[Capture]);
- `inr lo hi`: the window of offsets that an `inrange` constant `getelementptr` allows;
- `env`: a pointer the environment produced, which it may have based on any pointer into the
  block that it was given: the root stands for those pointers' roots
  ({ref "calls-pointers-the-environment-holds"}[Calls]);
- `mask o g`: an _anchor_, the fact that offset `o` of the block lies at an address `g` divides on
  every layout, which `llvm.ptrmask` records when it aligns the address beyond the block's
  alignment ({ref "memory-access-one-alignment-rule-over-every-layout"}[Memory access]). It is an
  alignment fact, not a "based on" root: it forbids nothing and is no argument's root.

LangRef describes the mechanism for `captures`: the callee gets "a new pointer with the same address
and a derived provenance" (LangRef c46feed, "Pointer Capture", "Provenance capture"). At a call's
entry, {name LLVM2Lean.IR.bindRoots}`bindRoots` gives a pointer argument a fresh `arg` root only
when an attribute of the parameter or of the function needs to tell the pointers based on the
argument from the others, such as `readonly`, `nofree`, `captures` or `initializes`
({ref "attributes"}[Attributes]). A module without such attributes runs as if `arg` roots did not
exist.

Roots pass along "based on" with the block, and through memory: a stored pointer's bytes hold the
whole pointer ({ref "memory-bytes"}[Bytes]).

An `inrange` window ({ref "memory-access-getelementptr"}[Memory access]) gives three rules, all
LangRef's: an access outside it is UB; a comparison is poison unless both pointers lie in the closed
window, and a `ptrtoint` of such a pointer is poison wherever it points (LangRef calls both results
undefined). While a call runs, an `arg` root is judged by _the effect check_, the check of each
access against the attributes of the running calls
({ref "attributes-the-effect-check"}[Attributes]); after the call, by capture.

# One layout and no provenance from integers
%%%
tag := "pointers-one-layout-and-no-provenance-from-integers"
%%%

Two decisions shape the rest of the chapter. Addresses come from one layout, which a run chooses
block by block as it allocates, and a proof covers every layout a run may choose. And an integer
carries no provenance: a pointer made from an integer has an address and nothing else until a use
gives it the block whose address the program had exposed by the cast. The reason for the second is
that LLVM's own folds break every rule that recovers provenance from the integer's computation,
while its alias analysis and its interpreter follow exposure; the evidence is in
{ref "readings-no-provenance-from-integers"}[Readings].

## Block addresses as internal choices
%%%
tag := "pointers-block-addresses-as-internal-choices"
%%%

Every block's base address is one
{ref "effects-layer-internal-choices-and-environment-answers" (remote := "fvm")}[internal choice]:
a choice the run makes itself, read from the internal oracle, as opposed to an answer of the
environment. {name LLVM2Lean.IR.Mem.alloc}`Mem.alloc` reads it when the block is allocated, and
{name LLVM2Lean.IR.Layout.decode}`Layout.decode` maps it onto the addresses the block may have:
the answer itself when it is admissible (next section); otherwise the first admissible
address, starting with the _bump pointer_, one past the newest block, rounded up to the block's
alignment and to 16. When no address is admissible, the run ends in `oom`.

The decoder lands in the admissible set, reaches every address of it, and fails only when the set is
empty: a {ref "choice-layer-partial-decoders" (remote := "fvm")}[partial decoder], in FVM's terms
({name LLVM2Lean.IR.Layout.decode_partial}`Layout.decode_partial`). A safety claim holds at every
oracle ({ref "semantics-safety-at-every-oracle"}[Safety at every oracle]), so at every admissible
layout, and no theorem can depend on where a block lies. The address is read once, so the commands
that read it are {ref "choice-layer-relocatable-commands" (remote := "fvm")}[relocatable], FVM's
term for commands whose run depends on the oracle only through the answers they consume; refinement
proofs treat layouts like any other choice.

The fallback serves the interpreter, whose answer 0 is never admissible: each block gets the bump
pointer, aligned to 16 as real allocators align. Values computed from addresses differ between
layouts, so the differential test against llubi, LLVM's reference interpreter, accepts a difference
in them only through a reviewed rule of its allowlist
({ref "fidelity-the-reviewed-allowlist"}[Fidelity]).

*Example.* `Layout.decode L occ floor size align k` takes the target's layout constants, the
ranges of the alive blocks, the bump pointer, the new block's size and alignment, and the oracle's
answer. For a block of 8 bytes aligned to 4, with the bump pointer at 1:

```lean
-- An admissible answer is the address.
#guard Layout.decode Mem.layout [] 1 8 4 20 == some 20
-- Null, then misaligned: the bump pointer rounded up to 16.
#guard Layout.decode Mem.layout [] 1 8 4 0 == some 16
#guard Layout.decode Mem.layout [] 1 8 4 2 == some 16
-- Overlapping an alive block at [16, 24), the bump pointer now at 24.
#guard Layout.decode Mem.layout [⟨16, 8⟩] 24 8 4 16 == some 32
```

The oracle chooses the address whenever its answer is admissible; the fallback only gives every
other answer a meaning.

Globals and functions get their addresses in the same way when the module is initialised
({ref "modules-globals-functions-and-labels-as-blocks"}[Modules]). `!absolute_symbol` bounds where
the linker puts a symbol's address (LangRef c46feed, "'`absolute_symbol`' Metadata"). Dropping the
bounds would report UB on layouts the linked program never has, and keeping them would mean placing
that symbol only inside its ranges, which the semantics does not do. A global or a function that
carries it is therefore refused by the front end
({ref "front-end-refused-where-the-semantics-cannot-be-exact"}[Reading a module]).

## Admissible layouts and address reuse
%%%
tag := "pointers-admissible-layouts-and-address-reuse"
%%%

An address is _admissible_ for a new block
({name LLVM2Lean.IR.Layout.Admissible}`Layout.Admissible`) when it is not null, is a multiple of
the block's alignment, keeps the block and its one-past address under the target's bound, and
keeps the block disjoint from every block alive at that moment; a block of size zero overlaps
nothing. The memory invariant keeps this as its clause {name LLVM2Lean.IR.Mem.Placed}`Mem.Placed`
({ref "memory-the-memory-invariant-and-its-laws"}[Memory]).

Dead and freed blocks occupy nothing, so a later block may take their addresses. An `alloca` that a
`lifetime.start` names starts dead, so it is placed without avoiding the others; when it becomes
alive, an alive block that overlaps it ends the run in `oom`
({ref "memory-llvmlifetimestart-and-llvmlifetimeend"}[Memory]). Such a run drew a layout the
program cannot have, and `oom` is an end the safety claims allow, so it counts against no proof.
The runs that go on see exactly the layouts admissible over the blocks' alive intervals, stack-slot
sharing included.

The layouts must be exactly those a compiled program may see: more would report UB that no run
has, fewer would miss UB. Reuse is what allocators do, and stack colouring, the compiler's sharing
of one stack slot among objects whose lifetimes do not overlap; a dead `alloca` keeps its address
when it becomes alive again (LangRef c46feed, "'llvm.lifetime.start' Intrinsic").

LangRef keeps an object's one-past pointer inside the address space (LangRef c46feed, "Allocated
Objects"), hence the one-past address under the bound, and lets an allocation of zero bytes return
a pointer that is not unique ("'alloca' Instruction"), hence the exemption of zero-size blocks.

## The address bound `2^47`
%%%
tag := "pointers-the-address-bound-247"
%%%

Blocks lie under `2^47` on both targets ({name LLVM2Lean.IR.Target.layout}`Target.layout`;
{ref "modules-the-one-supported-target"}[The two targets]). A process on x86-64 Linux gets no
address at or over it unless it asks the kernel for one, and the semantics assumes it does not: this
is part of the named assumption `target` ({ref "limits-assumptions-about-the-environment"}[Limits]).

The bound removes layouts that the assumption excludes, and with them UB that only they would give.
Every address inside a block, one-past included, has its sign bit clear
({name LLVM2Lean.IR.Mem.Wf.msb_addr}`Mem.Wf.msb_addr`). So `icmp samesign`, whose flag promises
that both operands have the same sign and which is poison otherwise, is never poison because of the
sign when it compares a block's address with null or a small integer
({ref "conversions-comparing-pointers-with-icmp"}[Conversions]). Without the bound, a block
at `2^63` or over would make such a comparison poison and a branch on it UB; the same goes for any
UB that depends on address bits 47 to 63. And no allocation of `2^47` bytes or more succeeds.

## Dead blocks whose addresses were reused
%%%
tag := "pointers-dead-blocks-whose-addresses-were-reused"
%%%

A load from a stack block outside its lifetime reads poison ({ref "memory-lifetime"}[Lifetime])
while no alive block overlaps it. Once one does ({name LLVM2Lean.IR.Mem.reused}`Mem.reused`), the
load is `unsupported`, tested after the rules that decide UB: a freed block, an access out of
bounds, a misalignment. A store there stays UB.

LangRef gives a load from a stack object outside its lifetime a poison result (LangRef c46feed,
"Object Lifetime") and says nothing once another object occupies its addresses. The two readings
differ, the old object's poison or the new object's bytes, which a compiled load reads, and the
semantics does not choose between them. The source of a memory copy (`llvm.memcpy`, its `inline`
form) gets the same answer ({ref "intrinsics"}[Intrinsic functions]).

## Addresses a program cannot observe
%%%
tag := "pointers-addresses-a-program-cannot-observe"
%%%

Two kinds of block have an address that is not one number of the compiled program. LLVM may merge
an `unnamed_addr` constant with an equal one or duplicate it, and merge such a function with an
identical one (LangRef c46feed, "Global Variables", "Functions"); `local_unnamed_addr` is read the
same way. The bits of a label address, made by `blockaddress`, may not be inspected (LangRef
c46feed, "Addresses of Basic Blocks"). Their blocks are flagged when the module is
initialised, by the fixed fields `unnamed` and `label` ({ref "memory-blocks"}[Memory, "Blocks"]).

Every operation that turns an `unnamed_addr` address into bits is `unsupported`: `ptrtoint`;
`ptrtoaddr`, which gives a pointer's address without capturing its provenance; `llvm.ptrmask`; an
integer read of the pointer's bytes ({ref "memory-pointer-bytes-read-as-an-integer"}[Memory]); and
a comparison with anything but null. Any value would be a guess about the linker.

A label address's bits are `unsupported` through the same four reads: `ptrtoint`, `ptrtoaddr`,
`llvm.ptrmask` and an integer read of its bytes. LangRef lets a program pass a label address around
"as long as the bits are not inspected", which makes inspecting them UB; the semantics does not
follow the bits to what inspects them, so even the round trip through an integer back to
`indirectbr`, which LangRef allows, is `unsupported` at the conversion. A label address compared
with a pointer other than null, poison included, is UB, and so is a pointer `getelementptr`
computes from one, at any offset into the label's block: LangRef defines a label address only as an
operand of `indirectbr` or compared with null, and LLVM folds such comparisons
({name LLVM2Lean.IR.ptrIcmp}`ptrIcmp`; {ref "readings-inspecting-a-label-address"}[Readings]).
`indirectbr` is in {ref "operations-block-addresses-and-indirectbr"}[Terminators and value
operations].

## `inttoptr`: an address without provenance
%%%
tag := "pointers-inttoptr-an-address-without-provenance"
%%%

`inttoptr` gives an address without provenance at the integer's value, zero-extended or truncated
to 64 bits ({name LLVM2Lean.IR.PVal.toPtr}`PVal.toPtr`). Such a pointer serves wherever only the
address counts: comparisons, `ptrtoint`, and `getelementptr` without `inbounds`
({ref "conversions-pointers-and-integers"}[Conversions],
{ref "memory-access-getelementptr"}[`getelementptr`]). Integer bytes read as a pointer give the
same value: LangRef's rule for a byte-type value whose bits are not those of one pointer in order,
which the semantics applies to loads (LangRef c46feed, "'bitcast .. to' Instruction").

The pointer value carries two records from the cast to every use: the pointer its integer came
from, its resolved contributor, and the cast's _stamp_, the blocks whose addresses had been exposed
by then and the cast's own address ({name LLVM2Lean.IR.I2PStamp}`I2PStamp`; next section).
`getelementptr`, `llvm.ptrmask` and `llvm.load.relative` move its address and keep both, and so
does every operation that passes a pointer on unchanged: `phi`, `select`, `freeze`, a vector or an
aggregate, a call's argument and its return value. Memory does not: stored, an address without
provenance is written as data bytes, and its reload carries neither
({name LLVM2Lean.IR.PPtr.resFree}`PPtr.resFree`). A use of the reload counts the exposures made by
the use instead: it is UB where every block that holds its address is unexposed, and `unsupported`
where one is exposed, since its cast's exposures are unknown.

The cost of no provenance from integers is that an access through such a pointer is `unsupported`
where the next section gives it no block back, after the UB its address and exposure decide.

# Resolving a pointer made from an integer
%%%
tag := "pointers-resolving-a-pointer-made-from-an-integer"
%%%

LangRef bases an `inttoptr` result on "all pointer values that contribute (directly or indirectly)
to the computation of the pointer's value" (LangRef c46feed, "Pointer Aliasing Rules"). LLVM reads
it otherwise, in the _exposure reading_: an integer may carry the provenance of a block whose
address was _exposed_ before the cast, by a `ptrtoint` or by reaching the environment, and of no
other. Its optimiser acts on that reading: its alias analysis asks whether a block was exposed
before the cast, so InstCombine and GVN forward a value stored in a block not exposed by then past
a store through the cast's result. Its interpreter llubi runs a stricter form, which also binds each
cast to the one block its first access reaches. Where the readings name different blocks, the
semantics follows exposure at the cast, judged at each use.

*At a use*, an access, a memory intrinsic, `free`, `realloc` or a `dereferenceable` check
({name LLVM2Lean.IR.PPtr.resolveR}`PPtr.resolveR`):

1. The address alone decides no UB: it is not 0, the access's alignment divides it, and its range
   does not wrap. These cases are UB under every reading
   ({ref "pointers-accesses-through-an-address-without-provenance"}[next section]). The alignment
   checked is the address's, so `std::align`'s rounding is defined on every layout
   ({ref "memory-access-one-alignment-rule-over-every-layout"}[Memory access]).
2. Among the blocks of the module whose range contains the address, the one that still _holds_ it,
   alive or ended by `lifetime.end` in a frame of the running thread, takes the use, at the address
   minus its base, if its address was exposed before the cast and it also holds the cast's own
   address ({name LLVM2Lean.IR.StG.exposedRes}`StG.exposedRes`). `ptrtoaddr` exposes nothing.
3. If blocks of the module contain the address but none that holds it was exposed before the cast,
   as when only freed blocks or those of ended frames contain it, the use is UB, llubi's "nullary
   provenance".
4. If no block of the module contains the address, the use is `unsupported`: the environment may
   have mapped that memory, which llubi, having no environment, cannot see.

Five more cases are `unsupported`, their exact forms left open:

- a holder that does not also hold the cast's address, as when `getelementptr` moved the pointer
  from one block into another: llubi binds the cast to the block its first access reaches, and
  "based on" names the block the integer came from;
- a pointer read back from memory whose holder is exposed at the use (previous section);
- a block that a parameter of a running call points into: any provenance exposed for it could be
  the one used, and the parameter's rules would then judge the access;
- a block that the pointer the integer came from points into with a root of its own, such as an
  `inrange` window;
- in a module that spawns, a dead `alloca` outside the running thread's frames: it may be another
  thread's block outside its lifetime, which holds its address, or an ended frame's, which does not.

Where the memory a thread sees does not show every thread's `free`s and running calls, exposure
decides nothing ({ref "threads"}[Threads]). A call finds its callee by the address alone
({ref "calls-function-pointers-and-code-blocks"}[Function pointers and code blocks]).

LLVM's passes read `inttoptr` and `ptrtoint` as pure functions of their operands. GVN and EarlyCSE
merge a cast made after an exposure with one made before it, LICM hoists a cast above an exposure
in its loop and sinks out of the loop a `ptrtoint` the loop does not use, GVN gives a cast an older
equal integer under an equality test, InstCombine deletes a `ptrtoint` whose result is unused, and
inlining carries each of these from one function to another. The alias analysis then reads the cast
as not reaching a block captured only after it, and the optimised program returns what the
source's exposure forbids (`c104`, `c108`). So a use that exposure would resolve into a stack or
heap block is `unsupported` unless every definition of the module is `optnone`, whose code no
function pass changes and no inlining moves. Such a module is one LLVM's function passes never
touch, as Clang's `-O0` output is: Clang marks each of its definitions `noinline optnone`. One
`optnone` function is not enough, since the
exposure the use relies on may sit in another function (`c108`, entry `xfn_optnone`). Globals,
constants and functions keep exposure's answer: the alias analysis orders captures only for an
`alloca`, a `noalias` call's result and a `noalias` or `byval` argument. The refusal goes beyond
what the passes change: an integer stored to memory and loaded back, returned by a call or merged by
a `phi` is refused too ({ref "readings-no-provenance-from-integers"}[Readings]). The examples below
mark their functions `optnone`, which keeps exposure's answer.

*Example.* The `std::align` idiom rounds an address up to 16 inside an `align 1` buffer; `@g` then
sets bit 2 of the rounded address:

```lean
def rounding : String := "
define i32 @f() noinline optnone {
  %b = alloca [64 x i8], align 1
  %i = ptrtoint ptr %b to i64
  %j = add i64 %i, 15
  %k = and i64 %j, -16
  %q = inttoptr i64 %k to ptr
  store i32 7, ptr %q, align 16
  %v = load i32, ptr %q, align 16
  ret i32 %v
}
define i32 @g() noinline optnone {
  %b = alloca [64 x i8], align 1
  %i = ptrtoint ptr %b to i64
  %j = add i64 %i, 15
  %k = and i64 %j, -16
  %l = or i64 %k, 4
  %q = inttoptr i64 %l to ptr
  store i32 7, ptr %q, align 16
  ret i32 0
}"

#guard runF rounding "f" == "ret 7"
#guard runF rounding "g" == "ub"
#guard runF (rounding.replace " noinline optnone {" " {") "f" == "unsupported"
```

At the store in `@f`, the `ptrtoint` exposed `%b`'s address before the cast, and its block is alive
and holds `%k`'s value, the address of both the cast and the store: the store runs on the block at
the offset `%k` minus its base, as it would had `%k` gone through memory before the cast. In `@g`
the address is 4 more than a multiple of 16, so the `align 16` store is misaligned: UB by the
address alone, whatever the block. With `ptrtoaddr` in place of `ptrtoint`, `%b`'s address is never
exposed, and the store in `@f` is UB. A
`dereferenceable` check on the block can only find UB, at a call's argument as at a returned value
(`checkAttrs`): the pointer stays without provenance, so past that UB the call or the value is
`unsupported`.

*The integer's slice.* At the cast, the integer operand's static slice follows it backwards through
integer arithmetic, bitwise and shift operations, `trunc`, `zext`, `sext`, an integer `bitcast` and
`freeze` ({name LLVM2Lean.IR.Func.i2pSliceOf}`Func.i2pSliceOf`), through definitions that dominate
the cast, and stops at anything else: a `phi`, a `select`, a `load`, a call, a parameter. The
pointer operands of the `ptrtoint`s it reaches are the _contributors_; the _resolved contributor_ is
the one whose block's closed range holds the address, if no other's does
({name LLVM2Lean.IR.provRes}`provRes`). Exposure does not read it: it serves the case of a
contributor with a root, and `getelementptr inbounds`, which checks its bounds against that block
when it is the only block the integer came from
({ref "memory-access-getelementptr-inbounds-without-provenance"}[Memory access]). Which values
contribute is a reading
({ref "readings-the-pointers-an-inttoptr-result-is-based-on"}[Readings]).

## Accesses through an address without provenance
%%%
tag := "pointers-accesses-through-an-address-without-provenance"
%%%

Three cases are decided by the address alone, before any resolution, and are UB
({name LLVM2Lean.IR.Mem.noprovAccess}`Mem.noprovAccess`): address 0, since the null pointer of
space 0 is associated with no address; an address that the access's alignment does not divide; a
range that wraps past `2^64`. None depends on the object, so all three are UB under every reading.

Past them, an access is UB where exposure makes it so, and `unsupported` where it does not resolve:
LangRef lets a nonzero integer point to memory allocated outside LLVM, which the model does not
hold. A `free` or `realloc` of such a pointer at a nonzero address follows the same rules; at
address 0 it acts on the null pointer. Within one step, UB is
decided before `unsupported`, save a few exceptions listed in
{ref "semantics-refusals-come-after-decided-ub"}[Refusals come after decided UB].

# Capture
%%%
tag := "pointers-capture"
%%%

`captures(…)` lists what a callee may capture of a pointer argument. For the address,
`address_is_null`, whether it is null, is a part of `address`, the whole address. For provenance,
`read_provenance`, the right to read through the pointer after the call, is a part of `provenance`,
the right to read and write. `none` captures nothing, and `address, provenance` everything, as no
attribute does (LangRef c46feed, "Parameter Attributes"); the front end reads the older `nocapture`,
which this LangRef no longer lists, as `captures(none)`.

For provenance, LangRef states the consequence: an access based on the argument after the call
returns or unwinds is UB if the provenance was not captured, and a store is UB if only
`read_provenance` was (LangRef c46feed, "Pointer Capture"). The address has
{ref "pointers-address-capture-on-definitions"}[a section of its own]. On a definition's parameter,
`captures` short of everything gives an argument with provenance outside the null block a root
({ref "pointers-roots-what-a-pointer-is-based-on"}[Roots: what a pointer is based on]); a null
argument, or an address without provenance, gets none ({name LLVM2Lean.IR.needsRoot}`needsRoot`).
The root's `keep`, from the provenance part alone, says what survives the activation: nothing,
reads, or everything
({name LLVM2Lean.IR.Captures.keep}`Captures.keep`). An access through a root whose activation has
ended is checked against it ({name LLVM2Lean.IR.rootsForbid}`rootsForbid`).

Roots make this expressible: the block stays alive and the caller's own pointer keeps its rights,
while the copies based on the argument lose theirs, which a check on the block cannot tell
apart.

*Example.* `@esc` keeps its argument in a global under `captures(none)`, and `@peek` under
`captures(read_provenance)`; each caller loads through the kept copy or through its own pointer:

```lean
def capture : String := "
@keep = global ptr null
define void @esc(ptr captures(none) %p) {
  store ptr %p, ptr @keep
  ret void
}
define void @peek(ptr captures(read_provenance) %p) {
  store ptr %p, ptr @keep
  ret void
}
define i32 @copy() {
  %a = alloca i32
  store i32 5, ptr %a
  call void @esc(ptr %a)
  %k = load ptr, ptr @keep
  %v = load i32, ptr %k
  ret i32 %v
}
define i32 @own() {
  %a = alloca i32
  store i32 5, ptr %a
  call void @esc(ptr %a)
  %v = load i32, ptr %a
  ret i32 %v
}
define i32 @reader() {
  %a = alloca i32
  store i32 5, ptr %a
  call void @peek(ptr %a)
  %k = load ptr, ptr @keep
  %v = load i32, ptr %k
  ret i32 %v
}"

#guard runF capture "copy" == "ub"
#guard runF capture "own" == "ret 5"
#guard runF capture "reader" == "ret 5"
```

The copy, not the object, lost its rights; under `read_provenance` it keeps the right to read, and a
store through it would be UB. A call site's `captures` that restricts provenance is not judged:
`unsupported` ({ref "attributes-attributes-the-semantics-does-not-judge"}[Attributes]). Across
threads, an access by a thread that has not seen the call's return is not counted as after it:
`unsupported` ({ref "readings-a-captures-access-unordered-with-the-return"}[Readings],
{ref "threads-what-cross-thread-checks-miss"}[Threads]).

## Capture through the return channel
%%%
tag := "pointers-capture-through-the-return-channel"
%%%

A `ret:` list bounds what the callee captures through its return value, and the list before it
what it captures through every other location: `captures(ret: address, provenance)` lets the
argument leave through the return value only (LangRef c46feed, "Pointer Capture", "Location
specific capture"). A root records that a pointer is based on the argument, not the way a copy
left the call, so the semantics keeps one provenance permission per parameter and merges the two
lists into it.

How it merges depends on what is judged. On a definition, or a call that is not to a declaration,
the body is judged, and joining the two provenances, keeping the larger, would drop a restriction
and with it some UB: a return provenance that differs from the other locations' is refused by the
front end. The address permissions are merged to the smaller: where only the `ret:` list allows
the address, a read of it while the call runs is `unsupported`. A `ret` of the pointer reads the
`ret:` list alone, and is defined where that list lets the address go
({ref "pointers-address-capture-on-definitions"}[next section]).

On a declaration, the environment's behaviour is judged against the attribute instead. The front end
joins the two lists and records the parameters whose two provenances differ. The join would let the
environment keep a pointer that it may only return, and write through it later, behaviours the
declaration excludes; so the environment's return is `unsupported` when one of those parameters
received a pointer with provenance other than null
({name LLVM2Lean.IR.capturesRetRefused?}`capturesRetRefused?`). For a built-in, whose behaviour the
semantics runs and judges itself, the join is exact.

*Example.* The same attribute on a definition and on a declaration:

```lean
def retDef : String := "
define ptr @id(ptr captures(ret: address, provenance) %p) {
  ret ptr %p
}"
def retDecl : String := "
declare ptr @ext(ptr captures(ret: address, provenance))
define i32 @f() {
  %a = alloca i32
  %r = call ptr @ext(ptr %a)
  ret i32 0
}
define i32 @g() {
  %r = call ptr @ext(ptr null)
  ret i32 0
}"

#guard runF retDef "id" == "refused"
#guard runF retDecl "f" == "unsupported"
#guard runF retDecl "g" == "ret 0"
```

The definition is refused before any run; the declaration runs, and only a call that hands it a
pointer with provenance other than null leaves the semantics without a claim. The refusal and the
`unsupported` answer both cost valid programs
({ref "limits-valid-programs-the-semantics-rejects"}[Limits]).

## Address capture on definitions
%%%
tag := "pointers-address-capture-on-definitions"
%%%

LangRef counts an address as captured when the function "can exhibit different observable behavior
based on the address of the pointer" (LangRef c46feed:3956-3957), and a `captures` without
`address` promises that it cannot. LLVM's passes act on a broken promise, choosing placements the
call's `captures` allows: InstCombine folds a caller's comparison of its `alloca` with a pointer
made from the address the callee read, and MemCpyOpt merges two `alloca`s a callee only compares.
A real capture is therefore UB. But whether behaviour depends on the address is a claim about two
runs at different placements, which one run cannot settle: a comparison may capture nothing, as in
a `memmove` that compares its pointers to choose a copy direction (:3974-3990). So a step that
reads an address kept private answers `unsupported`, the verdict of
{name LLVM2Lean.IR.capBreach}`capBreach` ({ref "readings-how-a-reading-is-chosen"}[How a reading is
chosen]).

Only the address part `none`, as in `captures(none)` or `captures(provenance)`, keeps the address
private. `address_is_null` keeps nothing: LLVM's passes read it as `address`, so none acts on a read
beyond whether the address is null. The promise is judged per call, on the argument that call got:
a null argument, or an address without provenance, gets no root and keeps nothing private, since no
placement of a block can change what the call does with it. Nor do `!nonnull` and `!align` on a
load, the `nonnull` and `align` attributes and the bundles of `llvm.assume` capture, as LLVM reads
them: they decide poison or UB from the address as usual.

While the activation runs, a step that reads the address of a pointer based on such a parameter is
`unsupported`, on the activation's thread or another: LangRef bounds the promise by the call, not
by the thread that reads. A conversion to an integer reads the whole address
({name LLVM2Lean.IR.StG.addrCaptureBarred}`StG.addrCaptureBarred`): `ptrtoint`, `ptrtoaddr`, an
integer or floating-point load of the pointer's bytes, the same read of a value of a _byte type_,
LLVM's type for raw memory data whose bytes may be parts of a pointer
({ref "types-and-values-types"}[Types]), a read of its bits by `bitextract` off byte boundaries,
and a `bitcast` to a pointer of its fragments out of order. At a call to a definition, a call site's
`captures` that keeps the address private is `unsupported` at the call: the promise is checked
through the roots the callee's own parameters give, and a call site's attribute makes none.

A `ret` of a pointer based on such a parameter is UB when the parameter's `ret:` list, or without
one its clause, keeps the address private ({name LLVM2Lean.IR.StG.retCaptured}`StG.retCaptured`,
which reads the return's own clause, {name LLVM2Lean.IR.ParamShadow.retAddr}`ParamShadow.retAddr`).
LangRef counts the return value as a location through which a function captures a pointer based on
its argument (:3992-3999), and InstCombine folds the caller's comparison of the result with the
`alloca` it passed. Unlike a comparison, the returned pointer is the capture itself, whatever the
caller does with it.

*After the call.* A copy of the pointer that outlives the call, stored where the caller reads it or
returned, still carries the parameter's root. Once the call has ended, if the parameter kept its
provenance, its clause having no `provenance` component, a read of the copy's address and a
comparison of the copy with any pointer but null, in its own block included, are `unsupported`
whatever the clause ({name LLVM2Lean.IR.StG.addrEnded}`StG.addrEnded`,
{name LLVM2Lean.IR.StG.cmpEnded}`StG.cmpEnded`): the clause is not kept once the activation is
popped. InstCombine folds the caller's comparison of its `alloca` with such a copy (`c106`). So a
clause that lets the address go, `captures(address)` or `captures(address_is_null)`, is refused
after the call as well; the exact answer, UB under `captures(none)` and defined under those, needs
the clause recorded in the root. After the call a comparison of the copy with null stays free,
wherever the copy points. A parameter whose provenance is captured, with no `captures` or under a
clause with `provenance`, is not checked after its call.

*Example.* `@leak` stores the address of a `captures(none)` argument; `@show` does the same under
`captures(address)`:

```lean
def addrCapture : String := "
@seen = global i64 0
define void @leak(ptr captures(none) %p) {
  %a = ptrtoaddr ptr %p to i64
  store i64 %a, ptr @seen
  ret void
}
define void @show(ptr captures(address) %p) {
  %a = ptrtoaddr ptr %p to i64
  store i64 %a, ptr @seen
  ret void
}
define i32 @f() {
  %p = alloca i32
  call void @leak(ptr %p)
  ret i32 0
}
define i32 @g() {
  %p = alloca i32
  call void @show(ptr %p)
  %a = load i64, ptr @seen
  %nz = icmp ne i64 %a, 0
  %r = zext i1 %nz to i32
  ret i32 %r
}"

#guard runF addrCapture "f" == "unsupported"
#guard runF addrCapture "g" == "ret 1"
```

No pointer is used after either call: only the conversion inside `@leak` loses the claim.

*Comparisons.* A comparison may read less of an address than a conversion does, and how much
depends on its operands ({name LLVM2Lean.IR.StG.cmpCaptureBarred}`StG.cmpCaptureBarred`). LangRef
counts as captured "any information about the address, including the fact that it does not equal
one specific value" (LangRef c46feed:3896-3899). Two pointers into one block, at offsets from 0 to
its size, differ by their offsets wherever the block lies, since the whole block lies under `2^47`
({ref "pointers-the-address-bound-247"}[The address bound]): comparing them reads nothing, unless
`llvm.ptrmask` set one of the offsets from the address. Nor does comparing a pointer inside its
block with null, whatever the predicate: no placement puts it at 0 or sets its sign bit. Every
other comparison reads the address, except those with null that give a constant, such as `ult` of a
pointer and null (:3959-3967).

A `cmpxchg` on pointers compares the value it reads with its compare operand as `icmp eq` does,
and is `unsupported` where that `icmp` is: LangRef lists `cmpxchg` among the instructions that
capture the address of their value operands (:4039), and LLVM's capture tracking counts its
compare and new operands as captured in full (CaptureTracking.cpp:346-357 at llvmorg-23.1.6).

These `unsupported` answers cost plain `clang -O1` output, not only attributes a front end writes.
LLVM's inference gives `captures(none)` to every pointer parameter of a function that only reads
memory, is `nounwind` and `willreturn`, and returns `void`, whatever its uses
(FunctionAttrs.cpp:1260-1267 at llvmorg-23.1.6): a run of such a function that compares the
parameter with another block, or converts it, answers `unsupported`.

*`llvm.ptrmask`.* A mask is no capture: LLVM's capture tracking passes it through to the uses of
its result (CaptureTracking.cpp:283-285, ValueTracking.cpp:7018-7019) and infers `captures(none)`
on a parameter that is only masked and accessed, as clang compiles `__builtin_align_down(p, 64)`
and a load (`firstOfLine` in `LLVM2Lean/Tests/IR/Sem/Pairs/Capture.lean`, defined at its
`align 64`). The result's uses are judged instead. A mask that clears a bit of the block's base
address ({name LLVM2Lean.IR.maskReadsAddr}`maskReadsAddr`) sets the result's offset from the
address; where the masked address is aligned beyond the block's alignment on every layout, the
mask records an anchor ({ref "pointers-roots-what-a-pointer-is-based-on"}[Roots]), and a
comparison of the result within its block reads the address. A mask that reads the address but
records no anchor leaves no mark a later read could consult, and is `unsupported` itself while the
address is kept private.

*Other threads.* Where the memory holds every thread's activations, another thread's call
restricts a step as the running thread's own does, and so does one that has ended but whose return
the reading thread has not seen through synchronisation, by its own clause
({name LLVM2Lean.IR.StG.addrUnseen}`StG.addrUnseen`). The guessing heap does not hold the other
threads' calls ({ref "memory-model-the-heaps-the-semantics-runs-over"}[Memory model]): in a module
that spawns, a step over it that reads any of the address of a pointer based on a parameter of
another thread's call, live or ended, is `unsupported`, whatever that parameter's clause.

*Not checked.* Two routes are known gaps ({ref "limits-known-gaps-pinned-by-tests"}[Limits]). The
old value of `atomicrmw`, or of `cmpxchg` on an integer, and a C-string read such as `strlen`'s
read a kept pointer's bytes without the integer load's check, though InstCombine and `-O2` fold the
caller's comparison on that route; tests pin it. And after its call, a parameter under
`captures(provenance)` is not checked: its address stays private, but no pass is known to act on
that (MemCpyOpt's stack move gives up on any captured provenance, `MemCpyOptimizer.cpp:1619-1620`
at llvmorg-23.1.6), and no program is known where that changes a run. Under
`captures(address_is_null, provenance)` nothing is kept private, during the call or after it.

# What a proof can use about addresses
%%%
tag := "pointers-what-a-proof-can-use-about-addresses"
%%%

A theorem about every run holds at every admissible layout, so it may use only what every layout
gives. Under the memory invariant {name LLVM2Lean.IR.Mem.Wf}`Mem.Wf`, which a
{ref "glossary-c" (remote := "fvm")}[contract] assumes of the initial memory and every step keeps,
these facts hold:

- the difference of two addresses in one block is the difference of their offsets
  ({name LLVM2Lean.IR.Mem.sub_same_block}`Mem.sub_same_block`): C's `p - q`, and
  `std::vector::size()`;
- within a block, one-past included, the order of addresses is the order of offsets;
- an offset within a block, a multiple of `n`, into a block whose alignment is a positive multiple
  of `n`, gives an address that is a multiple of `n`;
- two pointers strictly inside two distinct alive blocks have distinct addresses
  ({name LLVM2Lean.IR.Mem.eq_distinct_alive}`Mem.eq_distinct_alive`);
- nothing about the order of two blocks.

These are the facts C programs rely on, and each holds on every layout; the order of two blocks
holds on some layouts only.

*Example.* Two `malloc`s of 4 bytes, placed by the answers 16 and 32, then 32 and 16, come in
opposite orders:

```lean
example : Mem.twoBlocks 16 32 = some (16, 32) ∧ Mem.twoBlocks 32 16 = some (32, 16) :=
  Mem.cmp_both_outcomes
```

No theorem for every oracle can depend on which block comes first.

# Coverage and readings
%%%
tag := "pointers-coverage-and-readings"
%%%

The status of the constructs of LangRef's "Pointer Aliasing Rules" and "Pointer Capture":

:::table +header
*
  * construct
  * status
*
  * an access through a pointer with provenance; "based on" through `getelementptr`, `bitcast`
  * modelled: bounds and lifetime by block
*
  * roots: parameters an attribute consults, `inrange` windows, the environment's pointers
  * modelled
*
  * an access through null of space 0, or through a poison or `undef` pointer
  * modelled (UB)
*
  * block addresses
  * modelled: an internal choice over every admissible layout, `oom` when none
*
  * blocks at addresses at or over `2^47`
  * modelled: none, by the named assumption `target`
*
  * `!absolute_symbol`
  * refused (by the front end)
*
  * an `inttoptr` result
  * modelled: an address without provenance
*
  * an access, `free`, `realloc`, memory intrinsic or `dereferenceable` check through it
  * UB by the address; else resolved by exposure before the cast (a `dereferenceable` check: its
    UB there, then `unsupported`); UB where no block that holds the address was exposed by then;
    else `unsupported`
*
  * `inttoptr`'s and `ptrtoint`'s purity in LLVM's passes, which merge, hoist, sink or delete them
    across an exposure
  * `unsupported` where exposure would resolve a use into a stack or heap block in a module with a
    definition that is not `optnone`
*
  * a load from a dead block whose addresses an alive block took
  * `unsupported`
*
  * observing the address of an `unnamed_addr` constant or function, or a label address's bits
  * `unsupported`
*
  * a label address, or a pointer computed from one, compared with a pointer other than null
  * modelled (UB)
*
  * `captures` on a definition's parameter: provenance (`nocapture` included)
  * modelled
*
  * `captures` on a definition's parameter: a read of the address, on any thread
  * `unsupported` while the call runs, except under `address_is_null`, for a null or
    provenance-less argument, or where no placement changes the answer; after it, on a copy whose
    parameter kept its provenance, whatever the clause, comparisons with null excepted;
    `llvm.ptrmask`, `nonnull`, `align` and `llvm.assume` bundles no capture
*
  * `captures` on a definition's parameter: a `ret` of the pointer
  * modelled (UB where the `ret:` list, or without one the clause, keeps the address private)
*
  * `captures` on a definition's parameter: the old value of `atomicrmw` and of `cmpxchg` on an
    integer, C-string reads; after the call, a `captures(provenance)` parameter
  * modelled without the restriction (a known gap)
*
  * `captures` on a declaration's parameter
  * modelled at the environment ({ref "calls"}[Calls])
*
  * `captures(…, ret: …)` with a differing return provenance
  * refused on definitions and the calls not to a declaration; on declarations, `unsupported` at
    the environment's return
*
  * `captures` at a call site: provenance; an address part `none` at a call to a definition
  * `unsupported`
*
  * "Inference" under "Pointer Capture"; TBAA on IR without metadata
  * not about semantics
:::

Five readings have a section in {ref "readings"}[Readings]:
{ref "readings-no-provenance-from-integers"}[why exposure, not the integer's computation, gives
provenance back]; {ref "readings-the-pointers-an-inttoptr-result-is-based-on"}[which values an
`inttoptr` result is based on]; {ref "readings-inspecting-a-label-address"}[what inspecting a label
address gives]; {ref "readings-a-captures-access-unordered-with-the-return"}[a `captures` access by
a thread that has not seen the return]; and {ref "readings-alignment-checked-over-every-layout"}[an
access misaligned on some layout]. Six have their reason in this chapter: loads from reused dead
blocks ({ref "pointers-dead-blocks-whose-addresses-were-reused"}[Dead blocks]); an `unnamed_addr`
address turned into bits or compared with anything but null `unsupported`
({ref "pointers-addresses-a-program-cannot-observe"}[Unobservable addresses]); an access through an
address without provenance that no block of the module contains `unsupported`
({ref "pointers-accesses-through-an-address-without-provenance"}[Accesses without provenance]);
a read of an address a running call keeps private `unsupported`, a `ret` of it UB
({ref "pointers-address-capture-on-definitions"}[Address capture]); one provenance per parameter
for the return channel ({ref "pointers-capture-through-the-return-channel"}[Return channel]); and a
resolved pointer checked at its address's alignment
({ref "pointers-resolving-a-pointer-made-from-an-integer"}[Resolving]).

```lean -show
end LLVM2LeanManual.Pointers
```
