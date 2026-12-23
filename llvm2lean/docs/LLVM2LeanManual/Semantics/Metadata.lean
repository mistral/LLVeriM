import VersoManual
import LLVM2Lean

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

set_option pp.rawOnError true
-- The repository wraps Lean at 100 columns; Verso warns from 60 by default.
set_option verso.code.warnLineLength 100

#doc (Manual) "Metadata" =>
%%%
tag := "metadata"
%%%

LangRef presents metadata as extra information about the code "to the optimizers and code
generator", attached to instructions and to functions and globals (LangRef c46feed, "Metadata"),
and to the module as a whole ("Named Metadata"). Most of it is debug locations, profile counts and
hints, but some kinds change what a run may do: a `!nonnull` on a load makes a null result poison,
and `!tbaa` access tags make it undefined behaviour for some accesses to overlap. A semantics that
dropped such a kind would give a module fewer undefined behaviours than LLVM does, and a proof
about it would not hold of the binary that LLVM builds; one that refused every kind would refuse
most optimised C and C++ code, whose loads and stores carry `!tbaa`.

LLVM2Lean gives each kind one of four treatments. A kind whose meaning is a check on a value or a
step is _read_ into the instruction that carries it. The kinds that describe which accesses may
alias are dropped from the module and read into a table beside it, which a judgement over the
semantics' runs reads. A kind whose meaning the semantics cannot give exactly is _refused_ by the
front end, and every other kind is _dropped_. Metadata that is read or kept is checked as LLVM's
verifier checks it: malformed, it is an error, never treated as absent.

Most of the chapter is about the alias metadata; then come loop metadata, module flags and what
the front end drops.

# What the semantics reads of metadata
%%%
tag := "metadata-what-the-semantics-reads-of-metadata"
%%%

Dropping a kind is sound only if it adds to the module's own code no undefined behaviour, no poison
and no freedom in the values a step may produce; otherwise it is read, kept for the alias judgement,
or refused. On an instruction, the front end drops only the kinds on its list
({name}`LLVM2Lean.Frontend.Elab.mdKindsDropped`, which also holds the alias kinds and `!llvm.loop`,
read apart), reads the value kinds ({name}`LLVM2Lean.Frontend.Elab.mdKindsValue`) and
`!noalias.addrspace` on a load, a store, a `cmpxchg` or an `atomicrmw`, and refuses every other kind
({name}`LLVM2Lean.Frontend.Elab.checkMdKinds`): nothing tells whether an unknown kind adds
undefined behaviour.

:::table +header
*
  * kind
  * treatment
  * explained in
*
  * `!range` on a load or a call; `!nonnull`, `!noundef`, `!align`, `!nofpclass` on a load
  * read: a value that breaks it is poison, or the step is undefined (`!noundef`)
  * {ref "memory-access-metadata-on-a-load"}[Metadata on a load];
    {ref "attributes-a-calls-result-one-combined-check"}[A call's result]
*
  * `!noalias.addrspace` on a load, a store, a `cmpxchg` or an `atomicrmw`
  * read: the address spaces the accessed object may not be in
  * {ref "modules-addrspacecast-and-accesses-through-a-space"}[Accesses through a space]
*
  * `!llvm.loop`
  * read for three of its properties
  * {ref "metadata-loop-metadata"}[Loop metadata]
*
  * `!tbaa`, `!tbaa.struct`, `!alias.scope`, `!noalias`, `!llvm.access.group`, the loop property
    `llvm.loop.parallel_accesses`
  * dropped from the module, read into its alias table
  * {ref "metadata-alias-metadata"}[Alias metadata]
*
  * the named `!llvm.errno.tbaa`
  * dropped, checked first
  * {ref "metadata-metadata-the-front-end-drops"}[Metadata the front end drops]
*
  * `!fpmath`, `!dereferenceable`, `!dereferenceable_or_null`, `!invariant.load`,
    `!invariant.group`, `!callees`, any other kind; `!noalias.addrspace` on other instructions;
    `!callback` on a definition; `!absolute_symbol` on a function or a global;
    `!nvvm.annotations` in a GPU module
  * refused
  * this section; {ref "pointers-block-addresses-as-internal-choices"}[Block addresses]
*
  * the module flags `thread-model`, `SemanticInterposition`, `require-logical-pointer`
  * read
  * {ref "metadata-module-flags"}[Module flags]
*
  * debug information, the profile data and optimisation hints on the list
  * dropped
  * {ref "metadata-metadata-the-front-end-drops"}[Metadata the front end drops]
:::

The refused instruction kinds each make a promise that LLVM's optimiser relies on, whose breach
LangRef makes undefined behaviour (for `!invariant.group`, an assumption it states without a
consequence): the loaded pointer may be dereferenced, or is null (LangRef c46feed,
"'`dereferenceable`' Metadata"; LangRef c46feed, "'`dereferenceable_or_null`' Metadata"), the bytes
read never change (LangRef c46feed, "'`invariant.load`' Metadata"), the loads and stores tagged
`!invariant.group` through one pointer have one value (LangRef c46feed, "'`invariant.group`'
Metadata"), an indirect call reaches one of a list of functions (LangRef c46feed, "'`callees`'
Metadata"). The semantics' instructions have no field for them, and dropping one would erase
undefined behaviour. `!fpmath` (LangRef c46feed, "'`fpmath`' Metadata") instead allows a result
less accurate than IEEE 754 rounding, a set of values the semantics does not compute.
`!noalias.addrspace` is read on loads, stores, `cmpxchg` and `atomicrmw`, and refused on a call,
though LangRef attaches it there too (LangRef c46feed, "'`noalias.addrspace`'
Metadata").

Three more refusals. `!callback` on a definition promises that some arguments pass to a callback
untouched, which the semantics does not check. `!absolute_symbol` bounds a symbol's link-time
address (LangRef c46feed, "'`absolute_symbol`' Metadata"), which the semantics leaves to the layout
({ref "pointers-block-addresses-as-internal-choices"}[Block addresses]), so it would place the
symbol where the program never does. `!nvvm.annotations`, in a GPU module, is an older form of
kernel annotations that LLVM upgrades on reading, and the front end does not.

Among the kinds LangRef defines on instructions, the rule for every other kind also refuses
`!captures` (LangRef c46feed, "'`captures`' Metadata"), `!mem.cache_hint` (LangRef c46feed,
"'`mem.cache_hint`' Metadata"), `!irr_loop` (LangRef c46feed, "'`irr_loop`' Metadata"),
`!atomic.ignore.denormal.mode` (LangRef c46feed, "'`atomic.ignore.denormal.mode`' Metadata"),
`!callee_type` (LangRef c46feed, "'`callee_type`' Metadata"), `!mmra` (LangRef c46feed,
"'`mmra`' Metadata"), `!alloc_token` (LangRef c46feed, "'`alloc_token`' Metadata") and `!nofree`.

# Alias metadata
%%%
tag := "metadata-alias-metadata"
%%%

Five attachment kinds feed LLVM's alias analysis, which decides whether two accesses may touch the
same memory. With `!tbaa`, for _type-based alias analysis_ (TBAA), an access tag names the
source-language type of a load or a store, so that, as C17 rules (ISO/IEC 9899:2018, 6.5p7), an
`int` and a `short` access are known apart. `!alias.scope` and `!noalias` list scopes, each in a
domain, and two accesses may not alias when, in some domain, the other's `!noalias` lists every
scope of that domain in one's `!alias.scope`, or, in a domain declared with disjoint scopes, when
their `!alias.scope` lists name none in common. `!llvm.access.group`, with a loop's
`llvm.loop.parallel_accesses`, says the grouped accesses carry no dependence from one iteration to
another. Breaking these is undefined (LangRef c46feed, "'`tbaa`' Metadata", "'`noalias`' and
'`alias.scope`' Metadata", "'`llvm.loop.parallel_accesses`' Metadata"). `!tbaa.struct` gives the
tags of a copied structure's fields and lets the copy leave its padding unspecified.

These terms recur in the rest of the chapter:

- a _statement_ is an instruction or terminator of a defined function after elaboration, and its
  _position_ is the function, the basic block and its index there (not always the source's);
- an _interpretation_ is one of the meanings that LangRef's text admits where it is unclear;
  LLVM2Lean's choices among them, its readings, are gathered in {ref "readings"}[Readings of
  LangRef];
- the _constant flag_, an optional fourth operand of an access tag, says, when it is 1, that the
  accessed location is constant, as an alias-analysis answer with no rule on which runs break it
  (LangRef c46feed, "'`tbaa`' Metadata", "Representation");
- a _trigger_ is the execution of a statement whose alias metadata the judgement does not
  decide; a safety claim excludes it as it excludes an overlap.

The base semantics gives the alias kinds no meaning: the front end turns a text `M` and
{name}`LLVM2Lean.Frontend.strip` `M`, the same text without them, into the same module (as the tests
check). Each kind only adds undefined behaviour, or for `!tbaa.struct` a choice of values, so every
run of `strip M` is one that LLVM allows `M`: either it keeps the promises and `M` has the same run
(after a `!tbaa.struct` copy, the run that copies the gap bytes), or it breaks one and `M` may do
anything. A safety proof about the meaning, that no run ends in an error
({ref "effects-layer-safe-runs" (remote := "fvm")}[FVM's manual, "Safe runs"]), therefore holds for
a binary built from `strip M` ({ref "front-end-the-verified-text"}[The verified text]). For a binary
built from `M`, whose optimisations and back end assume the promises, a proof also needs that no run
breaks one: that is {ref "metadata-the-alias-judgement"}[the alias judgement].

The judgement reads the metadata from a table beside the module, {name}`LLVM2Lean.IR.AATable`, not
from a field: with a field, `M` and `strip M` would agree only by unfolding the whole semantics,
which `rfl` does not finish. The table lists the attached tags and their `noalias` and `undecided`
pairs (next section); every other pair aliases. For each statement that may access memory and
carries alias metadata, by position, it records the tag, the constant flag, whether the statement
is an `atomicrmw`, a `cmpxchg` or a call, and the kinds whose execution is a trigger.

Those kinds are `!tbaa.struct`, the constant flag, the scoped kinds and access groups of parallel
loops, which the judgement does not decide, and a tag on an `atomicrmw`, a `cmpxchg` or a call other
than a memory intrinsic. Two readings shape them. The scoped kinds count only in a module that
carries both: without `!noalias`, only a domain with disjoint scopes could keep two accesses apart,
and LangRef's format for one, with an `i1` operand, is one that LLVM 23.1.6's verifier rejects,
since a domain has one operand or two, the second a string: the front end rejects it as invalid IR,
as `llvm-as` does. And LangRef attaches access tags to loads and stores, atomic ones included, so a
tag on an `atomicrmw`, a `cmpxchg` or a call has no meaning LangRef gives, except on the four memory
intrinsics (`llvm.memcpy`, `llvm.memcpy.inline`, `llvm.memmove`, `llvm.memset`), whose tag applies
to the bytes they touch.

*Running example.* `@f(ptr %p, ptr %q)` stores `i32 1` through `%p` with an `int` tag, stores
`i16 9` through `%q` with a `short` tag, and loads an `i32` through `%p` with the `int` tag;
`@main` passes the same `alloca` for both pointers. The two types sit under Clang's
`omnipotent char` node, so their tags are `noalias`, and the second store breaks them. The example
recurs in the next three sections.

```lean
ll_def tbaaEx "
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-\
  f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"
define i32 @f(ptr %p, ptr %q) noinline {
  store i32 1, ptr %p, align 4, !tbaa !5
  store i16 9, ptr %q, align 2, !tbaa !8
  %v = load i32, ptr %p, align 4, !tbaa !5
  ret i32 %v
}
define i32 @main() {
  %a = alloca i32, align 4
  %r = call i32 @f(ptr %a, ptr %a)
  ret i32 %r
}
!3 = !{!\"omnipotent char\", !4, i64 0}
!4 = !{!\"Simple C/C++ TBAA\"}
!5 = !{!6, !6, i64 0}
!6 = !{!\"int\", !3, i64 0}
!7 = !{!\"short\", !3, i64 0}
!8 = !{!7, !7, i64 0}"
```

Its table, `tbaaEx.aa`, holds the two tags by node number, their `noalias` pair, and the three
statements of `@f` (definition 0, basic block 0, statements 0 to 2), none with a trigger kind:

```lean
open LLVM2Lean.IR in
#guard tbaaEx.aa ==
  ({ tags := [5, 8], noaliasPairs := [(5, 8)],
     stmts := [((0, 0, 0), { tbaa := some (.tag 5) }),
               ((0, 0, 1), { tbaa := some (.tag 8) }),
               ((0, 0, 2), { tbaa := some (.tag 5) })] } : AATable)
```

# The relation of two access tags
%%%
tag := "metadata-the-relation-of-two-access-tags"
%%%

An access tag names a _base type_, an _access type_ and an _offset_: the access reads or writes a
scalar of the access type at that offset inside an object of the base type. Type descriptors form
trees: a scalar type such as `int` has a parent, here `omnipotent char`, and a structure type lists
its fields at their offsets (LangRef c46feed, "'`tbaa`' Metadata", "Semantics").

LangRef's `ImmediateParent` steps from a point `(type, offset)` to the next: from a structure at
offset `o` to the field at `o`, the offset made relative to it, and from a scalar at offset 0 to its
parent. Two tags alias when one's `(base type, offset)` reaches the other's. The front end decides
this for every pair of attached tags ({name}`LLVM2Lean.Frontend.Elab.tagRel`),
with three outcomes ({name}`LLVM2Lean.IR.TagRel`): `alias`, `noalias` and `undecided`.

The third exists because fields may share an offset ("Representation"), as a union's members do,
so the walk can branch, and at some points it is undefined, as for a scalar at a non-zero offset.
The front end follows every choice: a pair is `noalias` or `alias` when every choice agrees, and
`undecided` otherwise or when a choice reaches an undefined point. Picking one choice would call
undefined a run that another interpretation allows.

Four rules fix the edge cases:

- tags under different type-tree roots alias: LangRef calls their relation unknown and LLVM assumes
  they may alias, so the metadata claims nothing;
- a tag aliases itself, by LLVM's identity of nodes: two tuples with the same operands are one node
  unless one is `distinct` (LangRef c46feed, "Metadata Nodes (`MDNode`)");
- a tag LangRef gives no meaning (a newer format LangRef does not document, or a scalar base type
  other than the access type) is _unknown_: it aliases itself and is `undecided` with every other
  tag, since it claims something in terms LangRef does not define;
- a tag in the older scalar format, a bare type node, is first upgraded as LLVM's parser does.

In the running example, neither `int` nor `short` reaches the other: `noalias`. A `char` tag would
alias both, since both reach `omnipotent char`, as a `char` may read any object (C17, ISO/IEC
9899:2018, 6.5p7).

# The alias judgement
%%%
tag := "metadata-the-alias-judgement"
%%%

The alias judgement, {name}`LLVM2Lean.IR.AAOkAt`, is a predicate on the runs of the base semantics,
which take one step of one statement at a time. It holds of a call when, at every oracle
({ref "semantics-oracles"}[Oracles]), the run never executes two tagged accesses on
a common byte of one memory block whose tags do not `alias`, and fires no trigger. A tagged access
whose bytes cannot be placed (a pointer into no block, an undefined length) is a trigger. The tags
are those of `!tbaa` (LangRef c46feed, "'`tbaa`' Metadata"); the kinds not judged come from
`!tbaa.struct` (LangRef c46feed, "'`tbaa.struct`' Metadata"), `!alias.scope` and `!noalias`
(LangRef c46feed, "'`noalias`' and '`alias.scope`' Metadata") and `!llvm.access.group`
(LangRef c46feed, "'`llvm.access.group`' Metadata").

This is the whole check a safety claim needs. LangRef's rule makes undefined every two accesses
that overlap on one object with tags that do not alias, loads included
({ref "readings-tbaa"}[Readings of LangRef, "TBAA"]). Each is two tagged accesses on a common byte
of one memory block, and memory never reuses a block's id, though a later block may take a dead
one's addresses ({ref "memory"}[Memory]), so excluding them needs no order of accesses, untagged
writes or lifetime events to track. The judgement also excludes the pairs whose relation depends on
an interpretation, and the triggers; telling those apart from the undefined pairs is the
interpreter's task (next section).

*The record of a step* ({name}`LLVM2Lean.IR.AARec.of`) is worked out from the statement at the
step's position and the state before it: the tagged accesses with their bytes (a load's or a
store's from its pointer, a memory intrinsic's ranges) and the triggers. Only a completed step adds
its record; a step that ends the run, by its own undefined behaviour or an `unsupported` error
({ref "semantics-runs-and-outcomes"}[Runs and outcomes]), adds none, so the step's own outcome comes
first.

*The state* keeps, for each byte of each memory block, the tags of the accesses that touched it; a
new access is checked against them, and each clash is a violation. It is a function of the run,
kept outside the machine.

*The claim.* {name}`LLVM2Lean.IR.SafeCall` `m T c s`, for the module `m` the front end builds from
`M` and the call `c` (a function and its arguments) from the state `s`, is the claim without
metadata, `SafeCallStrip m c s` ({ref "progress-the-safety-claims"}[The safety claims]), and the
judgement of `T` over the same runs. `T` is a parameter since `m` holds no metadata: the front end
builds both from `M`, and with that table the claim is for a binary built from `M` as it is. An
empty table adds nothing; a refutation of `SafeCallStrip m` refutes `SafeCall m T` at every table.

In the running example, the first store puts the `int` tag on the four bytes of `@main`'s `alloca`;
the second store touches bytes 0 and 1 with `short`, two violations; the load clashes with `short`
on the same bytes. The chapter's `tbaaExPairs` folds the records over the run of `@main` at the zero
oracle and lists the pairs as (position, byte, earlier tag, later tag, relation):

```lean -show
section
open LLVM2Lean LLVM2Lean.IR FVM
local instance : Who := Who.main

/-- The judgement's state after at most `n` completed steps of the run from `x`. -/
def foldRun (m : Module) (T : AATable) : Nat → MCfg → AAState → AAState
  | 0, _, h => h
  | n + 1, x, h =>
    match SemM.machineStep (sem SemCfg.exact m) Orc.zero x with
    | (_, .inl x') => foldRun m T n x' (h.step T (AARec.of T m Orc.zero x))
    | (_, .inr _) => h

/-- The pairs among the violations on the run of `@main` (definition 1). -/
def tbaaExPairs : List (StmtPos × Nat × TagRef × TagRef × TagRel) :=
  (foldRun tbaaEx tbaaEx.aa 100 (.call { code := .fn 1, args := [] } [], { mem := Mem.empty })
    {}).viol.filterMap fun v =>
      match v.what with
      | .pair _ off seen now rel => some (v.pos, off, seen, now, rel)
      | .trig _ => none
end
```

```lean
open LLVM2Lean.IR in
#guard tbaaExPairs ==
  [((0, 0, 1), 0, .tag 5, .tag 8, .noalias), ((0, 0, 1), 1, .tag 5, .tag 8, .noalias),
   ((0, 0, 2), 0, .tag 8, .tag 5, .noalias), ((0, 0, 2), 1, .tag 8, .tag 5, .noalias)]
```

Notice that the base run returns 9 without undefined behaviour, yet `SafeCall` fails. Threaded
claims and GPU launches have no alias judgement: the safety claim of a threaded program needs a
table without statements, and the interpreter answers `unsupported` for a launch, or a module that
declares a thread-library function, with a statement to judge
({ref "threads-the-machine-as-a-pool-program"}[The machine as a pool program]).

# The interpreter's alias verdicts
%%%
tag := "metadata-the-interpreters-alias-verdicts"
%%%

The interpreter, `llvm2lean-run`, folds the same records along its run, and on a run that finishes
it finds no violation exactly when the judgement of that run holds
({name}`LLVM2Lean.IR.AATap.loopP_done`). A verdict must also say which violations are undefined
under every interpretation; that sorting, checked by litmus tests but read by no theorem, puts each
in a tier ({name}`LLVM2Lean.IR.AATier`):

- *UB*: two tagged loads or stores, atomic or not, on a common byte of one block, whose tags are
  `noalias`;
- *pending `unsupported`*: every other violation (a `noalias` pair with a memory intrinsic's tag,
  which LangRef defines on loads and stores only, an `undecided` pair, a trigger), which changes no
  value and which the interpreter cannot show undefined under every interpretation: a trigger may
  prove defined or undefined once its kind is judged; the run goes on unchanged, its verdict
  pending on what follows;
- *terminal `unsupported`*: a `!tbaa.struct` copy with gaps, whose base-run copy of the gap bytes is
  one of the values every interpretation allows; the run goes on, but this is the one violation that
  can change later values.

A later UB pair, or the base run's undefined behaviour, makes the verdict UB under every
interpretation of what came before; otherwise a pending or terminal violation makes it
`unsupported`. LangRef's rule counts every pair of accesses, and LLVM acts on more than one kind:
GVN (global value numbering, which replaces a load with the value a store put there) on a read and
the store it reads, LICM (which hoists code out of loops) on two stores
({ref "readings-tbaa"}[Readings of LangRef, "TBAA"]).

A UB pair in which a load reads a byte whose last write is, _provably_, the other access is
reported as that read. Provably means that the interpreter saw every write since: a module
statement that writes the byte, or a step whose writes it cannot list
({name}`LLVM2Lean.IR.AAWrites.of`), such as a built-in (a C library function the semantics runs),
the store-back of a `writable` argument, the poison an exit leaves in `dead_on_*` or `initializes`
memory, or unwinding, ends the store's claim. The pair is UB either way; only its report changes.

In the running example, the second store makes a UB pair with the first: the verdict is UB. The
relaxed run, `llvm2lean-run --relaxed`
({ref "attributes-noalias-as-a-caller-assumption"}[`noalias` as a caller assumption]), which also
drops the metadata unjudged, returns 9.
`opt -O2` makes `@f` return 1, as GVN alone does by forwarding the first store's value to the load:
LLVM's interpreter llubi, which detects undefined behaviour, returns 1 on its output
({ref "fidelity"}[Fidelity]).

*What it costs.* The litmus tests show which `-O2` constructs end in `unsupported`, not how often: a
tagged `llvm.memcpy` whose bytes a later access reads at another type; a `!tbaa.struct` copy; scoped
metadata, which the inliner derives from `noalias` parameters; the access groups of
`#pragma omp simd`; a tag on an `atomicrmw`. Memory reused or read at another type inside one
object, across `llvm.lifetime` markers too, is UB, C++'s placement `new` over storage of another
type included. LLVM 23.1.6's LICM hoists an `int` store out of a loop, above a `short` store to a
common byte, as their tags do not alias (`corpus/llvm-readings/c78-tbaa-two-stores.ll`). A user has
three ways on: the default run of `strip M`, which `llvm2lean-run --emit-verified` writes, has
nothing to judge and keeps the default configuration's `noalias` check; a proof of `SafeCallStrip`
for the binary built from `strip M`; or a build without alias metadata (`clang -fno-strict-aliasing`
with two `-mllvm` options, {ref "front-end-the-verified-text"}[The verified text]), which
`--require-no-alias-md` checks carries none.

# Loop metadata
%%%
tag := "metadata-loop-metadata"
%%%

A loop identifier is the `!llvm.loop` node on the branch that closes a loop, a list of properties
(LangRef c46feed, "'`llvm.loop`'"). The front end reads three of them. `llvm.loop.mustprogress` says
the loop must terminate, unwind or interact with the environment; a run that spins in it otherwise
is undefined, as under the `mustprogress` attribute
({ref "attributes-mustprogress-and-willreturn"}[mustprogress and willreturn]). Which loops it binds
is a reading: those whose latches all carry one flagged node that refers to itself, the loop
identifier LLVM finds ({ref "readings-loops-flagged-llvmloopmustprogress"}[Loops flagged
`llvm.loop.mustprogress`]). `llvm.loop.parallel_accesses` marks, in the alias table, the statements
whose access groups it lists, and the vectorize hints are the third (next section). Other properties
are dropped hints.

## Loops with vectorize hints
%%%
tag := "metadata-loops-with-vectorize-hints"
%%%

LangRef calls the `llvm.loop.vectorize` properties "only optimization hints" (LangRef c46feed,
"'`llvm.loop.vectorize`' and '`llvm.loop.interleave`'"), but LLVM's loop vectorizer reads more: a
loop whose `llvm.loop.vectorize.enable` is nonzero, or whose `llvm.loop.vectorize.width` is
greater than 1, may have its floating-point reductions reordered without fast-math flags
({name}`LLVM2Lean.Frontend.Raw.MdIndex.loopReorders`). Reordering a sum of floats changes its
rounding, a value the semantics, which rounds each operation in order, never gives.

The front end therefore refuses a module that has such a loop and floating-point arithmetic
({name}`LLVM2Lean.Frontend.Elab.checkFpHints`). A hint counts where it appears directly and inside
a `.followup` property, read recursively: such a property gives the properties of the loops a
transformation, such as loop distribution, makes from this one.

The condition is on the module, not the loop's function, since the inliner brings a callee's
arithmetic into the hinted loop; an external function's, a `<math.h>` built-in's included, does not
count. The rule refuses too much: it counts `fcmp`, the conversions, an `atomicrmw fadd` or `fsub`,
`llvm.sqrt` and the round-to-integral intrinsics as arithmetic, though the vectorizer reorders no
reduction of them. Refusing too much is sound; accepting a reordered reduction is not.

# Module flags
%%%
tag := "metadata-module-flags"
%%%

The module flags, `!llvm.module.flags`, carry information about the module as a whole to LLVM's
subsystems, each with a rule for when modules are merged (LangRef c46feed, "Module Flags
Metadata"). The front end reads three of them.

- `thread-model` set to `"single"` lets LLVM lower atomic operations to plain accesses, and LangRef
  gives a second thread no meaning (LangRef c46feed, "Thread Model Module Flags Metadata"). A
  module's code starts threads on the CPU only through `pthread_create`, and a GPU module's kernel
  runs on every thread of its launch without it. So a module with the flag that declares that
  name or targets `nvptx64` is refused ({name}`LLVM2Lean.Frontend.Elab.checkThreadModel`; test (d)
  of {ref "threads-the-machine-as-a-pool-program"}[The machine as a pool program]),
  over-approximating a second thread: a module that never calls `pthread_create`, or a kernel
  launched on one thread, is refused too.
- `SemanticInterposition`, which LangRef does not describe, is LLVM's
  `Module::getSemanticInterposition`: a definition that is not `dso_local` (not known to be the one
  the linked program uses) may be replaced, so LLVM infers no attribute from its body, and the
  semantics assumes no inferred `willreturn` for it
  ({ref "attributes-mustprogress-and-willreturn"}[mustprogress and willreturn]). An alias that is
  not `dso_local` is interposable too, and no alias may point to it ({ref "modules"}[Modules]).
- `require-logical-pointer` makes `getelementptr` and `alloca` illegal in the module, in favour of
  logical-pointer intrinsics (LangRef c46feed, "Other Module Flags"). Unless its value is `0`, the
  front end refuses a `getelementptr` or `alloca` instruction as invalid IR, in unreachable code
  too, as LLVM's verifier does (`checkLogicalPointer`). It also refuses a constant
  `getelementptr`, which LangRef forbids but the verifier accepts.

# Metadata the front end drops
%%%
tag := "metadata-metadata-the-front-end-drops"
%%%

On instructions, the front end drops debug information and the profile data and hints on its
list, such as `!prof` or `!nontemporal`; an unlisted one, such as `!irr_loop`,
is refused. On functions and globals it drops every attachment but `!callback` on a definition and
`!absolute_symbol`. Of the named metadata it reads the module flags, checks `!llvm.errno.tbaa`
(the type of `errno`, which the semantics does not model) before dropping it, and drops the rest
but `!nvvm.annotations` in a GPU module.

None of them adds undefined behaviour, poison or a choice of values to the module's own code;
`!callback` on a declaration limits the environment, which only gains behaviours when it is
dropped. Dropped is not unchecked: an attachment naming an undefined node is an error, as in LLVM.

# Coverage and readings
%%%
tag := "metadata-coverage-and-readings"
%%%

The coverage of LangRef's metadata, by heading at `c46feed`, in the status words of
{ref "semantics-runs-and-outcomes"}[Runs and outcomes]:

:::table +header
*
  * LangRef
  * status
*
  * "Named Metadata", "Metadata", "Metadata Strings", "Metadata Nodes"
  * modelled: decoded and checked
*
  * specialized nodes (debug information)
  * dropped
*
  * "'`tbaa`' Metadata"
  * modelled by the alias judgement; the interpreter's verdict is UB or `unsupported`
*
  * "'`tbaa.struct`' Metadata"; "'`noalias`' and '`alias.scope`' Metadata" in a module with both;
    "'`llvm.access.group`' Metadata" with a parallel loop; constant-flagged tags; tags on an
    `atomicrmw`, a `cmpxchg` or a call other than the memory intrinsics
  * `unsupported` when executed
    ({ref "metadata-the-interpreters-alias-verdicts"}[The interpreter's alias verdicts])
*
  * "'`llvm.errno.tbaa`' Named Metadata"
  * dropped, checked first: the semantics does not model `errno`'s type
*
  * value metadata on loads and calls; `!noalias.addrspace` on loads, stores, `cmpxchg` and
    `atomicrmw`
  * modelled ({ref "memory-access-metadata-on-a-load"}[Metadata on a load])
*
  * `!fpmath`, `!dereferenceable`, `!dereferenceable_or_null`, `!invariant.load`,
    `!invariant.group`, `!callees`, any other kind of "Metadata"; `!noalias.addrspace` on other
    instructions; `!callback` on a definition; `!absolute_symbol`; `!nvvm.annotations` in a GPU
    module; a scope domain in LangRef's format (an `i1` second operand), invalid IR for LLVM
    23.1.6's verifier
  * refused
*
  * "'`llvm.loop`'": `llvm.loop.mustprogress`
  * modelled
*
  * "'`llvm.loop.vectorize`' and '`llvm.loop.interleave`'"
  * refused with floating-point arithmetic when `llvm.loop.vectorize.enable` is nonzero or
    `llvm.loop.vectorize.width` greater than 1; otherwise dropped
*
  * "Thread Model Module Flags Metadata"
  * modelled; `single` refused with `pthread_create` or on `nvptx64`
*
  * "Other Module Flags": `require-logical-pointer`
  * modelled: a `getelementptr` or `alloca` instruction under it is invalid IR, a constant
    `getelementptr` refused
*
  * the other module flags
  * not about semantics
*
  * threads and GPU launches with alias metadata to judge
  * `unsupported`, for the whole module
:::

The readings, each with its reason in its section:

- every pair of loads and stores on one object whose `!tbaa` tags do not alias is undefined
  ({ref "readings-tbaa"}[Readings of LangRef, "TBAA"]);
- a pair whose relation depends on the choice of field at a shared offset is `undecided`, and tags
  under different type-tree roots alias
  ({ref "metadata-the-relation-of-two-access-tags"}[The relation of two access tags]);
- the tags of loads and stores, atomic ones included, and of the four memory intrinsics count; a
  tag on an `atomicrmw`, a `cmpxchg` or another call, and a `noalias` pair with a memory
  intrinsic's tag, are `unsupported`; scoped metadata counts only
  in a module that carries both kinds ({ref "metadata-alias-metadata"}[Alias metadata]);
- vectorize hints license reordering
  ({ref "metadata-loops-with-vectorize-hints"}[Loops with vectorize hints]);
- `thread-model` refuses a possible spawn or a GPU module, and `require-logical-pointer` a constant
  `getelementptr` ({ref "metadata-module-flags"}[Module flags]).
