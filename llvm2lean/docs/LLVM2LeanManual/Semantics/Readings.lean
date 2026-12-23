import VersoManual
import LLVM2Lean

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

set_option pp.rawOnError true
-- The repository wraps Lean at 100 columns; Verso warns from 60 by default.
set_option verso.code.warnLineLength 100

#doc (Manual) "Readings of LangRef" =>
%%%
tag := "readings"
%%%

LangRef, at the commit `c46feed` that the semantics implements, leaves some cases open: a sentence
says nothing about a case, reads two ways, or makes a promise without saying what happens when the
promise is broken. A semantics answers every step of every run, so each open case gets an answer.
A _reading_ is that answer, together with the text it reads, the reason it was chosen, and the
evidence for the reason. The subject chapters state each rule where LangRef has it and link here;
this chapter holds the reasons and the evidence. Its last section lists every reading by LangRef
heading, those whose reason lives in a subject chapter included. A linked name in code font, such
as {name LLVM2Lean.IR.Mem.alignedAt}`Mem.alignedAt`, is the Lean declaration of a rule.

```lean -show
namespace LLVM2LeanManual.Readings
open LLVM2Lean LLVM2Lean.IR LLVM2Lean.Frontend FVM

/-- Run `main` of the module `src` by the big step `Module.call` at the oracles `o`: the trace's
events and how the run ends, or `none` if the module is refused or the run does not end. -/
def runMain (src : String) (o : Orc := Orc.zero) :
    Option (List Event × Except Outcome Ret) :=
  match elaborateText src with
  | .error _ => none
  | .ok m =>
    match m.wf, m.funcs.findIdx? (·.name == "main") with
    | .ok (), some f =>
      match runAt {} m f [] o with
      | .ret evs (r, _) => some (evs, r)
      | .div _ => none
    | _, _ => none

/-- How a run of `main` in the module `src` ends at the oracles `o`. -/
def runOutcome (src : String) (o : Orc := Orc.zero) : String :=
  match runMain src o with
  | some (_, .ok (.ret (.int _ (.val x)))) => s!"ret {x.toNat}"
  | some (_, .error (.ub _)) => "ub"
  | some (_, .error (.unsupported _)) => "unsupported"
  | some (_, .error .trap) => "trap"
  | some _ => "other"
  | none => "refused or diverges"
```

# How a reading is chosen
%%%
tag := "readings-how-a-reading-is-chosen"
%%%

The text leaves a case open in five ways:

- it is silent on the case;
- a sentence reads two ways, with different answers;
- two sentences disagree;
- it states a guarantee, an attribute's or a marker's, and gives its breach no consequence;
- its letter differs from what LLVM's code generator does on a target of the semantics, x86-64
  Linux by default or nvptx64 in the GPU mode ({ref "modules-the-one-supported-target"}[Modules
  and global values, "The two targets"]).

One rule decides every case, the rule of the whole semantics
({ref "coverage-exact-or-unsupported"}[Coverage, "Exact or unsupported"]): where LangRef reads two
ways, LLVM's code settles it, first the passes of its optimiser, then llubi, LLVM's interpreter of
LLVM IR that reports undefined behaviour (UB)
({ref "fidelity-llubi-as-the-reference-oracle"}[Fidelity, "llubi as the reference oracle"]). UB
that a step commits ends the run in the outcome `ub`, UB of a whole run, of progress or of alias
metadata, is judged apart from the steps, and `unsupported` is the outcome on which the semantics
makes no claim ({ref "semantics-runs-and-outcomes"}[Runs and the machine, "Runs and outcomes"]).
The rule has four steps:

1. *The text decides.* UB where LangRef, C17, C++ or POSIX makes the behaviour
   undefined. Where every _interpretation_ of the text, every meaning it admits, gives the same
   answer, UB or a value, the semantics gives it. The letter also wins over the code generator:
   the semantics is of LLVM IR as LangRef defines it, and a target that does more than the text
   asks is outside it.
2. *LLVM's optimiser decides.* Where LangRef states a guarantee and a pass of
   LLVM 23.1.6's optimiser acts on its breach, the breach is UB. A pass that reads an open case as
   defined, as InstCombine reads a pointer equal to null in `free`, settles it the same way.
3. *llubi decides the rest.* Where LangRef reads two ways and no pass acts on either reading,
   llubi's reading decides, read from its source and checked by running it. `unsupported` remains
   only where LLVM's code gives no answer or a run cannot tell whether a guarantee is broken.
4. *Named deviations.* Five rules depart from the steps above, each kept for a stated reason
   ({ref "readings-deviations-that-add-undefined-behaviour"}[Deviations]), among them `undef` read
   as poison, with uninitialised memory read as poison as its consequence; and alignment judged
   over every placement of the block.

Where a pass and llubi disagree, the pass decides, since it decides what the compiled program does,
and the reading's ledger row records the disagreement. llubi's run is its reading wherever its
source handles the construct, also where it deliberately does not check it. Where its source marks
the construct as not modelled, by a `TODO` or an "Unrecognized" error, or never names it, as
`returned` and the `tail` marker, llubi gives no answer, and the case stays `unsupported`. One
exception: where no pass could act on the case in any program, since none reads it, LLVM's code as a
whole treats it as defined, and so does the semantics, as for a `norecurse` cycle closed over time
({ref "readings-norecurse-cycles-on-the-call-stack"}[`norecurse` cycles on the call stack]).

A few _known gaps_ remain, where the semantics is defined though LangRef or POSIX has UB, or though
it should answer `unsupported`, and one where it has UB that LLVM's code does not; they are listed
with their tests
({ref "limits-known-gaps-pinned-by-tests"}[Limits, "Known gaps pinned by tests"]).

Step 2's UB keeps a proof from certifying a program that `-O2` breaks. UB on the other open cases
would reject programs that LLVM compiles as their authors meant, and weaken a refinement whose
source has it ({ref "refinement-what-a-refinement-preserves"}[Refinement, "What a refinement
preserves"]). `unsupported` claims neither way: a safety claim rules it out, so a proof must show
that no run reaches the case, and a test that reaches it reports no bug. Within one step of a run,
UB that the text decides comes before an `unsupported`, but for a few exceptions, listed in
{ref "semantics-refusals-come-after-decided-ub"}[Runs and the machine, "Refusals come after decided
UB"].

Facts outside the module, such as how much stack there is or what the C library does, are not
readings but _named assumptions_, labelled facts that the claims rest on
({ref "limits-assumptions-about-the-environment"}[Limits, "Assumptions about the environment"]).

*The evidence and the ledger.* A reading settled at step 2 names the pass that acts on it and,
where one exists, a small module with LLVM 23.1.6's output at `-O2` and, where the case names one
pass, after it; llubi runs the module before and after. A reading settled at step 3 names the line
of llubi's source that decides it and llubi's run on a stored case. Each settlement is a row of the
_ledger_, `corpus/llvm-readings/README.md`: the reading, what settled it, the LLVM release and the
command that rechecks it. `scripts/llvm/recheck-readings.sh` reruns every stored case against a
release and lists the rows whose outcome moved, so a move to a new LLVM release rechecks each one
({ref "fidelity-llvms-readings"}[Fidelity, "LLVM's readings"]).

*Who judges what.* Five parts give the answers:

:::table +header
*
  * who
  * judges
  * answers
*
  * the front end
  * a module's text
  * accepts it, or _refuses_ it: no run at all
    ({ref "front-end-what-the-front-end-refuses"}[Reading a module])
*
  * the semantics
  * each step of a run, given its oracles' answers
  * a value, poison included, or an outcome such as `ub` or `unsupported`
    ({ref "semantics-runs-and-outcomes"}[Runs and the machine])
*
  * the environment
  * an external call that no built-in runs
  * what an oracle chooses within the call's attributes
    ({ref "calls-external-calls-are-environment-frames"}[Calls])
*
  * the safety claims
  * every run of a call, at every oracle
  * hold if no run ends in `ub` or `unsupported`, and if the judgements of whole runs that no step
    makes, of progress and of alias metadata, find no UB; a run on which those are _undecided_ is
    excluded too ({ref "progress-the-safety-claims"}[Termination and progress])
*
  * the interpreter
  * one run at the zero oracles, in the default configuration, `SemCfg.exact`, plus the
    interpreter's bulk cap, and its heap cap under `--max-mem`
  * the semantics' outcome; its default run also applies the alias judgement, and after
    `timeout`, its bound on steps, it looks for a cycle that breaks `mustprogress`
    ({ref "semantics-the-executable-run"}[Runs and the machine])
:::

The sections follow the procedure: the cases the text leaves open, the deviations, the guarantees
checked against LLVM's optimiser with four groups that share their evidence (`noalias`,
`mustprogress`, TBAA, `tail`), and the invalid IR that the front end accepts.

# Where the text leaves a case open
%%%
tag := "readings-where-the-text-leaves-a-case-open"
%%%

Here the answer often turns on what the run decides, such as the order of two threads' events or
where a block lies: step 1 applies where every interpretation agrees, step 3 where they differ.

## A `captures` access unordered with the return
%%%
tag := "readings-a-captures-access-unordered-with-the-return"
%%%

Where an argument does not capture the provenance, "accesses that are based on the argument and are
performed after the function returns (or unwinds) cause undefined behavior" (LangRef `c46feed`,
"Pointer Capture", "Provenance capture"). With threads, "after" reads two ways: in the run's order,
or in _happens-before_, the order that synchronisation puts on events of different threads
({ref "glossary-h" (remote := "fvm")}[FVM's glossary]). An access by another thread unordered with
the return is after it only in the first, and the text of `captures`, unlike that of `noalias`, does
not choose. So such an access is `unsupported`; one that happens after the return is UB, and one
that happens before it counts as made during the call
({ref "threads-activations-bounded-by-happens-before"}[Threads and GPU launches, "Activations
bounded by happens-before"]).

## The pointers an `inttoptr` result is based on
%%%
tag := "readings-the-pointers-an-inttoptr-result-is-based-on"
%%%

A pointer made by `inttoptr` "is _based_ on all pointer values that contribute (directly or
indirectly) to the computation of the pointer's value" (LangRef `c46feed`, "Pointer Aliasing
Rules"), and the text does not say what contributes. The reading follows the data flow: the
operands of the executed integer arithmetic, bitwise, shift, conversion and `freeze` instructions
that compute the integer, and the chosen operand of a `select` or a `phi`. A `select`'s condition
or a branch only decides which value is computed, and does not contribute. Nor do three things the
text sets apart: a `getelementptr` index, since a `getelementptr` result is based on its pointer
operand alone; a `ptrtoaddr`, which "does not capture the provenance" ("'`ptrtoaddr .. to`'
Instruction"); and a pointer's bytes read as an integer, whose provenance LangRef strips.

Exposure, not this reading, decides which block a use reaches (next section). The data flow
serves two checks, through a static slice of the cast's operand that stops at a `select` or a
`phi`, finding fewer contributors than the reading allows, never more: a contributor with a root of
its own, such as an `inrange` window, makes a use of its block `unsupported`, and `getelementptr
inbounds` checks its bounds against the one block the integer came from
({ref "pointers-resolving-a-pointer-made-from-an-integer"}[Pointers, "Resolving a pointer made from
an integer"]).

## No provenance from integers
%%%
tag := "readings-no-provenance-from-integers"
%%%

An `inttoptr` result carries an address and no provenance; a use of it finds a block, or is UB or
`unsupported`, after the UB that its address alone decides
({ref "pointers-inttoptr-an-address-without-provenance"}[Pointers, "`inttoptr`: an address without
provenance"]). Two interpretations of the text meet here: the data flow of "based on" (previous
section), and _exposure_: a `ptrtoint` exposes its pointer's block, as the block's escape to the
environment does, and an integer may carry the provenance of any exposed block whose range holds
its value; `ptrtoaddr` exposes nothing. They name different blocks for an integer guessed, carried
through memory or made by `ptrtoaddr`.

LLVM follows exposure (step 2), and counts an exposure only if made before the cast. BasicAA reads
an `inttoptr` result as an escape source, which reaches no block whose address had not escaped
before it, so InstCombine and GVN forward a value stored in an `alloca` across a store through
`inttoptr (ptrtoaddr %a)` (`c91`), and GVN does so where a `ptrtoint` exposes `%a` only after the
cast (`c95`). llubi stamps each cast with the exposures made by then (`c90`, `c95`), and so does
the semantics: a use reaches the one block of the module whose range holds the address, alive or
dead by `llvm.lifetime.end` in a frame of the running thread, if the cast recorded it
({name LLVM2Lean.IR.StG.exposedRes}`StG.exposedRes`). It is UB, llubi's "nullary provenance", where
blocks of the module contain the address and the cast recorded none of those that still hold it,
as when the only one was freed ({name LLVM2Lean.IR.StG.unexposedAt}`StG.unexposedAt`), and
`unsupported` where no block of the module contains it: the environment may have mapped that
memory, which llubi cannot see.

LLVM's folds fit neither interpretation. InstCombine folds `inttoptr (ptrtoint p)` to `p`, and GVN
may replace an integer by one that a dominating `icmp eq` found equal. Let `p` point one past the
end of a block and `q` to the start of the next: a program that, under that comparison, stores
through `inttoptr (ptrtoint q)` stores into `q`'s block under either interpretation, and after both
folds through `p`, which either makes UB. The semantics follows the interpretations, not the folds.

A few uses stay `unsupported`: in a block that does not also hold the cast's own address, since
llubi binds each cast to the first block its uses reach, a binding the semantics does not follow
(`c96`); through a pointer read back from memory, whose bytes keep no record of its cast, where a
block that holds the address is exposed now (UB where blocks hold it and none is); into a block that
a parameter of a running call points into, since exposure could pick that parameter's provenance,
whose rules would then judge the access; where the pointer the integer came from carries a root of
its own into the block, such as an `inrange` window; at a dead `alloca` that may be another
thread's; and over a memory that does not show every thread's frees, as in a module that spawns
({ref "threads"}[Threads and GPU launches]).

LLVM's passes also read the casts as pure: GVN, EarlyCSE and LICM merge or hoist a cast across an
exposure, LICM sinks and InstCombine deletes an exposing `ptrtoint`, and GVN's equality propagation
gives a cast an older equal integer (`c104`, `c108`). LangRef's reading stands, but a claim must
hold of what LLVM 23.1.6 produces, so a use that exposure would resolve into a stack or heap block
is `unsupported` in a module with a definition that is not `optnone`
({ref "pointers-resolving-a-pointer-made-from-an-integer"}[Pointers]). Globals, constants and
functions, whose captures the alias analysis never orders, keep the answer; so does a module whose
every definition is `optnone`, which no function pass and no inlining changes: a module LLVM's
function passes never touch, such as Clang's `-O0` output.

## What a faulting instruction keeps
%%%
tag := "readings-what-a-faulting-instruction-keeps"
%%%

An instruction whose behaviour is undefined may have written or read some bytes before the check
that fails, and LangRef and `UndefinedBehavior.md` ("Immediate UB") do not say what it keeps of
that work. In one thread the run stops at the outcome and the question does not arise. With
threads, the judgement of whole runs lets the others go on, where the pool programs end the run,
and the answer decides two things for them: whether a byte the faulting instruction wrote is there
to read, and whether its accesses race with theirs.

Two questions are open: whether the instruction keeps what it wrote, and whether one whose fault
does not depend on what it read executed at all, its reads included. Each pair of answers is an
interpretation (FVM's _reading of a faulting move_), four in all, from keeping everything to
keeping nothing. Steps 1 and 3 apply: UB where every interpretation reports UB, no claim where they
differ
({ref "pool-layer-readings-and-the-exact-verdict" (remote := "fvm")}[FVM's manual, "Readings and
the exact verdict"]). The judgement that a threaded run is free of UB fails wherever some
interpretation reports UB, so it holds only where the exact verdict claims safety
({ref "memory-model-what-follows-undefined-behaviour"}[Memory model and atomic orderings, "What
follows undefined behaviour"]; {ref "memory-model-safety-of-a-threaded-run"}[Memory model and
atomic orderings, "Safety of a threaded run"]).

## Inspecting a label address
%%%
tag := "readings-inspecting-a-label-address"
%%%

The address of a basic block "only has defined behavior when used as an operand to the
'indirectbr' or for comparisons against null", yet it "may be passed around as an opaque pointer
sized value as long as the bits are not inspected", which "allows `ptrtoint` and arithmetic"
(LangRef `c46feed`, "Addresses of Basic Blocks"). The text decides every use (step 1), so llubi's
run, which converts a label address as any pointer (`c88`), settles nothing. A call through a
label address is UB. So is a comparison with a pointer other than null, of the label address
itself or of a pointer `getelementptr` computes from it at any offset into the label's block:
InstCombine rewrites a comparison of two such pointers into a comparison of the two label
addresses, and `-O2` folds it. A label address passed around, compared with null or taken by
`indirectbr` is defined.

Inspecting the bits is UB too, but a `ptrtoint` or `ptrtoaddr` of a label address only makes them
an integer, and the semantics does not follow the integer to what inspects it. So both conversions
are `unsupported`, a sound answer short of the text's, and so are an integer read of a label's
bytes and `llvm.ptrmask` of one ({ref "operations-block-addresses-and-indirectbr"}[Terminators and
value operations, "Label addresses and `indirectbr`"]).

## Pointer bytes read through an integer leaf
%%%
tag := "readings-pointer-bytes-read-through-an-integer-leaf"
%%%

LangRef says what a pointer's bits give when read as an integer only for its type of raw memory
bytes, the byte type: converted to an integer or floating-point type, they give "the value encoded
by the input bits with their provenance stripped without being exposed" ("'`bitcast .. to`'
Instruction"), a section that a `load` at a type other than the stored one defers to ("'`load`'
Instruction"). So a scalar integer or floating-point load of a pointer's bytes gives the address.
A vector's lanes are converted one by one by the same rule, so an integer or floating-point lane
gives its address bits too (step 1). On a leaf of an aggregate the text is silent; memory holds an
aggregate leaf by leaf, each as a scalar, so such a leaf gives the address as well
({name LLVM2Lean.IR.Ty.intMask}`Ty.intMask` marks those leaves and lanes). Where the semantics
does not give the address bits, as for a label or an address a running call's `captures` keeps
private, or a copy of one whose call has ended, the load is `unsupported`
({ref "memory-pointer-bytes-read-as-an-integer"}[Memory, "Pointer bytes read as an integer"]).

## Failed `cmpxchg` and `cmpxchg` on poison
%%%
tag := "readings-failed-cmpxchg-and-cmpxchg-on-poison"
%%%

A `cmpxchg` writes its new value "if the values are equal", and "a failed `cmpxchg` is equivalent
to an atomic load" (LangRef `c46feed`, "'`cmpxchg`' Instruction"). On x86-64 LLVM emits `lock
cmpxchg`, which writes the location back even when the comparison fails, so the compiled exchange
writes where the text has a load. The text decides (step 1), and memory follows it: it checks a
failed `cmpxchg` as a read, so on a constant it returns the value read, and its label for the
memory model is a read at the failure ordering ({ref "memory-model-accesses-as-labels"}[Memory
model and atomic orderings, "Accesses as labels"]). So a proof may hold of a failed exchange on
read-only memory whose compiled code writes there.

The attribute checks follow the text as well: they judge a `cmpxchg` as a read before its
comparison, and its write only once it succeeds
({ref "memory-access-cmpxchg-and-atomicrmw"}[`cmpxchg` and `atomicrmw`]). A failed one through a
`readonly` parameter, or under a `memory(...)` that allows the read but not the write, is
therefore defined, and a `noalias` parameter's record counts it as a read.

The text leaves a second case open: whether a comparison with poison, such as the value of an
object whose lifetime has ended, succeeds. Neither answer follows from it, so the run answers
`unsupported`, here for an exchange that compares 6 with the poison of a dead `alloca`; the
exchanges on a constant are in {ref "memory-access-cmpxchg-and-atomicrmw"}[Memory access and
addressing operations, "`cmpxchg` and `atomicrmw`"]:

```lean
def exchangeDead : String := "
declare void @llvm.lifetime.end.p0(ptr)
define i32 @main() {
  %a = alloca i32, align 4
  store i32 5, ptr %a, align 4
  call void @llvm.lifetime.end.p0(ptr %a)
  %r = cmpxchg ptr %a, i32 6, i32 9 seq_cst seq_cst, align 4
  %v = extractvalue { i32, i1 } %r, 0
  ret i32 %v
}"

#guard runOutcome exchangeDead == "unsupported"
```

## `getelementptr nusw` and `nuw` past the object
%%%
tag := "readings-getelementptr-nusw-and-nuw-past-the-object"
%%%

With `inbounds`, a `getelementptr` whose result leaves its object is poison. With `nusw` or `nuw`
alone, the text asks only that the address computation not wrap, and says that the result "may be
outside the object pointed to by the base pointer" (LangRef `c46feed`, "'`getelementptr`'
Instruction"). The reading: past the object is defined unless the computation wraps, which depends
on where the run places the block, so it is judged on the address this run gives it; the poison is
a value of this run, as the `align` attribute's is (next section). In an address space other than
0, whose numbering of addresses is the target's, the run answers `unsupported`
({ref "memory-access-getelementptr"}[Memory access and addressing operations,
"`getelementptr`"]).

## Alignment decided on the run's address
%%%
tag := "readings-alignment-decided-on-the-runs-address"
%%%

The `align` attribute and the `!align` metadata make a pointer without the stated alignment poison
("Parameter Attributes", `align`). Where each block lies is the run's choice, so the semantics
tests that poison on the address this run gives the pointer
({name LLVM2Lean.IR.Mem.alignedRun}`Mem.alignedRun`): a run in which another placement misaligns it
is another run. This adds no UB, and differs from the rule for accesses, a deviation
({ref "readings-alignment-checked-over-every-layout"}[Alignment checked over every layout]): a
caller's `align 4` argument does not prove the callee's `align 4` loads through it
({ref "pointers-what-a-proof-can-use-about-addresses"}[Pointers, "What a proof can use about
addresses"]).

# Deviations that add undefined behaviour
%%%
tag := "readings-deviations-that-add-undefined-behaviour"
%%%

A _named deviation_, step 4 of the procedure, is a rule under which the semantics departs from
LLVM's code, kept for a stated reason at a cost. Three have UB or poison where neither the text nor
LLVM's code has it, and cost the programs they reject. A safety proof stays sound under the
alignment rule, which adds UB and not poison, since a program safe under stronger rules is safe
under LangRef's. Under the two that give poison, `undef` read as poison, memory never written
included, and the `initializes` rule, it stays sound only where each later operation respects the
order of values, which is proved for some operations and not for others, floating point, pointer
arithmetic and calls among them ({ref "limits-unproved-obligations"}[Limits, "Unproved
obligations"]). The outcome of
one run may differ from llubi's, though, and a refinement whose source reaches such a case is weaker
than one under LLVM's rules
({ref "refinement-what-a-refinement-preserves"}[Refinement, "What a refinement preserves"]).
The limits chapter gathers the programs they reject
({ref "limits-valid-programs-the-semantics-rejects"}[Limits, "Valid programs the semantics
rejects"]).

There are five. Of the three that add UB or poison, two are explained in the sections below:
`undef` read as poison, adopted by decision, with a section of its own for memory never written,
which reads as poison as its consequence; and the alignment of accesses. The third is the table's
first row, with the reason its subject chapter gives. The last two answer `unsupported` where
LangRef gives a value: the fourth is the table's second row, and the fifth follows the table:

:::table +header
*
  * construct
  * the semantics
  * LangRef `c46feed`
  * why
*
  * `initializes`
    ({ref "attributes-the-initializes-attribute"}[Attributes and operand bundles])
  * a store through a pointer the environment produced, which may or may not be based on the
    argument, marks no byte initialised; an unmarked byte becomes poison at the return
  * a store through "a pointer based on the argument" marks its bytes ("Parameter Attributes")
  * the semantics cannot tell whether such a pointer is based on the argument
*
  * a pointer loaded from pointer fragments mixed with other bytes, out of order or of several
    pointers, when it is a leaf of an aggregate or a vector, or a fragment is of a pointer based on
    a parameter ({ref "memory-pointer-bytes-read-as-an-integer"}[Memory])
  * `unsupported`, unless a poison bit among the bytes makes the pointer poison
    ({name LLVM2Lean.IR.Fixed.loadRefusal}`Fixed.loadRefusal`); a scalar pointer load of other such
    fragments gives the address without provenance
  * a pointer "with the address given by the integer value of the input, and without provenance"
    ("'`bitcast .. to`' Instruction")
  * decoding an aggregate reads no block's address, and a pointer load does not carry the
    `captures` clauses that may keep a parameter's address private
:::

The fifth adds no UB either: it answers `unsupported` where LangRef gives a volatile access a
meaning.
The semantics runs a volatile load or store of 1, 2, 4 or 8 bytes only, at an alignment that its
size divides or, on x86-64, at any alignment ({name LLVM2Lean.IR.volatileOk}`volatileOk`). On the
target such an access is one instruction of its width, which the backend may neither split nor
merge, so it runs as one plain access. On x86-64 the legalizer splits no scalar access for its
alignment: it splits a load or store only when the target does not allow the misaligned access
(`LegalizeDAG.cpp:695-697` and `:522-525`, with `TargetLoweringBase.cpp:2166-2174`, at
`llvmorg-23.1.6`), and the x86 backend allows misaligned accesses of any size
(`X86ISelLoweringCall.cpp:386-387`). A volatile access of another size, or of another alignment on
another target, the backend may split into accesses that LangRef does not specify ("Volatile Memory
Accesses"), so the semantics cannot say which bytes each one touches
({ref "memory-volatile-accesses"}[Memory, "Volatile accesses"]).


## `undef` read as poison
%%%
tag := "readings-undef-read-as-poison"
%%%

LangRef's `undef` lets "the user of the value … receive an unspecified bit-pattern", afresh at each
use, so that `or i8 undef, 255` is "always 255" (LangRef `c46feed`, "Undefined Values"). The
semantics evaluates every `undef` to poison, after the front end has folded constant expressions
over it as LLVM's parser does; the rule, and why it is sound for safety, are in
{ref "types-and-values-undef"}[Types and values, "`undef`"].

*Why a deviation.* The other readings cost more. An exact `undef`, a set of values from which each
use draws anew, would give every operation and every proof a third kind of value. Reading `undef`
as one arbitrary defined value, as a `freeze` of it gives, would make a branch on `undef` defined,
which LangRef makes UB.

*What it costs.* The reading bites where LLVM makes a value defined from `undef` and the value then
reaches a branch, a `noundef` boundary or a divisor. Here `or i32 undef, -1` is -1 in LangRef and
poison in the semantics, so the branch on its comparison is UB here only:

```lean
def undefOr : String := "
define i32 @main() {
  %x = or i32 undef, -1
  %c = icmp eq i32 %x, -1
  br i1 %c, label %y, label %n
y:
  ret i32 1
n:
  ret i32 2
}"

#guard runOutcome undefOr == "ub"
```

llubi, which follows LangRef here, returns 1. In compiled C code `undef` itself is rare: it stands
for memory never written, which the next section reads as poison too, and that is where the cost
falls.

## Uninitialised memory reads as poison
%%%
tag := "readings-uninitialised-memory-reads-as-poison"
%%%

The memory of an `alloca` "is uninitialized, and loading from uninitialized memory produces an
undefined value" (LangRef `c46feed`, "'`alloca`' Instruction"), and `llvm.lifetime.start` leaves
an object "an uninitialized value". The reading is the `undef` decision applied to memory: a byte
never written reads as poison, in a fresh `alloca`, in memory from `malloc`, and in an object after
`llvm.lifetime.start`, and one poison byte makes an integer load poison
({name LLVM2Lean.IR.Mem.byteAt}`Mem.byteAt`). The memory of `calloc` is zero, and so is the padding
of a global's initialiser other than `undef` or `poison`; a store's padding is poison
({ref "memory-reads-of-unspecified-bytes"}[Memory, "Reads of unspecified bytes"]).

The cost falls on reads of memory never written: a branch on one is UB here, while llubi reads a
value and runs on. Bit-fields are the subtler case: Clang writes one by
loading its word, masking in the new bits and storing the word back, so in memory never written the
whole word, the written bits included, becomes poison, and so does the field read back.

## Alignment checked over every layout
%%%
tag := "readings-alignment-checked-over-every-layout"
%%%

For `load` and `store`, "overestimating the alignment results in undefined behavior" (LangRef
`c46feed`, "'`load`' Instruction", "'`store`' Instruction"). The sentence can be read on the address
this run gives the block, or on every address the block may get. The semantics takes the second:
an access, a `byval` or `sret` copy and the `align` bundle of `llvm.assume` are UB unless the
alignment divides both the block's alignment and the offset
({name LLVM2Lean.IR.Mem.alignedAt}`Mem.alignedAt`). One predicate that never reads an address then
serves checks and proofs, and a safety claim, which covers every placement, is the same under
either interpretation. A single run's outcome is not: an `alloca` with `align 4` loaded with
`align 8` is UB here, while llubi returned 7
({ref "memory-access-one-alignment-rule-over-every-layout"}[Memory access and addressing
operations, "One alignment rule over every layout"]).

One exception follows from `llvm.ptrmask`, which sets the offset from the address. Where the
_anchor_ it records shows the address aligned on every layout, an access through the pointer is
aligned, as step 1 makes it, beyond its block's alignment too
({name LLVM2Lean.IR.Fixed.alignsFor}`Fixed.alignsFor`); the `align` bundle of `llvm.assume` and
`llvm.load.relative` read the anchor too. The anchor reads no address, so the rule still judges
every placement of the block.

# Readings checked against LLVM's optimiser
%%%
tag := "readings-readings-checked-against-llvms-optimiser"
%%%

Many attributes state a guarantee and give its breach no consequence, as `returned` and `nofree` do.
Such a sentence reads two ways: breaking the guarantee is UB, or nothing follows from it. These
sections apply steps 2 and 3: where LLVM 23.1.6's optimiser exploits the guarantee, a breach is UB,
and the section names the pass; where no pass acts, llubi's reading decides; where LLVM's code gives
no answer, or a run cannot decide whether the guarantee is broken, the answer is `unsupported`. Some
cases go the other way: LLVM reads a global initialiser's padding as zero, equal
`llvm.memcpy.inline` ranges as defined and a pointer equal to null as null in `free` and `delete`,
and so does the semantics. On the signed zeros of `llvm.minnum` the text decides. The evidence is
stored as cases of `corpus/llvm-readings/`, and each reading is a row of its ledger
({ref "fidelity-llvms-readings"}[Fidelity, "LLVM's readings"]). llubi ignores
most of these guarantees and runs on, so the differential test lists its runs of four of them,
`returned`, `memory(...)`, `nofree` and `norecurse`, among its reviewed differences
({ref "fidelity-the-reviewed-allowlist"}[Fidelity, "The reviewed allowlist"]).

## Padding of a global's initialiser
%%%
tag := "readings-padding-of-a-globals-initialiser"
%%%

LangRef's "Global Variables" says nothing of an initialiser's padding, while a `store` fills an
aggregate's padding "with undef" ("'store' Instruction"). The reading: an initialiser's padding, and
the bytes of the global past its value, are zero, unless the initialiser is `undef` or `poison`
in every byte: then every byte is poison, as LLVM folds a load from a constant global so initialised
to `undef` or `poison`; a store's padding is poison. LLVM's code generator emits zero padding
and its constant folder folds a load of it to zero, and programs rely on it: a GCC torture test
passes a structure global by value and reads its padding ({ref "modules-global-variables"}[Modules
and global values, "Global variables"]).

## A result other than the `returned` argument
%%%
tag := "readings-a-result-other-than-the-returned-argument"
%%%

A parameter marked `returned` is one "the function always returns", and the attribute "is not
checked or enforced when generating the callee" (LangRef `c46feed`, "Parameter Attributes",
`returned`). InstCombine replaces the call's result by the argument. So a call in the module whose
result is not its `returned` argument is UB: under a call site's attribute, on any call; under the
callee's, when the semantics runs the callee, a definition or a _built-in_, a declared function
such as a C library function that the semantics runs itself
({ref "library-built-in-or-environment"}[Library functions, "Built in or environment"];
{name LLVM2Lean.IR.returnedArgsBad}`returnedArgsBad`). The environment, which runs the other
declarations, does not read `returned`: its result is any value the return attributes allow, and
the declaration's `returned` is not judged against it; a call site's `returned` is, as on any
call. Where no call in the module relies on the attribute, at the return of the entry function, of
a thread's start routine or a kernel, or of a callback, whether code outside relies on it cannot be
told, so a broken `returned` is `unsupported` (step 3;
{ref "attributes-a-calls-result-one-combined-check"}[Attributes and operand bundles, "A call's
result: one combined check"]).

## Reads under a `memory(...)` right `none`
%%%
tag := "readings-reads-under-a-memory-right-none"
%%%

The attribute `memory(...)` gives a function a right per kind of location: under `read`, "writing to
the location is immediate undefined behavior"; under `none`, "no reads or writes to the location are
observed outside the function", with no consequence for either (LangRef `c46feed`, "Function
Attributes", `memory(...)`). EarlyCSE, LLVM's pass that removes redundant computations, merges two
calls of a `memory(none)` function across a store between them, as GVN does (`c57`). So a read that
only a right `none` forbids is UB, after the access's own checks, whoever makes it: the module's
code, a built-in, the thread library or the environment
({name LLVM2Lean.IR.StG.noneRead}`StG.noneRead`; {ref "attributes-the-effect-check"}[Attributes
and operand bundles, "The effect check"]).

A write under `none` is UB too, as under `read` ({name LLVM2Lean.IR.Act.forbids}`Act.forbids`),
for the same reason: LLVM reads the function as writing nothing. GVN forwards the caller's store
across the call to the load after it, EarlyCSE does the same, and the native build returns the value
stored before the call at `-O0` as at `-O2` (`c58`).

An access of no byte reads and writes nothing, so no pass can act on it under any `memory(...)`,
and llubi reads no `memory(...)`: LLVM's code reads it as defined (`c70`). The semantics judges it
as a sized access, so under a right that forbids it, it is UB: a known gap that adds UB, pinned by
the pair `zeroMemNone` ({ref "limits-valid-programs-the-semantics-rejects"}[Limits, "Valid programs
the semantics rejects"]).

## A built-in's `memory(...)` row
%%%
tag := "readings-memory-rows-are-upper-bounds"
%%%

Each built-in has a row of the location kinds it may access
({name LLVM2Lean.IR.Libc.Fn.effects}`Libc.Fn.effects`), and a declaration's `memory(...)` is
checked against it before the call. LangRef's undefined behaviour under `read` is "writing to the
location" (`c46feed`, "Function Attributes", `memory(...)`), so the row is an upper bound on the
accesses, and the judgement is on the accesses the call makes. A call of `memcpy`, `memmove`,
`memset` or `bzero`, or of a fortified form of the first three, with length 0 accesses no argument
memory ({name LLVM2Lean.IR.Libc.Fn.effectsOn}`Libc.Fn.effectsOn`), so a declaration
`memory(argmem: read)` or `memory(none)` does not make it undefined behaviour. LLVM's
`InferFunctionAttrs` intersects its own row with the declaration's, so such a declaration is a
promise that holds exactly of the calls that write nothing, and `optimizeMemCpy` rewrites a call of
`memcpy` to the intrinsic `llvm.memcpy`, which is judged per access: the program was undefined
before the rewrite and defined after it. Pointers stay judged at length 0 as C17 asks (see
{ref "library-strings-and-memory"}[Strings and memory]); only the `memory(...)` row is not. The
same holds of a `readonly`, `writeonly` or `readnone` parameter attribute on such a pointer
({name LLVM2Lean.IR.Libc.Fn.argEffectOn}`Libc.Fn.argEffectOn`): a call that reads and writes no
byte breaks none of them. A calling function's `memory(...)` needs no second rule: the live
activations are judged on inaccessible memory and `errno` only, which the length does not change,
and on blocks access by access, which a length 0 makes none of.

## Frees only a function's `nofree` forbids
%%%
tag := "readings-frees-only-a-functions-nofree-forbids"
%%%

A `nofree` function "does not free any memory allocation which existed before the call" (LangRef
`c46feed`, "Function Attributes", `nofree`), with no consequence stated. LLVM's
`Value::canBeFreed` relies on it: a pointer dereferenceable when a `nofree` function starts stays
dereferenceable, and SimplifyCFG may move a load ahead of a free. So a free that only the `nofree`
of a live {ref "glossary-a" (remote := "fvm")}[activation] forbids is UB where the heap places the
block before the activation began, as it does in a module that never spawns
({name LLVM2Lean.IR.StG.fnNofreeOnly}`StG.fnNofreeOnly`); a free that is invalid anyway is UB by
its own rule first. In a module that spawns
({ref "threads-the-machine-as-a-pool-program"}[The machine as a pool program]), the heap may not
record which thread made a block, so its age is not decided: such a free is `unsupported`, and so
is another thread's free that only the call's `nofree` forbids
({ref "threads-nofree-when-a-blocks-age-is-undecided"}[Threads and GPU launches, "`nofree` when a
block's age is undecided"]).

## `norecurse` cycles on the call stack
%%%
tag := "readings-norecurse-cycles-on-the-call-stack"
%%%

A `norecurse` function "never occurs inside a cycle in the dynamic call graph" (LangRef `c46feed`,
"Function Attributes", `norecurse`), with no consequence stated. GlobalOpt, LLVM's pass over global
variables, turns a global that only a `norecurse` function accesses, and writes before it reads,
into a local of it, which is wrong once the function runs twice at once on one stack. In `c55`
such a function calls itself: llubi's run returns 0, and after GlobalOpt, as at `-O2`, `main`
returns 2. So entering a function already active, by a call or a callback, closes a cycle through
every activation from its outermost one to the top of the stack, and the entry is UB if any of
them is `norecurse` (step 2).

A cycle that no stack holds runs defined, and that is the exact answer. A cycle closed over time,
as when `@f` calls `@g`, `@f` returns, and later a call of `@g` calls `@f`, reads two ways: the
function "does not participate in recursion", and the examples are call chains, but the cycle is
one "in the dynamic call graph". No pass can act on activations that never overlap: GlobalOpt
localises only a global that each activation writes before it reads, and the Attributor reads
`norecurse` only against an activation live at the same time; llubi reads no `norecurse`. So the
rule's exception for a case no pass could act on applies (R65, `c80`). The code generator's IPRA
and AMDGPU stack sizing read the attribute as no cycle of the static call graph, which is
stronger than either reading.

Two activations at once on two threads close no cycle, as LangRef reads it: each thread has its
own stack. GlobalOpt's local breaks that run all the same (`c76`), also where FunctionAttrs inferred
the attribute itself at `-O2` (`c77`) and where only inlining builds the pattern (`c109a`). LangRef
defines the run, but a pass acts on it, so LangRef's answer does not stand (step 2, R09), and the
local's answer is no behaviour of the IR: a read that the local might answer differently is
`unsupported`, in the run over the registry and in the safety claim, and so is a GPU launch of a
module whose global LLVM may localize
({ref "threads-a-global-read-across-overlapping-activations"}[Threads and GPU launches, "A global
read across overlapping activations"]).

## An exit write under the limits it meets
%%%
tag := "readings-the-returning-activation-does-not-judge-its-own-exit-write"
%%%

Under `initializes`, a normal return writes `undef`, read as poison, to the bytes of the ranges that
no store through the argument marked (LangRef `c46feed`, "Parameter Attributes", `initializes`). The
poison is a write through the argument, so the live and ended activations of other threads judge it
as a store through it, and so do the callers' parameters that judge a write, such as `noalias`
(step 1; {ref "attributes-the-initializes-attribute"}[Attributes and operand bundles, "The
`initializes` attribute"]). The text leaves open whether the write is an access of a function whose
limits it meets: the `memory(...)`, `readonly` or `readnone` of the returning function or of a
caller, and the returning function's other parameters' `noalias`.

Where such a limit forbids writing the argument and the write would write bytes, LLVM's passes read
the write two ways, so the return is `unsupported` ({name LLVM2Lean.IR.StG.exitAt}`StG.exitAt`;
`c105`). DSE deletes a caller's store before such a call, which is sound only if the call writes the
range, while InstCombine moves a load of the range below the call, which is sound only if it does
not (`c97`). FunctionAttrs counts the call as
writing the range when it infers the caller's `initializes`, and as writing nothing when it infers
`memory(none)` for the callee and `memory(argmem: read)` for its caller (`c100`).

The returning function's other parameters' `noalias` does not judge the write
({name LLVM2Lean.IR.checkFinalize}`checkFinalize`; `c92`). DSE uses the attribute only to delete
the caller's earlier stores, and drops it where another argument may alias
(`getInitializesArgMemLoc`, `DeadStoreElimination.cpp:2525-2603`), and llubi does not model
`initializes` (`tools/llubi/lib/Interpreter.cpp:2037`): no pass can act on the write there, so
LLVM's code gives the defined meaning.

## Accesses of no byte
%%%
tag := "readings-accesses-of-no-byte"
%%%

A `load` or `store` of a type of size zero, such as `{}` or `[0 x i32]`, touches no byte. Whether
LangRef's access rules cover such an access reads two ways. The text says that it is "undefined
behavior to access an allocated object that isn't alive" and that "storing to it is still undefined
behavior" outside its lifetime (LangRef `c46feed`, "Object Lifetime"), but not whether an access of
nothing is one, and the bounds and read-only rules leave the same question. Through null, LLVM acts
on the reading under which the rules cover it: SimplifyCFG drops the edge that brings null to such
an access (`passingValueIsAlwaysUndefined`, `SimplifyCFG.cpp:8830`) and turns a store to a constant
null into `unreachable` at any size (`markAliveBlocks`, `Local.cpp:2753-2766`; `c49`-`c51`). So an
access of no byte through null is UB (step 2), as is one into a block that does not exist, and so is
a misaligned one, whose alignment is a property of the pointer, not of the bytes (step 1), unless an
`llvm.ptrmask` anchor aligns its address, as at any size
({ref "readings-alignment-checked-over-every-layout"}[Alignment checked over every layout]).

Elsewhere no pass relies on either reading: through a freed or far out-of-bounds pointer,
InstCombine and `-O2` delete the access as an access of nothing, which either reading allows,
SimplifyCFG keeps it, and no pass folds its path away (`c52`, `c53`, `c70`). llubi checks an access
of no byte as a sized one, so its reading decides (step 3): an access of no byte through a freed
block or past a block's end, and a store of no byte to a dead block or to a `constant` global of
address space 0, are UB ({name LLVM2Lean.IR.Mem.zeroUB}`Mem.zeroUB`; {ref "memory-blocks"}[Memory,
"Blocks"]). llubi makes only a global the IR calls `constant` read-only, so it runs a store of no
byte to a function or a label address as defined (`c94`). The semantics answers `unsupported`
there, and for a read-only global outside address space 0, short of llubi's answer: its access
check lets no write through to a read-only block, and outside space 0 a block does not record
whether the IR calls it `constant` ({name LLVM2Lean.IR.Mem.zeroSizeAccess}`Mem.zeroSizeAccess`). A
load from a dead block stays defined, as a sized one is, though llubi reports one from a returned
frame as UB: the Attributor's hoisted load decides there (`c85`, step 2). One past the end is in
bounds.

llubi models no `tail` marker, and no pass can act on an access of no byte, so LLVM's code reads
such an access to a block a `tail` call hides as defined. From another thread the semantics agrees:
an access of no byte to a hidden frame is defined, unless the guessing heap has refused the hiding
call first, a `tail` call of a declaration (R69;
{ref "readings-tail-callees-reading-the-callers-alloca"}[Tail callees reading the caller's
`alloca`]). On the thread whose call hides the block it still answers `unsupported`, a limit the
ledger keeps open (R49), not a reading, for a load or a store, and so it does for a load of no byte
from a dead block whose addresses an alive block has taken, as at any size.

With threads, the guessing heap behind the safety claim
{name LLVM2Lean.IR.Module.SafeThreads}`Module.SafeThreads` reads a block's liveness from its log,
which holds every thread's frees and the hides of `tail` calls to defined functions, and judges an
access of no byte by the same rules: through a block another thread freed, or by a store to a block
the log shows dead, it is UB.
A load of no byte from a block the log shows dead is `unsupported` there, as a sized one is, since
a step cannot see whether an alive block has taken its addresses
({ref "memory-model-the-heaps-the-semantics-runs-over"}[Memory model and atomic orderings, "The
heaps the semantics runs over"]).

A volatile access of no byte is `unsupported` even through null, once a misaligned pointer's UB is
judged: LangRef lets a volatile access use an address that points to no memory ("Volatile Memory
Accesses"), and the semantics runs volatile accesses of 1, 2, 4 or 8 bytes only, a named deviation
({ref "memory-volatile-accesses"}[Memory, "Volatile accesses"]). `llvm.memcpy` and `llvm.memset` of
length 0 do nothing through any pointer, as llubi runs them. The C library keeps C17's rule
(ISO/IEC 9899:2018, 7.24.1p2): a `memcpy`, `memmove` or `memset` of length 0 is UB through null,
into a freed or dead block, into a block a `tail` call hides, past a block's end, and into read-only
memory as a destination ({ref "library-strings-and-memory"}[Library functions, "Strings and
memory"]).

## Calls through a null pointer
%%%
tag := "readings-calls-through-a-null-pointer"
%%%

A null pointer "is associated with no address" (LangRef `c46feed`, "Pointer Aliasing Rules"), and a
call is not a memory access, so the text gives a call through null no consequence. InstCombine turns
such a call into `unreachable`, so it is UB (step 2). On a call through any other pointer that
designates no function, a label address and poison aside, no pass acts (`c86`). llubi finds a callee
by its address alone and reports any other call as UB, so its reading decides (step 3;
{name LLVM2Lean.IR.Callee.resolve}`Callee.resolve`): a call through a pointer inside a block that is
not code is UB, and so is one through a pointer without provenance at an address such a block holds;
a pointer without provenance at a function's address calls that function. Four stay `unsupported`: a
pointer outside its block, whose address may be a function's; an address no block of the module
holds, where the environment may have code; an address two blocks of code share; and any address
where the memory a thread sees does not show every block, as in a module that spawns
({ref "calls-function-pointers-and-code-blocks"}[Calls, "Function pointers and code blocks"]).

## A pointer equal to null in `free`
%%%
tag := "readings-a-pointer-equal-to-null-in-free"
%%%

C17 makes `free` of a null pointer do nothing and `realloc` of one a `malloc` (ISO/IEC 9899:2018,
7.22.3.3p2 and 7.22.3.5p3). In LLVM IR a pointer may carry a heap block's provenance at the
address 0, where a `getelementptr` without `inbounds` can move it, and `icmp eq` with null, which
compares addresses, then gives 1. Whether such a pointer is null for the C library reads two ways.
Under `minsize`, InstCombine turns `if (p != null) free(p)` into `free(p)`
(`tryToMoveFreeBeforeNullTest`, `InstructionCombining.cpp:4077`), which is sound only if every
pointer equal to null frees nothing. So `free` reads a pointer whose address is 0 as null, by
`icmp`'s own address test (step 2) ({name LLVM2Lean.IR.Libc.deallocArg}`Libc.deallocArg`;
{ref "library-the-heap-and-allocator-families"}[Library functions, "Heap blocks and allocator
families"]).

`delete` and `realloc` read it the same way, each by its own evidence. No pass acts on `delete` of
such a pointer: InstCombine erases a call of `delete` on null and keeps the call on the address-0
pointer, and llubi runs
`delete` as `free`, null by its address, so llubi settles it (step 3, `c66`). Nothing of LLVM's code
decides `realloc`: llubi has no `realloc`, and no pass reads the block as invalidated (`c67`). There
C17 decides (ISO/IEC 9899:2018, 7.22.3.5p3, with the equality of pointers of 6.5.9p6): `realloc` of
such a pointer is a `malloc` (step 1).

## `llvm.memcpy.inline` and overlapping ranges
%%%
tag := "readings-llvmmemcpyinline-and-overlapping-ranges"
%%%

Two sentences disagree. The ranges of `llvm.memcpy.inline` "are not allowed to overlap", and its
behaviour "is equivalent to the behavior of `llvm.memcpy.*`" (LangRef `c46feed`,
"'`llvm.memcpy.inline`' Intrinsic"), whose ranges "must either be equal or non-overlapping"
("'`llvm.memcpy`' Intrinsic"). Ranges that overlap from different start addresses are UB under
both (step 1). Equal ranges are UB under the first only, and LLVM reads them as defined (step 2):
llubi, which reports the UB that LLVM's rules give, runs such a copy, and InstCombine erases it as
a copy that changes nothing. So equal ranges copy the bytes onto themselves; overlap is judged by
address, not by block ({name LLVM2Lean.IR.checkInlineRanges}`checkInlineRanges`;
{ref "intrinsics-standard-c-library-intrinsics"}[Intrinsic functions, "Standard C library
intrinsics"]).

## Signed zeros in `llvm.minnum` and `llvm.maxnum`
%%%
tag := "readings-signed-zeros-in-llvmminnum-and-llvmmaxnum"
%%%

For these intrinsics "-0.0 is considered to be less than +0.0", but without `nsz` "not all backends
currently respect the specified signed zero ordering" (LangRef `c46feed`, "'`llvm.minnum.*`'
Intrinsic", and the same under "'`llvm.maxnum.*`' Intrinsic"). The order is the text's, and the
warning speaks of back ends, not of the call's meaning, so the semantics follows the text on both
targets (step 1). LLVM's constant folder and llubi order the zeros as the text does; x86-64 code
from LLVM 23.1.6 does not (`c61`). At `-O0` each call on loaded values returns its first operand
on a tie, so `minnum(+0.0, -0.0)` is `+0.0`; at `-O2`, which merges each commuted pair into one
call, the results of the four calls on loaded values are all `+0.0`. A native differential test
may therefore disagree with the semantics on a minimum or maximum of two zeros, and a difference
there is the back end's. A call with `nsz`, under which either zero could be returned, is refused
({ref "front-end-what-the-front-end-refuses"}[Reading a module, "What the front end refuses"];
{ref "intrinsics-floating-point-intrinsics"}[Intrinsic functions, "Floating-point intrinsics"]).

# `noalias`
%%%
tag := "readings-noalias"
%%%

On a return value, `noalias` "indicates that the function acts like a system memory allocation
function, returning a pointer to allocated storage disjoint from the storage for any other object
accessible to the caller" (LangRef `c46feed`, "Parameter Attributes", `noalias`), with no
consequence for a result that breaks it. LLVM exploits it. The semantics refuses every non-null
such result of a defined function: the run is `unsupported`.

## `noalias` results into storage the caller knows
%%%
tag := "readings-noalias-results-into-storage-the-caller-knows"
%%%

A defined function's non-null `noalias` result that points into storage the caller already knows
is `unsupported` ({name LLVM2Lean.IR.CalleeLate.why?}`CalleeLate.why?`): a global, a constant or a
function; an `alloca` or `va_start` area of the running thread's stack, within its lifetime or not;
a `byval` copy of a call still pending; or a heap block made before the call. LLVM exploits it.
BasicAA, LLVM's basic alias analysis, reads such a call as a new object, which aliases no global,
`alloca` or argument, and GVN then forwards a stored value across a store through the result. In
the smallest case, `f` returns the global `@g`:

```lean
def noaliasGlobal (attr : String) : String := s!"
@g = global i32 0
define {attr} ptr @f() noinline \{
  ret ptr @g
}
define i32 @main() \{
  %p = call ptr @f()
  store i32 1, ptr @g
  store i32 2, ptr %p
  %v = load i32, ptr @g
  ret i32 %v
}"

#guard runOutcome (noaliasGlobal "noalias") == "unsupported"
#guard runOutcome (noaliasGlobal "") == "ret 2"
```

The run stops at `main`'s check of the result, before either store. llubi and the native build
return 2; after LLVM 23.1.6's GVN, `main` returns 1, as in eight more modules with the result in a
caller's `alloca`, a variable argument area, a `byval` copy or a heap block made before the call
(`c03`, `c30` to `c34`, `c37`, `c47`, `c48` of `corpus/llvm-readings/`). UB would follow LLVM in
these modules but not for an arena allocator, whose result points into older storage and is still
the new object LangRef promises. Telling the two apart needs the range the allocator hands out to
become a block of its own, which the semantics does not do, so these results are `unsupported`.

## Other `noalias` results
%%%
tag := "readings-other-noalias-results"
%%%

Every other non-null `noalias` result of a defined function is `unsupported`: a heap block the
callee made, another thread's stack block, a block of a popped memory frame, a freed block, a
pointer without provenance. That includes the case the attribute is meant for, a fresh block from a
defined allocation function, whose call thus ends the run. A null result is defined, and a declared
allocator such as `malloc`, a built-in, is not judged here. LLVM exploits several of these cases
too, GVN's output returning 1 in three more modules. The answer is a limit of the semantics, not a
reading: telling a block the callee made for this call from one it made and published where the
caller reaches it needs a walk of all the caller reaches, which the state does not keep.

# `mustprogress`
%%%
tag := "readings-mustprogress"
%%%

A `mustprogress` function is "required to return, unwind, or interact with the environment in an
observable way", or "the behavior is undefined" (LangRef `c46feed`, "Function Attributes",
`mustprogress`); the text leaves open which runs break the rule. The rule is in
{ref "attributes-mustprogress-and-willreturn"}[Attributes and operand bundles, "`mustprogress` and
`willreturn`"], the violation and the claims that exclude it in
{ref "progress-violations-of-mustprogress-and-willreturn"}[Termination and progress, "Violations of
`mustprogress` and `willreturn`"].

## The two readings of the `mustprogress` carve-out
%%%
tag := "readings-the-two-readings-of-the-mustprogress-carve-out"
%%%

The text adds a _carve-out_: "If a `mustprogress` function calls a function not marked
`mustprogress`, and that function never returns, the program is well-defined even if there isn't
any other observable progress." Take `f` and `g` marked `mustprogress`, `f` calling `g`, and `g`
calling `h`, which spins without being marked. The text admits two interpretations, named the
_literal_ and the _transitive_ reading. On the literal reading only the direct callee excuses its
caller: `g` is excused by `h`, but `f`, whose callee `g` is `mustprogress`, is not. On the
transitive reading any callee down the chain excuses, and `f` is excused too
({ref "trace-layer-excuses" (remote := "fvm")}[FVM's manual, "Excuses"]).

A run in which both readings find a violation has UB. One in which only the literal reading finds
one is _undecided_ ({name LLVM2Lean.IR.MPUndecided}`MPUndecided`): the semantics makes no claim
about it, as with `unsupported`, but no step answers it, since a violation belongs to the whole
run. The safety claim {name LLVM2Lean.IR.SafeCallAt}`SafeCallAt` excludes both. The interpreter,
which runs only a finite prefix, reports UB for a cycle both readings condemn, and leaves a run
undecided between them at `timeout`.

## `willreturn` inferred past the carve-out
%%%
tag := "readings-willreturn-inferred-past-the-carve-out"
%%%

LLVM's FunctionAttrs pass marks `willreturn` a `mustprogress` definition that only reads memory,
whatever its callees do, and `-O2` then deletes a call whose result is unused. In the chain of the
previous section, with `g` reading a global and `h` not inlined, LLVM 23.1.6 marks `f` and `g`
`willreturn`, empties `f`, and `main` returns at once, where the input runs forever. The semantics
marks the same functions or fewer, the `mustprogress` definitions that only read memory and that
LLVM analyses. For their activations the transitive excuse is withdrawn, since LLVM deletes the
call whatever the callee does: the violation the literal reading finds is UB
({name LLVM2Lean.IR.MPInfViol}`MPInfViol`). The carve-out's own case, a direct callee that never
returns, stays defined.

## Allocation calls and progress
%%%
tag := "readings-allocation-calls-and-progress"
%%%

A call of an allocation function synchronises in C17's sense (ISO/IEC 9899:2018, 7.22.3p2), so
under the transitive reading it counts as progress. But LLVM gives `malloc`, `calloc`, `realloc`
and `free` their `allockind` by name, and LangRef lets a call of an allocation function use "a
virtual, side-effect-free allocator instead" ("Function Attributes", `allockind`): such a call is
no interaction with the environment. So a call of a function with `allockind`, written or given by
name, counts under neither reading ({name LLVM2Lean.IR.Decl.countsAs}`Decl.countsAs`): a `malloc`
and `free` spin in a `mustprogress` function is UB, and LLVM 23.1.6 at `-O2` removes it. The C++
allocation functions get no `allockind` and still count under the transitive reading.

## Progress through atomics and built-ins
%%%
tag := "readings-progress-through-atomics-and-built-ins"
%%%

LangRef counts as synchronisation the atomic accesses "that enforce an order", thus not `unordered`
and `monotonic` ones ("Function Attributes", `nosync`); C++ counts every atomic operation and fence
as progress (ISO/IEC 14882:2020, \[intro.progress\]). So the readings differ on weaker atomics:
under the literal reading an atomic access counts only if it may synchronise, under the transitive
one every atomic access and fence counts.

A silent cycle with a step that counts under both readings is no violation, one with no step that
counts under either is UB, and one whose only counting steps are weaker atomics, fences,
single-thread scopes or synchronising built-ins without `allockind` is undecided: the interpreter
answers `unsupported` when it finds such a cycle. The safety claim of a run with threads holds of
no module where a function, call or loop owes progress
({ref "limits-no-progress-judgement-for-threads"}[Limits, "No progress judgement for threads"]).

## Atomic spins are silent
%%%
tag := "readings-atomic-spins-are-silent"
%%%

Atomic accesses and fences are memory operations, not events of the trace, so a loop spinning on
them is a _silent_ cycle, one that emits nothing
({ref "trace-layer-silent-divergence-of-an-activation" (remote := "fvm")}[FVM's manual, "Silent
divergence of an activation"]); whether it makes progress is the previous section's question.
Output, external calls, `llvm.sideeffect` and volatile accesses are events.

## Loops flagged `llvm.loop.mustprogress`
%%%
tag := "readings-loops-flagged-llvmloopmustprogress"
%%%

The loop metadata `llvm.loop.mustprogress` "corresponds to the `mustprogress` function attribute"
(LangRef `c46feed`, "'`llvm.loop.mustprogress`' Metadata"), without saying which loop owes progress
when its latches, the basic blocks that jump back to its header, carry different loop nodes. In a
function without `mustprogress`, a loop owes progress when all its latches carry one flagged node
that refers to itself. A loop with a flagged latch for which LLVM finds no such node (a latch
without the node, a latch with another one, or a node that does not refer to itself) owes progress
under the literal reading only, and the run answers `unsupported`
({ref "progress-loops-that-owe-progress"}[Termination and progress, "Loops that owe progress"]).

## UB after the events before a silent suffix
%%%
tag := "readings-ub-after-the-events-before-a-silent-suffix"
%%%

A violation of `mustprogress`, a property of a run that never ends, is a divergence that keeps the
events emitted before its silent suffix ({name LLVM2Lean.IR.mpViol_run}`mpViol_run`), as
`UndefinedBehavior.md` says: "Without `willreturn`, UB in LLVM will never exhibit time-traveling
around observable behavior" ("Time Travel";
{ref "bases-why-a-divergence-keeps-its-partial-trace" (remote := "fvm")}[FVM's manual, "Why a
divergence keeps its partial trace"]). Since it is a divergence, not an outcome, the reading under
which a refinement lets `ub` stand for any behaviour does not apply to it
({ref "refinement-time-travel"}[Refinement, "Time travel"]).

# TBAA
%%%
tag := "readings-tbaa"
%%%

TBAA, type-based alias analysis, tags each access with a type, and "if memory accesses alias even
though they are noalias according to `!tbaa` metadata, the behavior is undefined" (LangRef
`c46feed`, "'`tbaa`' Metadata"). The text counts every pair of accesses that alias (step 1), loads
included, not only the pair GVN exploits, a read and the store whose bytes it reads; LICM acts on
two stores too, hoisting an `int` store past a `short` store whose tag does not alias (`c78`). So
every pair of loads and stores on a common byte of one object with tags that do not alias is UB:
two loads, two stores, a load of a dead `alloca`, the accesses of one `alloca` over two lifetimes,
and C++ storage reused at another type. A pair with the tag of a memory intrinsic, `atomicrmw` or
`cmpxchg` is `unsupported`, since LangRef attaches access tags to loads and stores only
({ref "metadata-the-interpreters-alias-verdicts"}[Metadata, "The interpreter's alias verdicts"]).

Alias metadata speaks of pairs of accesses, which no step sees together, so it is judged apart from
the steps: a step gives it no meaning, the safety claim adds the alias judgement over the whole run
as a condition, which excludes every pair whose tags do not alias, and the interpreter's default
run applies that judgement as it runs
({ref "metadata-the-relation-of-two-access-tags"}[Metadata, "The relation of two access tags"]). In
the evidence a function stores `i32 1` through `p` tagged `int` and `i16 9` through `q` tagged
`short`, then loads `p`: with `p` equal to `q`, llubi returns 9, and after LLVM 23.1.6's GVN the
function returns 1.

# `tail`
%%%
tag := "readings-tail"
%%%

On a call, the markers `tail` and `musttail` "imply that the callee does not access any value
derived from the caller's stack frame, which is torn down before the callee runs" (LangRef
`c46feed`, "'`call`' Instruction"), unless it is passed as a `byval` argument. A store into the
caller's memory frame is UB either way, a store to objects whose lifetime has ended ("Object
Lifetime"). A load is the open case: the marker would make it UB, the memory frame's end would
make it poison.

## Tail callees reading the caller's `alloca`
%%%
tag := "readings-tail-callees-reading-the-callers-alloca"
%%%

A load by a `tail` or `musttail` callee, or by a function it calls, from an `alloca` of its caller,
static or dynamic, is UB when the call passes no `byval` argument
({name LLVM2Lean.IR.Stack.tailAllocas}`Stack.tailAllocas`). BasicAA answers that such a call
neither reads nor writes the caller's `alloca`s, and dead store elimination (DSE) then deletes the
caller's store before the call:

```lean
def tailRead (marker : String) : String := s!"
define i32 @g(ptr %p) noinline \{
  %v = load i32, ptr %p
  ret i32 %v
}
define i32 @main() \{
  %a = alloca i32
  store i32 42, ptr %a
  %r = {marker} call i32 @g(ptr %a)
  ret i32 %r
}"

#guard runOutcome (tailRead "tail") == "ub"
#guard runOutcome (tailRead "") == "ret 42"
```

llubi returns 42; after LLVM 23.1.6's DSE, and at `-O2`, the program returns 0, as its native build
does. DSE deletes the store in four more modules (`musttail`, a reader further down the calls, a
dynamic `alloca`, a `tail` call of `llvm.memcpy`), `-O2` in all but the last, and in a sixth, where
the callee's load is volatile (`c71`): a volatile load from a hidden `alloca` is UB as the plain
one is, and so is a volatile store into it, whose reload by the caller `-O2` folds to the caller's
own store (`c99`). A C library function reading a block of a hidden memory frame is UB by C17's
lifetime rule (ISO/IEC 9899:2018, 6.2.4p2).

Another thread's load, `cmpxchg` or copy from such an `alloca` while the call runs is UB too: DSE
deletes the caller's store before the call whatever another thread reads during it, as `c72` shows
with a thread the callee starts and joins, and `c98` with a callee that is a declaration,
`pthread_create` or `pthread_join`. The guessing heap logs a hide only when the callee pushes a
frame, which a declaration does not, so over that heap a `tail` call of a declaration from a frame
that holds a block is `unsupported` while another thread may run (R69;
{ref "memory-model-the-heaps-the-semantics-runs-over"}[Memory model and atomic orderings, "The
heaps the semantics runs over"]).

## Loads from a memory frame a tail call hides
%%%
tag := "readings-loads-from-a-frame-a-tail-call-hides"
%%%

Where LLVM does not exploit the marker, the load is `unsupported` (step 3): from a memory frame
hidden by a call that also passes a `byval` argument, from a `va_start` area, and from the caller's
own `byval` parameter, a copy that no memory frame holds but the call hides with its memory frame
({name LLVM2Lean.IR.Mem.hiddenRead}`Mem.hiddenRead`). In the three modules that show these cases,
DSE and `-O2` keep the caller's store. A volatile load or store into such a block is `unsupported`
as well: no pass acts on it, `-O2` keeping the caller's reload after the store (`c99`), and llubi
ignores `tail`. Another thread's read is `unsupported` in these cases too, and for a reason of its
own: the frame is torn down for that thread, so its load would read poison, unless the callee's
memory frame has taken the addresses, which a step cannot see.

# Invalid IR the front end accepts
%%%
tag := "readings-invalid-ir-the-front-end-accepts"
%%%

A module that LLVM's parser or verifier rejects is _invalid IR_, with no meaning in LangRef. The
front end refuses most of it, and accepts a few classes, each read as the valid module it differs
from:

- declarations and types out of the textual order LLVM's parser enforces, which mean the same once
  reordered;
- metadata, string attributes and linker properties that the front end drops unchecked, which do
  not affect a run;
- unused `llvm.*` declarations with a wrong signature, and attributes written on an intrinsic's
  declaration, which LLVM replaces by its own.


The cases are listed in {ref "fidelity-the-negative-corpus"}[Fidelity, "The negative corpus"], and
the checks the front end runs in {ref "front-end-verifier-rules-checked-on-the-raw-module"}[Reading
a module, "Verifier rules checked on the raw module"].

# Readings by LangRef heading
%%%
tag := "readings-readings-by-langref-heading"
%%%

The table lists every reading of LangRef that the manual makes, under the heading of LangRef
`c46feed` it reads, in LangRef's order. An entry "item: reading" names a sub-heading or list item
of that heading first. A link to a section of this chapter leads to its reasons here; any other
leads to the section of a subject chapter that gives them. Two readings answer no single heading:
what a faulting instruction keeps is listed under the memory model, and the invalid IR the front
end accepts under well-formedness.

:::table +header
*
  * LangRef heading
  * readings
*
  * Well-Formedness
  * {ref "readings-invalid-ir-the-front-end-accepts"}[invalid IR the front end accepts]
*
  * Global Variables
  * {ref "readings-padding-of-a-globals-initialiser"}[a global initialiser's padding is zero, poison
    under `undef`]; {ref "modules-global-variables"}[a global declaration's contents are the
    environment's bytes]; {ref "pointers-addresses-a-program-cannot-observe"}[`unnamed_addr`:
    `unnamed_addr`
    address compared with non-null]; {ref "modules-global-variables"}[`local_unnamed_addr`:
    `local_unnamed_addr` read as `unnamed_addr`];
    {ref "modules-alignment-of-a-global-without-align"}[alignment: alignment of a global without
    `align`]; {ref "modules-global-variables"}[alignment: an `align` below the ABI alignment
    raised outside a section]; {ref "modules-address-spaces-of-a-target"}[initialiser: NVPTX
    shared or local zeros read as `undef`, so poison]
*
  * Parameter Attributes
  * {ref "attributes-abi-attributes-agree-at-a-call"}[ABI attributes differing at a call:
    `unsupported`]; {ref "attributes-byval-copies"}[`byval`: `byval` types of one allocation size];
    {ref "attributes-byval-copies"}[`byval`: whose rights judge a `byval` copy's read];
    {ref "attributes-byval-copies"}[`byval`: `readnone` or `writeonly` callee's copy is poison];
    {ref "readings-alignment-decided-on-the-runs-address"}[`align`: `align` decided on the run's
    address]; {ref "readings-noalias-results-into-storage-the-caller-knows"}[`noalias` (return
    value): `noalias` results into storage the caller knows: `unsupported`];
    {ref "readings-other-noalias-results"}[`noalias` (return value): other `noalias` results:
    `unsupported`]; {ref "readings-a-captures-access-unordered-with-the-return"}[`captures`: a
    `captures` access unordered with the return];
    {ref "readings-a-result-other-than-the-returned-argument"}[`returned`: a result other than the
    `returned` argument]; {ref "attributes-value-checks"}[`dereferenceable`: `dereferenceable`'s
    implied read is an access]; {ref "attributes-a-calls-result-one-combined-check"}[`noundef`: a
    call's `!range` judged with `noundef`];
    {ref "calls-a-calls-arguments-in-three-passes"}[`writable`, `byval`: order of `writable`
    store-backs and `byval` copies]; {ref "attributes-the-initializes-attribute"}[`initializes`: a
    store maybe based on the argument marks nothing, an external call's is `unsupported`];
    {ref "readings-the-returning-activation-does-not-judge-its-own-exit-write"}[`initializes`: an
    exit write a limit forbids: `unsupported`; other parameters' `noalias` do not judge it]
*
  * Function Attributes
  * {ref "attributes-reads-before-the-write-are-poison"}[`memory(...)`: reads before the write are
    poison]; {ref "library-attributes-on-built-in-library-functions"}[`memory(...)`: a built-in's
    read made poison: `unsupported`];
    {ref "readings-reads-under-a-memory-right-none"}[`memory(...)`: reads and writes under a
    `memory(...)` right `none`]; {ref "calls-the-environments-approximate-root-sets"}[`memory(...)`:
    an environment step gets a pointer only from a block it may read];
    {ref "readings-frees-only-a-functions-nofree-forbids"}[`nofree`: frees only a function's
    `nofree` forbids]; {ref "readings-norecurse-cycles-on-the-call-stack"}[`norecurse`:
    `norecurse` cycles on the call stack];
    {ref "threads-a-global-read-across-overlapping-activations"}[`norecurse`: a global read
    across overlapping activations];
    {ref "floating-point-the-default-environment"}[`denormal_fpenv`: non-IEEE denormal modes refused
    with FP math]; {ref "readings-the-two-readings-of-the-mustprogress-carve-out"}[`mustprogress`:
    the two readings of the carve-out];
    {ref "readings-willreturn-inferred-past-the-carve-out"}[`mustprogress`: `willreturn` inferred
    past the carve-out]; {ref "readings-allocation-calls-and-progress"}[`mustprogress`, `allockind`:
    allocation calls count as no progress];
    {ref "readings-progress-through-atomics-and-built-ins"}[`mustprogress`, `nosync`: progress
    through atomics and built-ins]; {ref "readings-atomic-spins-are-silent"}[`mustprogress`: atomic
    spins are silent]; {ref "readings-ub-after-the-events-before-a-silent-suffix"}[`mustprogress`:
    UB after the events before a silent suffix]
*
  * Operand Bundles, Assume Operand Bundles
  * {ref "attributes-llvmassume-bundles-with-poison-operands"}[poison operands of `llvm.assume`
    bundles]
*
  * Data Layout
  * {ref "modules-modules-without-a-data-layout-or-triple"}[no layout: LangRef's defaults, refused
    where differing]; {ref "modules-modules-without-a-data-layout-or-triple"}[`x86_fp80` 16-aligned
    without a layout]
*
  * Target Triple
  * {ref "modules-modules-without-a-data-layout-or-triple"}[no triple: x86-64 Linux]
*
  * Object Lifetime
  * {ref "memory-lifetime"}[a memory frame's end makes its blocks dead];
    {ref "readings-accesses-of-no-byte"}[accesses of no byte: UB where a sized access is, as llubi
    checks them, `unsupported` in a block a `tail` call hides and as stores to code or a read-only
    global outside space 0];
    {ref "pointers-dead-blocks-whose-addresses-were-reused"}[load from a reused dead block:
    `unsupported`]
*
  * Pointer Aliasing Rules
  * {ref "readings-calls-through-a-null-pointer"}[calls through a null pointer];
    {ref "readings-the-pointers-an-inttoptr-result-is-based-on"}[the pointers an `inttoptr` result
    is based on]; {ref "readings-no-provenance-from-integers"}[no provenance from integers];
    {ref "pointers-accesses-through-an-address-without-provenance"}[access through an unresolved
    provenance-less address]
*
  * Pointer Capture
  * {ref "pointers-address-capture-on-definitions"}[Address capture: an address kept private read
    where the behaviour may depend on it: `unsupported`; `nonnull`, `align` and `assume` bundles
    no capture]; {ref "pointers-capture-through-the-return-channel"}[Location specific capture:
    capture through the return channel];
    {ref "pointers-address-capture-on-definitions"}[Location specific capture: a `ret` of a
    `captures(none)` pointer is UB, unless the `ret:` list lets the address go];
    {ref "pointers-address-capture-on-definitions"}[Address capture: a copy that outlives its call,
    read or compared after it: `unsupported`];
    {ref "calls-pointers-the-environment-holds"}[Provenance capture: a revoked copy handed back to
    an external call is never accessed]
*
  * Volatile Memory Accesses
  * {ref "memory-volatile-accesses"}[a volatile access may end in `trap`];
    {ref "readings-deviations-that-add-undefined-behaviour"}[volatile accesses of 1, 2, 4 or 8
    bytes only]
*
  * Memory Model for Concurrent Operations
  * {ref "readings-undef-read-as-poison"}[racing or unwritten bytes read poison, not `undef`];
    {ref "memory-model-a-racing-read-is-poison"}[a race is not UB: the race rule];
    {ref "memory-model-llvms-default-model"}[no tearing in coherence];
    {ref "readings-what-a-faulting-instruction-keeps"}[what a faulting instruction keeps]
*
  * Atomic Memory Ordering Constraints
  * {ref "memory-model-synchronisation-scopes-and-unordered"}[`unordered`: `unordered` kept outside
    coherence]; {ref "memory-model-llvms-default-model"}[`monotonic`: coherence-only for
    `monotonic`]; {ref "memory-model-llvms-default-model"}[read-modify-writes: every update atomic
    towards the write it reads]; {ref "memory-model-llvms-default-model"}[`release`: C++20 release
    sequences]; {ref "memory-model-synchronisation-scopes-and-unordered"}[`syncscope`: non-system
    scopes read as plain];
    {ref "memory-model-singlethread-accesses-in-threaded-modules"}[`syncscope`: `singlethread`
    atomics refused in a module that may start a thread]
*
  * Floating-Point Environment
  * {ref "floating-point-the-default-environment"}[`rint`, `nearbyint` computed as `roundeven`];
    {ref "floating-point-the-default-environment"}[non-IEEE denormal modes refused with FP math]
*
  * Behavior of Floating-Point NaN values
  * {ref "floating-point-nans"}[no extra target NaN payloads on x86-64; `nvptx64` read the same]
*
  * Floating-Point Semantics
  * {ref "floating-point-formats"}[`bfloat` computed by IEEE 754 rules]
*
  * Fast-Math Flags
  * {ref "floating-point-fast-math-flags"}[`nsz`: `nsz` flips the operands' zeros, not the
    result's]; {ref "floating-point-contractions"}[Rewrite-based flags: `contract` through an
    unflagged instruction]; {ref "floating-point-contractions"}[Rewrite-based flags: `contract` on
    `fptrunc` refused]
*
  * Pointer Type
  * {ref "modules-addrspacecast-and-accesses-through-a-space"}[null of another space may designate
    an object]; {ref "conversions-pointers-and-integers"}[`ptrtoint`, `ptrtoaddr` and `icmp`
    outside space 0 refused]
*
  * Undefined Values
  * {ref "readings-undef-read-as-poison"}[`undef` read as poison]
*
  * Poison Values
  * {ref "readings-undef-read-as-poison"}[`undef` read as poison];
    {ref "types-and-values-poison"}[poison operand UB if any value is]
*
  * Addresses of Basic Blocks
  * {ref "readings-inspecting-a-label-address"}[a label address's bits: `unsupported`; a pointer
    computed from one compared: UB]; {ref "calls-function-pointers-and-code-blocks"}[a call through
    a label address is UB]
*
  * '`tbaa`' Metadata
  * {ref "metadata-the-relation-of-two-access-tags"}[tags under different roots alias];
    {ref "metadata-alias-metadata"}[Semantics: atomic loads and stores carry TBAA tags];
    {ref "metadata-alias-metadata"}[Semantics: a tag on another call or RMW: `unsupported`];
    {ref "readings-tbaa"}[Semantics: every `noalias` pair of loads and stores is UB];
    {ref "metadata-the-relation-of-two-access-tags"}[Representation: field choice at a shared
    offset: `undecided`]
*
  * '`noalias`' and '`alias.scope`' Metadata
  * {ref "metadata-alias-metadata"}[scoped metadata counts only with both kinds]
*
  * '`llvm.loop.vectorize`' and '`llvm.loop.interleave`'
  * {ref "metadata-loops-with-vectorize-hints"}[vectorize hints license FP reordering: refused]
*
  * '`llvm.loop.mustprogress`' Metadata
  * {ref "readings-loops-flagged-llvmloopmustprogress"}[loops flagged `llvm.loop.mustprogress`]
*
  * '`indirectbr`' Instruction
  * {ref "operations-block-addresses-and-indirectbr"}[`indirectbr` through a provenance-less pointer
    goes by its address]
*
  * '`unreachable`' Instruction
  * {ref "operations-terminators"}[`unreachable` is UB]
*
  * '`sdiv`' and '`srem`' Instructions
  * {ref "operations-signed-division-of-a-poison-dividend"}[a poison dividend by `-1` is UB]
*
  * Byte Operations
  * {ref "operations-byte-operations"}[`bitextract`, `bitinsert`: a poison offset gives the
    out-of-range result]
*
  * '`extractelement`' and '`insertelement`' Instructions
  * {ref "operations-vector-operations"}[a poison index gives the out-of-range result]
*
  * '`alloca`' Instruction
  * {ref "readings-uninitialised-memory-reads-as-poison"}[uninitialised memory reads as poison];
    {ref "memory-the-stack-budget"}[insufficient stack: `stackOverflow`, not UB];
    {ref "progress-the-stack-never-runs-out"}[without a budget the stack never runs out]
*
  * '`load`' Instruction
  * {ref "readings-alignment-checked-over-every-layout"}[alignment checked over every layout];
    {ref "readings-alignment-decided-on-the-runs-address"}[`!align`: `!align` decided on the run's
    address]; {ref "readings-pointer-bytes-read-through-an-integer-leaf"}[pointer bytes read through
    an integer leaf]
*
  * '`store`' Instruction
  * {ref "readings-alignment-checked-over-every-layout"}[alignment checked over every layout]
*
  * '`cmpxchg`' Instruction
  * {ref "memory-access-spurious-failure-of-a-weak-cmpxchg"}[spurious failure of a weak `cmpxchg`];
    {ref "readings-failed-cmpxchg-and-cmpxchg-on-poison"}[a failed `cmpxchg` reads; poison
    comparisons]
*
  * '`getelementptr`' Instruction
  * {ref "readings-getelementptr-nusw-and-nuw-past-the-object"}[`nusw` and `nuw` past the object];
    {ref "conversions-pointers-and-integers"}[`inrange`: a `ptrtoint` result LangRef calls
    undefined is poison, as `undef` is]; {ref "conversions-comparing-pointers-with-icmp"}[`inrange`:
    a comparison result LangRef calls undefined is poison]
*
  * '`ptrtoaddr .. to`' Instruction
  * {ref "conversions-pointers-and-integers"}[`ptrtoaddr` gives `ptrtoint`'s bits]
*
  * '`inttoptr .. to`' Instruction
  * {ref "readings-the-pointers-an-inttoptr-result-is-based-on"}[the pointers an `inttoptr` result
    is based on]; {ref "readings-no-provenance-from-integers"}[no provenance from integers];
    {ref "pointers-resolving-a-pointer-made-from-an-integer"}[a resolved pointer aligned by its
    address]; {ref "readings-no-provenance-from-integers"}[`unsupported` where the passes may move
    the cast]
*
  * '`bitcast .. to`' Instruction
  * {ref "readings-pointer-bytes-read-through-an-integer-leaf"}[pointer bytes read through an
    integer leaf]
*
  * '`addrspacecast .. to`' Instruction
  * {ref "modules-addrspacecast-and-accesses-through-a-space"}[a result left to the target:
    `unsupported`]
*
  * '`fcmp`' Instruction
  * {ref "floating-point-reassoc-and-fast-on-fcmp"}[`reassoc` and `fast` on `fcmp` refused]
*
  * '`phi`' Instruction
  * {ref "front-end-phis-as-block-parameters"}[duplicate `phi` entries for one predecessor agree];
    {ref "conversions-phi"}[fast-math flags other than `contract` refused]
*
  * '`select`' Instruction
  * {ref "conversions-select"}[fast-math flags other than `contract` refused]
*
  * '`freeze`' Instruction
  * {ref "types-and-values-freeze"}[a frozen poison pointer has no provenance]
*
  * '`call`' Instruction
  * {ref "readings-tail-callees-reading-the-callers-alloca"}[`tail`: `tail` callees reading the
    caller's `alloca`]; {ref "readings-loads-from-a-frame-a-tail-call-hides"}[`tail`: loads from a
    memory frame a `tail` call hides]; {ref "calls-tail-calls"}[`tail`: store into a memory frame a
    `tail` call hides]; {ref "readings-calls-through-a-null-pointer"}[calls through a null pointer];
    {ref "calls-calls-at-another-type"}[Semantics: calls at another type: two K&R shapes];
    {ref "library-built-in-c-library-functions"}[Semantics: a built-in called at another type:
    `unsupported`]; {ref "library-the-names-llvm-recognises"}[Semantics: LangRef's library rule read
    through TargetLibraryInfo]; {ref "library-functions-linked-under-a-c-library-name"}[Semantics:
    unrecognised call to a built-in name runs it];
    {ref "library-standard-library-functions-without-a-built-in"}[Semantics: library function
    without a built-in: `unsupported`]
*
  * Variable Argument Handling Intrinsics
  * {ref "calls-variable-arguments"}[`va_list` laid out as the SysV psABI's]
*
  * '`llvm.va_end`' Intrinsic
  * {ref "memory-reads-of-unspecified-bytes"}[a read of the bytes `va_end` leaves]
*
  * '`llvm.stackrestore`' Intrinsic
  * {ref "intrinsics-code-generator-intrinsics"}[restoring a token not live: `unsupported`]
*
  * '`llvm.memcpy`' Intrinsic
  * {ref "intrinsics-standard-c-library-intrinsics"}[volatile copy: the plain copy after an event]
*
  * '`llvm.memcpy.inline`' Intrinsic
  * {ref "readings-llvmmemcpyinline-and-overlapping-ranges"}[equal ranges defined, other overlaps
    UB]
*
  * '`llvm.minnum.*`' and '`llvm.maxnum.*`' Intrinsics
  * {ref "readings-signed-zeros-in-llvmminnum-and-llvmmaxnum"}[`-0.0` less than `+0.0`, as the text
    says]
*
  * '`llvm.rint.*`' and '`llvm.nearbyint.*`' Intrinsics
  * {ref "floating-point-the-default-environment"}[computed as `roundeven`]
*
  * Exception Handling Intrinsics
  * {ref "calls-exceptions"}[`llvm.eh.typeid.for`: selectors numbered across the module]
*
  * Memory Use Markers, '`llvm.lifetime.start`' Intrinsic
  * {ref "memory-llvmlifetimestart-and-llvmlifetimeend"}[after `stackrestore`: `lifetime.end` does
    nothing, `lifetime.start` `unsupported`]
*
  * '`llvm.load.relative`' Intrinsic
  * {ref "intrinsics-general-intrinsics"}[misaligned or with provenance: `unsupported`]
*
  * '`llvm.is.constant.*`' Intrinsic
  * {ref "intrinsics-general-intrinsics"}[a `freeze` of its answer]
:::

Readings of other texts live with their subjects: of C17, C++ and glibc in
{ref "library"}[Library functions], but for the pointer equal to null in `free`, which follows LLVM
({ref "readings-a-pointer-equal-to-null-in-free"}[A pointer equal to null in `free`]), of C++'s
unwinding in
{ref "calls-uncaught-exceptions-cleanups-then-trap"}[Calls, "Uncaught exceptions: cleanups, then
`trap`"], of POSIX
threads and PTX in {ref "threads"}[Threads and GPU launches], and of `UndefinedBehavior.md` in
{ref "semantics-undefined-behaviour-is-an-outcome"}[Undefined behaviour is an outcome]. The named
assumptions are gathered in {ref "limits-assumptions-about-the-environment"}[Limits, "Assumptions
about the environment"], and the constructs refused where the text decides them, in
{ref "coverage-the-table"}[Coverage, "The table"].

```lean -show
end LLVM2LeanManual.Readings
```
