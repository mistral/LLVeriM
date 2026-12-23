import VersoManual
import LLVM2Lean

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

set_option pp.rawOnError true
-- The repository wraps Lean at 100 columns; Verso warns from 60 by default.
set_option verso.code.warnLineLength 100

#doc (Manual) "Attributes and operand bundles" =>
%%%
tag := "attributes"
%%%

An attribute, or an operand bundle, is a promise written on a function, a parameter or a call: a
promise about a value that crosses the call, about what the callee does to memory while it runs, or
about the caller's memory once it returns. LangRef `c46feed` makes most broken promises poison or
undefined behaviour, and LLVM's optimiser transforms code on the strength of each one, those it
gives no consequence included. A semantics that drops a promise is more defined than LLVM: it proves
properties of programs that the optimiser then changes.

LangRef sorts parameter attributes into two kinds ("Parameter Attributes"): _ABI attributes_, which
"affect how values are passed to/from functions" and must appear at both the call site and the
callee, "otherwise the behavior may be undefined"; and _optimisation attributes_, for which "the
intersection of their implied semantics applies": every promise of either side holds. LLVM2Lean
checks each promise where its violation can be seen, and where it cannot check one exactly, it makes
no claim rather than drop it. The table of {ref "attributes-where-attributes-are-checked"}[Where
attributes are checked] is the chapter's map.

# Terms used throughout
%%%
tag := "attributes-terms-used-throughout"
%%%

Seven terms recur throughout; most are explained in another chapter, linked from their bullet.

- *Outcomes.* A broken promise gives _poison_, a value that becomes undefined behaviour (UB) when an
  instruction needs a defined one ({ref "types-and-values-poison"}[Poison]), or UB itself; where the
  semantics cannot decide exactly, `unsupported`. These words, and the statuses refused and dropped,
  are those of {ref "semantics-runs-and-outcomes"}[Runs and outcomes]; the front end drops an
  attribute only where nothing a run does depends on it, `target_mem0` and `target_mem1` excepted
  ({ref "attributes-the-effect-check"}[The effect check]).
- *Readings.* Where LangRef is silent or ambiguous, the semantics chooses a meaning, usually the one
  LLVM's optimiser relies on, and records why: a _reading_, with its evidence in
  {ref "readings"}[Readings of LangRef].
-  *The activation's record.* Entering a defined function pushes, beside its frame
  ({ref "semantics-the-llvm-frame"}[The LLVM frame]), the _activation's record_
  ({name LLVM2Lean.IR.Act}`Act`), the limits the call runs under: its attributes met with the call
  site's, and the shadows of its pointer arguments. It is popped when the frame returns or unwinds.
  Built-ins push records too, and so does an external call whose own or whose parameters' attributes
  restrict it; an intrinsic call, which is no activation, pushes none.
- *Rights.* `memory(...)` gives each kind of location a _right_, `none`, `read`, `write` or
  `readwrite`: `argmem`, memory reached through pointers based on the function's arguments;
  `inaccessiblemem`, memory the module cannot reach; `errnomem`, `errno`; and the _default kind_,
  every other location.
-  *Shadow.* A pointer argument whose parameter carries a limit or `dead_on_*` gets a _shadow_ in
  the activation's record ({name LLVM2Lean.IR.ParamShadow}`ParamShadow`): the parameter's attributes
  and what the call has done through the argument and around it, the `noalias` ledger, the
  `initializes` marks and the bytes written under `dead_on_*`.
-  *Root.* A pointer derived from such an argument carries a _root_ naming it, inherited through
  computations, stores and loads: it is how the semantics follows LangRef's "based on"
  ({ref "pointers-roots-what-a-pointer-is-based-on"}[Roots: what a pointer is based on]). A root
  outlives the call, so it also carries what `captures` lets survive; an `inrange` bound of a
  `getelementptr` makes one too.
- *Configurations.* The default configuration, `SemCfg.exact`, written `{}`
  ({ref "semantics-the-machine"}[The machine]), checks `noalias`; the relaxed configuration,
  `SemCfg.relaxed`, does not, and differs in nothing else
  ({ref "attributes-noalias-as-a-caller-assumption"}[`noalias` as a caller assumption]).

# Where attributes are checked
%%%
tag := "attributes-where-attributes-are-checked"
%%%

Every attribute that LLVM2Lean checks during a step falls into one of seven kinds, and the kind
decides where it is checked and what breaking it gives. Without the sorting the rules look
arbitrary: `nonnull` makes a null argument poison while `noundef` makes a poison argument UB,
`readonly` is judged inside the callee, and an ABI difference answers `unsupported`.

:::table +header
*
  * kind
  * attributes
  * checked
  * a violation gives
  * explained in
*
  * value checks
  * `nonnull`, `align`, `range`, `nofpclass`; `noundef`, `dereferenceable`,
    `dereferenceable_or_null`, `returned`; at a call, `byval`, `sret`, `writable`
  * on the value that crosses a call
  * poison for the first four; UB for the others, or `unsupported` where the semantics cannot
    decide
  * {ref "attributes-value-checks"}[Value checks];
    {ref "attributes-pointer-parameters-that-own-memory"}[Pointer parameters that own memory]
*
  * limits on the callee
  * `memory(...)`, `nofree`, `nosync`, `nounwind`, `noreturn`, `norecurse`
  * on every access while the function runs, its callees' included; at its entry and exit for
    the last three
  * UB, or `unsupported` where the semantics cannot decide; poison for a read before the write
    under a write-only right
  * {ref "attributes-limits-on-the-callee"}[Limits on the callee];
    {ref "attributes-the-effect-check"}[The effect check]
*
  * limits through a parameter
  * `readonly`, `writeonly`, `readnone`, `nofree`, `initializes`
  * on every access through a pointer based on the parameter, while the function runs
  * UB, or poison for some reads
  * {ref "attributes-the-effect-check"}[The effect check];
    {ref "attributes-the-initializes-attribute"}[The `initializes` attribute]
*
  * rights withdrawn
  * `noalias`, `captures`
  * on accesses during the call (`noalias`) or after it (`captures`); on reads of the address and
    the return during it (`captures`)
  * UB; `unsupported` for a read of an address kept private
  * {ref "attributes-noalias"}[`noalias`]; {ref "attributes-the-effect-check"}[The effect check];
    {ref "pointers-address-capture-on-definitions"}[Address capture]
*
  * object pinned
  * `nofreeobj`
  * on every free while the function runs
  * UB
  * {ref "attributes-nofree-and-nofreeobj"}[`nofree` and `nofreeobj`]
*
  * memory given up at exit
  * `dead_on_unwind`, `dead_on_return`
  * when the callee unwinds or returns
  * the bytes written through the argument become poison
  * {ref "attributes-deadonunwind-and-deadonreturn"}[`dead_on_unwind` and `dead_on_return`]
*
  * agreement at the call
  * the ABI attributes
  * by comparing the call site with the callee
  * `unsupported`
  * {ref "attributes-abi-attributes-agree-at-a-call"}[ABI attributes agree at a call]
:::

`nofree` appears twice, on a function for every free the call makes, on a parameter for the frees
through one argument. Outside the seven kinds are `mustprogress` and `willreturn`, judged on whole
runs ({ref "attributes-mustprogress-and-willreturn"}[`mustprogress` and `willreturn`]); a
declaration's attributes, which bound the environment
({ref "attributes-environment-steps-judged-by-live-activations"}[Environment steps]); operand
bundles ({ref "attributes-operand-bundles"}[Operand bundles]); dropped attributes
({ref "attributes-attributes-without-effect-on-runs"}[Attributes without effect on runs]).

The syntax keeps a function's attributes in {name LLVM2Lean.IR.FnAttrs}`FnAttrs` and a parameter's
or result's in {name LLVM2Lean.IR.ParamAttrs}`ParamAttrs`, on the callee and on the call site; how
the two sides combine is in {ref "attributes-call-site-attributes"}[Call site attributes].

*A call, step by step.* At the call: a difference between the two sides in `byval` or `sret`; each
argument's value check, with the checks that `byval`, `sret` and `writable` make (the copy's read,
the result's place, the store-back) and the store-backs' write checks; the other ABI differences and
the call-site attributes the activation's record cannot hold (`unsupported`); the `byval` copies and
the store-backs. On entry to a defined function: its parameters' check against its own attributes,
`norecurse`, the push of the activation's record. At its `ret`: the result's check against its own
return attributes, and `noreturn`; on an unwind, `nounwind`. On the way out, `dead_on_*` and
`initializes` poison the arguments' memory, a result based on a parameter whose `captures` keeps
its address private is UB, and the record is popped. Back in the caller: a
call-site `noreturn`; the copies end, or a call-site `dead_on_*` poisons what its `writable` stored
back; the result's combined check runs; a `noalias` result and `returned` are judged.

```lean -show
namespace LLVM2LeanManual.AttributesChapter
open LLVM2Lean LLVM2Lean.IR LLVM2Lean.Frontend

/-- How a run of `main` ends, at the zero oracle, in the default configuration. -/
def mainEnds (src : String) (cfg : SemCfg := {}) : String :=
  match elaborateText src with
  | .error e => s!"refused: {e}"
  | .ok m =>
    match m.wf with
    | .error e => s!"refused: {e}"
    | .ok () =>
      match m.funcs.findIdx? (·.name == "main") with
      | none => "no main"
      | some f =>
        match runAt cfg m f [] with
        | .ret _ (.ok (.ret (.int 32 (.val x))), _) => s!"returns {x.toInt}"
        | .ret _ (.ok _, _) => "returns another value"
        | .ret _ (.error (.ub why), _) => s!"undefined behaviour: {why}"
        | .ret _ (.error (.unsupported what), _) => s!"unsupported: {what}"
        | .ret _ (.error _, _) => "another outcome"
        | .div _ => "diverges"
```

# Value checks
%%%
tag := "attributes-value-checks"
%%%

A value that crosses a call is judged by one check against every attribute list that applies to it,
{name LLVM2Lean.IR.checkAttrsAll}`checkAttrsAll`: at a call's argument, the call site's list and the
callee's; at its result, the callee's return attributes, the call site's and the call's `!range`
metadata. The value passed on is the one the check returns, with the poison it made.

A one-list form judges a definition's parameters on entry, the value of a `ret`, and the arguments
and result of an external call ({ref "calls-external-calls-are-environment-frames"}[External
calls]). So a definition's parameters are checked at the call and again on entry, which covers a
function that no defined caller called.

The check runs in a fixed order, over all the lists at once:

1. the poison conditions of every list: an empty `range`, `range(iN 0, 0)`, which no value
   satisfies; `nofpclass`; then `range`, `nonnull` and `align`;
2. at a call's result, the poison condition of the call's `!range`;
3. `noundef` from any list: a value that holds poison is UB, and so is a poison pointer that
   `dereferenceable` needs, since LangRef makes `dereferenceable` imply `noundef`;
4. `dereferenceable` and `dereferenceable_or_null`, at the largest size any list gives.

The order lets poison made under one list meet `noundef` from another: judged list after list, a
callee's `noundef` checked before the call site's `nonnull` would accept a null pointer not yet
poison, though LangRef applies both. The value passed on is the checked one for the same reason: a
callee that LLVM compiles assuming its parameter is not null receives the poison that `nonnull`
made.

*Example.* The chapter's examples run `main` with a hidden helper, `mainEnds src cfg`: it elaborates
and checks the text `src`, runs `main` at the zero oracles in the configuration `cfg`, `{}` unless
given, and prints how the run ends: `returns n`, `undefined behaviour: why` or `unsupported: what`;
`refused: why` when the front end rejects the text, and a short phrase for any other end. In this
program, `@f` promises a pointer that is not null and not poison, and `main` passes `null`:

```lean
def nonnullUb : String := "
define i32 @f(ptr nonnull noundef %p) {
  ret i32 1
}
define i32 @main() {
  %r = call i32 @f(ptr null)
  ret i32 %r
}"
```

`nonnull` makes the argument poison, and `noundef` makes that poison UB; without `noundef`, `@f`
gets a poison argument it never uses, and the program returns 1:

```lean
/-- info: "undefined behaviour: argument 0 violates noundef" -/
#guard_msgs in #eval mainEnds nonnullUb
#guard mainEnds (nonnullUb.replace " noundef" "") == "returns 1"
```

What to notice: neither attribute alone makes the call undefined; one check, poison first, does.

*`dereferenceable` implies an access.* LangRef says that a pointer under `dereferenceable(n)` "can
be loaded from speculatively without a risk of trapping", and states no consequence for one that
cannot. LLVM2Lean reads the attribute as a read of the first `n` bytes made by the call, checked
against the block's bounds and lifetime but against no activation's rights, so the attribute on
bytes that are not dereferenceable is UB at the boundary. The reason is LLVM's use of it: its
optimiser may load through the pointer earlier than the program would, and an unreadable pointer
would then fault where the source program did not. On a nonzero address without provenance, the
check finds the UB of a range that wraps, the UB of an address that blocks of the module contain
though none that holds it was exposed, and, on the exposed block the address resolves to, if any,
the UB of its bytes; then it answers `unsupported`, at a call's argument after the call's other
checks, since the pointer stays without provenance
({ref "pointers-resolving-a-pointer-made-from-an-integer"}[Resolving a pointer made from an
integer]).

## A call's result: one combined check
%%%
tag := "attributes-a-calls-result-one-combined-check"
%%%

The three sources of a call's result are checked together, in the caller
({name LLVM2Lean.IR.callResult}`callResult`). Checked one after the other, a call site's `range` or
the call's `!range` could make the result poison after the callee's `noundef` had passed it. LangRef
gives `!range` its poison ("'`range`' Metadata") and `noundef` its UB ("Parameter Attributes"); the
semantics takes the two sentences together to make such a call undefined, a reading. llubi, LLVM's
reference interpreter, applies `!range` after `noundef` and accepts the
call ({ref "fidelity-llubi-as-the-reference-oracle"}[llubi]).

*`returned`.* LangRef marks a parameter `returned` when "the function always returns the argument as
its return value", and adds that it "is not checked or enforced when generating the callee", with no
consequence for a function that breaks it. Callers rely on it: InstCombine, LLVM's pass that
simplifies instructions in place, replaces the call's result by the argument. So a result other than
the `returned` argument is UB in the caller, after the result's checks, and `unsupported` where no
defined caller remains to rely on it: at the return of the entry function, of a thread's start
routine or of a kernel, or of a callback to the environment
({ref "readings-a-result-other-than-the-returned-argument"}[A result other than the `returned`
argument]).

*Value metadata on a call.* `!nonnull`, `!align`, `!noundef` and `!nofpclass` are metadata of a
`load` ({ref "memory-access-metadata-on-a-load"}[Metadata on a load]), refused on a call
({ref "metadata-what-the-semantics-reads-of-metadata"}[What the semantics reads of metadata]).

# Limits on the callee
%%%
tag := "attributes-limits-on-the-callee"
%%%

LangRef states many promises over the whole time a function runs: `memory(...)` limits the memory it
accesses, `nofree` the allocations it frees, `readonly` the writes through a parameter. What a
function does includes what its callees do, unseen at the boundary, so such a limit lives in the
activation's record for as long as it holds.

A pointer argument gets a shadow when its parameter carries `readonly`, `writeonly`, `readnone`,
`nofree`, `nofreeobj`, a `captures` narrower than `all`, `initializes` or a checked `noalias`, each
of which judges what is done through that argument, or `dead_on_*`, whose shadow records the bytes
written through it. Every pointer argument with provenance gets one
when `memory(...)` gives `argmem` other rights than the default kind, since telling argument memory
from the rest needs to know what a pointer is based on; and, when an argument points to the running
thread's `errno` object, when it gives `argmem` a right beyond `errnomem`'s, since an access to the
object through an argument counts under both. Without such an argument no access based on one
reaches the object, so `errnomem` decides no root.

While the activation is live, its record judges every access its thread makes, by the function, its
callees or the built-ins they call: each access asks the record of every live activation on the
thread's stack ({ref "attributes-the-effect-check"}[The effect check]), so a limit binds the callees
as LangRef's "the function" does.

An argument gets a root only when it gets a shadow, and an `inrange` bound makes one too. A run that
made no root, whose activations' records leave every kind of memory open and which no other thread's
limits reach, takes the effect check's fast path
({name LLVM2Lean.IR.StG.accessFree}`StG.accessFree`): it spends no time on attributes it does not
use.

## Environment steps judged by live activations
%%%
tag := "attributes-environment-steps-judged-by-live-activations"
%%%

A call to a function that the module only declares, other than an intrinsic, runs as an _environment
frame_ of FVM ({ref "effects-layer-environment-frames" (remote := "fvm")}[FVM's environment
frames]). A built-in's or a C++ runtime function's frame runs the semantics' own rules; for any
other declaration but another C library name, which is `unsupported`, the environment oracle chooses
the steps: what the function writes, frees, returns, or which function of the module it calls back.
Each is an _environment step_ ({ref "calls-external-calls-are-environment-frames"}[External calls
are environment frames]). The declaration's own limits, its `memory(...)`, `nounwind`, `noreturn`,
`nofree`, `nosync`, and its parameters' `readonly`, `writeonly`, `readnone`, `captures`, `nofree`
and `nofreeobj`, remove the actions that would break them. The environment, whose code is not there
to read, is then the callee most likely to break the module's limits.

So each environment step is judged after it is taken, against every live activation's record, other
threads' included ({name LLVM2Lean.IR.checkEnvStep}`checkEnvStep`): its writes on the bytes it
changed, its frees on the blocks it freed. Its reads leave no trace, so every live block that it may
read is judged as if read whole.

The step does not reveal the pointer it went through, and under `readonly` or `noalias` the pointer
matters: a write through a pointer based on a `readonly` parameter is UB, the same write through
another pointer to the block is not. The semantics keeps the pointers that reached the environment,
with their roots, in two sorts. The environment _surely holds_ a pointer that a live external call
received as an argument, one it loads at this step from a block the step may read, one standing for
a block it can name, and, at a step whose `inaccessiblemem` right reads, one that an earlier step
allowed to write that memory surely got, which some environment keeps there and loads back. It
_might hold_ any other: one it received in an earlier step or call and may have kept nowhere it
can load again, one it got through a parameter that forbids
the access, one it produced
({ref "calls-the-environments-approximate-root-sets"}[The environment's approximate root sets]).

A step is UB when a surely held pointer makes it so: some environment that the declarations allow
then breaks the rule through that pointer. When only a pointer it might hold would break a rule,
calling the step UB would rest on the semantics' approximation rather than on LangRef, so the step
answers `unsupported`, after any UB the sure pointers decide. Through a copy whose `captures`
rights have ended, kept or handed back to it as an argument, the environment makes no access they
withdrew ({ref "attributes-the-effect-check"}[The effect check]); a write or a free that only such
a copy would allow is one no legal environment makes, and is `unsupported`.

*Example.* `@f(ptr readonly %p)` stores `%p` into a global `@G`, then calls an unrelated external
`@ext()`; `main` passes a pointer to its `alloca`. `@G` has external linkage, so the environment can
name it and load `%p` from it: a pointer it surely holds. An environment that writes the `alloca`'s
block during `@ext` may have written through it, so the step breaks `readonly` and is UB. If `@G`
holds instead a second argument `%q` to the same block, not based on `%p`, the same write is
defined. What to notice: the environment is judged by the pointers it may use.

On a declaration, `nocallback` forbids callbacks, not accesses
({ref "calls-callbacks-within-the-declared-attributes"}[Callbacks within the declared attributes]);
on a definition LangRef gives it no effect.

## `noreturn`, `nounwind` and `norecurse`
%%%
tag := "attributes-noreturn-nounwind-and-norecurse"
%%%

Three function attributes promise how a call ends or begins, and are judged at a frame's edges.
Returning from a `noreturn` function or call is UB, as LangRef says, and so is unwinding out of a
`nounwind` one. On a declaration they remove the environment's actions to return or to unwind.

Entering a function that is already active is UB when a `norecurse` function lies on the call stack
between its outermost activation and the top ({name LLVM2Lean.IR.enterActive}`enterActive`): if `@g`
is `norecurse`, and `@f` calls `@g`, which calls `@f`, the second entry of `@f` is UB. LangRef only
says that such a function "never occurs inside a cycle in the dynamic call graph", but LLVM relies
on it. A cycle that no single call stack holds runs defined. Closed over time (`@f` calls `@g` and
returns, later `@g` calls `@f`), neither GlobalOpt nor the Attributor acts on its run, and the
semantics defines it
({ref "readings-norecurse-cycles-on-the-call-stack"}[`norecurse` cycles on the call stack]). Two
activations at once on two threads close no cycle as LangRef reads it, but GlobalOpt's local can
tell them apart, and a read where it would is `unsupported`
({ref "threads-a-global-read-across-overlapping-activations"}[A global read across overlapping
activations]).

A call-site `norecurse` on a call to a definition without it is `unsupported`: it would make this
one activation `norecurse`, while the check reads a list of active functions, not of calls, and
dropping it would make the program more defined.

## `nofree` and `nofreeobj`
%%%
tag := "attributes-nofree-and-nofreeobj"
%%%

A `nofree` function frees no allocation that existed when it was entered, on any path that frees:
`free`, `delete`, `realloc`, the C++ runtime's release of an exception, the environment's frees.
LangRef gives a broken function `nofree` no consequence; LLVM relies on it, and the semantics makes
such a free UB, after the free's own checks
({ref "readings-frees-only-a-functions-nofree-forbids"}[Frees only a function's `nofree` forbids]).

Two frees are `unsupported` instead. With several threads, "existed when it was entered" means
before the entry in the happens-before order, which a heap that runs threads cannot always tell for
another thread's block ({ref "threads-nofree-when-a-blocks-age-is-undecided"}[`nofree` when a
block's age is undecided]). And the stack that `pthread_exit` frees: the reading that makes a heap
free UB is not extended to it.

A `nofree` parameter forbids freeing through a pointer based on it; `nofreeobj` pins the argument's
object for the call, whatever the pointer and the thread.

Ending a block is not freeing it: a memory frame's pop, the end of a `byval` copy and
`llvm.lifetime.end` leave a block dead, which LangRef calls being "marked as dead again"
("'`llvm.lifetime.start`' Intrinsic"), not a free. Only `pthread_exit` frees a stack.

## Attributes the semantics does not judge
%%%
tag := "attributes-attributes-the-semantics-does-not-judge"
%%%

Some promises cannot be checked by any step of a run. `speculatable` says that a function has no
effect besides its result and no UB, and LangRef warns that if it is false, "the undefined behavior
may be observed even if the call site is dead code". Code that never runs cannot be checked, so
entering a `speculatable` definition answers `unsupported`, and so does a call-site `speculatable`
on an intrinsic that LLVM's table marks speculatable, after the intrinsic has run. On any other
callee without it, a call-site `speculatable` breaks a rule of LLVM's verifier, and the front end
refuses it. On a declaration it has no effect: the environment keeps behaviours it would exclude,
which hides no UB.

Other promises have no place in the activation's record when a call site makes them. A call hands
its function attributes to the callee, not its argument attributes, and the shadows come from the
callee's own parameters, so a call site's `readonly`, `writeonly`, `readnone`, `nofree`,
`nofreeobj`, `initializes`, or a `captures` that limits provenance, has nothing to join. Dropping it
would make the program more defined, so the call is `unsupported`, after every check of its
arguments ({ref "semantics-refusals-come-after-decided-ub"}[Refusals come after decided UB]).

A call-site `captures` that limits only the address is `unsupported` on a call to a definition and
accepted on a call to a declaration: the environment's answers do not depend on the addresses it is
given, so no external call can show such a capture.

*Allocator attributes on definitions.* `allocsize`, `allockind`, `allocptr` and
`nocreateundeforpoison` describe an allocation function: its result's size and kind, the argument it
reallocates or frees, a result free of poison. On a definition they are obligations that the
semantics would have to check at its return and does not, so the front end refuses them on
definitions, calls to definitions and indirect calls
({ref "front-end-refused-where-the-semantics-cannot-be-exact"}[Refused where the semantics cannot be
exact]).

On a declaration, `allocsize`, `allockind` and `nocreateundeforpoison` bound what the environment
may return; `allocptr` is dropped, as it matters only to the next two kinds. A non-null result of an
`allockind("realloc")` function is `unsupported`, since it keeps and invalidates its argument's
contents, which memory does not model; so is the return of an `allockind("free")` function given a
non-null pointer, since the front end does not keep which argument is freed; and so is a poison
result of a `nocreateundeforpoison` function given no poison. `allocalign`, which marks the
argument that gives a non-null result's alignment, is refused everywhere: the environment's results
do not honour it, and no definition's return is checked against it.

## The zeroed variant of an allocator
%%%
tag := "attributes-the-zeroed-variant-of-an-allocator"
%%%

`"alloc-variant-zeroed"="V"` is accepted on a function and on a call site, and dropped under a named
assumption. It names a function `V` that LangRef calls "equivalent to an allocator function, but
returns zeroed memory" (LangRef `c46feed:2168-2171`). LLVM's dead-store elimination
reads it: a direct call that carries it, as a call-site or a callee attribute, of a function other
than the C library's `malloc`, followed by a `memset` of zeros of as many bytes as the call's first
argument, becomes a call of `V` on the same arguments and calling convention (`tryFoldIntoCalloc`,
`DeadStoreElimination.cpp:2267-2352` at `llvmorg-23.1.6`). The semantics runs the original call
and the `memset`. The two agree when `V` behaves as the callee followed by zeroing what it returns.
That is the contract of Rust's `GlobalAlloc::alloc_zeroed`, the attribute's main producer:
"Behaves like `alloc`, but also ensures that the contents are set to zero before being returned".
`llvm2lean-run --assumptions` lists that fact as `alloc-variant-zeroed`, with the variants the
module names ({ref "limits-assumptions-about-the-environment"}[Assumptions about the
environment]).

A module that defines `V`, as a function body, an alias or an ifunc, or that names a variable so,
is refused. LLVM finds `V` by name among the module's global values, so its output would run the
module's own code in place of the call and the `memset`, and the semantics does not check that code
against them.

LLVM's verifier also rules on the attribute, and the front end rejects the same modules as invalid
IR: an empty value, and a function of the module under the name that lacks the site's
`"alloc-family"`, `allockind("zeroed")`, the site's function type or, on a function, its calling
convention.

# The effect check
%%%
tag := "attributes-the-effect-check"
%%%

Every access of the module's code and of the built-ins goes through one function, the _effect check_
({name LLVM2Lean.IR.checkEffect}`checkEffect`): a `load` or `store`, a memory intrinsic, a built-in
reading a C string, a `byval` copy's read, a `writable` store-back. The environment's steps follow
the same rules. One function is what makes the limits hold: no access of the program goes around
them; the implied read of `dereferenceable`, and the copy for a callee that may not read it, are not
accesses of the caller's. It asks, in this order, which fixes the rule a run reports when several
break:

1. the records of other threads' live activations, through their `noalias` parameters
   ({ref "attributes-attributes-across-threads"}[Attributes across threads]);
2. the roots of the pointer: an `inrange` bound, a `captures` whose call has ended;
3.  the rights of every live activation's record, by the kind of the location: `argmem` when the
   pointer is based on one of the activation's arguments, the default kind otherwise
   ({name LLVM2Lean.IR.Act.forbids}`Act.forbids`);
4. the shadows: `readnone`, `readonly` and `initializes` for a pointer based on the parameter,
   `noalias` for any access to its block;
5. for a write, a note of the bytes written, for
   {ref "attributes-reads-before-the-write-are-poison"}[Reads before the write are poison].

*`captures`.* `captures(...)` says what a callee may keep of a pointer argument after the call. The
argument's root outlives the call, so a copy the callee kept, in a global say, is judged against
what the attribute let survive, while the caller's own pointer keeps its rights
({ref "pointers-capture"}[Capture]). The environment stands for legal code, so it never makes
through such a copy an access its rights no longer allow: LangRef makes that access the UB, not
storing the copy ("Pointer Capture").

An activation's limits do not cover the stack blocks its thread made since it began, for any access,
nor a constant or a function's code for a read. LangRef gives the reason: "it is always valid to
read and write allocas, and to read global constants, even if `memory(none)` is used, as these
effects are not externally observable" ("Function Attributes", `memory`). Whether another
thread's stack block is exempt is not decided in the step: an access that only the exemption allows
is `unsupported` ({ref "threads-a-calls-own-allocas-across-threads"}[A call's own allocas across
threads]).

`inaccessiblemem` holds no block of the module, nor does `errnomem` outside a linked program; their
rights judge the environment and the built-ins. In a linked program, `errnomem` is the right on the
running thread's `errno` object, and judges every access to it, the module's own included
({ref "library-attributes-on-built-in-library-functions"}[Attributes on built-in library
functions]). A volatile access, which may reach inaccessible memory, is `unsupported` while a live activation's
`memory(...)` forbids writing it ({ref "memory-volatile-accesses"}[Volatile accesses]). The front
end drops `target_mem0` and `target_mem1`, target-specific state that no block holds. Unlike
`inaccessiblemem`, an external call that may access that state is not judged against a `memory(...)`
that excludes it, so a run where such a call breaks the caller's `memory(...)` is defined here.

*A read under `none`.* A read that only a right `none` forbids is UB, decided last: LLVM's EarlyCSE
and GVN, passes that remove redundant loads and computations, reuse such a function's result across
a store it would have read ({ref "readings-reads-under-a-memory-right-none"}[Reads under a
`memory(...)` right `none`]).

*An access of no byte* is judged as a sized one, so a right that forbids it makes it UB, where the
exact verdict is defined: it reads and writes nothing, no pass can act on it, and llubi models no
`memory(...)` (pinned by `zeroMemNone`, `LLVM2Lean/Tests/IR/Sem/Pairs/KnownGaps.lean`).

*`readonly` and `readnone` parameters.* A store through a pointer based on a `readonly` parameter is
UB while its activation is live, and so is any access through one based on a `readnone` parameter
({name LLVM2Lean.IR.ParamShadow.access}`ParamShadow.access`), as LangRef says. Such a pointer keeps
its root when a callee derives it or memory holds it.

## Reads before the write are poison
%%%
tag := "attributes-reads-before-the-write-are-poison"
%%%

A function under a write-only right, `memory(write)` or `argmem: write`, may still read the memory
it writes, and LangRef says what such a read gives: "Reading the location prior to writing it
results in a poison value", while "Only writes to the location are observable outside the function
call" ("Function Attributes", `memory`). A `writeonly` parameter is "understood in the same way".
LLVM2Lean takes both sentences literally: a read of a byte that no write has reached since the
activation began reads poison, for that read only ({name LLVM2Lean.IR.unreadBytes}`unreadBytes`),
and memory keeps the byte. A copy of such bytes, by `memcpy` for instance, writes the poison it
read. Poisoning memory instead would change what the caller reads after the call, against the second
sentence.

*Example.* In this program, `@f` may only write, but it reads the global `@g` and returns what it
read; `main` branches on the result:

```lean
def writeOnlyUb : String := "
@g = global i32 7
define i32 @f() memory(write) {
  %v = load i32, ptr @g
  ret i32 %v
}
define i32 @main() {
  %v = call i32 @f()
  %c = icmp eq i32 %v, 7
  br i1 %c, label %y, label %n
y:
  ret i32 1
n:
  ret i32 0
}"
```

The load in `@f` reads poison, and the branch on it is UB; if `main` branches instead on a load of
`@g` of its own, after the call, it reads 7:

```lean
/-- info: "undefined behaviour: br on poison" -/
#guard_msgs in #eval mainEnds writeOnlyUb
#guard mainEnds (writeOnlyUb.replace "%c = icmp eq i32 %v, 7"
  "%w = load i32, ptr @g\n  %c = icmp eq i32 %w, 7") == "returns 1"
```

What to notice: the poison is in the read, not in memory.

# `noalias`
%%%
tag := "attributes-noalias"
%%%

LangRef's `noalias` says that "memory locations accessed via pointer values based on the argument or
return value are not also accessed, during the execution of the function, via pointer values not
based on the argument or return value", for the locations "modified, by any means, during the
execution of the function"; any other access is UB ("Parameter Attributes").

LLVM's optimiser relies on it. In the following program, `@f` stores 7 through `%p`, 9 through `%q`,
then reads through `%p`, and `main` passes the same `alloca` twice. Run as written, it returns 9.
LLVM 23.1.6's `opt -O2` forwards the first store to the load, since `%q` may not reach what `%p`
modifies, and the optimised program returns 7:

```lean
def noaliasSrc : String := "
define i32 @f(ptr noalias %p, ptr %q) {
  store i32 7, ptr %p
  store i32 9, ptr %q
  %v = load i32, ptr %p
  ret i32 %v
}
define i32 @main() {
  %a = alloca i32
  %r = call i32 @f(ptr %a, ptr %a)
  ret i32 %r
}"
```

A semantics without the check proves that this program returns 9, which its compiled form does not.
In the default configuration, each `noalias` parameter of a definition keeps a ledger in its shadow,
byte by byte: accessed through the parameter, accessed not through it, modified. A byte modified
during the call and accessed both ways is UB, whichever access comes last, the environment's
included:

```lean
/--
info: "undefined behaviour: noalias: a byte modified and accessed both through the parameter
and not"
-/
#guard_msgs (whitespace := lax) in #eval mainEnds noaliasSrc
#guard mainEnds noaliasSrc SemCfg.relaxed == "returns 9"
```

A module none of whose definitions has a `noalias` parameter has the same sequential semantics in
both configurations ({name LLVM2Lean.IR.sem_withNoalias}`sem_withNoalias`), so a proof made in
either holds in the other ({ref "progress-the-safety-claims"}[Termination and progress, "The safety
claims"]).

*`noalias` results.* On a result, `noalias` says that the function "acts like a system memory
allocation function", returning storage disjoint from anything the caller can reach. On a
declaration, or at a call site of one the environment runs, the environment's result is then null
or a fresh block ({ref "calls-values-the-environment-hands-back"}[Values the environment hands
back]). At a call site of a built-in that makes no new block, such as `strcpy`, which returns its
destination, a non-null result is `unsupported`. On a
definition LangRef states no consequence for breaking it, and every non-null result is
`unsupported`, judged by the caller after its checks of the result. LLVM relies on the claim, and a
result into storage the caller knows (a global, an `alloca`, a `byval` copy of a pending call, a
heap block made before the call) breaks it, but an arena allocator's result points into older
storage too, so the release does not tell the two apart. A heap
block the callee made may be the promised new block, and telling it from one the callee published
where the caller reaches it needs a walk of that memory, which the state does not keep
({ref "readings-noalias-results-into-storage-the-caller-knows"}[Known storage];
{ref "readings-other-noalias-results"}[Other `noalias` results]).

On a call's argument, `noalias` has nothing to join, for the reason of
{ref "attributes-attributes-the-semantics-does-not-judge"}[Attributes the semantics does not judge],
and the front end refuses the module.

## `noalias` as a caller assumption
%%%
tag := "attributes-noalias-as-a-caller-assumption"
%%%

The relaxed configuration ({name LLVM2Lean.IR.SemCfg.relaxed}`SemCfg.relaxed`) keeps no ledger: a
call that breaks `noalias` runs on as if the attribute were absent, and that every caller keeps the
promise is left to the user, as an assumption. Checking is the default because a claim made without
it may hold of a call that LLVM's optimiser compiles otherwise, as in the previous example.

Refusing `noalias` instead would refuse ordinary C++. Clang marks every `sret` parameter `noalias`,
even at `-O0`: a function returning a structure of three `long`s takes `ptr dead_on_unwind noalias
writable sret(%struct.S) align 8` for its result.

The interpreter's default run checks `noalias`; `--relaxed` runs the relaxed configuration and also
drops the alias metadata without judging it ({ref "fidelity-the-interpreter"}[The interpreter]). The
differential tests add `--relaxed` only for a module carrying alias metadata that declares a
thread-library function ({ref "threads-the-machine-as-a-pool-program"}[the thread tests]), which the
default run answers `unsupported`, as it judges such metadata for one thread only
({ref "fidelity-the-differential-test"}[The differential test]).

Checking has two costs. The program logic, the rules by which programs are proved
({ref "program-logic"}[Program logic]), assumes that a callee leaves the live activations' records
unchanged, while every access during a checked `noalias` call updates that call's ledger. So a call
to a callee whose arguments get shadows, made while a checked `noalias` parameter is live, is out of
its reach; every C++ function returning a class by value has one, its `sret`. And a GPU thread with
a checked `noalias` parameter is `unsupported` at its entry: launched threads run without the
registry of each other's activations' records, so nothing would judge their accesses against each
other's ledgers.

# Pointer parameters that own memory
%%%
tag := "attributes-pointer-parameters-that-own-memory"
%%%

Some parameter attributes hand the callee memory that the caller provides: a copy of the caller's
object (`byval`), a place for the result (`sret`, `writable`), bytes that the callee must write
(`initializes`), bytes that are dead once the call ends (`dead_on_unwind`, `dead_on_return`). Each
is checked at the call, at the callee's exit, or on the accesses in between.

## `byval` copies
%%%
tag := "attributes-byval-copies"
%%%

A `byval` argument passes an object by value through a pointer: LangRef says that "a hidden copy of
the pointee is made between the caller and the callee", and that "the copy is considered to belong
to the caller not the callee" ("Parameter Attributes", `byval`). So the caller reads the source when
its argument is checked, a read the live activations' records judge, and bytes the read sees as
poison are poison in the copy. The copy is placed in a fresh block once every argument is checked
({name LLVM2Lean.IR.makeCopies}`makeCopies`; {ref "calls-a-calls-arguments-in-three-passes"}[A
call's arguments in three passes]), and ends dead, without a free, when the call returns or unwinds.

A callee whose `byval` parameter is `readnone` receives a copy of poison bytes, since it may not
read them. So does one whose parameter is `writeonly`, since it would read them as poison before
writing them.

*`byval` types of one allocation size.* The call site and the callee each state a type with `byval`,
which LangRef says "is only used for its allocation size and alignment (if there is no explicit
align attribute)". So two types of one allocation size give the same copy, and the call is defined.
A `byval` without `align` is `unsupported` at the call: LangRef then leaves the copy's alignment to
the target, which the semantics does not model.

*`byval` copies only the caller's rights forbid.* A `byval` copy that only the caller's rights
forbid is `unsupported`: the copy's read belongs to the caller, but LangRef does not say whether the
caller's `memory(...)` covers this hidden read, and LLVM does not count it among the caller's
accesses. So a read of the source that only a `memory(...)` right or a `readnone` root forbids
answers `unsupported` ({name LLVM2Lean.IR.byvalForbidden}`byvalForbidden`), while one that the
source block, another thread's `noalias`, an ended `captures` or a `noalias` shadow forbids is UB:
those rules hold whoever reads.

## `sret` and `writable` arguments
%%%
tag := "attributes-sret-and-writable-arguments"
%%%

`sret(T)` marks the address where the callee writes its result, and LangRef asks the caller to
guarantee that "loads and stores to the structure may be assumed by the callee not to trap and to be
properly aligned" ("Parameter Attributes", `sret`). The semantics checks at the call that `T`'s
allocation size of bytes can be stored there, at the argument's `align` or else `T`'s alignment; a
call that fails is UB.

`writable` says more: its dereferenceable bytes are, in LangRef's words, "loaded and stored back on
entry to the function", which licenses the compiler to "introduce spurious stores on entry". The
semantics makes that load and store at the call, as an access of the caller judged by the live
activations' records: a write they forbid is UB, and a read they forbid stores back poison. The
store-back is the write that LLVM may introduce, made visible to the checks.

## The `initializes` attribute
%%%
tag := "attributes-the-initializes-attribute"
%%%

`initializes((lo, hi), ...)` says that the function writes the listed bytes of its argument before
returning, and does not read them first. LangRef defines it by its effect on a run: a store marks
bytes as initialised; a load of an unmarked byte returns poison; a volatile or atomic write of one
is UB; at a normal return, the unmarked bytes are overwritten with `undef`, which reads as poison
here ({ref "readings-undef-read-as-poison"}[`undef` read as poison]).

LLVM2Lean follows that definition through the parameter's shadow. A plain store through a pointer
based on the parameter marks the bytes it writes. A read of an unmarked byte through such a pointer
is poison; memory keeps the byte, which a read through another pointer sees. An atomic or volatile
write of an unmarked byte through such a pointer is UB. A `cmpxchg` that reads one is `unsupported`:
it writes only if its comparison succeeds, and LangRef does not say whether comparing poison does.

*The exit write.* At a normal return the unmarked bytes become poison; an unwind changes nothing.
LangRef calls that poison a write, but does not say whether it is the function's access under
`memory(...)`, `readonly` or `readnone`, and LLVM 23.1.6's passes read it two ways: dead-store
elimination deletes a store before a call whose limits forbid writing the argument, which needs the
write, while InstCombine moves a load of the range across such a call, which needs none. So where
bytes are left to poison and a limit forbids writing the argument, the return is `unsupported`
({name LLVM2Lean.IR.StG.exitAt}`StG.exitAt`): a `memory(...)` right of an activation of the
running thread, the returning one or a caller, or a `readonly` or `readnone` parameter the pointer
is based on.

Elsewhere the poison is written, judged as a store through the argument
({name LLVM2Lean.IR.checkFinalize}`checkFinalize`): by another thread's live or ended `noalias`
call, by a caller's `noalias` parameter, by a caller's `initializes` and `dead_on_*` parameters,
which the write marks and joins, and by the pointer's roots. The callers' rights play no other part,
and the returning activation's other parameters' `noalias` does not judge it: dead-store
elimination uses the attribute only to remove the caller's earlier stores. llubi does not model
`initializes`. A return that leaves no unmarked byte in the block, or whose block is freed, writes
nothing and asks no limit.

On a declaration, the environment frame keeps the same shadow: its stores and its callbacks' through
the argument mark bytes, its callbacks' loads of unmarked bytes read poison, and its normal return
poisons the unmarked bytes, judged as a module function's return is, the declaration's `argmem`
right and the parameter's `readonly` or `readnone` among the limits. A store over an unmarked byte
that may or may not be based on the argument is `unsupported` from the environment, whose pointer is
unknown; from the module, through a pointer the environment produced, as in a callback, it marks
nothing: a deviation
({ref "readings-deviations-that-add-undefined-behaviour"}[Deviations]). On a call site the attribute
has nothing to join, and a built-in, whose behaviour is fixed, would leave the bytes it does not
write unchanged, where LangRef overwrites them: both are `unsupported`.

## `dead_on_unwind` and `dead_on_return`
%%%
tag := "attributes-deadonunwind-and-deadonreturn"
%%%

`dead_on_unwind` says that the caller does not read the argument's memory after the call unwinds,
and `dead_on_return` after it returns or unwinds. LangRef defines both as if "any memory written
through the pointer during the execution of the function is overwritten with a poison value", under
`dead_on_return(N)` "only writes within the specified range" ("Parameter Attributes"). The
parameter's shadow records the bytes written through a pointer based on the argument while the
activation runs, its callees' writes included, and the `writable` store-back, which LangRef counts
for `dead_on_unwind` ({name LLVM2Lean.IR.ParamShadow.wrote}`ParamShadow.wrote`). At the exit the
attribute names, those bytes become poison, within the `N` bytes; a caller reading a byte the
callee did not write reads its value. A `byval` copy is left alone.

Where a write may or may not go through the argument, through a pointer the environment produced,
the exit is `unsupported`, and so it is for an argument without provenance, whose writes carry no
root. Another thread's write through the argument during the call is `unsupported` where the
registry of live activations sees it ({ref "threads-activations-across-threads"}[Activations across
threads]), as the record is the calling thread's. Unlike the `initializes` exit write, the poison
is judged only by the activations another thread enters after it, never by a live or ended one, a
known gap ({ref "limits-known-gaps-pinned-by-tests"}[Known gaps pinned by tests]).

A call site splits the poison with its callee: the caller poisons what its own `writable` stored
back, within its attribute's extent, the callee's exit what was written through its parameter under
its own attribute, and a call-site extent beyond both is `unsupported`. So is a call of a built-in
or C++ runtime function with a `dead_on_*` parameter, whose writes no activation records. An
environment frame poisons the whole extent, which one environment the declaration allows may write
through the argument. Under a `readonly` or `readnone` parameter, or a `memory(...)` that forbids
writing `argmem`, it may write none, and poisons nothing.

# `mustprogress` and `willreturn`
%%%
tag := "attributes-mustprogress-and-willreturn"
%%%

`mustprogress` says that a function will "return, unwind, or interact with the environment in an
observable way", or the behaviour is undefined; `willreturn`, which implies it, that a call "comes
back and continues execution at a point in the existing call stack" ("Function Attributes"). A frame
owes progress when its function or its call site carries either attribute, and a `willreturn` frame
also owes a return, an unwind counting as one.

No single step shows that a run will never progress or come back. So the safety claim of a call
({ref "progress-the-safety-claims"}[Termination and progress, "The safety claims"]) also rules out,
at every oracle, a run that stays forever in a frame owing progress without an event that counts as
progress, and a run in which a `willreturn` frame never comes back, because the run goes on forever
or ends, by `exit` or a trap, while the frame is live
({ref "progress-violations-of-mustprogress-and-willreturn"}[Termination and progress, "Violations of
`mustprogress` and `willreturn`"]).

What counts as progress, and why calls to allocation functions do not, is in
{ref "progress-what-counts-as-progress"}[Termination and progress, "What counts as progress"] and
{ref "readings-allocation-calls-and-progress"}[Allocation calls and progress]. LangRef makes one
exception: "If a `mustprogress` function calls a function not marked `mustprogress`, and that
function never returns, the program is well-defined even if there isn't any other observable
progress". It reads two ways ({ref "readings-the-two-readings-of-the-mustprogress-carve-out"}[The
two readings of the `mustprogress` carve-out]), and LLVM infers `willreturn` past it
({ref "readings-willreturn-inferred-past-the-carve-out"}[`willreturn` inferred past the carve-out]).

# Attributes across threads
%%%
tag := "attributes-attributes-across-threads"
%%%

LangRef extends two limits to other threads in words: `noalias` "also applies to accesses from other
threads, unless they happen-before function entry, or function exit happens-before them", and
`nofreeobj`, whose free "must happen-before function entry or function exit must happen-before the
free". So an access is judged first against the records of other threads' live activations, through
their `noalias` parameters and the liveness of their `captures`; a free against their `nofreeobj`
and `noalias` parameters and, at their exit, their `nofree`; a read of an address against the
`captures` that keep it private ({ref "pointers-address-capture-on-definitions"}[Address capture]).
No other limit of theirs judges this thread.

`nosync` says that a function does not synchronise with another thread. An external call _may
synchronise_ when neither its declaration nor its call site carries `nosync` and its `memory(...)`
lets it access memory; one made while a live activation's record carries `nosync` is UB, since some
environment the declaration allows synchronises. Whether an atomic access or fence of the module
synchronises depends on what another thread does, which the step does not see, so one that may is
`unsupported` there when the module may run another thread
({ref "threads-the-machine-as-a-pool-program"}[the thread tests];
{ref "threads-activations-across-threads"}[Activations across threads]). So is a call of the thread
library that may synchronise, a mutex's lock or unlock, a condition variable's wait, signal or
broadcast, a C++ initialisation guard's acquire, release or abort, under its own `nosync` or a live
activation's ({ref "threads-the-thread-library"}[The thread library]). Both come after the step's
UB.

# Call site attributes
%%%
tag := "attributes-call-site-attributes"
%%%

A call may carry function, parameter and return attributes of its own. LangRef applies "the
intersection of their implied semantics" to a call site's and a callee's parameter attributes
("Parameter Attributes"), and computes a call's memory effects as "`CallSiteEffects &
(FunctionEffects | OperandBundleEffects)`" ("Function Attributes", `memory`), where bundles add
nothing here. The semantics reads the other function attributes the same way. A call site's function
attributes are met with the callee's ({name LLVM2Lean.IR.FnAttrs.meet}`FnAttrs.meet`): `memory(...)`
kind by kind, to the rights that both allow, and every other promise held when either side makes it.
Its parameter attributes join the callee's in the value check.

A call site therefore only adds limits, except that its `allocsize` and `"alloc-family"`, the family
of functions that may free the result, give way to the callee's; dropping the call site's only gives
the environment more results. A call-site attribute that the activation's record cannot hold makes
the call `unsupported`, and an intrinsic call pushes no record, so a `memory(...)`, `nofree` or
`speculatable` on one that the front end accepts is `unsupported`, after the intrinsic has run.

*Example.* In this program, `@f` carries no attribute and reads a global; the call in `main`
promises `memory(none)`:

```lean
def siteNoneUb : String := "
@g = global i32 7
define i32 @f() {
  %v = load i32, ptr @g
  ret i32 %v
}
define i32 @main() {
  %r = call i32 @f() memory(none)
  ret i32 %r
}"
```

The call site's right `none` is met with `@f`'s rights, and `@f`'s load breaks it:

```lean
/--
info: "undefined behaviour: memory(...): the function reads memory its memory(...) gives the
right none (LLVM reads such a function as reading nothing)"
-/
#guard_msgs (whitespace := lax) in #eval mainEnds siteNoneUb
#guard mainEnds (siteNoneUb.replace " memory(none)" "") == "returns 7"
```

What to notice: the UB is at a load inside `@f`, which has no attribute, because the record of
`@f`'s activation carries the call site's limit.

## ABI attributes agree at a call
%%%
tag := "attributes-abi-attributes-agree-at-a-call"
%%%

ABI attributes say how a value is passed: `zeroext` and `signext` extend a small integer, `inreg`
puts it in a register, `byval` and `sret` pass memory, and `nest`, `swiftself`, `swiftasync` and
`alignstack` serve calling conventions. LangRef requires them on both sides, "otherwise the behavior
may be undefined". The semantics compares them on each declared parameter and on the result
({name LLVM2Lean.IR.abiMismatch}`abiMismatch`): `byval` by presence, its type's allocation size and
its `align`; `sret` by presence and type; the others by presence, `alignstack` also by alignment. A
difference is `unsupported`, not UB, because LangRef says only "may be undefined": whether such a
call goes wrong depends on the target's calling convention, which the semantics does not model.

A difference in `byval` or `sret` themselves is answered before the arguments are evaluated, an
exception to the rule that decided UB comes first
({ref "semantics-refusals-come-after-decided-ub"}[Refusals come after decided UB]): the argument
checks would read the copy's source or the result's place at a size the two sides disagree on. Any
other difference, a `byval`'s `align` included, waits for those checks and the `writable`
store-backs, which may decide UB first.

An `sret` type compares as LLVM identifies types, a named structure by its name. The extra arguments
of a variadic call have no declared counterpart and are not compared; an intrinsic takes no ABI
attribute, so any on its call is a difference.

# Operand bundles
%%%
tag := "attributes-operand-bundles"
%%%

An operand bundle is a tagged list of values attached to a call, such as
`[ "align"(ptr %p, i64 16) ]`, which LangRef says is "like metadata, but dropping them is incorrect
and will change program semantics" ("Operand Bundles"). The semantics' call has no place for
bundles, so the front end refuses every bundle but `align`, `nonnull`, `ignore` and `cold` on
`llvm.assume`, by which a program states a fact it guarantees ({ref "intrinsics"}[Intrinsic
functions]). That includes a bundle on a call it would otherwise drop, such as a call of
`llvm.donothing`: dropping the call would drop the bundle.

On `llvm.assume`, the `align` and `nonnull` bundles are kept, each as a check of its fact, UB when
the fact is false; `ignore` and `cold`, which state nothing about values, are dropped. An
`llvm.assume` with bundles must have the condition `i1 true`, as LangRef requires, or the front end
refuses it.

## `llvm.assume` bundles with poison operands
%%%
tag := "attributes-llvmassume-bundles-with-poison-operands"
%%%

LangRef makes a violated assume bundle UB ("Assume Operand Bundles"), and its bundle section says
nothing of poison operands. The semantics applies LangRef's rule for them ("Poison Values"):
"immediate undefined behavior occurs if a poison value is used as an instruction operand that has
any values that trigger undefined behavior". So a poison operand stands for every value it could be,
and the bundle is violated when some value violates it
({name LLVM2Lean.IR.alignVerdict}`alignVerdict`,
{name LLVM2Lean.IR.nonnullVerdict}`nonnullVerdict`): `"nonnull"(ptr poison)` is UB, while
`"align"(ptr poison, i64 1)` holds, as every pointer is aligned to one byte.

An `align` bundle may give an offset, `"align"(ptr %p, i64 %align, i64 %offset)`, about `%p -
%offset`. When `%align` is not a power of two, LangRef requires that "the pointer value must be
all-zero", which reads as `%p` or as `%p - %offset`. With `%p` at address 8, `"align"(ptr %p, i64 3,
i64 8)` is UB under the first reading and holds under the second. Where the readings differ, the
bundle is `unsupported`, after the UB of every bundle of the call.

# Attributes without effect on runs
%%%
tag := "attributes-attributes-without-effect-on-runs"
%%%

The front end sorts every attribute that LLVM's parser accepts into classes, each with a fate.
Mapped attributes become fields of the syntax; ABI attributes are kept for the agreement check
alone. Code-generation and optimisation hints are dropped: inlining hints, `hot` and `cold`,
`optforfuzzing`, stack protectors, sanitizer switches, `uwtable`, `noext`, `immarg`, most string
attributes, and the attributes of global variables, sanitizer switches and `code_model` ("Global
Variables", "Global Attributes"). Floating-point environment attributes are dropped where they
describe the IEEE default and refused where a function computes under another
({ref "floating-point"}[Floating point]).

What the semantics gives no meaning is refused: `naked`, `null_pointer_is_valid`, coroutines,
`inalloca`, `preallocated` and `byref` (other ways of passing an argument in memory), `elementtype`,
`swifterror`, and `convergent` on declarations and on call sites, except, in the GPU mode, on a call
to a definition or a GPU intrinsic. An attribute keyword that the front end has not classified is
refused, so a new keyword of LLVM is never silently dropped.

Three attributes, and the strings `"no-builtins"` and `"no-builtin-<name>"`, act without changing a
step. `builtin`, `nobuiltin` and, on the callers, those strings decide whether LLVM takes a
definition under a C library name for the library function, in which case the front end refuses the
module ({ref "library-functions-defined-under-a-c-library-name"}[Functions defined under a C library
name]). `optnone` on a definition turns off the reading by which LLVM infers `willreturn`. And
`optnone`, `nobuiltin` or those strings on a declaration of `malloc`, `calloc`, `realloc` or `free`
keep LLVM from treating it as an allocation function.

Attribute groups, `#N` ("Attribute Groups"), are merged into the list that references them after its
inline attributes, and of two attributes of one kind the later wins; the older memory spellings,
such as `readonly` on a function, are intersected instead.

# Coverage and readings
%%%
tag := "attributes-coverage-and-readings"
%%%

The table gives each attribute's status ({ref "semantics-runs-and-outcomes"}[Runs and outcomes]),
and for a modelled one where it is checked. The generated table of every construct is in
{ref "coverage"}[Coverage].

:::table +header
*
  * status
  * attributes
*
  * modelled, at the boundary
  * `noundef`, `nonnull`, `align`, `range`, `nofpclass`, `dereferenceable`,
    `dereferenceable_or_null` and `returned`, on parameters, results and call sites; a call's
    `!range`
*
  * modelled, over an activation
  * `memory(...)` and its older spellings (its `target_mem*` entries dropped), `nofree`, `nosync`;
    on a definition's parameters `readnone`, `readonly`, `writeonly`, `nofree`, `nofreeobj`,
    `captures`, and `noalias` in the default configuration
*
  * modelled, at a frame's edges
  * `noreturn`, `nounwind`, `norecurse`
*
  * modelled, pointer parameters
  * `byval`, `sret`, `writable`, `initializes` (definitions and declarations), `dead_on_unwind`,
    `dead_on_return`
*
  * modelled, on runs
  * `mustprogress`, `willreturn`
*
  * modelled, about the environment
  * on declarations: `memory(...)`, `nounwind`, `noreturn`, `nofree`, `nosync`, `nocallback`,
    `allocsize`, `allockind`, `"alloc-family"`, `nocreateundeforpoison`, a `noalias` result;
    their parameters' `readonly`, `writeonly`, `readnone`, `captures`, `nofree`, `nofreeobj`;
    `speculatable` (more behaviours kept)
*
  * modelled, agreement at a call
  * `zeroext`, `signext`, `inreg`, `nest`, `swiftself`, `swiftasync`, `alignstack`, `byval`,
    `sret`
*
  * modelled, operand bundles
  * `align` and `nonnull` on `llvm.assume`
*
  * refused
  * `byref`, `preallocated`, `inalloca`, `elementtype`, `swifterror`, `naked`,
    `null_pointer_is_valid`, coroutine attributes; `noalias` on a call's argument; `convergent` on
    declarations and on call sites, except, in the GPU mode, on a call to a definition or a GPU
    intrinsic; allocator attributes on definitions,
    calls to them and indirect calls; a zeroed variant (`"alloc-variant-zeroed"`) the module
    defines; `allocalign` everywhere, as the alignment it promises of a result is not modelled;
    non-IEEE floating-point environments where a function computes in floating point; a call-site
    `speculatable` on a callee without it; pointer
    attributes outside address space 0; `nofpclass` on an aggregate or `x86_fp80`; a `captures`
    whose `ret:` provenance differs, on a definition or a call to one; every other operand
    bundle; value metadata other than `!range` on a call; an unclassified attribute keyword
*
  * `unsupported`
  * an ABI difference; a `byval` without `align`; entering a `speculatable` definition; a call-site
    `readonly`, `writeonly`, `readnone`, `nofree`, `nofreeobj`, `initializes`, `captures` or
    `norecurse` that the activation's record cannot hold; `memory(...)` or `nofree` on an intrinsic
    call, or `speculatable` on one LLVM marks speculatable; `nofreeobj` on a result; `returns_twice`
    entering a declaration that is not a jump primitive ({ref "jumps"}[Non-local jumps]); a
    `noalias` result outside the known cases; a broken `returned` with no defined caller;
    `initializes` or `dead_on_*` on a built-in; a call-site `dead_on_*` beyond the callee's and its
    own `writable` range; a `dead_on_*` record that cannot be exact; an
    environment step that only a pointer it might hold makes undefined, a write that only
    `errnomem` allows, or a write or a free that only a revoked copy allows; an `initializes` exit
    write that a limit forbids; a `byval` read that only rights forbid; the results that
    allocator facts do not model; an atomic access, a fence or a
    thread-library call that may synchronise, under `nosync` in a module that may run another
    thread; a volatile access under a `memory(...)` that forbids writing inaccessible memory; an
    access to another thread's stack block that only the `alloca` exemption allows; an assume
    `align` whose two readings differ, or an assume `align` or `nonnull` bundle that needs the
    address of a block whose fixed fields are unknown; a `cmpxchg` on an unmarked `initializes`
    byte; a free that only a function's `nofree` forbids, of a block whose age is undecided or of
    the stack `pthread_exit` frees; a GPU thread with a checked `noalias` parameter; a call-site
    `readnone` on a `byval` argument; a `byval` copy a `writable` store-back overlaps;
    `dereferenceable` on a nonzero address without provenance, after the UB of its bytes; a callback
    during an external call with a `noalias`, `readonly`, `readnone` or `nofree` pointer argument
*
  * dropped
  * code-generation and optimisation hints, `noext`, `immarg`, most string attributes; `ignore`
    and `cold` bundles; global attributes; `"alloc-variant-zeroed"`, under a named assumption
    ({ref "attributes-the-zeroed-variant-of-an-allocator"}[The zeroed variant of an allocator])
:::

Readings, argued in {ref "readings"}[Readings of LangRef]:
{ref "readings-a-result-other-than-the-returned-argument"}[`returned`],
{ref "readings-norecurse-cycles-on-the-call-stack"}[`norecurse`],
{ref "readings-frees-only-a-functions-nofree-forbids"}[`nofree`],
{ref "readings-reads-under-a-memory-right-none"}[reads under `none`],
{ref "readings-noalias-results-into-storage-the-caller-knows"}[`noalias` results into known
storage], {ref "readings-other-noalias-results"}[other `noalias` results],
{ref "readings-the-two-readings-of-the-mustprogress-carve-out"}[the `mustprogress` carve-out],
{ref "readings-willreturn-inferred-past-the-carve-out"}[`willreturn` past it],
{ref "readings-allocation-calls-and-progress"}[allocation calls]. Argued here: `dereferenceable` as
an access ({ref "attributes-value-checks"}[Value checks]); `!range` under `noundef`
({ref "attributes-a-calls-result-one-combined-check"}[A call's result]); reads before the write as
poison ({ref "attributes-reads-before-the-write-are-poison"}[Reads before the write]); `byval`
types by size, and whose rights judge a copy ({ref "attributes-byval-copies"}[`byval` copies]);
the stores that mark bytes, and an exit write a limit forbids as `unsupported`
({ref "attributes-the-initializes-attribute"}[`initializes`]); which side poisons the bytes written
under `dead_on_*` ({ref "attributes-deadonunwind-and-deadonreturn"}[`dead_on_*`]); an ABI
difference as `unsupported` ({ref "attributes-abi-attributes-agree-at-a-call"}[ABI attributes]);
poison operands of assume bundles
({ref "attributes-llvmassume-bundles-with-poison-operands"}[assume bundles]).

```lean -show
end LLVM2LeanManual.AttributesChapter
```
