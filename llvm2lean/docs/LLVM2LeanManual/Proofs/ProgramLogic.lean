import VersoManual
import LLVM2Lean

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

set_option pp.rawOnError true
-- The repository wraps Lean at 100 columns; Verso warns from 60 by default.
set_option verso.code.warnLineLength 100

#doc (Manual) "The program logic" =>
%%%
tag := "program-logic"
%%%

A property of an LLVM function is stated in LLVM2Lean as a triple about a call of it: a precondition
on the state before the call, a postcondition on the result and the state after it, and an exception
postcondition for the runs that end otherwise or never end
({ref "background-triples-and-weakest-preconditions" (remote := "fvm")}[FVM's manual, "Triples and
weakest preconditions"]). The call is the big step {name LLVM2Lean.IR.Module.call}`Module.call`,
FVM's meaning of a call: it builds the frame of a new _activation_, one run of the function from
call to return ({ref "glossary-a" (remote := "fvm")}[FVM's glossary]), then runs it until it returns
({ref "machine-layer-the-big-step-and-the-machine" (remote := "fvm")}[FVM's manual, "The big step
and the machine"]). Its runs carry every effect of LLVM: undefined behaviour, unmodelled constructs,
internal choices, memory accesses that attributes restrict, and calls of every kind.

FVM gives the tools that do not depend on the language: triples on Lean's `Std.WP`, the
verification-condition generator `vcgen`, jumps as exceptions, contracts on the big step, and the
rules for loops and recursion ({ref "logic-layer" (remote := "fvm")}[FVM's manual, "The
program-logic layer"]). None of them knows an LLVM instruction. This chapter is the other half,
which LLVM2Lean supplies once for every program, at four layers, each using the one before:

- _Instructions:_ the lemmas `vcgen` applies
  ({ref "program-logic-specifications-and-vcgen"}[Specifications and vcgen]), with their
  simplification set ({ref "program-logic-normal-forms-and-the-simplification-set"}[Normal forms and
  the simplification set]), memory corollaries ({ref "program-logic-memory-corollaries"}[Memory
  corollaries]) and floating-point steps
  ({ref "program-logic-floating-point-specifications"}[Floating point specifications]).
- _Blocks:_ the call of a defined function as a loop over its blocks
  ({ref "program-logic-the-block-view"}[The block view]).
- _Functions:_ contracts, and what a callee leaves of its caller's state
  ({ref "program-logic-function-contracts"}[Function contracts],
  {ref "program-logic-modifies-clauses"}[Modifies clauses],
  {ref "program-logic-what-a-call-keeps"}[What a call keeps]).
- _Programs:_ a whole run, with the exit handlers that run after the entry function returns
  ({ref "program-logic-whole-program-runs"}[Whole program runs]).

*Whole state and owned memory.* Every statement in this chapter is about the whole state of the
semantics, and a result is stated and used in this form: a contract on the call, what the call keeps
of its caller's state, a whole run. A body is usually proved over _owned memory_ instead, with FVM's
local triples, which speak only of the memory the body owns; what crosses a call there, and how, is
sorted in {ref "ownership-local-triples"}[Local triples]. A _lifting_ lemma then turns the result
into a statement of this chapter ({ref "ownership-back-to-whole-state-statements"}[Back to
whole-state statements]); the {ref "proofs"}[opening of this part] says which tool fits which
proof.

*Notation.* An assertion of the semantics, of type `SemM.Assn St Event`, takes three arguments,
written `o s h`: the _oracle_, which answers the run's open choices
({ref "semantics-oracles"}[Oracles]); the state; and the history, the events the run has shown so
far. A postcondition takes the result first. A statement also binds the running thread,
{name LLVM2Lean.IR.Who}`Who`, which a step may read, and so holds for any thread; a whole program's
run is the main thread's, {name LLVM2Lean.IR.Who.main}`Who.main`. A module enters a proof as a
literal that `ll_def` writes ({ref "front-end-modules-in-proofs"}[Modules in proofs]), and the
proofs that use this chapter's statements are in {ref "examples"}[Worked examples].

```lean -show
namespace ProgramLogicDoc
open Std.WP Lean.Order FVM LLVM2Lean LLVM2Lean.IR
```

# Specifications and vcgen
%%%
tag := "program-logic-specifications-and-vcgen"
%%%

`vcgen` walks a program command by command and applies, at each command, a specification lemma
registered with `@[spec]`; what it cannot prove it leaves as a goal, a _verification condition_ (VC)
({ref "background-generating-verification-conditions" (remote := "fvm")}[FVM's manual, "Generating
verification conditions"]). Where no lemma matches, it stops, or it must unfold the semantics, whose
structure fields and list traversals it cannot take apart. LLVM2Lean registers a lemma for each
construct of the fragment the logic covers. Each lemma is stated on constructors, a literal
instruction or a value step on literal values, and never matches a projection; a module that
`ll_def` writes is literal.

Every lemma is a transformer-style specification
({ref "logic-layer-specifications-read-off-an-equation" (remote := "fvm")}[FVM's manual,
"Specifications read off an equation"]): its precondition is the weakest precondition of a small
program built from `pure`, `throw`, `bind`, `if` and `match`, or, at a choice or a load, a `∀` over
the answers, met with a side condition where one is needed. `vcgen` takes that program apart with
its own rules, one goal per branch, so a side condition surfaces exactly where the semantics can
fail. A lemma with a fixed postcondition would lose what the caller knows and the instruction does
not mention.

The lemmas take the postcondition `Q` and the exception postcondition `E` as parameters, and
three shapes recur.

*UB as a branch.* Undefined behaviour (UB) is an _outcome_, an end of the whole run
({ref "semantics-runs-and-outcomes"}[Runs and outcomes]). An integer operation's lemma throws it
in the branch where LangRef's criterion holds, and a contract whose exception postcondition allows
no outcome turns that branch into a VC: the criterion is false here.

An integer value is _defined_ when it holds bits, `.val x`, and _poison_ otherwise
({ref "types-and-values-poison"}[Poison]). On defined operands without flags, lemmas more specific
than the general one, which `vcgen` tries first, give the result as a bit-vector term and the
criterion in arithmetic form: `y = 0` for `udiv` and `urem`, `y = 0 ∨ x = intMin ∧ y = -1` for
`sdiv` and `srem` (LangRef `c46feed`, "`sdiv` Instruction"). In the lemma for `sdiv`,
{name LLVM2Lean.IR.Spec.binOp_sdiv_val}`Spec.binOp_sdiv_val`, the literal
`⟨false, false, false, false⟩` is an integer operation's four flags, `nsw`, `nuw`, `exact` and
`disjoint`, all absent:

```lean
example (w : Nat) (x y : BitVec w) (Q : Val → SemM.Assn St Event)
    (E : SemM.EPost Outcome St Event) :
    Triple
      (Val.binOp .sdiv ⟨false, false, false, false⟩ w (.int w (.val x)) (.int w (.val y)) : M Val)
      (wp (if y = 0 ∨ (x = BitVec.intMin w ∧ y = -1)
          then throw (.ub "sdiv: divisor may be zero, or INT_MIN / -1")
          else pure (.int w (.val (x.sdiv y))) : M Val) Q E)
      Q E :=
  Spec.binOp_sdiv_val (Q := Q) (E := E) w x y
```

The `throw (.ub …)` branch is the VC: a proof shows that the divisor is not zero and that the
division does not overflow. The other hands the quotient to the postcondition as a term.

*A choice as a `∀`.* `freeze` of a poison integer returns an arbitrary value, an _internal choice_
({ref "effects-layer-internal-choices-and-environment-answers" (remote := "fvm")}[FVM's manual,
"Internal choices and environment answers"]) that the oracle answers; its value rule is in the
types chapter ({ref "types-and-values-freeze"}[`freeze`]). The state keeps, for each kind of
choice, an _oracle counter_, `s.ticks`: a choice reads the answer at the counter and advances it,
`bump .int` for an internal choice. A triple holds at every oracle, so the postcondition must
hold for every answer `c`, as {name LLVM2Lean.IR.Spec.freezeVal_int}`Spec.freezeVal_int` states:

```lean
example (w : Nat) (x : PVal w) (Q : Val → SemM.Assn St Event)
    (E : SemM.EPost Outcome St Event) :
    Triple (freezeVal (.int w x))
      (fun o s h => ∀ c : BitVec w,
        Q (.int w (.val (x.freezeWith c))) o (s.setTicks (s.ticks.bump .int)) h)
      Q E :=
  Spec.freezeVal_int (Q := Q) (E := E) w x
```

`x.freezeWith c` is `x` when it is defined and `c` otherwise, and the counter has moved past the
answer read. An integer load is a `∀` too, over the value the memory returns:
{name LLVM2Lean.IR.Spec.loadIntM}`Spec.loadIntM` asks that the load read no address a live
`captures` keeps private (`IntReadOK`: no parameter keeps one, or the bytes hold no fragment of
such a pointer; {ref "pointers-address-capture-on-definitions"}[Address capture]), then the
postcondition for every integer that the memory's load returns, and the exception postcondition
for every failure. The next instruction
then sees an integer constructor, and the memory laws pin its value in the VC
({ref "program-logic-memory-corollaries"}[Memory corollaries]).

*No VC for plumbing.* An operand read is a `match` on the basic block's _value environment_ `ρ`, the
array of the values its instructions see, at the operand's index, its _level_. On a literal value
environment the simplification set resolves it
({ref "program-logic-normal-forms-and-the-simplification-set"}[next section]), so a read costs no
VC.

The same style carries LLVM's finer rules. `ptrtoint`'s lemma asks, as a VC, that the pointer's
block has an address the program may observe and that no running function forbids capturing it; it
gives the address as a term and marks the block _escaped_, a flag saying that code outside the
module may now reach the block ({ref "pointers-addresses-a-program-cannot-observe"}[Addresses a
program cannot observe]).

An integer checked against the attributes of a parameter or a result gets only the `noundef` check
when the attribute set is _plain_: it carries none of the attributes that ask more, such as `range`,
`nonnull`, `align` or `nofpclass`, which the simplification set decides on a literal set. A set
that is not plain needs a lemma of its own: `range` on an integer has one, and so do
`nonnull`, `align` and `dereferenceable` on a pointer ({ref "program-logic-the-block-view"}[The
block view]); `vcgen` stops where there is none.

# Normal forms and the simplification set
%%%
tag := "program-logic-normal-forms-and-the-simplification-set"
%%%

On a literal module, one simplification set closes every branch that cannot happen, so the VCs that
a walk leaves are the program's own side conditions and its postcondition. Each lemma of the
previous section turns an instruction into a `match` or an `if`, and without the set every branch
would be a goal: the missing value of an operand lookup, the UB branch of an opcode that has no UB,
a test on an attribute set that the module states literally. The set is a list of rewrite lemmas
that settle these on a literal value environment and function.

The value layer's normal forms make the arithmetic readable. There is one equation per opcode,
comparison predicate and integer conversion, each proved by `rfl`, with the flags as a literal
structure; {name LLVM2Lean.IR.Logic.eval_add}`Logic.eval_add` is the one for `add`:

```lean
example (w : Nat) (n u e d : Bool) (x y : BitVec w) :
    IBinOp.eval .add ⟨n, u, e, d⟩ (.val x) (.val y) =
      PVal.poisonIf (n && x.saddOverflow y || u && x.uaddOverflow y) (x + y) :=
  Logic.eval_add n u e d x y
```

With every flag `false`, the condition folds to `false` and the result is `.val (x + y)`, the
bit-vector sum. With `nsw`, the first flag, the condition is the signed overflow, so a VC that needs
a defined sum asks that it does not overflow.

`vcgen` applies the set as it splits, to the hypothesis each branch adds and to the state at which
the next weakest precondition is taken; it does not rewrite the postcondition. A value rewritten in
a hypothesis reaches the goal by substitution. The value environment that a jump passes stays a term
in the goal, `Env.jump ρ k vs`: the first `k` levels of `ρ`, then the target's parameters `vs`, laid
out as {ref "program-logic-function-contracts"}[Function contracts] says; a proof computes it with
{name LLVM2Lean.IR.Logic.jump_all}`jump_all` and {name LLVM2Lean.IR.Logic.jump_all_mk}`jump_all_mk`,
of {ref "reference-llvm2leanirspectactic"}[`LLVM2Lean.IR.Spec.Tactic`].

One rewrite keeps the kernel fast: LLVM's decrement `add %x, -1` reaches Lean as
`x + 4294967295#32`, which the set writes `x - 1#32`, and likewise at 8, 16 and 64 bits
({ref "kits-proofkit"}[ProofKit] says why the kernel needs it).

Two tactics go with the set. `llvm_simp` unfolds the value layer's operations, the definitions
behind those equations, in the VCs left at the end and their hypotheses. `vcs_eq n` fails unless
exactly `n` goals are open: placed after a walk, it pins the number of VCs a block gives, so a
test fails when a walk leaves a goal it should have closed. The walks over owned memory use the
same set ({ref "ownership"}[Owned memory]).

# Memory corollaries
%%%
tag := "program-logic-memory-corollaries"
%%%

A memory step leaves its success and its failure in the VC as statements about the memory's
functions: a load's `∀` over what the memory returns, a store's new memory, an `alloca`'s new block.
The memory laws decide such statements ({ref "memory-memory-laws-for-proofs"}[Memory laws for
proofs]); a proof that unfolds the memory instead gets lost in its definitions. The corollaries
package the laws into a few predicates for code with pointer arguments, so that each load and each
store of such code leaves a VC that one lemma about a predicate closes.

`Room m p d` says that `p`'s block exists, is not the null block, and has `d` bytes from `p`'s
offset, with no signed overflow of the offset: enough for a `getelementptr inbounds`, `nuw` or
`nusw` to `p + d` to be defined. {name LLVM2Lean.IR.Spec.gep_val64}`Spec.gep_val64` is the lemma
for a `getelementptr` with one defined 64-bit index, read as unsigned, on a pointer with
provenance: the result is `p` advanced by the index times the element's size, and room for those
bytes is the VC.

{name LLVM2Lean.IR.IntArr}`IntArr` `m w sz al p xs` is an integer array as loads see it:
`xs.length` elements of type `iw`, one every `sz` bytes from `p`, each loading at alignment `al`
with its value, and room for all of them. A loop's load VC, `∀ x, load … = .ok (.int w x) → …`,
closes by reading the element off the array. Its writable form adds that each element may be
written, and gives the store VCs: the store succeeds, and afterwards the array holds the new
element.

A fact about an array must also survive the steps that do not touch it. One lemma per form carries
an array across a change that keeps the memory's blocks and contents, so the fact survives a call
that keeps them: one that allocates, frees and writes nothing
({ref "program-logic-function-contracts"}[Function contracts]). Its function runs neither `alloca`
nor `llvm.stacksave`, so its _memory frame_ ({ref "memory-frame-ownership-in-one-record"}[Memory
frames]), the list of the stack blocks its activation holds, is empty, and its return changes
neither the blocks nor the contents. A bare "frame" is FVM's, the state of an activation.

*The effect VC.* An access through a pointer is also judged by the limits of the live activations,
those of the calls not yet returned. Each has a record of its limits, _the activation's record_
({ref "attributes-limits-on-the-callee"}[Limits on the callee]): its `memory(...)` attribute and its
pointer parameters' attributes, such as `readonly`. A parameter's attributes apply to the pointers
based on it, which carry a _root_, a tag naming what a pointer is based on, here that parameter
({ref "pointers-roots-what-a-pointer-is-based-on"}[Roots: what a pointer is based on]). The state's
_root flag_ says whether any pointer of the run carries a root yet; while none does and every live
activation allows every access, an access takes a fast path that judges nothing
({ref "attributes-the-effect-check"}[The effect check]).

The logic states that an access passes unchanged as one VC, {name LLVM2Lean.IR.EffectOK}`EffectOK`:
either no pointer carries a root and no activation restricts anything, or every live activation lets
the access through that pointer pass or exempts its block. An activation exempts the blocks LangRef
lets it reach under any `memory(...)`: its own `alloca`s, which it may read and write, and the
global constants, which it may read (LangRef `c46feed`, "Function Attributes"). Two lemmas give
`EffectOK` from these exemptions, the second for activations without
`noalias` parameters.

Some accesses change an activation's record instead. A store under an activation that tracks its
writes (`memory(write)`, `argmem: write`, a `writeonly` parameter) is noted in the activation's
record, and a store into an `initializes` range is marked
({ref "attributes-the-initializes-attribute"}[The `initializes` attribute]). The _default
configuration_, `SemCfg.exact`, written `{}` in Lean, checks `noalias`: an access through a
`noalias` parameter updates the activation's record of the accesses through it
({ref "attributes-noalias"}[`noalias`]); the _relaxed configuration_ does not
({ref "attributes-noalias-as-a-caller-assumption"}[`noalias` as a caller assumption]). These
accesses have VCs of their own, {name LLVM2Lean.IR.EffectNoted}`EffectNoted`,
{name LLVM2Lean.IR.EffectMarked}`EffectMarked` and, under the exact `noalias` check,
{name LLVM2Lean.IR.EffectNA}`EffectNA`, all in
{ref "reference-llvm2leanirspecmem"}[`LLVM2Lean.IR.Spec.Mem`].

# Floating point specifications
%%%
tag := "program-logic-floating-point-specifications"
%%%

A floating-point step's result is a choice among candidates: the exact bits when the result is not a
NaN, LangRef's choices of NaN when it is one, and more under the fast-math flags
({ref "floating-point-floating-point-results-as-choices"}[Floating-point results as choices]). Its
specification is therefore a `∀` over the candidates, and over poison when a flag
leaves no candidate. One function of the semantics, {name LLVM2Lean.IR.pick}`pick`, makes the
choice, and the general specification of each step that chooses through it (the arithmetic, `fneg`,
`fptrunc`, `fpext`, `llvm.fma`) reduces to its lemma, {name LLVM2Lean.IR.Spec.pickM}`Spec.pickM`:

```lean
example (fp : FpCfg) (w : Nat) (cs : List (BitVec w)) (Q : PVal w → SemM.Assn St Event)
    (E : SemM.EPost Outcome St Event) :
    Triple (pick fp cs)
      ((fun o s h => cs = [] → Q .poison o (s.setTicks (pickTicks fp cs.length s.ticks)) h) ⊓
        (fun o s h => ∀ c ∈ cs, Q (.val c) o (s.setTicks (pickTicks fp cs.length s.ticks)) h))
      Q E :=
  Spec.pickM fp E Q cs
```

The first conjunct is the poison case, asked only when there is no candidate; the second asks the
postcondition at every candidate. The oracle counter advances as the configuration says: at every
`pick`, or only when there are two candidates or more, so that a step with one possible result
reads no answer.

*Per format.* `vcgen` finds a lemma by matching the operands' literal width, as in `.int 64 x`, and
`FTy.width .double` is not literally `64`, so a lemma stated at the width of any format `f` is never
found. Each specification is therefore stated once for every format with arithmetic, `half`,
`bfloat`, `float`, `double` and `fp128`, and once for every pair the instruction allows, a narrower
format to a wider one for `fpext` and the reverse for `fptrunc`: two local macros write each out as
an instance of a general lemma. The names carry the format, before the variant's suffix, as in
{name LLVM2Lean.IR.Spec.fbinVal_double_val}`Spec.fbinVal_double_val`.

*Variants.* Most steps have three lemmas, and `vcgen` tries the most specific first; `uitofp`,
`sitofp` and `llvm.fmuladd` have the general one and `_val`, and `fptoui` and `fptosi` the general
one alone. The general lemma's candidates follow the instruction's fast-math flags; the other two,
without flags, take the _value layer_'s, the exact bits or LangRef's NaNs:

:::table +header
*
  * lemma
  * flags
  * operands
  * the postcondition is asked at
*
  * general
  * any
  * defined or poison
  * every candidate under the flags; poison when there is none or an operand is poison
*
  * `_none`
  * none
  * defined or poison
  * every candidate of the value layer; poison on a poison operand
*
  * `_val`
  * none (`nsz` allowed on `fcmp`)
  * defined
  * every candidate of the value layer: the exact bits alone when the result is not a NaN
:::

The `_none` variant is the case of a value loaded from memory. A load of a format is the integer
load of its width, so the bits reach the next instruction as an integer constructor, and the memory
laws give their definedness in the VC.

`fcmp`, `uitofp` and `sitofp` give their value without a choice, poison under the flags' conditions;
`fptoui` and `fptosi` give the operand truncated toward zero, poison on a NaN, an infinity or a
value out of range. A `select` on a defined `i1` becomes an `if` that `vcgen` splits, so Clang's
`a > b ? a : b`, an `fcmp` then a `select`, returns one of its operands as it is.

`llvm.fmuladd` is a `∀` over its results, the fused candidates and then the unfused ones, at any
oracle counters, so a proof cannot rely on the counters after it. A _contraction_ is LLVM's licence,
under the `contract` flag, to fuse a multiplication and an addition into one `llvm.fma`; the front
end records on an `fadd`, `fsub` or `fmul` the fusions it could form
({ref "floating-point-contractions"}[Contractions]). Such an instruction reduces to a step that
returns one of its own candidates or one of a contraction's, `llvm.fma`'s on defined operands
without value flags, and a general lemma about steps that return one of a list gives the `∀` over
them.

Two cases have no specification. `x86_fp80` has no arithmetic in the semantics: every step but
`fneg` without flags, a bit operation, ends in `unsupported`, the outcome of a construct the
semantics does not model, reached at run time ({ref "semantics-runs-and-outcomes"}[Runs and
outcomes]); its only lemma is that `fneg`'s, on a defined operand. A value checked against
`nofpclass` at a boundary has an attribute set that is not plain, and `vcgen` stops at the check.
The package's floating-point proofs walk owned memory, over the same candidate sets
({ref "ownership-floating-point-steps"}[Floating point steps]).

# The block view
%%%
tag := "program-logic-the-block-view"
%%%

The big step runs a frame loop: each step of the machine runs one instruction of the top frame,
and a call in the middle of a block suspends the frame until the callee returns. A proof on that
loop would follow frames. The block view states, once and for the real semantics, that the call
of a defined function is its entry followed by a loop over its blocks: the frame loop with each
call's steps folded into one, so that one round of the loop runs one whole block
({ref "machine-layer-path-compression-and-the-proof-pipeline" (remote := "fvm")}[FVM's manual,
"Path compression and the proof pipeline"]).

This is {name LLVM2Lean.IR.Module.call_fn}`Module.call_fn`. A call names the code it enters,
`.fn f`, the function at index `f` of the module; its arguments; the argument types `tys` that the
call site states, which only an external call reads; and the call site's function attributes `site`.

```lean
example [Who] (cfg : SemCfg) (m : Module) (f : FnId) (fn : Func)
    (hf : m.funcs[f]? = some fn) (args : List Val) (tys : List Ty) (site : FnAttrs) :
    Module.call cfg m ⟨.fn f, args, tys, site⟩ =
      (enterFn cfg m f args site >>= fun ρ =>
        runBM (fnBody cfg m (Module.call cfg m) f fn) (0, ρ)) :=
  Module.call_fn cfg m hf args tys site
```

The first part enters the function: the call site's `norecurse` check, the new memory frame and
activation, and the value environment `ρ` of the parameters. The second, FVM's loop over a graph
whose jumps are exceptions, runs the blocks from label `0`, the entry.
{name LLVM2Lean.IR.fnBody}`fnBody` runs a basic block from its entry in a value environment, in
direct style: its instructions, where a call runs through the meaning of calls it is given, then its
terminator, where a jump throws the target label with the target's value environment and `ret`
returns.

With FVM's rule for jumps as exceptions, a function's proof is a _cut map_: an assertion at the
entry of each block, keyed on its label
({ref "logic-layer-jumps-as-exceptions" (remote := "fvm")}[FVM's manual, "Jumps as exceptions"]).
`vcgen` stops at every jump and asks for the cut map at the target, so each block is walked once,
from its own entry, and each edge of the graph gives one VC. The block view holds too at any
approximant of the meaning of calls, the step that fixpoint induction needs for recursion.
{ref "program-logic-function-contracts"}[Function contracts] shows a cut map.

*Labels.* A block's label is its number in the front end's reverse post-order of the graph, `0`
for the entry, not its position in the source; a cut map is keyed on these numbers. `ll_def`
records the source name of each label as `name.labels_f<i>` for the module's `i`-th definition
({ref "front-end-modules-in-proofs"}[Modules in proofs]), and `llvm_labels` names the numbers after
them ({ref "kits-named-verification-conditions"}[Named verification conditions]). In this loop the
exit block is written before the body:

```lean
ll_def countMod "
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-\
  n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"
define i32 @count(i32 noundef %n) {
entry:
  br label %loop
done:
  ret i32 %i
loop:
  %i = phi i32 [ 0, %entry ], [ %i1, %loop ]
  %i1 = add i32 %i, 1
  %c = icmp slt i32 %i1, %n
  br i1 %c, label %loop, label %done
}"

#guard countMod.labels_f0 == ["%entry", "%loop", "%done"]
```

The body `%loop` is label `1` and the exit `%done` label `2`, so `@count`'s loop invariant sits at
label `1`.

*Ends.* The bookkeeping at the end of a call and of a function, releasing the copies of `byval`
arguments and ending the memory that `dead_on_return` or `dead_on_unwind` marks, is guarded by
tests on the attribute sets, which the simplification set decides on a literal module: it
leaves nothing when the attributes are absent.

*Call sites.* Clang at `-O1` marks the pointer arguments it knows `nonnull`, and a C++ reference
also `align` and `dereferenceable`; a callee may declare them on its parameters and results.
Whichever side states them, their memory condition is a VC of the call,
{name LLVM2Lean.IR.PtrArgsOK}`PtrArgsOK`: the pointer's block has an address, which is not `0`
under `nonnull` and meets every `align`, and the bytes that `dereferenceable`, or on a pointer that
is not null `dereferenceable_or_null`, asks for are readable.

A `tail` call hides the caller's stack blocks while the callee runs and reveals them when it
returns ({ref "calls-tail-calls"}[Tail calls]). Unfolding the call step leaves its two tests on
the flag, before the call and after it, undecided, so a walk would split into four paths, two of
them impossible. A lemma of its own decides the flag on the literal call, and the walk takes one
path.

# Function contracts
%%%
tag := "program-logic-function-contracts"
%%%

A function contract is a triple on the big step for a call of the function, proved once from the
body and used at every call site without unfolding the callee. Its postcondition relates the state
after the call to the caller's state before it, so that the caller keeps what it knew. FVM states
contracts on the big step ({ref "machine-layer-contracts-on-the-big-step" (remote := "fvm")}[FVM's
manual, "Contracts on the big step"]) because a single statement then covers the calls that return,
those that end in an outcome and those that run forever, and the machine that runs the whole program
inherits it. The exception postcondition says which ends are excluded, and two are standard:

```lean
example : EF = ((fun _ _ _ => False), DivPost.partial) := rfl
example : ET = ((fun _ _ _ => False), DivPost.total) := rfl
```

Both allow none of the eight outcomes ({ref "semantics-runs-and-outcomes"}[Runs and outcomes]): no
`ub`, `unsupported` or `illFormed`, and no `exit`, `trap`, `oom`, `stackOverflow` or `cut` either.
`EF` allows a run that never ends,
including the silent divergence that {ref "progress"}[Termination and progress] counts as UB:
partial correctness. `ET` does not, so every call ends: total correctness. Neither is a safety
claim: a callee that may allocate needs an exception postcondition that admits `oom`
({ref "kits-llvmkit"}[LLVMKit]).

*A contract, part by part.* `@count`, the loop of the previous section, returns `0` when `n ≤ 1`,
signed, and `n - 1` otherwise. Its contract, for a call of the module's function `0` from a caller
state `s₀`:

```lean
/-- The arguments of a call of `@count`. -/
def countArgs (n : BitVec 32) : List Val := [.int 32 (.val n)]

/-- What `@count` returns. -/
def countSpec (n : BitVec 32) : BitVec 32 := if n.sle 1#32 then 0#32 else n - 1#32

/-- `@count`'s contract, called from `s₀`. -/
abbrev CountContract [Who] (n : BitVec 32) (s₀ : St) : Prop :=
  ⦃fun _ s _ => s = s₀ ∧ 0 ∉ s.active ∧ s.mem.Wf⦄
    Module.call {} countMod ⟨.fn 0, countArgs n, [], {}⟩
  ⦃fun r _ s _ => r = .ret (.int 32 (.val (countSpec n))) ∧ St.Kept s₀ s; ET⦄
```

- _The precondition_ names the caller's state, `s = s₀`, for the postcondition to compare with.
  `0 ∉ s.active`, `@count` not running yet, is the simplest way to meet the entry condition that the
  call closes no cycle through a `norecurse` function. `s.mem.Wf`, the memory's invariant, holds
  from the empty memory on and across every call, and the lemmas that lift an owned-memory proof
  need it.
- _The call_ runs at the default configuration `{}`, on function `0`, the module's first
  definition, with no argument types (a defined function does not read them) and no call-site
  attributes.
- _The postcondition_ takes the result, `.ret v` for a return (`.unwind` is an exception
  unwinding into the caller), here `countSpec n`, and asks that the call keep the caller's state,
  `St.Kept s₀ s`, which this section defines after the call-site lemma.
- _The exception postcondition_ is the second of the two standard ones: total correctness and no
  outcome.

A `#guard` checks the result against the semantics' run on a few inputs:

```lean
/-- The value a run of `@count` on `n` returns, if it returns one. -/
def countRun (n : BitVec 32) : Option Val :=
  match IR.runAt {} countMod 0 [.int 32 (.val n)] with
  | .ret _ (.ok (.ret v), _) => some v
  | _ => none

#guard [0#32, 1#32, 2#32, 7#32, -3#32].all fun n =>
  countRun n == some (.int 32 (.val (countSpec n)))
```

*From the body.* One theorem turns a proof of the body into the contract; its hypotheses are
entering's conditions and the body's triple:

```lean
example [Who] {cfg : SemCfg} {m : Module} {f : FnId} {fn : Func} {args : List Val}
    {tys : List Ty} {site : FnAttrs} (hf : m.funcs[f]? = some fn)
    (hok : entryOKr cfg fn args site = true) {P : SemM.Assn St Event} (hroom : RoomFor cfg f P)
    {Q : Ret → SemM.Assn St Event} {E : SemM.EPost Outcome St Event}
    (hP : ∀ o s h, P o s h → NorecOK m f s ∧ ArgsOKr s.mem (argPairs fn.paramAttrs args))
    (hbody : ∀ s₀, Triple (runBM (fnBody cfg m (Module.call cfg m) f fn)
        (0, (enterR cfg f fn site args s₀).1.toArray))
      (fun o s h => P o s₀ h ∧ s = (enterR cfg f fn site args s₀).2) Q E) :
    Triple (Module.call cfg m ⟨.fn f, args, tys, site⟩) P Q E :=
  Module.call_of_body_argsR hf hok hroom hP hbody
```

- `hok` is decided by evaluation on the literal module: a call site's `norecurse` only on a
  `norecurse` function, no function attribute that the semantics does not check (only
  `speculatable`), the right number of arguments, and a function that is not variadic.
- `hroom` asks room for the call's stack charge when a stack budget is set; the default sets none
  ({ref "memory-the-stack-budget"}[The stack budget]).
- `hP` asks of the caller's state that the call closes no cycle of active functions through a
  `norecurse` one, and that the arguments pass their entry checks, such as `noundef`.
- `hbody` is the body's triple: the block view's loop from label `0`, in the value environment and
  the state that entering makes from `s₀`, which the theorem computes exactly
  ({ref "calls-entering-a-function-and-resuming-its-caller"}[Entering a function and resuming its
  caller]).

*The cut map.* The body's triple is proved by a cut map over the block entries. On the whole state
an entry has the type `Label × Env → SemM.Assn St Event`: it takes the label and the value
environment the jump passes, then the oracle, the state and the history. A basic block's value
environment holds, level by level, the values its immediate dominator sees at its end, then its own
parameters: a landing pad's payload, then its phis. For `@count`:

```lean
/-- `@count`'s cut map, inside the call from `s₀`. -/
def countCut (n : BitVec 32) (s₀ : St) : Label × Env → SemM.Assn St Event
  | (0, ρ), _, s, _ => ρ = (countArgs n).toArray ∧ InCall s₀ s ∧ TopFrameEmpty s.mem
  | (1, ρ), _, s, _ =>
    (∃ k, ρ = #[.int 32 (.val n), .int 32 (.val k)] ∧ (k = 0#32 ∨ (0#32).slt k ∧ k.slt n)) ∧
      InCall s₀ s ∧ TopFrameEmpty s.mem
  | (2, ρ), _, s, _ =>
    (∃ k i c, ρ = #[.int 32 (.val n), .int 32 (.val k), i, c] ∧ k = countSpec n) ∧
      InCall s₀ s ∧ TopFrameEmpty s.mem
  | _, _, _, _ => False
```

At label `1`, `ρ` holds the argument `n` and the phi `%i` as `k`, and the assertion is the loop's
invariant: `k` is `0`, or lies strictly between `0` and `n`, signed. At label `2`, the exit, the
value environment adds `%i1` and `%c`, and `k` is the result. Every entry also says that the state
is inside the call from `s₀`, one memory frame above the caller's with the caller's blocks and
contents, and that the function's memory frame holds no block. A total proof adds a measure, here
the distance from `k` to `n`. {ref "examples-a-loop"}[A loop] proves a contract of this shape,
`gcd`'s, with its cut map and measure over owned memory, where an assertion also takes the memory
the proof owns.

*At the call site.* {name LLVM2Lean.IR.spec_of_contract_rel_total}`spec_of_contract_rel_total` turns
a contract stated for every start state `s₀`, with a postcondition relating the final state to `s₀`,
into a transformer-style lemma for the call
({ref "effects-layer-contracts-at-a-call-site" (remote := "fvm")}[FVM's manual, "Contracts at a call
site"]):

```lean
example {α : Type} {x : M α} {P : SemM.Assn St Event} {R : α} {Rel : St → St → Prop}
    (hc : ∀ s₀, Triple x (fun o s h => s = s₀ ∧ P o s h) (fun r _ s _ => r = R ∧ Rel s₀ s) ET)
    (Q : α → SemM.Assn St Event) (EU : Outcome → St → List Event → Prop) :
    Triple x (P ⊓ fun o s _ => ∀ s' h', Rel s s' → Q R o s' h') Q (EU, DivPost.total) :=
  spec_of_contract_rel_total hc Q EU
```

The caller's postcondition must hold at the result `R` in every state related to the caller's
own. Registered with `@[spec]`, such a lemma is what `vcgen` applies at each call of the function.

The relation that makes this useful is {name LLVM2Lean.IR.St.Kept}`St.Kept`, the relation of a
callee that allocates, frees and writes nothing, not even an `alloca` that its return ends, since an
ended block stays in the memory, dead: the blocks, their contents, the memory frames, the
activations' records, the active functions, the root flag and the stack usage are the caller's. It
says nothing of the rest of the state: the stack's high-water mark, or the next activation id, which
it even lets drop. The contract of the first page, {ref "how-to-verify-stating-the-contract"}[How to
verify a program], has this form.

*Entering with roots.* Clang's default `-O1` attributes on pointer parameters, such as `readonly`
or `captures(none)`, give each such argument a root naming its parameter, through which the
callee's activation restricts accesses. The callee needs of its caller only that the caller's own
activations let those accesses pass, with fresh activation ids and the pointer's roots naming only
ids already taken: {name LLVM2Lean.IR.StG.CallerPasses}`StG.CallerPasses`.

A caller without attributes meets it, and so does an `-O1` caller that passes its own parameter, its
own `alloca`, a constant it reads, or a global that the `memory(...)` of each of its activations
lets it reach. The relation of a rooted callee that allocates, frees and writes nothing is
`St.KeptR`, `St.Kept` with two changes: the root flag may become set, and the next activation id
only grows, which keeps the ids fresh for the caller's next rooted call.

*Recursion.* FVM's rules for recursive contracts apply, with the body run at an approximant of the
meaning of calls ({ref "logic-layer-contracts-of-recursive-functions" (remote := "fvm")}[FVM's
manual, "Contracts of recursive functions"]); which rule serves which logic is in
{ref "ownership-recursion-and-loop-invariants"}[Recursion and loop invariants].

# Modifies clauses
%%%
tag := "program-logic-modifies-clauses"
%%%

A callee that writes cannot promise to keep its caller's state
({ref "program-logic-function-contracts"}[Function contracts]), nor can one that allocates, since
every block it makes stays in the memory after it returns, a stack block dead and a heap block
alive; without that promise, its caller loses every fact it had about memory. Such a callee promises
a _modifies clause_ instead: a relation that names the bytes the call may write, its _write set_,
and keeps the rest. {name LLVM2Lean.IR.St.WritesOnly}`St.WritesOnly` `W s s'` says that every byte
outside the write set `W` of a block that existed before the call is unchanged, and that every such
block keeps its metadata, except that it may become escaped. Blocks allocated during the call are
unconstrained. The memory frames, the activations' records, the active functions and the stack usage
are the caller's, and the root flag may become set.

A write set is a list of byte ranges, {name LLVM2Lean.IR.WSet}`WSet`:

```lean
example : WSet = List (BlockId × Nat × Nat) := rfl
```

An entry `(b, x, n)` is the bytes from `x` to `x + n`, excluded, of block `b`. Ranges rather than
whole blocks let a caller keep its facts about the part of a block that the callee does not write,
such as a structure's other fields.

The escape flag may change because no memory access reads it: only the _environment_ does, here the
code outside the module that external calls run
({ref "calls-external-calls-are-environment-frames"}[External calls are environment frames]), not a
basic block's value environment `ρ`. A `ptrtoint` sets the flag, and so does every step of the
environment, so a modifies clause allows both without naming the block in its write set.

Three things lie beyond any modifies clause, each for a reason:

- _Frees._ A callee that frees a block of its caller changes its liveness, and one that hides it,
  as a `tail` call hides its caller's stack blocks, changes its hidden flag; no write set covers
  either, so such a callee has no modifies clause.
- _An external call's writes._ A step of the environment may write every escaped writable block.
  Its write set would have to name the blocks escaped at the time of the call, which depend on the
  state, while `W` is fixed before the call.
- _Facts beyond the bytes and metadata of old blocks:_ the memory's well-formedness, the absence of
  a block, or that a block has not escaped.

These gaps are gathered in {ref "limits-open-gaps-of-the-program-logic"}[Open gaps of the program
logic].

A writer's contract states, for each start state `s₀`, its result, `St.WritesOnly W s₀ s`, and a
fact `Post` about the final state, typically the written bytes. At the call site,
{name LLVM2Lean.IR.spec_of_contract_writes_total}`spec_of_contract_writes_total` turns it into a
lemma for the call, as for a callee that keeps its caller's state:

```lean
example {α : Type} {x : M α} {P : SemM.Assn St Event} {R : α} {W : WSet} {Post : St → Prop}
    (hc : ∀ s₀, Triple x (fun o s h => s = s₀ ∧ P o s h)
      (fun r _ s _ => r = R ∧ St.WritesOnly W s₀ s ∧ Post s) ET)
    (Q : α → SemM.Assn St Event) (EU : Outcome → St → List Event → Prop) :
    Triple x (P ⊓ fun o s _ => ∀ s' h', St.WritesOnly W s s' → Post s' → Q R o s' h') Q
      (EU, DivPost.total) :=
  spec_of_contract_writes_total hc Q EU
```

The caller continues from every state that writes only inside `W` from its own and satisfies
`Post`. Its facts outside `W` follow by lemmas that carry an integer array, or a linked structure
of pointers, across any change that writes only outside it. The destination is described before
the call by a writable array whose elements may hold anything, poison included, which a fresh
`alloca` also satisfies; since it says nothing of the bytes, every modifies clause keeps it, and
`Post` gives the new values.

Keeping the caller's state implies the modifies clause of every write set, so such a contract serves
wherever a modifies clause is expected. A callee entered with roots has rooted forms of these
relations, which add that the next activation id only grows. A reader that marks a block of its
caller escaped, by converting a pointer to it to an integer, states the rooted clause of the empty
write set, since the rooted relation of a callee that allocates and writes nothing keeps the flag. A
writing callee under a caller whose activation tracks those writes is out of reach of all of them, a
gap listed with the others.

# What a call keeps
%%%
tag := "program-logic-what-a-call-keeps"
%%%

FVM's local triple ({ref "memory-layer-the-local-triple" (remote := "fvm")}[FVM's manual, "The local
triple"]) moves facts about the memory's _global part_, the part that no code owns, across unknown
code only through the memory model's _rely_: what any one memory operation keeps of that part
({ref "memory-layer-memory-models" (remote := "fvm")}[FVM's manual, "Memory models"]). For LLVM, the
rely lets the stack usage, the hidden flags, the set of live blocks and, but for one rule (a block
no memory frame holds stays so), the memory frames move freely. Two guards a caller needs after a
call are global facts that the rely does not keep: the access guard, which asks among other things
that the block is not hidden ({ref "ownership-owned-arrays"}[Owned arrays]), and `alloca`'s guard,
that the list of memory frames is not empty.

A whole call gives them back. The callee pops exactly the memory frame it pushed, which restores the
stack usage, and a `tail` call's hiding of the caller's stack is undone when the callee returns or
unwinds into it. Within a call, every `tail` call the callee makes is undone so; a caller's own
`tail` call hides its stack before the call starts and reveals it after the call ends, which the
caller's step and resumption cover rather than this relation.
{name LLVM2Lean.IR.MemInst.CallKept}`MemInst.CallKept` `g g'` states what a call keeps, between the
global part `g` at its start and `g'` at its end:

- the rely holds from `g` to `g'`;
- the memory frames are `g`'s;
- the stack usage is `g`'s;
- every block of `g` that is visible, that is not hidden, is still visible.

Only that direction of the hidden flag is kept, the one the access guard needs.

Every call of every module that returns or unwinds to its caller keeps
`CallKept`, with no hypothesis. Read off a run,
{name LLVM2Lean.IR.Module.call_kept_run}`Module.call_kept_run` states it so:

```lean
example [Who] (cfg : SemCfg) (m : Module) (c : CallTarget) {o : Orc} {s s' : St}
    {l : List Event} {r : Ret} (h : (Module.call cfg m c).run o s = .ret l (.ok r, s')) :
    MemInst.CallKept (MemInst.globOf s.mem) (MemInst.globOf s'.mem) :=
  Module.call_kept_run c h
```

It compares the memory's global part before and after the run, and is proved once, for the
semantics. The local triples use it through the call rule
({ref "ownership-calls-in-a-body"}[Calls in a body]).

"Keeps" has two strengths. A callee that keeps its caller's state
({ref "program-logic-function-contracts"}[Function contracts]) promises the blocks and their
contents unchanged, which its contract must prove. What every call keeps,
`CallKept`, is much less, the rely, the memory frames, the stack
usage and which blocks are visible, and needs no proof per function.

# Whole program runs
%%%
tag := "program-logic-whole-program-runs"
%%%

A program's run is not the call of its entry function. {name LLVM2Lean.IR.run}`IR.run` initialises
the module, then runs the call on the machine above the start frame
({ref "semantics-the-llvm-frame"}[The LLVM frame]). When the entry function returns, the start frame
runs every exit handler registered with `__cxa_atexit` before the run returns, as a return from
`main` is a call of `exit` (ISO/IEC 9899:2018, 5.1.2.2.3;
{ref "library-allocation-and-the-ends-of-the-program"}[Allocation and the ends of the program]). An
exception that unwinds out of the entry function ends the run in a trap, the outcome of a run that
aborts ({ref "semantics-runs-and-outcomes"}[Runs and outcomes]).

So a call contract gives the run's result only with a fact it does not state: no handler is
registered when the call returns. Two `#guard`s show it on `sevenMod`, whose function returns `7`,
with a harness the manual hides: they resume the start frame with that result from the state
initialisation leaves, `initSt`, and from the same state with the function registered by hand as a
handler, `withHandler`, which no run reaches since the module calls no `__cxa_atexit`. The first
returns `7`. The second ends in `unsupported`: the start frame calls a handler as a `void (ptr)`
function, and a call at another type is target-specific in LangRef.

```lean -show
local instance : Who := Who.main

ll_def sevenMod "
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-\
  n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"
define i32 @seven() {
entry:
  ret i32 7
}"

/-- The result or outcome of `x` at the zero oracle from `s`, with the final state. -/
def resultAt {α : Type} (x : M α) (s : St) : Option (Except Outcome α × St) :=
  match x.run Orc.zero s with
  | .ret _ (r, s') => some (r, s')
  | .div _ => none

/-- The state after the module is initialised. -/
def initSt : Option St := (resultAt (initModule sevenMod) { mem := Mem.empty }).map (·.2)

/-- That state with `@seven` registered by hand as an exit handler. -/
def withHandler : Option St :=
  initSt.bind fun s => s.addrs.funcs[0]?.map fun q =>
    s.setAtexit { s.atexit with handlers := [(.ptr (.val q), .ptr (.val q))] }

/-- The start frame resumed with the entry function's result `7`. -/
def afterEntry (s : St) : Option (Except Outcome Ret) :=
  (resultAt (runM (sem {} sevenMod) (.ret (.ret (.int 32 (.val 7#32))) rootStack)) s).map (·.1)

/-- The run returned `7`. -/
def returnsSeven : Except Outcome Ret → Bool
  | .ok (.ret v) => v == .int 32 (.val 7#32)
  | _ => false

/-- The run ended in `unsupported`. -/
def endsUnsupported : Except Outcome Ret → Bool
  | .error (.unsupported _) => true
  | _ => false
```

```lean
#guard (initSt.bind afterEntry).map returnsSeven == some true
#guard (withHandler.bind afterEntry).map endsUnsupported == some true
```

Two facts supply the missing one. In a module without declarations no call registers a handler,
{name LLVM2Lean.IR.Module.call_noHandlers}`Module.call_noHandlers`: only `__cxa_atexit` registers
one, and it runs in the environment frame of a declaration. Its proof is a frame invariant, "no
handler is registered" ({ref "machine-layer-frame-invariants" (remote := "fvm")}[FVM's manual,
"Frame invariants"]). Module initialisation registers no handler either, and it cannot fail when
the module has no global variables or GPU kernels: it then allocates only code blocks, and a code
block always finds an address.

{name LLVM2Lean.IR.run_of_call}`run_of_call` puts them together for a module without declarations:

```lean
example {cfg : SemCfg} {m : Module} (hm : m.decls.size = 0) {f : FnId} {args : List Val}
    {P R : SemM.Assn St Event} {Q : Val → Prop} {E : SemM.EPost Outcome St Event}
    (hi : Triple (initModule m) P (fun _ o s h => R o s h ∧ s.atexit.handlers = []) E)
    (hc : Triple (Module.call cfg m ⟨.fn f, args, [], {}⟩) R
      (fun r _ _ _ => ∃ v, r = .ret v ∧ Q v) E) :
    Triple (IR.run cfg m f args) P (fun r _ _ _ => ∃ v, r = .ret v ∧ Q v) E :=
  run_of_call hm hi hc
```

A triple of the initialisation that ends with no handler registered, `hi`, and a call contract that
returns a value satisfying `Q`, `hc`, give the run's result. Both are stated for the main thread,
which the theorem fixes as `IR.run` does.

# What the logic covers
%%%
tag := "program-logic-what-the-logic-covers"
%%%

The table says what the logic gives a proof about each construct. Every construct in it is
modelled by the semantics, except `x86_fp80` arithmetic, which ends in `unsupported`. Where a
construct has no lemma, `vcgen` stops there, and a proof must unfold the step.

:::table +header
*
  * construct
  * what the logic gives
*
  * integer `bin` on scalars and vectors, `icmp`, integer casts, `select`, the unary integer
    intrinsics, integer and pointer constants
  * a lemma each; the value as a term, UB as a branch
*
  * `ptrtoint`
  * a lemma; the observable address as a VC
*
  * `freeze`, integer and pointer loads
  * `∀`-lemmas
*
  * `store`, `alloca`, `getelementptr`; atomic accesses on one thread
  * lemmas whose VCs the memory laws close; room and integer-array predicates
*
  * accesses through pointers with roots
  * the effect VC, and its noted, marked and `noalias` forms
*
  * floating-point steps of `half`, `bfloat`, `float`, `double` and `fp128`; `llvm.fma`,
    `llvm.fmuladd`, contractions
  * `∀`-lemmas over the candidates, per format; for `fcmp` and the integer conversions, the value
    as a term
*
  * calls of defined functions, `tail` calls, `-O1` attributes at call sites
  * the block view; contracts on the big step, with or without roots; modifies clauses
*
  * every call
  * what every call keeps
*
  * whole programs without declarations
  * the run from the initialisation and the call contract
*
  * `x86_fp80` arithmetic; attribute sets that are not plain and have no lemma of their own,
    such as `nofpclass` at a boundary (a `range` on an integer and `nonnull`, `align`,
    `dereferenceable` on a pointer have theirs)
  * no lemma
*
  * frees and external calls' writes inside a callee; a writing callee under a caller that tracks
    its writes
  * no modifies clause
:::

The logic has no readings of its own. A _reading_ is the meaning the semantics chose where LangRef's
text is unclear ({ref "readings"}[Readings]); the logic's lemmas restate the semantics' steps, so
they follow the readings of the chapters they cite. The gaps of the last two rows, with their
reasons, are in {ref "limits-open-gaps-of-the-program-logic"}[Open gaps of the program logic].

```lean -show
end ProgramLogicDoc
```
