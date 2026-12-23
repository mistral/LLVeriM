import VersoManual
import LLVM2Lean
import LLVM2Lean.ProofKit
import LLVM2Lean.Kit

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

set_option pp.rawOnError true
-- The repository wraps Lean at 100 columns; Verso warns from 60 by default.
set_option verso.code.warnLineLength 100

#doc (Manual) "The proof kits" =>
%%%
tag := "kits"
%%%

A proof about a compiled function meets the same chores again and again. It checks on one input that
the function reaches undefined behaviour, reads back what a `memmove` wrote, relates an overflow
flag to the integer it guards, proves a recursion whose contract relates the final state to the
caller's, and works through goals numbered by a generator of verification conditions.
The _proof kits_ are two libraries of tactics and lemmas that do these chores once. A lemma in them
is a theorem and a tactic builds a proof that the kernel checks, so a proof that uses a kit
assumes nothing more than one without it.

The kits work beside {ref "program-logic"}[The program logic] and {ref "ownership"}[Owned memory]:
they run a module on one input, prove lemmas the logic's goals need, and name the goals. The first
page proves its claims about runs with one of them ({ref "how-to-verify-running-it"}[Running it]).
`import LLVM2Lean.Kit` brings the kit for LLVM, `import LLVM2Lean.ProofKit` the generic one. This
chapter says what each gives and when to reach for it; the {ref "reference-kits"}[Reference] lists
their modules, whose sources state the lemmas.

# Two kits
%%%
tag := "kits-two-kits"
%%%

The kits split by one rule: a piece that needs no notion of LLVM goes to _ProofKit_, and a piece
about LLVM2Lean's own definitions, its memory, values, calls and safety claims, or a module's `.ll`
text, goes to _LLVMKit_. ProofKit's statements speak only of what Lean and FVM's core define, so
they hold for every language built on FVM.

FVM's _core_ is what every language on FVM uses; its libraries, such as the concurrency
libraries, are optional parts that a language need not use. In the core, a language gives its
meaning as a _frame semantics_: three functions that start one
{ref "glossary-a" (remote := "fvm")}[activation] of a function, step it to its next decision (go
on, return, or call), and resume it when a callee returns
({ref "machine-layer-frame-semantics" (remote := "fvm")}[FVM's frame semantics]), written in FVM's
_semantic monad_ of choices, outcomes, state and events
({ref "effects-layer-the-semantic-monad" (remote := "fvm")}[the semantic monad]).

The rule is checked rather than trusted. ProofKit imports only Lean's `Init` and `Std` and FVM's
core; its three meta modules, which work on Lean's syntax and goals, also import `Lean`. The
package's layer check, `scripts/layers.py`, fails on any other import. Its tests add only ProofKit
and FVM's core, none of FVM's tests, as no module of the package may import them, so they cannot use
LLVM: they run its evaluation on a toy language of their own, a copy of the one FVM's tests use.

LLVMKit holds the rest: what reads LLVM2Lean's types, and LLVM's forms of ProofKit's runs and
contracts. ProofKit's run of a call, {name ProofKit.Eval.driveCall}`ProofKit.Eval.driveCall`, takes
any frame semantics; LLVMKit's, {name LLVMKit.Eval.driveCall}`LLVMKit.Eval.driveCall`, is that run
at LLVM's semantics of a module. A proof about a module states its runs and contracts in LLVMKit's
form, and can use ProofKit's recursion rule and bit-vector facts as they are; which recursion rule
serves which logic, and which the case studies use, is in
{ref "ownership-recursion-and-loop-invariants"}[Recursion and loop invariants].

Neither kit is imported by the semantics, nor by the semantics' own tests and validations. The
case studies, proofs about the programs of the validation cards
({ref "examples-the-bench-proofs-and-the-case-studies"}[The bench proofs and the case studies]),
import them, as do the kits' own tests. The semantics thus reads no kit, and what its tests and
validations establish stands without any; a kit can change at the pace of the proofs that use it
without a change to the definitions a theorem is about.

Neither kit restates a lemma of Lean's core library or of LLVM2Lean: a proof uses the original, and
the kit's documentation points to it.

The table maps the two halves; the sections below explain each row.

:::table +header
*
  * area
  * ProofKit, for any language on FVM
  * LLVMKit, for LLVM2Lean
*
  * evaluation
  * the fuelled run and its adequacy; `eval_decide`, `kernel_rfl`
  * the start state, undefined behaviour, the safety claims; `llvm_eval`
*
  * calls
  * relational contracts and their recursion rule
  * those contracts at LLVM's call; recursion under a stack budget
*
  * values
  * overflow flags; exact truncation; a rational truncated to an integer
  * `fptosi` and `fptoui`; float literals and `bitcast`; the overflow intrinsics
*
  * arrays
  * a sign-extended index
  * a call's array argument at any element width (`ArrFr`)
*
  * memory operations
  * none
  * `memset`, `memcpy`, `memmove`; the `alloca` path
*
  * naming goals
  * names from source text, unique tags, renamed hypotheses
  * the module's labels and registers: `llvm_labels`, `llvm_lvcs`
*
  * proof cost
  * term size, kernel conversions, negative constants
  * none
:::

# ProofKit
%%%
tag := "kits-proofkit"
%%%

ProofKit asks little of a language. For evaluation, the frame semantics' functions must never
diverge: each call of them finishes at every _oracle_, the answers to the semantics' open choices
({ref "semantics-oracles"}[Oracles]). FVM's rule 2 asks more, that these functions neither call nor
loop ({ref "machine-layer-three-rules-for-a-frame-semantics" (remote := "fvm")}[three rules for a
frame semantics]); evaluation needs only this half of it,
{name FVM.FrameSem.PrimsNoDivAll}`PrimsNoDivAll`. The relational recursion rule needs calls in the
semantic monad, and goal naming a wrapper around a generator of verification conditions.

*Evaluation in the kernel.* FVM's executable run steps the machine, a stack of activations, in a
loop bounded by fuel ({ref "effects-layer-the-executable-run" (remote := "fvm")}[the executable
run]). The loop is a closed, computable function, so the kernel can run it: a test of how a run
ended is a `Bool`, which `decide +kernel` proves by computing it. ProofKit's _adequacy_ theorems
make that a fact about the semantics: a run that finished within its fuel, with an end the test
accepts, is a run of the machine that halts with that end
({name ProofKit.Eval.halts_of_endP}`halts_of_endP`); a run out of fuel is a finite run to where it
stopped, for a progress detector to inspect. Either way the claim is about one run at one oracle.

When kernel evaluation fails, `decide`'s message is the same for a false claim and for a computation
the kernel cannot finish, and names the elaborator's stuck point, not the kernel's. `eval_decide`
asks the kernel itself and says which of three things happened: the claim is false; the kernel is
stuck on a term it cannot reduce, such as an opaque constant, an axiom or a free variable, which it
names with the reason; or the kernel failed, with its message.

`kernel_rfl` serves an equation with free variables, which `decide` refuses. When both sides
compute without reading the variables, such as a run that never reads the memory contents it is
given, the kernel checks the equation by computation alone.

*Recursion rules.* FVM's core already proves a recursive function by any well-founded measure,
with contracts indexed by a _ghost_, a value the proof names and the program does not compute, such
as the caller's state or a length the memory holds; the measure may read the ghost
({ref "logic-layer-contracts-of-recursive-functions" (remote := "fvm")}[contracts of recursive
functions], {ref "logic-layer-well-founded-measures" (remote := "fvm")}[well-founded measures]). A
_relational_ contract takes the caller's state `s₀` as its ghost, so that its postcondition relates
the final state to it, as "the caller's stack is unchanged" does
({ref "effects-layer-contracts-at-a-call-site" (remote := "fvm")}[contracts at a call site]).
ProofKit's {name ProofKit.call_rec_rel}`call_rec_rel` joins FVM's two rules for such contracts in
the semantic monad: each smaller call is assumed in the form of FVM's call-site rule, so a
generator of verification conditions uses it as it stands, and the measure's decrease, read from
the state at the call, becomes a verification condition at each recursive call.

*Goal naming.* ProofKit gives the generic half of a wrapper that names the goals and hypotheses a
generator leaves ({ref "kits-named-verification-conditions"}[Named verification conditions]).

*Bit-vector facts.* Compiled code computes with bit vectors where a specification speaks of
integers. ProofKit relates the two:

- the overflow flags of Lean's bit vectors for addition, subtraction and multiplication, signed
  and unsigned, are each "the exact integer result is out of range", so a specification over
  integers becomes the flag the code tests, and back;
- a truncation to a narrower width keeps the value when the value fits;
- whether a float's value, a rational `±n/d`, truncated toward zero fits a `w`-bit integer, as an
  equivalent condition on `n` and `d` without division, which `decide` settles on literals, so
  that `omega` never meets `n / d`;
- a non-negative index keeps its value through sign extension.

*The kernel's cost.* Two commands find why the kernel checks a proof slowly or rejects it with a
deep recursion: `#term_stats` measures the proof term, and `#kernel_conversions` replays the
kernel's checks of definitional equality one by one and reports the failing or slow ones.

One cause has a lemma. A negative constant reaches a proof as its two's complement:
`add i64 %j, -4` becomes `j + 18446744073709551612#64`. Bit-vector addition adds the values as
natural numbers, and natural-number addition recurses on its second argument, so the kernel
unfolds the constant one successor at a time. `j - 4#64` is the same value, and subtraction unfolds
to the sum `(2⁶⁴ - 4) + j`, whose second argument is the variable: the kernel stops at once. The
kit's lemma, `add_neg_lit`, states that rewriting for any negative constant: a proof instantiates
it at its constant and hands it to the walk as a rewrite. The simplification set already rewrites
`-1` ({ref "program-logic-normal-forms-and-the-simplification-set"}[Normal forms and the
simplification set]).

# LLVMKit
%%%
tag := "kits-llvmkit"
%%%

*`llvm_eval`.* A claim about one run of a concrete module takes one line: `llvm_eval` runs the
module in the kernel and closes the goal from what the run computed. The goal says that the run of
a call from a given state returns a value or ends in undefined behaviour (UB, an outcome of the run:
{ref "semantics-undefined-behaviour-is-an-outcome"}[Undefined behaviour is an outcome]), or that a
safety claim fails: from a given state, or for the claim over every state with nothing active, that
not every such state makes the call safe, which the run from the state module initialisation
builds (the empty state, if initialisation fails) shows. That goal does not say which state fails,
and it can hold of a correct call, one that reads a global, since a state with nothing active may
hold no globals. The run reads the zero oracle, which answers 0 to every choice, unless the goal
names another, and stops after 100,000 steps unless `(fuel := n)` says otherwise.

A _safety claim_ holds at every oracle ({ref "progress-the-safety-claims"}[The safety claims]). One
run cannot prove such a claim, but it refutes one: a run that reaches UB, or that the progress
detector finds in a silent cycle that owes progress ({ref "progress-the-detector"}[The detector]),
is a counterexample ({name LLVMKit.Eval.not_safeCall_of_eval}`not_safeCall_of_eval`). A claim about
every input is the program logic's.

*Running example: `reverse`.* The function `reverse(a, n)` of a validation card reverses `n` `int`s
in place: `%entry` returns at once when `n` is at most 1, a preheader computes the last index, the
loop `%while.body` swaps `a[i]` with `a[j]`, and `%return` returns; it recurs in the next section.
`ll_def` reads it as `revMod`: the function alone from Clang's `-O1` text, without linkage
keywords, metadata and attribute groups.

```lean -show
namespace Kits
open LLVM2Lean FVM LLVM2Lean.IR LLVMKit.Eval

ll_def revMod "target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-\
  f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"

define void @reverse(ptr nofree noundef captures(none) %a, i32 noundef %n) {
entry:
  %or.cond = icmp ugt i32 %n, 1
  br i1 %or.cond, label %while.body.preheader, label %return

while.body.preheader:
  %j.018 = add i32 %n, -1
  %0 = zext i32 %j.018 to i64
  br label %while.body

while.body:
  %indvars.iv22 = phi i64 [ 0, %while.body.preheader ], [ %indvars.iv.next23, %while.body ]
  %indvars.iv = phi i64 [ %0, %while.body.preheader ], [ %indvars.iv.next, %while.body ]
  %arrayidx = getelementptr inbounds nuw [4 x i8], ptr %a, i64 %indvars.iv22
  %1 = load i32, ptr %arrayidx, align 4
  %arrayidx3 = getelementptr inbounds nuw [4 x i8], ptr %a, i64 %indvars.iv
  %2 = load i32, ptr %arrayidx3, align 4
  store i32 %2, ptr %arrayidx, align 4
  store i32 %1, ptr %arrayidx3, align 4
  %indvars.iv.next23 = add nuw nsw i64 %indvars.iv22, 1
  %indvars.iv.next = add nsw i64 %indvars.iv, -1
  %3 = and i64 %indvars.iv.next, 4294967295
  %cmp1 = icmp samesign ult i64 %indvars.iv.next23, %3
  br i1 %cmp1, label %while.body, label %return

return:
  ret void
}
"
```

Called with a null pointer and `n = 2`, `reverse` loads through it, so one run refutes its safety
claim. With `n = 1` it returns before any access, and `llvm_eval` fails saying how the run ended:

```lean
theorem reverse_null_unsafe : haveI : Who := Who.main;
    ¬ SafeCall revMod revMod.aa ⟨.fn 0, [.ptr (.val .null), .int 32 (.val 2)], [], {}⟩
      (initState revMod) := by
  llvm_eval

/--
error: llvm_eval: the claim is false: the kernel reduces the claim to `false`
The run returned, without UB.
-/
#guard_msgs in
example : haveI : Who := Who.main;
    ¬ SafeCall revMod revMod.aa ⟨.fn 0, [.ptr (.val .null), .int 32 (.val 1)], [], {}⟩
      (initState revMod) := by
  llvm_eval
```

```lean -show
/--
info: 'Kits.reverse_null_unsafe' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms reverse_null_unsafe
```

The kernel can run a module because the memory was built for it: its bytes are a tree map keyed
by block and offset, whose lookups the kernel reduces, where a hash map's would go through hashing
the kernel cannot unfold. So it evaluates loads, stores, the placement of new blocks, the C
library's string reads, and the detector's comparison of two memories, which finds a loop that came
back to where it was.

*Memory operations.* LLVMKit states what a load reads after a successful `memset`, `memcpy` or
`memmove`. `memmove` reads all its source bytes before it writes any, so its lemmas state the
contents after the step against the memory before it, which covers every overlap: a load in the
destination equals the load at the matching offset of a live source before the copy
({name LLVMKit.MemOps.load_memmove_eq_load_src}`load_memmove_eq_load_src`). A successful `memcpy`
is the same step, with UB added only on ranges that overlap without being equal, so its lemmas
follow from `memmove`'s. They extend {ref "memory-memory-laws-for-proofs"}[the memory's laws].

An `alloca` runs three steps, each with its lemmas: a size check (UB from 2⁶³ bytes); the _stack
charge_, which adds the `alloca`'s cost (its size, in the IR cost model) to the stack in use and
fails, with a stack overflow, only past the budget
({ref "memory-the-stack-budget"}[The stack budget]); and the placement of a new block, whose bytes
read as poison ({ref "types-and-values-poison"}[Poison]). At the function's return its blocks become
dead, not freed ({ref "memory-lifetime"}[Lifetime]; {ref "ownership-owned-arrays"}[Owned arrays]).
Placement may also answer out of memory; no safety claim rules that out, so a contract admits it
among the outcomes it allows.

*Values.* `fptosi` and `fptoui` are stated through the operand's value as a rational: its
truncation when that fits, poison otherwise and on a NaN or an infinity, so no rounding code is
left in a goal ({ref "floating-point"}[Floating point]). A `double` or `float` literal, spelt as
the constant `bitcast` of its bits, and a scalar `bitcast` between an integer and a float are the
identity on the bits. The `*.with.overflow` intrinsics give the wrapped value and the flag, which
ProofKit relates to the exact integer ({ref "intrinsics"}[Intrinsics]). These literal, `bitcast`
and intrinsic specifications are registered with `llvm_lvcgen`, the walk that proves a block by
matching each step to a specification ({ref "ownership-the-walk"}[The walk]), so importing their
module lets it step through them, the intrinsics on defined operands.

*Calls.* LLVMKit states relational contracts at LLVM's call, with a variant that admits outcomes
such as out of memory, and ProofKit's rule proves them. Under a stack budget, a recursion needs room
for `d` frame pushes of at most `k` bytes each: each call's push takes one, the call keeps the rest
for the calls it makes, and it gives its own back at its return. From a _total_ contract, one that
also proves the call ends, that allows no outcome, under the budget,
{name LLVMKit.safeCallWithinAt_of_contract}`safeCallWithinAt_of_contract` gives the safety claim
within the budget ({ref "progress-stack-budgets"}[Stack budgets]).

*Arrays.* `LLVMKit.Arrays.ArrFr` is the state inside a call that reads and writes one array argument
and holds no `alloca` block: the array, what the call keeps, and the effect checks through the
argument, at any element width, in the program logic's whole-state form. A `double` array uses it as
an `i64` array does, since LLVM2Lean keeps a float as its bit pattern: a `double` load moves the
same eight bytes as an `i64` one. Owned arrays are in {ref "ownership-owned-arrays"}[Owned arrays].

# Named verification conditions
%%%
tag := "kits-named-verification-conditions"
%%%

A walk tags the goals it leaves in its own terms: `llvm_lvcgen` tags them by block number and
opcode, `bb2`, `ret`, `ub`, `load`. A block's number is its place in reverse post-order, not its
name in the source ({ref "program-logic-the-block-view"}[The block view]). A proof keyed on numbers
breaks when the compiler adds a block before the loop, and a _cut map_, an assertion at the entry of
each block keyed on its label, keyed on `2` does not tell its reader which block it means.

Naming follows the kits' split. ProofKit's half knows no LLVM: it makes an identifier from a source
name, numbers repeated tags `t`, `t_2`, `t_3` ({name ProofKit.VC.setTagsUnique}`setTagsUnique`), and
renames hypotheses. LLVMKit's half makes identifiers of the blocks' source labels, which `ll_def`
records ({name LLVMKit.VC.labelIdent}`labelIdent`: `%while.body` becomes `while_body`, and
`%return`, a Lean keyword, `return_`). The elaborated function holds its registers by level, without
names, so LLVMKit reads the register a branch tests from the `.ll` text itself.

`llvm_labels M` declares, for each block of the `i`-th function that the module `M` defines, a
constant `M.f<i>.L.<block>` equal to the block's number and usable as a `match` pattern. For
`reverse`, the module's function 0, the numbers follow reverse post-order and the names the source:

```lean
llvm_labels Kits.revMod

open Kits.revMod.f0 in
#guard [L.entry, L.while_body_preheader, L.while_body, L.return_] = [0, 1, 2, 3]
```

A measure for the loop's termination is then keyed on source labels. It decreases on every edge:
from `%entry` (`len + 3`, `len` the array's length) to the preheader (`len + 2`) to the loop
(`len + 1 - i`), and around the loop, where the lower index `i` grows. The value environment `ρ`
holds the registers by level; its sixth is `i`, `%indvars.iv22`.

```lean
open Kits.revMod.f0 in
/-- `reverse`'s measure: down along the blocks, and by the lower index around the loop. -/
def μ (len : Nat) : Label × Env → Nat
  | (L.entry, _) => len + 3
  | (L.while_body_preheader, _) => len + 2
  | (L.while_body, ρ) => match ρ.getD 5 .unit with
    | .int _ (.val i) => len + 1 - i.toNat
    | _ => 0
  | _ => 0
```

`llvm_lvcs` takes `llvm_lvcgen`'s clauses (definitions to unfold and facts to rewrite with,
specifications, loop invariants, facts that close goals), runs its walk, and names what is left:

- an edge to block `%dst` gives `dst.inv` for a fact the cut map asks there, `dst.dec` for the
  measure's decrease, and `dst.frame` for the owned memory the cut map asks;
- the function's `ret` gives `ret` and `ret.frame`, and a UB branch gives `ub`;
- a side condition that a step's specification needs and the walk could not prove gives
  `<block>.<opcode>`, as `while_body.load`; anything else gives `side`.

The fact a branch learns is named after the register it tests, `h_c` for `%c`, and a repeated tag
is numbered.

Unlike `llvm_lvcgen`, `llvm_lvcs` also takes each edge's environment apart against the cut map's:
where the cut map says the value environment is `#[…, i, j]` for some `i` and `j`, the edge's
values fix the witnesses level by level, instead of leaving them for a solver to guess. Switching
tactics thus changes the names and the edges' goals, nothing else.

The case study proves `reverse`, on its own copy of the module, block by block with this measure;
on `%while.body`, `llvm_lvcs` leaves eight goals:

:::table +header
*
  * tag
  * what it asks
*
  * `while_body.inv`, `while_body.inv_2`, `while_body.inv_3`
  * three facts the cut map asks at the back edge: the two new indices are defined (no
    overflow), and an arithmetic fact on them
*
  * `while_body.dec`
  * the measure decreases on the back edge
*
  * `while_body.frame`
  * the array, one swap further on, is the one the cut map asks at the back edge
*
  * `return_.dec`
  * the measure decreases on the exit edge
*
  * `return_.frame`
  * the array is reversed at the exit edge
*
  * `ub`
  * the exit test `%cmp1` is poison, a case the proof shows impossible
:::

`return_` is the block `%return`, reached by the exit edge; the function's `ret` is met in that
block's own proof. No `while_body.load` or `.store` is left: the room in the array and the right to
write are closed by facts the proof hands to the walk. The branch's fact is `h_cmp1`.

`llvm_lvcs` pays for a block that leaves more than a couple of goals, or for a proof meant to
outlive a recompilation; for a block with one or two goals, `llvm_lvcgen`'s own tags serve as well.

# What the kits leave open
%%%
tag := "kits-what-the-kits-leave-open"
%%%

- *Concurrent programs.* Neither kit has an area for threads, the memory model or GPU launches.
- *Every input.* Evaluation decides one run, of one input, at one oracle.
- *One walk.* Source names cover `llvm_lvcgen`'s walk only, through `llvm_lvcs`, which finds the
  block under proof in its goal, at a numeral or at a name for one, such as an `llvm_labels`
  constant.
- *Four memory operations.* The read-after-write lemmas cover `memset`, `memcpy`, `memmove` and
  `alloca`; another built-in that writes memory is proved through
  {ref "memory-memory-laws-for-proofs"}[the memory's laws].
- *No meaning of their own.* Each lemma is a theorem about the semantics the other chapters
  describe; the kits claim nothing about what LLVM means.
