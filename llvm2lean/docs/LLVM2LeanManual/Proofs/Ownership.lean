import VersoManual
import LLVM2Lean
import LLVM2Lean.Tests.Bench.B2.Sum

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

set_option pp.rawOnError true
-- The repository wraps Lean at 100 columns; Verso warns from 60 by default.
set_option verso.code.warnLineLength 100

#doc (Manual) "Owned memory" =>
%%%
tag := "ownership"
%%%

A contract over LLVM2Lean's whole state ({ref "program-logic"}[The program logic]) must also say
what the call leaves as it found it, and a caller derives each fact it had about memory again after
every call from that clause. FVM's program logic over owned memory
({ref "memory-layer-the-program-logic" (remote := "fvm")}[FVM's manual, "The program logic"])
avoids it: a proof speaks only of the memory a program uses, and the rest passes the program with no
clause about it; what no one owns crosses a call by a clause or by none, as the first section sorts.
When to prefer this logic is said in the {ref "proofs"}[Proofs part's opening].

:::table +header
*
  * part
  * what it gives
*
  * Local triples
  * what a contract over owned memory owns, what it states as facts, and what carries each
*
  * Owned arrays
  * the resources for LLVM's data, with the guards an access needs
*
  * The effect check over owned memory
  * the check that runs before every access, as a step that keeps what is owned
*
  * From whole-state proofs
  * whole-state specifications of steps and calls, used over owned memory
*
  * The walk; the body walk
  * two tactics that prove a function's blocks step by step
*
  * Calls in a body
  * a call for the price of the callee's contract
*
  * Floating point steps
  * which floating-point steps a walk takes, and which it leaves to the proof
*
  * Recursion and loop invariants
  * one rule for a family of recursive functions; a ready invariant for array readers
*
  * Back to whole-state statements
  * a contract over owned memory lifted to a triple over the whole state
*
  * What the walks cover
  * how the walks take each construct
:::

*The running example.* B2's `sum`, from the package's benchmarks of C functions, adds up an array
of `int`s:

```
int sum(const int *a, int n) {
  int s = 0;
  for (int i = 0; i < n; i++) s += a[i];
  return s;
}
```

At `-O1` clang marks `%a` `readonly` and the function `memory(argmem: read)`: it reads only through
its pointer arguments. Its body is a loop of `load i32` and `add nsw`. Its statements recur below,
each an `example` that the bench proof's theorem proves, and "The body walk" shows one block of its
proof; `str_len`'s whole proof, of the same shape, is in {ref "examples-an-array-in-memory"}[An
array in memory].

# Local triples
%%%
tag := "ownership-local-triples"
%%%

A contract over owned memory is FVM's _local triple_ ({name}`FVM.Memory.LTriple`): a triple that
holds beside every assertion, so whatever else the start state owns, the end state still owns. It
reaches the memory inside a language's state through a _lens_
({ref "memory-layer-a-lens-onto-the-memory" (remote := "fvm")}[FVM's manual, "A lens onto the
memory"]); LLVM2Lean's is {name LLVM2Lean.IR.MemInst.stL}`stL`
({ref "from-fvm-the-semantics-memory-steps-through-the-lens"}[The semantics' memory steps through
the lens]).

The split follows FVM's _frame rule_, which carries the assertion beside a triple through the
program unchanged; an assertion holds only the memory's _items_. In LLVM's memory, as FVM's model
sees it ({ref "from-fvm-the-memory-as-an-instance-of-the-generic-layer"}[The memory as an instance
of the generic layer]), an item is one of two things:

- a _cell_, one offset of one block, whatever it holds: a byte, or nothing where no byte was
  stored;
- a block's _record_, its lifecycle: alive, dead (a stack block outside its lifetime, after its
  function returned or after `llvm.stackrestore`, or a `byval` copy after its call), or freed.

A contract _owns_ ({ref "memory-layer-ownership" (remote := "fvm")}[Ownership]) the cells and
records its function touches. A contract states everything else
that LLVM's steps read as _facts on the state_: pure conjuncts of the precondition or the
postcondition. No one owns that part of the state. The table sorts it, with what carries each part
across a call:

:::table +header
*
  * part of the state
  * what it holds
  * across a call
*
  * owned items
  * cells and block records
  * the frame rule
*
  * the memory's global part
  * each block's size, alignment, address, kind and flags (hidden, escaped and others); which
    blocks are alive; the memory frames, the stack usage and the pending `byval` copies
  * the call rule, for what every call keeps; the callee's relation, for more
*
  * the activations
  * each live activation's record; the root flag; the next activation id
  * the callee's relation
*
  * the pointers the environment holds
  * the pointers that escaped to code outside the module
    ({ref "calls-pointers-the-environment-holds"}[Pointers the environment holds])
  * nothing: a callee's `ptrtoint` or external call adds to them
:::

The _global part_ is the part of the memory that no one owns; what every call keeps of it is the
program logic's ({ref "program-logic-what-a-call-keeps"}[What a call keeps]). It knows which blocks
are alive, the one bit of a record that placing blocks in the address space reads; the owned record
says whether a block that is not alive is dead or freed. The _memory frames_, one per running
defined function, list the stack blocks each _holds_
({ref "memory-frame-ownership-in-one-record"}[Memory frames]): "own" is kept for owned memory, and a
bare "frame" is FVM's, the state of an activation.

The _activation's record_ is the limits an activation runs under
({ref "program-logic-memory-corollaries"}[Memory corollaries]). A pointer carries _roots_, tags
naming what it is based on: an argument of an activation, an `inrange` window, or the environment
({ref "pointers-roots-what-a-pointer-is-based-on"}[Roots: what a pointer is based on]). The _root
flag_ is set when the first root is made and never cleared, so while it is unset no pointer carries
one; entering a function that roots its arguments takes a fresh activation id.

Across a step, a whole-state specification keeps whatever the step does not change, but a local
specification keeps beside it only what is owned ("The walk" says how facts cross it). Across a
call, the callee's contract states what it keeps of its caller's state as a relation between the
state `s₀` at the call and the state `s` at the return. A _reader_ allocates, frees and writes
nothing; a _writer_ allocates and frees nothing and changes only the bytes it owns. A reader that
escapes no block keeps its caller's blocks, their bytes and its stack, the memory frames and
activations, with the root flag and the next activation id only growing (`St.KeptR s₀ s`,
{ref "program-logic-function-contracts"}[Function contracts]; entered without roots, `St.Kept s₀ s`,
the root flag equal, the next activation id unconstrained); a reader that escapes a caller block,
by a `ptrtoint` or an external call that writes nothing, keeps them but for the `escaped` flag, the
rooted modifies clause of the empty write set
({ref "program-logic-modifies-clauses"}[Modifies clauses]). A writer keeps the stack and the
global part's entry for each block, `KeptG s₀ s`; its bytes are the frame rule's ("Calls in a
body"). A callee that allocates keeps neither, since its blocks stay in the block table: over owned
memory its `ret` gives the caller its stack and the guards of its blocks,
`St.StackKept s₀ s ∧ GuardsKept s₀.mem s.mem`; its modifies clause is a whole-state statement
({ref "program-logic-modifies-clauses"}[Modifies clauses]).

A _native contract_ is a contract proved as a local triple through `stL`; a _whole-state
statement_ is a triple of the whole-state logic, the kind that {ref "program-logic"}[The program
logic] proves. The semantics' outcomes ({ref "semantics-runs-and-outcomes"}[Runs and outcomes]) are
a local triple's errors
({ref "memory-layer-error-kinds-in-triples" (remote := "fvm")}[Error kinds in triples]). A contract
that excludes them all has the error assertion `False`; one of total correctness has the divergence
postcondition {name}`FVM.DivPost.total`, which no run that never ends meets.

# Owned arrays
%%%
tag := "ownership-owned-arrays"
%%%

An array is owned as the cells of a range of one block together with the block's record, at a
_permission_ ({ref "memory-layer-permissions-and-resources" (remote := "fvm")}[FVM's manual,
"Permissions and resources"]): the full permission lets a step write, a fraction only read. A
reader and its caller each hold a fraction, and the frame rule gives each part back. The record
comes with the cells because every access reads it: a store into a dead
block is undefined behaviour, and a load from one reads poison.

The _ownership library_ (the modules under `LLVM2Lean.IR.Own`) has few resources:

- {name LLVM2Lean.IR.Own.ownInts}`ownInts` `w q π xs`: the `iw` integers `xs` stored one after the
  other from `q`, owned at `π`; a C string is the case `w = 8`;
- cells owned in full whatever they hold, for a writer's destination before it writes, or a struct
  whose padding was never stored;
- a list's link fields, as cells across blocks with each block's record once: two nodes in one
  block, each owned as an array with its block's record, would need that one record twice.

An access also needs its _access guard_: the range is in a visible block (not hidden, as a `tail`
call hides its caller's stack blocks, {ref "calls-tail-calls"}[Tail calls]), within its bounds,
aligned, and writable for a write. The guard reads the global part, which no resource owns. Stated
apart, it is easy to leave out, and a load's specification without it is
false.

So the library bundles the guards with the bytes. A resource reads only what it owns, never the
current state, so the guards are read off a _snapshot_ `m₀`, the memory as it was when the array was
handed over. One relation, the same for every array, says that the snapshot's guards still hold:
every block of `m₀` is still there with the same fixed fields (address, size, alignment, kind and
others) and hidden flag. Inside a call, the body's invariant gives it, the caller's blocks unchanged
(`InCallG`, `InCallKept`); across a call, the callee's relation keeps it. The call rule does not,
since `CallKept` keeps visibility one way only ({ref "program-logic-what-a-call-keeps"}[What a call
keeps]).

Owning the integers' data bytes, as `ownInts` does, is narrower than the whole-state logic's array
as loads see it ({ref "program-logic-memory-corollaries"}[Memory corollaries]). A byte of LLVM's
memory is data, a fragment of a stored pointer, or an unspecified byte
({ref "memory-bytes"}[Bytes]), and an integer
load reads a fragment as that pointer's address byte
({ref "memory-pointer-bytes-read-as-an-integer"}[Pointer bytes read as an integer]). The wider
resource owns the bytes stored there, whatever they are, and a fact on the state says that each
element reads as its value.

`sum`'s contract over owned memory is {name BenchProofs.B2.Sum.sum_call_bytes}`sum_call_bytes`, over
the wider resource with its guards, {name LLVM2Lean.IR.Own.ownStoredG}`ownStoredG`, whose case of
bytes, at 8 bits, alignment 1 and one element per stored byte, is `ownArrG`. Restated:

```lean
namespace OwnershipChapter

open Std.WP LLVM2Lean FVM FVM.Memory LLVM2Lean.IR LLVM2Lean.IR.MemInst LLVM2Lean.IR.Own
open BenchProofs.B2.Sum

variable {w : Who}

example (mdl : Module) (g : FnId) (hg : mdl.funcs[g]? = some sumMod.f0) (p : Ptr)
    (π : Perm) (bs : List Byte) (xs : List (BitVec 32)) (n : BitVec 32)
    (hL : xs.length = n.toNat) (hn : n.msb = false) (hov : NoOv xs) (tys : List Ty)
    (m₀ : Mem) (s₀ : St) :
    LTriple stL (Module.call {} mdl ⟨.fn g, [.ptr (.val p), .int 32 (.val n)], tys, {}⟩)
      (fun _ s _ r => (s = s₀ ∧ g ∉ s.active ∧ (0 < xs.length → s.CallerPasses p false) ∧
        GuardsKept m₀ s.mem ∧ ReadsInts 32 (globOf s.mem) p bs xs) ∧
        ownStoredG m₀ 32 p π .read 4 xs.length bs r)
      (fun v _ s _ r => (v = .ret (.int 32 (.val (psum xs xs.length))) ∧ St.KeptR s₀ s) ∧
        ownStoredG m₀ 32 p π .read 4 xs.length bs r)
      (fun _ _ _ _ => False) DivPost.total :=
  sum_call_bytes mdl g hg p π bs xs n hL hn hov tys m₀ s₀

end OwnershipChapter
```

*Reading the statement.* An assertion takes the oracle, the state, the history of events and the
owned part (`fun _ s _ r`); a postcondition first takes the call's result `v`. `sum` is function `g`
of any module `mdl`, called with `p` and `n` at the argument types `tys` the call site states. It
runs under the default configuration (the first `{}`) with no call-site attribute (the last `{}`).
`n` counts the elements `xs` (`hL`) and is non-negative as an `int` (`hn`); no partial sum
`psum xs k`, of the first `k` elements, overflows (`hov`), since `add nsw` makes poison on an
overflow.

*What to notice.* The precondition owns the bytes `bs` stored from `p` at any permission `π`, with
the read guards of `|xs|` `i32` elements off the snapshot `m₀`. The rest is facts: the state is
`s₀`; `sum` is not running (its `norecurse`); for a non-empty array, the caller's activations let
reads through `p` pass; the snapshot's guards hold (`GuardsKept`); the bytes read as `xs`
(`ReadsInts`). The postcondition gives the bytes back, with the reader's relation; the rest of
memory passes by the frame rule. A narrower corollary owns the data bytes, `ownInts 32 p π xs`.

# The effect check over owned memory
%%%
tag := "ownership-the-effect-check-over-owned-memory"
%%%

Before every plain `load` or `store`, the semantics runs the effect check, which judges the access
against the records of the live activations and the pointer's roots and makes a forbidden access
undefined behaviour ({ref "attributes-the-effect-check"}[The effect check];
{ref "attributes-limits-on-the-callee"}[Limits on the callee]); `sum`'s loads meet it under its own
`memory(argmem: read)`. The check reads only state that no resource owns: in FVM's terms it is a
step of an _access policy_, a checker whose state lies beside the memory
({ref "memory-layer-access-policies" (remote := "fvm")}[FVM's manual, "Access policies"];
{ref "from-fvm-the-access-policy"}[The access policy]). So the owned memory passes it unchanged,
for a read and a write alike.

The specification states the check's success as a _policy pass_ on the state,
{name LLVM2Lean.IR.Own.PolPass}`PolPass` `Φ s q n write`: the policy, at the state `s`, lets the
access of `n` bytes through `q` pass, to a policy state where `Φ` holds. `Φ`, the fact on the
state that the proof carries, holds before the access, and the pass says that it holds again
after. A read must also come back whole: the check can make
some bytes of a read poison rather than raise undefined behaviour, a byte that a write-only limit
hides until it is written or an `initializes` parameter's byte not yet written
({ref "attributes-the-initializes-attribute"}[The initializes attribute]), and the pass
excludes both.

Under a policy pass,
{name LLVM2Lean.IR.Own.ltripleL_checkInstEffect_policed}`ltripleL_checkInstEffect_policed` says that
the check is never undefined behaviour and that `Φ` holds after it. On the fast path
({ref "program-logic-memory-corollaries"}[Memory corollaries]) the pass holds at once, the state
unchanged.

Some passes change the fact, from `Φ` before the access to `Ψ` after it. A store through an
`initializes` parameter marks the bytes it wrote; a write under an activation that tracks its
writes is noted; and the default configuration, which checks `noalias`, updates the activation's
record of the bytes accessed through each `noalias` parameter and through other pointers
({ref "attributes-noalias"}[noalias]).

The check is specified alone: FVM's rule for a policed access, the check and its access together,
does not match an instruction's step, which runs other steps between them. Atomic accesses follow
the same plan, an atomic store as the policy's atomic write, an `atomicrmw` as one
read-modify-write, and a `cmpxchg` as its read, its write checked after the exchange when it
succeeds, a check specified on the fast path only
({ref "memory-model-atomic-accesses-on-one-thread"}[Atomic accesses on one thread]). Their
`nosync` rule is judged at the end of the step (`nosyncLate`), not by the check, and the atomic
pass states its condition: the ordering cannot synchronise, or no live activation is `nosync`
({name LLVM2Lean.IR.Own.SyncOK}`SyncOK`).

# From whole-state proofs
%%%
tag := "ownership-from-whole-state-proofs"
%%%

A whole-state proof becomes a local triple wherever the step it covers provably keeps every owned
resource, so such a step needs no second specification, nor a function whose whole-state contract
keeps its caller's state a second proof. There are two routes.

*Steps that leave the memory alone.* LLVM's per-instruction specifications of the whole-state logic
({ref "program-logic-specifications-and-vcgen"}[Specifications and vcgen]) are _plain triples_,
triples over the whole state ({ref "logic-layer" (remote := "fvm")}[FVM's manual, "The
program-logic layer"]). They are registered for the walks of the next sections: `llvm_lvcgen`
turns them into local triples by FVM's rules
({ref "memory-layer-steps-that-leave-the-memory-alone" (remote := "fvm")}[FVM's manual, "Steps that
leave the memory alone"]), and the body walk, whose proof is a plain triple, applies them as they
are. A specification that says the step does what a smaller program does
turns that program's local triple into the step's, and a deterministic step's specification gives
its answer with the state kept.

*A proof with a relation.* A second whole-state triple says what the program does to the memory:
every finished run, returning or failing, ends in a memory related to its start by a relation
`Rel`, and `Rel` keeps every owned resource. Then the first triple is a local triple whose owned
memory passes the run ({name LLVM2Lean.IR.Own.ltripleL_of_rel}`ltripleL_of_rel`). Four relations
serve:

- the identity, for a step that leaves the memory as it was;
- the pop of a memory frame that holds no block, which a function without `alloca` makes at its
  `ret`: the pop changes the global part only, so every cell and record is as it was;
- the escape of a block, which `ptrtoint` makes: it sets the block's `escaped` flag, in the global
  part, so every cell and record is as it was;
- a whole call that gives back every block and its contents, as a whole-state contract that keeps
  its caller's state says ({ref "program-logic-function-contracts"}[Function contracts]), with the
  memory invariant at its end, which every call keeps: so a function proved on the whole state,
  by a contract total and free of outcomes, is called from a proof over owned memory
  ({name LLVM2Lean.IR.Own.ltripleL_call_of_kept}`ltripleL_call_of_kept`).

# The walk
%%%
tag := "ownership-the-walk"
%%%

The tactic `llvm_lvcgen` proves a native contract by walking a function's basic blocks. It is FVM's
_symbolic executor_ `lvcgen`, which matches each step to a specification, and the owned parts the
specification asks for to the owned memory
({ref "memory-layer-the-symbolic-executor" (remote := "fvm")}[FVM's manual, "The symbolic
executor"]). An LLVM basic block is a program of the block monad, not of the semantic monad, and its
steps reach the memory through checks, so LLVM supplies four things.

1. *The block monad flattened.* In the block monad a jump is an exception
   ({ref "program-logic-the-block-view"}[The block view]). On the literal block, the definitions
   that run it, from the instructions' steps to the jump, unfold into a program of the semantic
   monad. A call instruction stays whole until the walk reaches it, since its run branches on the
   call's result, and the rest of the block unfolds inside each branch.
2. *Specifications for both kinds of step.* The memory-free steps go through the whole-state
   specifications ("From whole-state proofs"); the memory steps through local specifications,
   some registered once (a store, the pop of a memory frame), others given to the tactic by the
   proof that needs them (the loads over owned arrays, the effect check).
3. *Facts on the state kept.* A load's specification comes with a _keep lemma_: the load writes
   nothing, so every fact on the state crosses it. A step guarded by a fact and then deterministic,
   such as a `getelementptr` on one 64-bit index, is taken through its guarded whole-state
   specification, under which the other facts stay.
4. *Side conditions* by LLVM's simplification set: an operand read in a literal value environment,
   a literal attribute set or an opcode without undefined behaviour leaves no branch.

A call of the tactic reads `llvm_lvcgen [d, h₁] specs [s₁, s₂] invariants [I, μ] using h₂`:
definitions to unfold and facts to rewrite with, local specifications to add, a cut map and
measure for a loop the walk meets inside the program, and facts that close the goals left. LLVM's
proofs cut the graph into blocks first (below), so no walk meets a loop and none uses
`invariants`. A fact in `using` only closes goals, so a fact that
should decide a branch, such as the absence of an overflow that removes a `poison` branch, goes in
the first clause.

The goals left carry names: at a block's end, `bb<l>` for a
jump to block `l`, `ret` for a return and `ub` for undefined behaviour raised; a step's side
condition by its instruction's opcode (`load`, `gep`). The proof kits name them after the source's
labels instead ({ref "kits-named-verification-conditions"}[Named verification conditions]).

A function's graph is proved one basic block per declaration. The _cut map_ gives each block's
entry an assertion, and the _measure_, a number at each entry, decreases at every jump, which rules
out a run that never ends. FVM's _block triple_ ({name}`FVM.Memory.BlockTriple`) states, for every
block, that from its entry's assertion it ends in a jump to a block whose assertion holds with the
measure down, or in the function's postcondition. Each block is a lemma proved by `llvm_lvcgen`,
and FVM's rule for a body, {name}`FVM.Memory.LTriple.runBM_total`, assembles them, each with its own
heartbeat budget and kernel check.

# The body walk
%%%
tag := "ownership-the-body-walk"
%%%

The tactic `llvm_bwalk` is FVM's _body walk_ on LLVM's blocks
({ref "memory-layer-the-body-view" (remote := "fvm")}[FVM's manual, "The body view"]). In the body
view, the owned memory is one hypothesis about the state, a list of owned parts called _atoms_
({name}`FVM.Memory.Body`), and each memory step is a backward rule that names the position of the
atom it uses. The walk searches for nothing.

A second walk exists for its cost: `lvcgen` matches atoms at every request, at a cost that grows
with the atoms owned and the facts gathered, which LLVM's checks make many, while the body walk's
price is the positions a proof writes. Both prove the same local triples, so the choice is made per
function body, unseen by its callers.

LLVM supplies three things. A body-walk proof is a plain triple over the whole state, so the block
is walked over the block monad as it is written, with no flattening. The memory steps' local
specifications are restated in the body view's shape: a load
over guarded stored bytes, the effect check through the policy, the `ret`'s pop of a memory frame
that holds no block. By default, though, the walk takes a plain access's effect check through its
guarded whole-state specification, as `sum`'s loads do. And `llvm_bentry` opens a block from its
entry's assertion, so that a proof names its facts before the walk.

An `alloca` makes a new atom, a _slot_: the new block's cells owned in full with its record, either
unwritten ({name LLVM2Lean.IR.Own.slotU}`slotU`) or holding an integer, which a store changes and
a load reads. At the `ret`, the pop of the memory frame that holds the
slots' blocks makes their records dead, which is how a stack block ends, and the slots are dropped
({ref "memory-access-alloca"}[alloca]; {ref "memory-lifetime"}[Lifetime]). The pop of any memory
frame takes its blocks' records in full and gives them back dead.

`sum` shows both walks. Its contract over the stored bytes is proved in body mode: each block walked
by `llvm_bwalk`, the blocks assembled by {name}`FVM.Memory.LTriple.runBM_body`, `runBM_total`'s form
in the body view. A second contract owns nothing, for an empty array, whose body reaches only its
entry and exit blocks; `llvm_lvcgen` walks it. Its loop block, label 2, shows the syntax. `BB … 2 ρ`
is the block's triple; `llvm_bentry` opens the entry, its variables `c` and `i` named after the cut
map's binders, and `rename_i` names its fact `hix`, `i < |xs|`; the load's local specification goes
through `LTriple.bodySpecAtLit`, which names the atoms before and after it, the one `ownStoredG`,
and its position, after the empty list. The goals left are the load's room and effect check, then on
each edge the measure's decrease and the cut map's assertion.

```lean
namespace OwnershipChapter

open Lean.Order Std.WP LLVM2Lean FVM FVM.Memory LLVM2Lean.IR LLVM2Lean.IR.MemInst
open LLVM2Lean.IR.Own MProp BenchProofs.B2 BenchProofs.B2.Sum

variable {w : Who}

example (mdl : Module) (g : FnId) (s₀ : St) (m₀ : Mem) (q : Ptr) (π : Perm) (bs : List Byte)
    (xs : List (BitVec 32)) (n : BitVec 32) (call : CallTarget → M Ret) (R : LProp)
    (hK₀ : GuardsKept m₀ s₀.mem) (hR₀ : ReadsInts 32 (globOf s₀.mem) q bs xs)
    (hL : xs.length = n.toNat) (hn : n.msb = false) (hov : NoOv xs) (ρ : Env) :
    BB mdl g s₀ q xs n (ReadInvG g s₀ q xs.length) (ownStoredG m₀ 32 q π .read 4 xs.length bs)
      call R 2 ρ := by
  llvm_bentry
  rename_i hix
  have hL31 := len_lt xs n hL hn
  have hs1 := saddOverflow_one64 i (by omega)
  have hu1 := uaddOverflow_one64 i (by omega)
  have hi1 := toNat_add_one64 i (by omega)
  have hn64 : (n.setWidth 64).toNat = n.toNat := by simp; omega
  have hovD : (xs.getD i.toNat 0#32).saddOverflow (psum xs i.toNat) = false := hov _ hix
  have h0 : 0 < xs.length := by omega
  try simp only [BitVec.ofNat_eq_ofNat] at hs1 hu1
  llvm_bwalk [LTriple.bodySpecAtLit (body_loadInt32G_stored (π := π) (acc := .read)
      (L := xs.length) (ReadInvG g s₀ q xs.length) (fun _ h => h.kept hK₀)
      (fun _ h => h.readsInts hR₀) i.toNat hix rfl DivPost.total) R
      [ownStoredG m₀ 32 q π .read 4 xs.length bs] [ownStoredG m₀ 32 q π .read 4 xs.length bs]
      [] [] rfl rfl]
    using hs1, hu1, hovD
  case vc1 =>
    rename_i hb
    rw [Logic.allocSize_arr4_i8]
    exact hb.facts.room32 hK₀ (hb.head_fact fun _ h => h.1) hix
  case vc2 => rename_i hb; exact (hb.facts.pass h0).effectOK rfl rfl rfl
  all_goals rename_i hb' hc
  all_goals simp only [beq_iff_eq, ← BitVec.toNat_inj, hi1, hn64] at hc
  all_goals simp only [Logic.eval_add, Logic.icmp_eq, hs1, hu1, Bool.false_and,
    Bool.and_false, Bool.or_false, PVal.poisonIf_false]
  case vc3 => simp [μ, Env.jump]; omega
  case vc5 => simp [μ, Env.jump, hi1]; omega
  case vc4 =>
    simp only [cutBody, envS]
    refine ⟨c, ?_, hb'⟩
    have hx : xs.length = i.toNat + 1 := by omega
    simp [Env.jump, hx, psum, List.getD_eq_getElem?_getD]
  case vc6 =>
    simp only [cutBody, envS]
    refine ⟨c, i + 1#64, ?_, by rw [hi1]; omega, hb'⟩
    simp [Env.jump, hi1, psum, List.getD_eq_getElem?_getD]

end OwnershipChapter
```

# Calls in a body
%%%
tag := "ownership-calls-in-a-body"
%%%

A function's native contract is proved once, from its body; a call of it then costs one
specification, the callee's contract. The frame rule carries the caller's owned memory across, and
its facts on the state cross as "Local triples" sorts them.

*A contract from a body.* A call of a defined function is its entry, then its body
({ref "calls-entering-a-function-and-resuming-its-caller"}[Entering a function and resuming its
caller]). The entry starts the callee's activation: it pushes a memory frame that holds no block,
pushes the activation's record, and roots the pointer arguments as the callee's attributes ask. It
changes no block and no byte, so every owned resource passes it, and a local triple of the body
gives the call's. Three rules do so:

- {name LLVM2Lean.IR.Own.ltripleL_call_of_body}`ltripleL_call_of_body`, for any entry, from a body
  proved from the exact state that entering makes (`gcd`'s, {ref "examples-a-loop"}[A loop]);
- `ltripleL_call_unrooted`, its case where no argument needs a root, the body starting inside the
  call with an empty memory frame (the first page, {ref "how-to-verify-the-proof"}[The proof]);
- `ltripleL_call_fn` with `ltripleL_enterFn`, from any whole-state triple of the entry, so that the
  body starts from an invariant of the proof's choosing (`sum`'s, and `str_len`'s in
  {ref "examples-an-array-in-memory"}[An array in memory]).

*What the callee keeps.* Inside the call, a reader keeps its caller's blocks and bytes and a writer
the caller's global entries; the `ret`, a pop of the memory frame, turns these into the relations of
"Local triples", one pop rule per relation:

:::table +header
*
  * pop rule
  * the body's facts at the `ret`
  * the call's relation
  * for
*
  * `ltripleL_popFrame_keptU`
  * inside the call, its memory frame holding no block
  * `St.Kept`
  * a reader entered without roots
*
  * `ltripleL_popFrame_kept`
  * the caller's state kept inside the call (`InCallKept`)
  * `St.KeptR`
  * a reader entered with roots
*
  * `ltripleL_popFrame_keptG`
  * the caller's global entries kept (`InCallG`)
  * `KeptG`
  * a writer
*
  * `ltripleL_popFrame_wr`
  * writes only inside `W` (`InCallWR`)
  * `St.WritesOnlyR W`
  * a reader that escaped a block, or a writer of `W`
:::

`U` marks the unrooted pop; the `R` of `St.KeptR`, the rooted relation.

*The call rule.* The two guards of {ref "program-logic-what-a-call-keeps"}[What a call keeps] are
facts on the global part that the rely does not keep.
{name LLVM2Lean.IR.Module.call_rule}`Module.call_rule` gives them back: a fact on the global part
that every pair related by `CallKept` keeps ({ref "program-logic-what-a-call-keeps"}[What a call
keeps]) may be added to a call's local triple, to its precondition and to its postcondition at a
return. The guards are such facts, as are their conjunctions and universal statements. The rule does
not give the caller's owned memory, which the frame rule carries.

*At the call site.* The walk is given the callee's contract; the rest of the call instruction has
rules of its own: the call's beginning, decided on the literal module, the arguments' checks, a
`tail` call's hiding of the caller's memory frame, when it holds no block and no argument is
`byval`, which changes nothing ({ref "calls-tail-calls"}[Tail calls]), and the resumption with the
checks of the result ({ref "attributes-a-calls-result-one-combined-check"}[A call's result, one
combined check]). A returned integer under a `range` leaves the range as a goal.

*The caller's facts across the call.* At the call site, the caller names a fact `Φ` before the call
and a fact `Ψ` after it, `Ψ` following from `Φ` through the callee's relation
({name LLVM2Lean.IR.Own.ltripleL_call_keepTo}`ltripleL_call_keepTo`); its case `Ψ = Φ` is
`ltripleL_call_keep`.

A writer's relation keeps the facts that the caller's activations let accesses through its pointers
pass (`CallerPasses`, `ArgPassR`), the guards of its blocks, and any fact on the policy's state that
reads the activations' records as they are and the root flag and the next activation id only as
lower bounds, since a callee may set the flag and take ids. It does not keep the fast path's fact,
that no pointer carries a root, which a callee that roots its argument ends.

*The order of the rules.* The walk takes the first rule whose program matches, without trying the
next, so the library registers the rule for a defined result before the general one. The rule for
an argument covers every attribute set that asks for no action when the call ends; a set that does
(`byval`, `dead_on_return`, `returned`) has no rule over owned memory, and the walk leaves a goal no
proof closes.

*Built-ins.* A call of a built-in library function is its steps composed from local triples: the
checks of its arguments, the built-in under its own limits, the checks of its result
({ref "library"}[Library functions]). `strlen` over an owned C string and `memcpy` between two
owned areas have such contracts.

# Floating point steps
%%%
tag := "ownership-floating-point-steps"
%%%

The walk takes the floating-point steps at `double`, and `sitofp` and `uitofp` at `float` too, and
never decides a case that it cannot prove. An arithmetic result is a choice among candidates
({ref "floating-point-floating-point-results-as-choices"}[Floating-point results as choices]), and
choosing may read the oracle ({ref "semantics-oracles"}[Oracles]), which changes the state. The step
is not deterministic, so the walk's ways with a whole-state specification that need no guard, a
smaller program or a deterministic answer, do not take LLVM's specification of it. The steps are
taken in four ways:

- comparisons without `nnan` or `ninf` on defined operands, `select`, `fptosi` and `fptoui`, and
  `sitofp` and `uitofp` without flags on a defined operand: through their whole-state
  specifications ({ref "program-logic-floating-point-specifications"}[Floating point
  specifications]);
- an arithmetic step without flags, on defined operands, whose result is not a NaN: through a
  guarded form ({name LLVM2Lean.IR.Own.triple_fbinVal_double_bits}`triple_fbinVal_double_bits`),
  since the exact bits are then the only candidate and a single candidate reads nothing, unless
  the configuration makes every operation read; the guard is left as a goal;
- arithmetic under any flags, `llvm.fma` and `llvm.fmuladd`, and `fneg`, `fpext` and `fptrunc`
  without flags: through local specifications that keep every candidate value;
- comparisons with `nnan` or `ninf` or on an undefined operand, `fneg`, `fpext` and `fptrunc`
  with flags, and `sitofp nsz`
  and `uitofp nsz`: the walk leaves them as goals. The proof rewrites a flagged `fneg`, `fpext` or
  `fptrunc` to a choice and takes the choice's local specification, and unfolds a `nsz`
  conversion by hand.

The proof chooses between the guarded form and the specification that keeps every value: the walk
tries a local specification the proof gives it before any whole-state one.

# Recursion and loop invariants
%%%
tag := "ownership-recursion-and-loop-invariants"
%%%

A recursive function, or a group that call each other, has a rule in each logic: FVM's rules on
the big step for whole-state triples
({ref "logic-layer-contracts-of-recursive-functions" (remote := "fvm")}[FVM's manual, "Contracts of
recursive functions"]), ProofKit's `call_rec_rel` for a relational contract in the semantic monad
({ref "kits-proofkit"}[ProofKit]), and two rules over owned memory, below. The package's case
studies `fact_rec` and `ackermann` use none: a Lean induction on a measure of the arguments gives
the recursive call's contract, which `ltripleL_call_keep` takes at the call site
({ref "examples-a-call"}[A call]).

The rules over owned memory range over a family of contracts indexed by a _logical call_, a value
mapped to the call it makes. For a function that reads an array, a logical call is the pointer and
length it receives, the elements the array holds and the caller's state, mapped to the call with
that pointer and length. Functions that call each other are one family, whose logical calls cover
them all ({ref "memory-layer-loops-graphs-and-recursion" (remote := "fvm")}[FVM's manual, "Loops,
graphs and recursion"]).

*Total correctness* takes a measure into a well-founded order, and the body proves each recursive
call's precondition, whose pure conjunct is the measure's decrease
({name LLVM2Lean.IR.Own.ltripleL_call_rec_total_wf}`ltripleL_call_rec_total_wf`;
{ref "memory-layer-total-rules" (remote := "fvm")}[Total rules]). A measure that the state holds,
such as the length of a list in memory, is a ghost index of the precondition.

*Partial correctness* takes fixpoint induction: the body runs at an approximant of the meaning of
calls, below the big step, with the recursive calls going through the approximant
({name LLVM2Lean.IR.Own.ltripleL_call_rec}`ltripleL_call_rec`;
{ref "memory-layer-partial-correctness" (remote := "fvm")}[Partial correctness]). A callee outside
the family keeps there the contract it has at the big step, weakened to partial correctness, so a
recursive function that also calls a function proved apart uses that function's contract. Whether a
run that never ends breaks a `mustprogress` obligation is refuted apart, activation by activation
({ref "progress-the-modular-rule"}[The modular rule]).

Both rules also come in the shape that the rule of "Calls in a body" takes at a call site, so the
recursive call is an ordinary call there and its decrease one more goal.

A loop is proved by FVM's cut map built from parts: a functional part per label, the facts every
block keeps, the owned memory. For a function that reads an array through its first argument, as
clang's `-O1` compiles it, the facts are the same for every such reader: the state inside the call
as it was, the reads passing, the range readable, aligned and with room.
{name LLVM2Lean.IR.Own.ArrReadInv}`ArrReadInv` states them once, so a proof of such a reader writes
only the functional part per label.

# Back to whole-state statements
%%%
tag := "ownership-back-to-whole-state-statements"
%%%

A native contract is _lifted_ to a whole-state statement with one hypothesis added, the memory
invariant ({ref "memory-the-memory-invariant-and-its-laws"}[The memory invariant and its laws]), so
that results are stated as {ref "program-logic"}[The program logic] states them and callers on the
whole state use them. A local triple says nothing of a memory without the invariant: its definition
starts from a well-formed memory. The hypothesis costs a caller little: a run starts from the empty
memory, which has it, and every call and every whole run keeps it.

The lifting itself is {name LLVM2Lean.IR.Own.triple_of_ltripleL}`triple_of_ltripleL`. The
whole-state precondition must give the invariant and the owned resource; the owned resource at the
return must give the postcondition. What the call keeps of its caller's state comes back as pure
facts of the postcondition. An array as loads see it gives its stored bytes, owned in full and read
as its values: the wider resource of "Owned arrays". The tactic `llvm_from_native` applies the
lifting and finds these side facts.

A writer's contract says more once lifted. At a start state, the assertion beside it can be taken to
be exactly the rest of the memory, so at the return the call has written only inside the cells it
owns and has kept every block's record: its modifies clause
({ref "program-logic-modifies-clauses"}[Modifies clauses]) follows from the frame rule.

`sum`'s whole-state statement is lifted from its two native contracts: the one over the stored bytes
for a non-empty array, and the one that owns nothing for an empty one:

```lean
namespace OwnershipChapter

open Std.WP LLVM2Lean FVM FVM.Memory LLVM2Lean.IR LLVM2Lean.IR.MemInst LLVM2Lean.IR.Own
open BenchProofs.B2.Sum

variable {w : Who}

example (mdl : Module) (g : FnId) (hg : mdl.funcs[g]? = some sumMod.f0)
    (a : Ptr) (xs : List (BitVec 32)) (n : BitVec 32) (hL : xs.length = n.toNat)
    (hn : n.msb = false) (hov : NoOv xs) (tys : List Ty) (s₀ : St) :
    ⦃fun _ s _ => s = s₀ ∧ g ∉ s.active ∧ (0 < xs.length → s.CallerPasses a false) ∧
      IntArrOrNull s.mem 32 4 4 a xs ∧ s.mem.Wf ∧ NoArgFrag (storedBytes s.mem a (xs.length * 4))⦄
      Module.call {} mdl ⟨.fn g, [.ptr (.val a), .int 32 (.val n)], tys, {}⟩
    ⦃fun r _ s _ => r = .ret (.int 32 (.val (psum xs xs.length))) ∧ St.KeptR s₀ s; ET⦄ :=
  sum_rel mdl g hg a xs n hL hn hov tys s₀

end OwnershipChapter
```

The precondition names no owned resource. It states the array as loads see it, `i32` elements 4
bytes apart and aligned to 4, or a null pointer when the array is empty
(`IntArrOrNull s.mem 32 4 4 a xs`); every element loads with its value, which gives the guards. The
lifting adds the memory invariant (`s.mem.Wf`). Every specification over an integer array carries
one more hypothesis, {name LLVM2Lean.IR.Own.NoArgFrag}`NoArgFrag` of the array's stored bytes:
they hold no fragment of a pointer based on a parameter, since an integer load of such a fragment
is `unsupported` while that parameter's `captures` keeps its address private
({ref "pointers-address-capture-on-definitions"}[Address capture]). Data bytes hold none, and on a
concrete state `decide +kernel` proves it. The exception postcondition excludes every outcome and
divergence.

*Bug theorems.* A _bug theorem_ refutes a property of a function: no contract of it holds. Two
lemmas reduce one to a native contract that owns nothing. A total one that fixes the function's
result from a start state forces that result, so a property asking for another fails
({name LLVM2Lean.IR.Own.ltripleL_forces}`ltripleL_forces`); one whose every run ends in an
outcome, its error assertion naming the outcome, refutes every property that excludes outcomes.
Owning nothing, the start state needs only a well-formed memory, which the empty state has; the
bench's refuted functions are proved so
({ref "examples-the-bench-proofs-and-the-case-studies"}[The bench proofs and the case studies]).

*A contract that applies.* A contract that no state meets proves nothing, so a test shows a
concrete state that meets the precondition
({ref "memory-layer-a-triple-that-applies" (remote := "fvm")}[FVM's manual, "A triple that
applies"]). {name LLVM2Lean.IR.Own.globalsMem}`globalsMem` builds a well-formed memory of global
blocks by evaluation, on which the guards and the whole-state arrays are decided.

# System calls
%%%
tag := "ownership-system-calls"
%%%

A system call reads and writes two memories: the caller's bytes and the kernel's objects, the
descriptor table and the open file descriptions behind it
({ref "library-system-calls"}[System calls]). Its contract is a local triple through the pair of
the memory and the OS state ({ref "from-fvm-the-os-library"}[The OS library]), and owns a kernel
object as it owns a block: {name LLVM2Lean.IR.Own.osPt}`osPt` is the points-to of the object's one
cell, with a permission and the object's contents. A proof that makes no system call never meets
the pair, since a triple through the memory alone lifts to it.

The contracts take `cfg.osSource = .oracle` ({name LLVM2Lean.IR.SemCfg.osSource}`SemCfg.osSource`)
as a hypothesis, as do the case studies, so they hold for a run whose answers are the
environment's. A run that takes its answers from a file or a record is outside them
({ref "library-where-the-answers-come-from"}[Where the answers come from]).

*A call over several steps.* The rule for a built-in's call reaches a call that ends in its first
step, and a POSIX entry whose call goes on keeps its next phase in its frame and runs it at the
frame's next step ({ref "library-the-posix-entry"}[The POSIX entry]). So the POSIX entry has its
own rule, {name LLVM2Lean.IR.Own.ltripleO_call_posix}`ltripleO_call_posix`, which chains a
triple per section through any lens. The contracts built on it cover:

- `write` to an outside stream, over two sections; `read` from one; and `close` of a stream whose
  description holds its last reference;
- `read`, `write`, `close`, `lseek` and `fstat` on a descriptor that names no description: `-1`,
  `EBADF` in `errno`;
- `fstat`, with the 144 bytes of some metadata; `lseek` on a regular file or a directory, whether
  or not its description is shared, and on a stream, where it fails with `ESPIPE`;
- `getpid`, `getppid`, `clock_gettime`, `getrandom` and `_exit`.

The case study `Tests/CaseStudies/OwnTests/WriteClose.lean` chains `write`, `close` and `write`
on descriptor 1: the last returns `-1` with `EBADF` in `errno`, the slot is free and the
description closed. It proves the three calls chained from a state whose OS state has started
(`PosixCall`); in `main`'s run the OS state starts at the first `write`, the program's first OS
entry, so the theorem does not reach that run. Nor does it prove `main`'s whole body, since no walk
runs a body through the pair.

*The raw entry.* An intrinsic has no frame
({ref "intrinsics-an-intrinsic-runs-in-its-callers-frame"}[An intrinsic runs in its caller's
frame]), and the raw entry runs all of a call's sections in its caller's step, so the POSIX
entry's call rule does not apply. Its contracts are triples of the intrinsic's step
itself, the sections chained in one program
({name LLVM2Lean.IR.Own.ltripleG_syscall}`ltripleG_syscall`): `getpid`, `gettid` (the process
id, as the table's calls run on the main thread), `getppid`, `exit_group`, `write` to a stream,
`clock_gettime` of a clock that may go back and `getrandom`. A contract takes the resolution of an
address word as a hypothesis ({name LLVM2Lean.IR.Own.RawResolves}`RawResolves`): the word reaches
its block only by resolving as `inttoptr` does
({ref "pointers-resolving-a-pointer-made-from-an-integer"}[Resolving a pointer made from an
integer]). The hypothesis follows from the `ptrtoint` of a pointer into an alive block
({name LLVM2Lean.IR.Own.RawResolves.of_expose}`RawResolves.of_expose`), given the memory
invariant, no dead block of the running thread's stack holding the address, no parameter shadow on
the block, and exposure standing for the block: always for a global, a constant or a function, and
for a stack or heap block only when every definition of the module is `optnone`. The case study
`Tests/CaseStudies/OwnTests/RawHello.lean` chains a raw `write` of `hello\n` and an `exit_group`
with status 3, and takes the cast's state and the block's record in place of the hypothesis.

*`lseek` under the position lock.* A directory, or a description whose reference count is not 1,
takes the description's position lock, and the lock's release advances its word's version in the
description's cell on every path, a failure included. A fraction of the cell cannot be written, so
the contract owns the cell in full and gives it back with the new offset and that version advanced
({name LLVM2Lean.IR.Own.ltripleO_call_lseek_offset}`ltripleO_call_lseek_offset`). A regular file
that counts one reference takes no lock, and its contract gives the cell back holding exactly the
new offset ({name LLVM2Lean.IR.Own.ltripleO_call_lseek_file}`ltripleO_call_lseek_file`). Both cover
the origins `SEEK_SET`, `SEEK_CUR` and `SEEK_END`; a larger origin on a description with an offset
has no contract.

*Clocks.* A clock that never goes back, such as `CLOCK_MONOTONIC` or `CLOCK_BOOTTIME`, keeps its
last reading in a cell of its own. The first reading creates the cell and its record, both owned
after the call
({name LLVM2Lean.IR.Own.ltripleO_call_clock_gettime_first}`ltripleO_call_clock_gettime_first`),
and a later reading owns the cell in full and returns a reading no earlier than the last, which the
cell then holds
({name LLVM2Lean.IR.Own.ltripleO_call_clock_gettime_next}`ltripleO_call_clock_gettime_next`). The
wall clocks and the calling thread's own time keep no reading, and
{name LLVM2Lean.IR.Own.ltripleO_call_clock_gettime}`ltripleO_call_clock_gettime` covers them; the
raw entry's contract is for those clocks only.

# What the walks cover
%%%
tag := "ownership-what-the-walks-cover"
%%%

The semantics' status words, such as `unsupported` ({ref "semantics-runs-and-outcomes"}[Runs and
outcomes]), say what a run does; this table says how a proof goes. For the main constructs, the
walks take each through a _local specification_ over owned memory; through a
_whole-state specification_, plain or guarded by a fact; as a _goal_ left to the proof and never
decided by the walk; or through _no rule_. A function that needs a construct with no rule is proved
on the whole state, as far as that logic reaches ({ref "program-logic-what-the-logic-covers"}[What
the logic covers]), and called through its contract.

:::table +header
*
  * construct
  * how the walks take it
*
  * integer `bin` operations, `icmp`, `zext`, `trunc`, `sext`, `select`; integer min, max, `abs`
  * whole-state specification
*
  * `br`, `switch`, `phi`, `ret`
  * the block's own definitions, unfolded
*
  * `undef` and `poison` integer constants
  * whole-state specification: poison
*
  * a global's address
  * local specification, from a fact naming its entry in the address table
*
  * `getelementptr` on one 64-bit index, by a signed index, or constant
  * guarded whole-state specification
*
  * plain `load` and `store`: integers, pointers, struct fields, list links
  * local specification
*
  * the effect check of an access
  * local specification under a policy pass; on the fast path, and by default in the body walk,
    guarded whole-state specification
*
  * atomic `load`, `store`, `cmpxchg`, `atomicrmw`, `fence`, on one thread
  * local specification
*
  * `alloca`; the pop of a memory frame at `ret`
  * local specification
*
  * `ptrtoint`
  * local specification, but not of an `unnamed_addr` constant or function, a label address, or a
    pointer whose parameter's `captures` keeps its address
*
  * floating point at `double`
  * as "Floating point steps" says; comparisons with `nnan` or `ninf` or on an undefined operand,
    flagged `fneg`, `fpext`, `fptrunc` and `nsz` conversions are goals
*
  * a direct call of a defined function
  * the callee's contract
*
  * a call of a memory-free intrinsic
  * whole-state specification
*
  * `strlen`, `memcpy`
  * local specification
*
  * an `initializes` parameter at an exit that leaves no byte of its ranges unwritten; `noalias` in
    the default configuration
  * local specification
*
  * a returned integer under `range`
  * goal: the range
*
  * a call whose argument's attribute set asks for an action at its end (`byval`, `dead_on_return`,
    `returned`); a call of another external function; `invoke` (its resumption); vectors;
    `inttoptr`
  * no rule
:::

The walks add no reading of their own, but two of the semantics' readings show in their proofs.
`undef` is read as poison ({ref "readings-undef-read-as-poison"}[undef read as poison];
{ref "types-and-values-undef"}[undef]), so a constant `undef` that reaches a branch is undefined
behaviour in a native proof as it is in a whole-state one. And the bytes of an `initializes`
parameter that the function did not write become poison at its exit, a write that the other
activations judge as a store through the argument, and `unsupported` where a limit forbids it
({ref "attributes-the-initializes-attribute"}[The initializes attribute]). The specification of the
exit covers the quiet return, which leaves no byte unwritten of a range within the block, or whose
block is freed ({name LLVM2Lean.IR.FinalizeQuiet}`FinalizeQuiet`, as an out-parameter's proof has
it): it then asks no limit, judges nothing and writes nothing.
