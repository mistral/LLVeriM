# Benchmark B2: pointer arguments, memory and loops

B1 (`bench/b1/README.md`) proved nine bug-fix cases, nine small integer-only functions with
Snappy's one-line helper. B2 measures the program logic on code that B1 never exercised: **pointer
arguments, loads and stores through `getelementptr`, and loops**, compiled by Clang at its default
`-O1`, with the attributes it infers.
Eight classic C functions, each proved at the call level (a contract on `Module.call`) with **total
correctness and UB-freedom** (`ET`: no outcome, so no UB, `unsupported` or ill-formed run, and no
divergence) and a functional property. Each function's contract is relative to the caller's state
and holds from any caller that lets the function's accesses through its pointer arguments pass
(`StG.CallerPasses`), Clang's own `-O1` callers included. `sum`, `add_all` and `copy` are used
without unfolding by three callers as Clang compiles them (`SumCaller.lean`, `WriterCaller.lean`),
and a whole `-O1` program, a `main` calling `sum`, is proved: its run returns 10 at every oracle
(`Main.lean`; see *What the contracts cover*).

## Setup

* Sources: `bench/b2/src/*.c`: the eight functions and `insert` (not proved), one per file;
  `arr_max_double.c`, `arr_max` over `double` (the first floating-point proof, `ArrMaxDouble.lean`);
  `push.c`, the list builder of `ListLen.lean`'s check (`pushMod`); and the callers: `twice.c`,
  `writers.c` (`add_then_sum`, `copy_then_sums`) and `main_sum.c`, each with its callees' C copied
  in. The callees are marked `noinline` there: `-O1` inlines them otherwise
  (and folds `main` to `ret i32 10`), which leaves no call to prove with the callee's contract. A
  callee's instructions are then those compiled from its own file; its attribute group gains
  `noinline` (and, in `writers.c`, `"no-builtins"`), and metadata numbers differ. IR:
  `bench/b2/ll/`, produced by `sh bench/b2/gen.sh` (clang 23.1.3,
  `--target=x86_64-unknown-linux-gnu`): `NAME.O1.ll` (the version proved), `NAME.O2.ll` (default
  `-O2`) and `NAME.O2nv.ll` (`-O2` without vectorisation or unrolling). Each proof's `ll_def` is
  byte-identical to its `NAME.O1.ll` (`bin_search.O2.ll` for the `-O2` proof; checked).
* **Compile flags.** None beyond the target, `-std=c11` and the IR output, so Clang's
  `FunctionAttrs` infers attributes. Every function is `nofree norecurse nosync nounwind`, every
  parameter `noundef`; the pointer parameters and the functions' `memory(...)` are:

  | function | pointer parameters | `memory(...)` |
  |---|---|---|
  | `sum`, `find`, `bin_search`, `arr_max` | `%a`: `nofree readonly captures(none)` | `argmem: read` |
  | `str_len` | `%s`: `nofree readonly captures(none)` | `argmem: read` |
  | `add_all` | `%a`: `nofree captures(none)` | `argmem: readwrite` |
  | `copy` | `%dst`: `noalias nofree writeonly captures(none)`; `%src`: `noalias nofree readonly captures(none)` | `argmem: readwrite` |
  | `list_len` | `%p`: `nofree readonly captures(address_is_null)` | `read, inaccessiblemem: none, target_mem: none` |
  | `twice` | `%a`: `nofree readonly captures(none)` | `argmem: read` |
  | `add_then_sum` | `%a`: `nofree captures(none)`; `%b`: `nofree readonly captures(none)` | `argmem: readwrite` |
  | `copy_then_sums` | `%dst`: `nofree captures(none)`; `%src`: `nofree readonly captures(none)` | `argmem: readwrite` |
  | `main` | none | `none` |

  `bin_search` at `-O2` also has `range(i32 -1, -2147483648)` on its result, `twice`
  `range(i32 -2147483648, 2147483647)` and `copy_then_sums` `range(i32 0, 2)`. Entering such a
  function gives its pointer arguments "based on" roots (`bindRoots`, docs: pointers, "Roots: what a
  pointer is based on"): the activation then judges every access, through its rights and the
  parameters' shadows, and the proofs go through the program logic's rules for rooted functions
  (*The proofs*). The callers call their callees in `tail` calls; `main` passes a constant global,
  `@__const.main.a`, marked `nonnull` at the call site.
  `str_len`, `copy` and `writers.c` also need `-fno-builtin`; otherwise `-O1` replaces the loops by
  calls to `strlen` and `llvm.memcpy`.
* **`-O2`.** `str_len` and `list_len` give the same body as `-O1`. `find` is the same up to value
  names. Default `-O2` **vectorises** `sum`, `add_all`, `arr_max` and `copy` (`<4 x i32>` loads,
  `llvm.vector.reduce.*`), which the logic cannot handle (see Gaps). Without vectorisation they
  are identical to `-O1`. `arr_max_double` is not vectorised at `-O2` (no vector type in
  `arr_max_double.O2.ll`); default `-O2` unrolls it by four, and without unrolling it is identical
  to `-O1`. `bin_search` at `-O2` is a different body, a rotated loop with 6 blocks
  instead of 8. It is proved separately (`BinSearchO2.lean`).
* Proofs: `LLVM2Lean/Tests/Bench/B2/<Name>.lean`, with shared definitions in `Common.lean`. They import
  `BenchProofs.B2.*` from `LLVM2Lean/Tests/Bench.lean`. Build one module at a time:
  `lake build LLVM2Lean.Tests.Bench.B2.Sum`.

### What the contracts cover

Every contract, `NAME_rel`, has the shape

```lean
⦃fun _ s _ => s = s₀ ∧ g ∉ s.active ∧ s.CallerPasses a false ∧ <points-to of the arguments>⦄
  Module.call {} mdl ⟨.fn g, [.ptr (.val a), .int 32 (.val n), …], tys, {}⟩
⦃fun r _ s _ => r = .ret … ∧ St.KeptR s₀ s; ET⦄
```

for every caller state `s₀` (a ghost), any argument types `tys` and no call-site attribute; the
pointer arguments may carry the caller's roots. Some postconditions also restate the arguments'
points-to, which follows from `St.KeptR` (`IntArr.congr`). The precondition is what entering with
roots needs of the caller: the function is not active (its `norecurse`: `NorecOK.of_not_mem`), and
for each pointer argument `q`, `StG.CallerPasses q w` (`w` for a write through it): the activation
ids are fresh (`StG.IdsBelow`: every live activation's id is below `StG.nextAct`, so the arguments'
new roots name no outer activation), `q`'s roots name taken ids, and the caller's activations let
the access through `q` pass (`StG.passesPtr`: by their roots and rights on it, or by exempting `q`'s
block, a stack block made while they run or a constant read, `LangRef c46feed:2341-2344`; it reads
the block's kind). An unattributed caller meets it with a root-free pointer
(`StG.CallerPasses.of_untaggedFree`: its activations restrict no access based on none of their
parameters, `StG.untaggedFree`), an `-O1` caller with its own parameter's pointer
(`StG.CallerPasses.ofEntered`, `Spec/Call.lean`), its own `alloca` (`.stack`), a constant it lets
be read (`.const`) or a global its right on other memory lets be read (`.untagged`: a
`memory(read)` caller passing a mutable global). `sum` asks it for a non-empty array only (a null
`a` gets no root), `add_all` for a read and a write through `a`, `copy` for a write through `dst`
and a read through `src`.
`St.KeptR s₀ s` gives the caller its frames, activations, active functions, blocks and contents
back, so every fact it had about memory survives the call; the root flag and the next activation
id may grow, since entering with roots sets the first and takes an id (`St.Kept` fixes the flag
and says nothing of the id, so no such function's contract can state it).
The readers' contracts, `sum_rel`, `twice_rel`, `str_len_rel`, `find_rel`, `arr_max_rel`,
`arr_max_double_rel`, `bin_search_rel` and `bin_search_O2_rel`, are proved over owned memory (local
triples walked by `llvm_lvcgen`, `LLVM2Lean/IR/Own/`, no whole-state proof underneath, from a native
contract `NAME_call_bytes`), and their precondition also asks a well-formed memory (`s.mem.Wf`), as
every statement derived from them does; so are the writers' contracts, `add_all_rel` and
`copy_rel` (native contracts `add_all_local`, `copy_local`), and their call-site forms
`AddAll.add_all_rel_call` and `Copy.copy_rel_call`, which ask the same `s.mem.Wf`; and so is
`list_len_rel`, with the same `s.mem.Wf`, from the native contract `list_len_call_own` over the
list's links owned as cells (`ownCells`, `IR/Own/ListSeg.lean`), which the list as loads see it
gives (`own_lsegO_of_ptrChain`). Each contract that loads an integer array also asks, next to
`s.mem.Wf`, that the array's stored bytes hold no fragment of a pointer based on a parameter
(`NoArgFrag (storedBytes s.mem a …)`): an integer load of one reads an address a live `captures`
may keep private, which the semantics refuses (`IntReadOK`, `IR/Spec/Inst.lean`). A concrete
state discharges it by `decide +kernel`; data bytes always meet it (`NoArgFrag.intBytes`).

The older statements are corollaries for an unattributed caller (`(s.untaggedFree = true ∧
s.IdsBelow)` and root-free pointers): `sum_spec`, `arr_max_spec`, `str_len_spec`, `list_len_spec`,
`find_kept`, `bin_search_kept`, `bin_search_O2_kept`, `add_all_rel_spec`, `copy_rel_spec`; and
`find_spec`, `bin_search_spec`, `bin_search_O2_spec`, `add_all_spec`, `copy_spec` are the
contracts from the environment, in the function's own module, whose postcondition keeps the arrays
instead of `St.KeptR` (`Common.lean`, *Names of the contracts*).

The two writers state instead what they write: `St.WritesOnlyR (wset a xs) s₀ s`, the caller's
stack kept as in `St.KeptR`, and its memory unchanged but for `a`'s `|xs|` `int`s
(`Mem.WritesOnly`: every block that existed keeps its metadata up to the escape flag, which may
only be set, and every byte of it outside the write set its value). A caller's facts outside the
write set then follow by the frame lemmas: integer arrays (`IntArr.writesOnly`,
`IntArrOrNull.writesOnly`, with `WSet.Avoids` as the disjointness condition), pointer loads and
linked structures (`Mem.WritesOnly.load_ptr`, `PtrChain.writesOnly`); not `Mem.Wf`, a block's
absence or "not escaped". `copy` writes into `|xs|` writable `int` slots whatever they hold
(`IntArrU`: a fresh `alloca`, or a block after `llvm.lifetime.start`, holds poison), and also
assumes that `dst` and `src` are in different blocks: `noalias` is a caller assumption (docs:
attributes and operand bundles, "noalias as a caller assumption"). `add_all` reads each element
before writing it, so it takes defined integers (`IntArrW`). Both also ask a well-formed memory
(`s.mem.Wf`), from which their native contracts' readings give back the write set
(`triple_of_writer32R`, `triple_of_ltripleL_writer2`). `copy_rel_spec`, `copy_call` and `copy_spec`
keep their older statements, with a destination holding defined integers, as corollaries
(`IntArrU.of_intArrW`).

`sum`, `add_all` and `copy` hold in every module `mdl` that has them as its function `g`, and are
used by four callers as Clang's default `-O1` compiles them, without unfolding the callee:
`twice`, `add_then_sum`, `copy_then_sums` and `main` take their callees' contracts over owned
memory (`sum_call_bytes`, `sum_call_nil`, `AddAll.add_all_local`, `Copy.copy_local` and their
empty-array forms; `main` through `sum_call_main`) through `ltripleL_call_keep`:

* `twice(a, n) = sum(a, n) + sum(a, n)` (`SumCaller.lean`): Clang merges the two calls into one
  `tail call` and doubles the result with `shl nsw`, so `twice_rel` also asks that the doubled sum
  not overflow;
* `add_then_sum` (`WriterCaller.lean`): `add_all` on `a`, then the sum of an array `b` outside `a`'s
  `int`s, which is `b`'s sum before the call;
* `copy_then_sums` (`WriterCaller.lean`): `copy`, then whether the sums of `dst` and `src` are
  equal, which they are: `src`'s points-to survives `copy` by its modifies clause.

Each caller is entered with roots and passes its own parameters' pointers on, which carry its
roots; its activation lets the callees' accesses through them pass (`StG.CallerPasses.ofEntered`).
The callers are proved over owned memory, through their callees' native contracts at the call
sites (`ltripleL_call_keep`): the caller's state inside its own call is the fact each callee keeps
(`twice`'s `TFrB`, `add_then_sum`'s `ATSInv`, `copy_then_sums`'s `CTSInv`: `add_all` and `copy`
leave `KeptG`, `sum` `St.KeptR`), the other array in the frame. `add_then_sum` has one native
contract per shape of its arrays: `b` in another block, `b` beside `a` in its block (its cells
owned alone, half lent to `sum` with half the block's record), and the empty arrays. A `tail` call hides and
reveals the caller's frame, which owns no block (`triple_hideFrame_empty`). The callers' contracts
have the same shape (`twice_rel`, `add_then_sum_rel`, `copy_then_sums_rel`; `NAME_spec` for an
unattributed caller), derived from the native ones with `Mem.Wf` and the read arrays' `NoArgFrag` at
the call.

**A whole program** (`Main.lean`): Clang turns `main`'s local array into a private constant
`@__const.main.a`, gives `main` `memory(none)` and calls `sum` in a `tail call` with the
constant's address. `main_spec` proves that `main` returns `10`, total and UB-free, from any state
with no function active, no activation and a nonzero next activation id (as `St.init`), whose
address table and memory hold the constant as `initModule` places it (`GlobArr`: global `0` at
offset `0` of a `const` block at a nonzero address, holding `1, 2, 3, 4`, its pointer without
roots, its bytes data: `GlobArr.noFrag`), and whose memory is well formed (`s.mem.Wf`).
`init_pre` proves that `initModule`
establishes all of it but `Mem.Wf` at every oracle and cannot fail (no `oom`); `Mem.Wf` from the
empty memory is `CallKept.wfK_initModule`'s. `main_run` proves that the program's run (`IR.run`:
initialisation, the call above the start frame, then the exit processing, which finds no handler:
`Module.call_noHandlers`) returns `10`; `main_runAt` states it for the reference run `IR.runAt`.
`main_spec` comes from a contract over owned memory (`main_call_bytes`: the constant's stored bytes
owned, read-only), whose one block is walked by `llvm_lvcgen`: the global operand
(`ltripleL_const_global`), the `nonnull` call-site check (`Spec.checkArg_ptrArgs`,
`PtrArgsOK.of_addr`), `sum`'s contract over owned memory at the call (`sum_call_bytes` through
`ltripleL_call_keep`), with `StG.CallerPasses.const` (`main`'s `memory(none)` exempts the reads of a
constant); the run, through `run_of_call` (`LLVM2Lean/IR/Spec/Run.lean`) and total state triples for
`initModule` (`TST`).

The other five contracts are stated in the module of the function alone. `IntArrOrNull` lets
`sum`'s `a` be null when `xs` is empty: `sum(NULL, 0)` is defined, and a null argument gets no
root. `list_len_rel` takes a list whose node pointers may carry roots (`LSegR`, a `PtrChain` of
nodes each of which the caller lets be read, `StG.CallerPasses`), as in a list that `-O1` code
linked by storing rooted pointers: nodes rooted by parameters of ended activations whose roots
withdraw nothing pass for a caller whose activations restrict nothing (`callerPasses_of_ended`).
Each node of the invariant `Node` also carries `NullCmpFree`: no live activation's `captures`
clause keeps whether the node pointer is null private, since `list_len` compares it with null
(`nullCmpFree_of_ended` for a list linked by `-O1` code).
A check pins it on Clang's `-O1` `push` (`src/push.c`, `void push(struct node **h, struct node
*n)`): after two calls from a caller with no activation, at the zero oracle, the state and the
head meet `list_len_rel`'s precondition with `k = 2` but for `Mem.Wf` (decided by `listPreB`, sound
by `listPreB_sound`; `Mem.Wf` is not checked: it is expected of the harness's run, not proved for
it, `runAt_wf` covering `IR.runAt`'s returning runs only) and `list_len` returns `2` (`pushBuild`;
one oracle and one caller, not a proof; `push` has no contract). A builder that returns the node
gets `captures(ret: …)`, which the front end rejects (*Remaining*). `list_len_spec` takes the
root-free `LSeg` (`LSeg.toR`).

### The proofs

The points-to of an array is `IntArr m w sz al p xs`: `xs.length` integers, one every `sz` bytes,
each loadable at alignment `al` with its value. It also requires room for all of them in `p`'s
block. `IntArrW` adds that the elements are writable. For `list_len` the points-to is `LSegR`, a
null-terminated chain of nodes through the `next` field (`PtrChain`). The readers (`sum`, `str_len`,
`twice`, `find`, `arr_max`, `arr_max_double`, both `bin_search`s and `list_len`), the writers
(`add_all`, `copy`), their callers (`add_then_sum`, `copy_then_sums`) and `main` are proved over
owned memory:
`llvm_lvcgen` walks each block from the state inside the call, the array owned as the bytes stored
there (`ownStoredG`, `IR/Own/StoredInts.lean`), `list_len`'s list as its links owned as cells
(`ownCells`, `IR/Own/ListSeg.lean`), the call contracts follow by the native entry rules
(their modules' docs), and an empty array has its own contract, owning nothing (`NAME_call_nil`,
`NAME_local_nil`); a writer owns its array by its values (`ownReadsG`, `IR/Own/Writers.lean`), and
`copy` its destination as slots whatever they hold (`ownSlots`, `IR/Own/WriterPair.lean`). `main`
is entered through `ltripleL_call_fn` and `ltripleL_enterFn`, the constant owned as its stored
bytes (`ownStoredG`), and calls `sum` through `Sum.sum_call_bytes`. No B2 proof is whole-state any
more.

The body receives each rooted pointer with its root above the caller's roots, pruned of the roots of
ended activations that restrict nothing any more (`rootVals`, `Ptr.pruneRoots`: `a` becomes
`{ a.pruneRoots acts with tags := .arg s₀.nextAct 0 .none :: (a.pruneRoots acts).tags }`), and the
caller's points-to holds of it, since memory reads a pointer's block and offset only. `root_simp`
computes the entry (`rootVals`, the entered activation `rootAct`) on the literal module. A whole-state proof's cut map carried a frame (each file's `Fr`, before its
port, packed it with the points-to and the facts below): inside the call with the caller's blocks
and contents (`InCallKept`), or with the memory changed only inside the write set (`InCallWR`) for
a writer, and one fact per rooted parameter that the entry gives from the caller's
`StG.CallerPasses`: `ArgPassR`
(an access through it passes the effect check: one `ArgPassR.effectOK` per load or store, the VC of
`Spec.checkInstEffect_load_ok`/`_store_ok`; `ArgPassR.ofEntered`) or `ArgNoteR` (a store through a
`writeonly` parameter, which the activation notes: `Spec.checkInstEffect_store_noted`, selected by
erasing `Spec.checkInstEffect_store_ok`; over owned memory, `copy`'s stores through `%dst`
take the same verdict through the policy, `polPass_noted`, from `ArgNoteR.ofEntered`). `list_len`'s
first load reads through the rooted head (`St.passesPtr_enter`); the node pointers it loads carry
the roots they were stored with, none of them `list_len`'s: its `memory(read)` judges them as based
on none of its parameters, the caller's activations as a read by the caller (`passesPtr_cons`). At
the `ret`, `InCallKept.exit` gives `St.KeptR` and `InCallWR.exit` gives `St.WritesOnlyR`.

## Results

| Function | Property proved (`*_rel`) | Blocks | VCs (per block) | Lines | Axioms | Blockers |
|---|---|---|---|---|---|---|
| `sum` | `n = \|xs\|`, no partial sum overflows (`add nsw`) ⟹ returns `psum xs \|xs\|`; caller's state kept (`St.KeptR`); any module, any caller that lets the reads through `a` pass (`StG.CallerPasses`); `a` null if `n = 0`; a well-formed memory (`s.mem.Wf`) | 4 | 9 (3, 1, 5, 0) | 316 | std | — |
| `add_all` | `n = \|xs\|`, no `x + k` overflows ⟹ `a` holds `xs.map (· + k)`; writes nothing else (`St.WritesOnlyR`); any module, any caller that lets the reads and writes through `a` pass; `s.mem.Wf` | 4 | 11 (3, 2, 6, 0) | 401 | std | — |
| `find` | `n = \|xs\|` ⟹ returns the first index of `key` (`List.findIdx?`), else `-1`; any caller that lets the reads through `a` pass; `s.mem.Wf` | 6 | 15 (3, 2, 3, 5, 2, 0) | 345 | std | — |
| `str_len` | `s` holds `xs ++ [0]`, no zero in `xs` ⟹ returns `\|xs\|`; reads no byte past the terminator; any caller that lets the reads through `s` pass; `s.mem.Wf` | 3 | 4 (1, 3, 0) | 196 | std | `-fno-builtin` (else a call to `strlen`) |
| `copy` | `dst`, `src` in different blocks, `n = \|xs\|`, `dst` has `\|xs\|` writable `int` slots whatever they hold (`IntArrU`) ⟹ `dst` holds `xs`, `src` unchanged; writes nothing else (`St.WritesOnlyR`); any module, any caller that lets the writes through `dst` and the reads through `src` pass; `s.mem.Wf` | 4 | 5 (block 2; not pinned by `vcs_eq`) | 366 | std | `-fno-builtin` (else `llvm.memcpy`) |
| `bin_search` | `xs` sorted, `n = \|xs\|` ⟹ returns an index of `key`, or `-1` and `key ∉ xs` (`BSRes`); any caller that lets the reads through `a` pass; `s.mem.Wf` | 8 | 20 (2, 4, 3, 3, 2, 2, 4, 0) | 444 | std | needed `undef` spec (added), and its lift for the walk (`IR/Own/Consts.lean`) |
| `bin_search` `-O2` | the same contract on the rotated `-O2` body; the result's `range` checked at the `ret` | 6 | 18 (4, 3, 4, 2, 4, 1) | 327 | std | needed a `range` spec (added); over owned memory the `ret`'s range check is one VC, closed by the file's `inRange_res`, which unfolds `inRange` |
| `arr_max` | `n = \|xs\| ≥ 1` ⟹ returns `pmax xs (\|xs\|-1)`, the maximum (`pmax_ge`, `pmax_mem`); any caller that lets the reads through `a` pass; `s.mem.Wf` | 4 | 9 (3, 1, 5, 0) | 223 | std | needed intrinsic-call specs (added), and their lifts for the walk (`IR/Own/IntOps.lean`) |
| `list_len` | `p` heads a null-terminated list of `k < 2³¹` nodes whose pointers may carry roots, each one the caller lets be read (`LSegR`); `s.mem.Wf` ⟹ returns `k`; list unchanged (`LSegR.keptR`); a list linked by Clang's `-O1` `push` meets it but for `Mem.Wf` (executable check, 83 of the lines); proved over the owned links (`list_len_call_own`, `IR/Own/ListSeg.lean`) | 3 | 9 (5, 4, 0) | 460 | std | needed pointer-load and `== null` specs (added), then owned links and a pointer load over them |
| **Total (8 functions, `-O1`)** | | **36** | **82** | **2 751**, + 57 shared | | |

The floating-point variant of `arr_max` (not in the total):

| Function | Property proved | Blocks | VCs (per block) | Lines | Axioms |
|---|---|---|---|---|---|
| `arr_max_double` (`ArrMaxDouble.lean`) | `a` holds the bits `xs` of `n = \|xs\| ≥ 1` `double`s ⟹ returns the bits `fpmax xs (\|xs\|-1)` at every oracle, the running maximum under C's `>` (`fcmp ogt`, then `select`): an element (`fpmax_mem`) that no element compares greater than (`fpmax_max`); a NaN first element is returned bit for bit (`fpmax_nan_head`), a NaN later element is never chosen; any caller that lets the reads through `a` pass; `s.mem.Wf` | 4 | 9 (3, 1, 5, 0) | 276 | std |

The callers and the whole program, each proved without unfolding its callees, through their
callees' contracts over owned memory:

| Caller | Property proved | Blocks | VCs | Lines | Axioms |
|---|---|---|---|---|---|
| `twice` (`SumCaller.lean`) | `a` holds `xs`, no partial sum overflows, the doubled sum does not overflow (`shl nsw`) ⟹ returns the sum doubled; `St.KeptR`; any caller that lets the reads through `a` pass; `s.mem.Wf` | 1 | 2 | 297 | std |
| `add_then_sum`, `copy_then_sums` (`WriterCaller.lean`) | the sum of `b` after `add_all` on `a` is `b`'s sum before; after `copy` into a `dst` whatever it holds (`IntArrU`), the two sums are equal (returns `1`); each writes only `a`'s, `dst`'s `int`s (`St.WritesOnlyR`); `s.mem.Wf` | 2 | 0 (0, 0) | 819 | std |
| `main` (`Main.lean`) | the run (initialisation, `main`, exit processing) returns `10` at every oracle (`main_run`); `main`'s call from a state where the global holds what `initModule` places there (`main_spec`, `GlobArr`, established by `init_pre`); `s.mem.Wf` (from the empty memory: `wfK_initModule`) | 1 | 0 (the call-site check `PtrArgsOK` and `sum`'s contract proved before the walk) | 356 | std |

*Lines* are non-blank, non-comment lines, excluding the `ll_def` text, the
`import`/`open`/`namespace`/`set_option` lines and the file's final `end`, counted as in B1. *VCs*
is the sum of the `vcs_eq n` checks, block by block in label order (`copy`'s and `list_len`'s walks
have no `vcs_eq`: their counts, 5 and 9, are the goals their blocks leave, which the total counts).
*Axioms* (`#print axioms` of every contract): "std" is `propext`, `Classical.choice`,
`Quot.sound`. No `bv_decide`, no `sorry`.
The `-O2` `bin_search` (327 lines, 18 VCs) and the callers are not in the total.
Every block of the whole-state proofs had the VC count it had when the IR was compiled without the
inferred attributes; the owned-memory walks leave fewer (the table), the `-O2`
`bin_search`'s `ret` one, its `range` check. The callers are Clang's: `twice`'s one block had 5 VCs
in its whole-state proof and has 2 over owned memory, `copy_then_sums`' had 10 in its whole-state
proof and leaves none over owned memory.

**What is not proved.** `insert` (one pass of insertion sort, in `src/`) was not attempted. Its
`-O1` body indexes `a[j-1]` as `getelementptr [4 x i8], ptr %a, i64 %j` (no flags) followed by
`getelementptr i8, ptr %2, i64 -4`, and `Spec.gep_val64` cannot express a negative offset (see
Gaps). The vectorised `-O2` bodies are not proved either.

## What realistic code costs, compared with B1

B1 proved 9 fixed functions in 672 lines and 80 VCs: 30 blocks, all straight-line or branching
integer code, about 22 lines and 2.7 VCs per block. B2 proves 8 functions in 1 332 lines and 149
VCs: 36 blocks, about **37 lines and 4.1 VCs per block**, so 1.7× the lines per block and 1.5× the
VCs. A function costs about twice as much (167 lines against 75). (These figures, and the breakdown
below, are for the first version: 1 332 lines, IR compiled without the inferred attributes, every
contract environment-only. The proofs of the table, at default `-O1` with every contract relative to
the caller and usable from `-O1` callers, took 1 960 lines in their whole-state form, 83 of them
`list_len`'s executable check of Clang's `push`: 54 lines per block and 245 per function, 3.3× B1's
(3.1× without the check). Making the contracts take their caller through `StG.CallerPasses` added
293 lines to 1 596 and no VC.)
The increase comes from three places.

* **Memory accesses.** Each load or store costs three VCs: the `Room` of its `getelementptr`,
  the effect check (`EffectOK`), and the access's failure. A loaded
  value is also a universally quantified `PVal`, which the user pins with `IntArr.load_eq` before
  anything is computed from it. A loop body therefore has 7 to 11 VCs (B1's blocks have 1 to 4).
* **Loops.** Every edge costs two VCs, the measure's decrease and the cut map. The cut map spells
  out the target's environment, including every value the dominators define. Most of these values
  are never read again but must be existentially quantified: `bin_search`'s `%cleanup` carries 15
  of them. Cut maps and measures are 184 lines (14 %).
* **Boilerplate around the blocks.** The contract (entry checks of the arguments, the cut map's
  entry, dispatch to the block theorems) is 239 lines (18 %), almost identical across functions.
  Every B2 function enters through the native rooted entry (`ltripleL_enterFn`,
  `IR/Own/CallLocal.lean`; `Spec.enterFnR`).
  The block proofs are 768 lines (58 %) and the list and arithmetic facts 141 (11 %).

Two things make it cheaper than the counts suggest. First, the **domain reasoning is small**: the
array and list facts (`upd_set`, `pmax_ge`, `Sorted`/`Out` reasoning for binary search)
are short, and `omega` closes almost all the arithmetic once the `BitVec` counters are rewritten to
`toNat`. Second, **the library memory specs did their job**: `IntArrW.store` and
`IntArr.store_other` gave every store VC in one line, and `popFrame_of_empty` the frame at the
`ret`. The `-O2` `bin_search` reused the definitions and needed only a new cut map and block
proofs: 267 lines against 333 for `-O1` in their whole-state form, 327 against 444 over owned memory
(the `-O1` file holds the search's arithmetic lemmas, which both use). Its loop-head block, which
does the arithmetic, is a copy with the environment positions renamed.

## Gaps found by B2

Fixed (library, each with a test in `LLVM2Lean/Tests/` or `LLVM2Lean/Tests/Bench/B2/`; the list names each rule as it
was first stated: the whole-state walk, its entry, cut and recursion rules and the tests that ran it
are not in the package, whose rules over owned memory, `IR/Own/`, cover the same ground. A name
followed by _(gone)_ is no declaration of the package's; where the package has rules on the same
ground, they follow it):

* calls to intrinsics: `Spec.beginCall_intrinsic` (+ `intrinsicOK`); `llvm.smax`/`smin`/`umax`/`umin`
  (`Spec.exec_smax`, …) and their value normal forms (`Specs2.lean`: `max2`, `mm`);
* the `undef`/`poison`/`null` constants (`Spec.const_undef_int`, `Spec.const_poison_int`,
  `Spec.const_null`; `Specs2.lean`: `pick`, `pickP`);
* pointer loads, the metadata check on a loaded pointer, and `icmp eq ptr %q, null`
  (`Spec.loadPtrM`, `Spec.exec_load_ptr`, `Spec.valMd_apply_ptr`, `Spec.icmp_ptr_null`, with
  `NullBlk`);
* literal `allocSize`/`alignOr` (`[4 x i8]`, `align 4`) and `List.any` (call argument checks) in the
  LLVM simplification set (`IR/Spec/Tactic.lean`); `IntArr.store_other` for stores to another block;
* contracts with pointer arguments at call sites: `St.Kept`, `InCall`,
  `Module.call_of_body_noAlloca` and `init_of_body_noAlloca` _(gone; the package's contracts from
  bodies are `Module.call_of_body_argsR` and `Module.call_of_body_unrooted`)_,
  `Spec.checkAttrsAll_ptr`, `IntArrOrNull`, `IntArr.tail` _(gone)_; tests `SumCaller.lean` (a
  caller of `sum`, through `spec_of_contract_rel_total`) and `Recursion.lean`'s `rsum` (a recursive
  function on a pointer, through `init_of_body_args` _(gone; `rsum` is now proved over owned
  memory in `Tests/IR/Own/Body/RecursionBytes.lean`)_);
* effect checks after a root anywhere in the run: `EffectOK` and its specs
  `Spec.checkInstEffect_load_ok`/`_store_ok`, which rank above `Spec.checkInstEffect_load_loc`/
  `_store_loc` (`EffectFree`, a special case: `EffectFree.ok` _(gone)_); an untagged pointer under
  `StG.untaggedFree` passes (`EffectOK.untagged` _(gone)_), so `Pointers.lean` and the older B2
  statements assume `StG.untaggedFree` and untagged arguments instead of `StG.accessFree`;
* `align`/`dereferenceable` arguments without a points-to (after the uniform alignment rule):
  `PtrArgOK.room`, `PtrArgOK.load` (`Room.of_check`, `load_of_check`) _(all four gone; the package
  has `PtrArgOK.of_meta`, `PtrArgsOK.of_check` and `Own.load_ok_check`)_; test
  `Pointers.get_spec_attrs` _(gone)_;
* the attributes default `-O1` infers (`readonly`/`writeonly`/`captures(none)`/`nofree` parameters,
  `memory(argmem: …)`, `norecurse`): an entry rule for arguments that get "based on" roots, under
  any `memory(...)` and in modules with `norecurse` functions (`Module.call_of_body_rooted` _(gone;
  now `Module.call_of_body_argsR`)_, `entryOKr`, `NorecOK`, `StG.IdsBelow`, `EnteredR`, `root_simp`;
  without a root, `Module.call_of_body_unrooted`), the exit that keeps the caller's stack
  (`InCallR.exit`, `St.StackKept`, `St.KeptR`), and effect specs through a rooted pointer or under a
  restricting `memory(...)` (`EffectOK.arg` and `EffectOK.untaggedTop` _(gone)_, `EffectNoted` for a
  store the activation notes, `ArgPass`/`ArgNote`; an `-O1` caller of an `-O1` callee:
  `StG.CallerPasses`, `EffectOK.nested`); tests `Entry.lean`, `Effect.lean`, `Nested.lean`;
* contracts of the writers that keep the caller's facts outside what they write: modifies clauses
  (`St.WritesOnly`, `St.WritesOnlyR`, `spec_of_contract_writesR_total`, the frame lemmas
  `IntArr.writesOnly`, …; `Modifies.lean`); tests `Modifies.lean`, `WriterCaller.lean`;
* the result of a `void` call (`Spec.checkAttrsAll_unit`), a `range` return attribute
  (`Spec.checkAttrsFull_range`; `Specs2.lean`), a `tail` call (`Spec.hideFrameM`; `Nested.lean`);
* contracts usable from `-O1` callers: the verdict on an access reads its block's kind and the
  exemption of own `alloca`s and constant reads (`StG.passesPtr`, `Act.passesAt`; `EffectOK.stack`,
  `EffectOK.const`), `StG.CallerPasses` with `.stack` and `.const`, the entry's facts under any
  caller (`ArgPassR`, `ArgNoteR`), every B2 function's `NAME_rel`, rooted list nodes (`LSegR`);
  tests `O1Effects.lean`, the B2 files;
* call sites as Clang's `-O1` emits them: `nonnull` pointer arguments (`PtrArgsOK`,
  `Spec.checkAttrsAll_ptrArgs`), global operands (`Spec.const_global`), a `tail` call in one path
  (`Spec.stepI_call_tail`), a call result under the callee's `range` (`Spec.checkAttrsAll_int_val`);
  `CallSite.lean`, `WriterCaller.lean` and `Main.lean` walk their `tail` call sites over owned
  memory (`ltripleL_const_global`, `triple_hideFrame_empty`, `triple_checkReturnedArgs_quiet`,
  `ltripleL_checkAttrsAll_int_val`, `ltripleL_call_of_spec`, `IR/Own/`), and no B2 file walks one
  whole-state;
* modifies clauses: an escape is admitted (`BlockMeta.KeptOrEscaped`: `ptrtoint` and an external
  call's escape step are inside every write set), pointer loads and linked structures
  (`Mem.WritesOnly.load_ptr`, `PtrChain.writesOnly`); an escaping reader is stated with
  `St.WritesOnlyR []` (`St.KeptR` excludes it); test `Modifies.lean`;
* the run of a whole program (`main_run`; `Module.call_noHandlers`, `run_of_call`, `TST`,
  `Logic/Run.lean`) and `initModule` at every oracle (`init_pre`); `nonnull`, `align` and
  `dereferenceable` from the callee's declaration or result, with nothing erased
  (`Spec.checkAttrsAll_ptrArgs` ranked first, `PtrArgsOK.plain_iff`); constant `getelementptr`
  operands (`Spec.const_gep`) and the effect of a load or store through a constant pointer
  (`Spec.checkInstEffect_load_const`/`_store_const`, `EffectConst`); loads through an `initializes`
  out-parameter (`Spec.exec_load_int_ur`/`_ptr_ur`, `ArgMarked`) and its exit over any number of
  intervals (`ParamShadow.finalize_of_covered`); an out-parameter setter at the call level
  (`InCallWR.markWriteVia`, `StG.shadow?`); destinations whatever they hold (`IntArrU`: `copy`,
  `copy_then_sums`); the general call helpers moved from `Common.lean` into the library
  (`call_rootedC` _(gone)_, `StG.CallerPasses.ofEntered`), and a `memory(read)` caller passing a
  mutable global (`StG.CallerPasses.untagged`); `ptrtoint` (`Spec.castVal_ptrtoint`), `llvm.abs` and
  the unary bit intrinsics (`Spec.exec_abs`, …); tests `Run.lean`, `O1Effects.lean`, `Nested.lean`,
  `CallSite.lean`, `Specs2.lean`, and `ListLen.lean`'s check of `push`.

Remaining (the missing rule named first):

1. **Vector memory and reductions** (default `-O2`): no spec for loads and stores of `<N x iW>`, nor
   for `llvm.vector.reduce.*`. `Spec.loadIntM` is scalar.
2. **A `getelementptr` without flags, or with a negative offset**: there is no spec
   `gep {} t (.val p) [⟨64, .val i⟩] = .val (p.add (i.toNat * size))` without `Room`, and no
   normalisation of `p.add` modulo 2⁶⁴ for `a[j-1]` (blocks `insert`).
3. **Callers that track their writes** (a `writeonly` parameter, a right `write`): such a caller's
   activation records its callees' writes, so `St.StackKept` (activations equal) fails after a
   writing callee, and `StG.CallerPasses q true` cannot hold for a block it does not exempt. No B2
   caller tracks (the arrays `add_then_sum` and `copy_then_sums` write are also read). A relation
   with a growing `written` would not cover a wrapper that passes its own `writeonly initializes`
   out-parameter on: the callee's store also grows the `marked` of the wrapper's shadow.
4. **Spec selection by erasure** (whole-state `vcgen`): `vcgen` takes the highest-ranked spec that
   matches and does not fall back, so a noted store needs the plain one erased
   (`-Spec.checkInstEffect_store_ok`), and so do stores and loads through an `initializes`
   out-parameter; over owned memory the walk takes the check per block (`llvm_lvcgen … specs […]`,
   `copy`'s loop block).
5. **Modifies clauses**: a callee that frees a caller's block does not satisfy one (an escape is
   admitted: the flag only grows), the frame of a load is for integers and pointers (`load_int`,
   `load_ptr`, `PtrChain.writesOnly`), and write sets are written by hand (`AddAll.wset`).
6. **Points-to as a precondition of a load**: `vcgen` cannot use `IntArr` to produce the loaded
   value, because a spec cannot read a state predicate. Every load costs an `IntArr.load_eq` step,
   and frames (`store_other`, `congr`) are applied by hand. This needs separation-logic-style
   assertions that `vcgen` frames automatically.
7. **Side conditions of specs as VCs**: `intrinsicOK` and the `plain` attribute checks of a call
   (`[{}, {}].all ParamAttrs.plain = true`) come back as VCs and are closed by `rfl`: 4 of
   `arr_max`'s 11 loop VCs. `vcgen` could decide them.
8. **Cut-map and contract generation**: the per-block environments, the existentials and the
   dispatch could be generated from the CFG (`labels_f<i>`, `idom`, `inherit`, `params`).
9. **Memory invariants as preconditions**: that the null block is at address 0 (`NullBlk`) and
   that a list node's address is nonzero are user preconditions. They should follow from
   `Mem.Wf`/`Placed`, but no lemma states them. What `initModule` makes of a global is proved for
   `Main`'s module (`init_pre`), with no general lemma.
10. **Arguments without provenance**: a pointer argument is `.ptr (.val p)` in `ArgOK`; a null made
    by `inttoptr` or read from zeroed memory is `.ptr (.noprov 0)`, outside it, although the
    semantics accepts it as null under `dereferenceable_or_null`.
11. Minor: a `(1#32).toInt` that `simp` folded to `1` was not understood by `omega` (`arr_max`,
    worked around with `exact_mod_cast`).
12. **Memory intrinsics**: calls of `llvm.memset`/`llvm.memcpy`/`llvm.memmove` have no exec spec,
    and `intrinsicOK` is false on their `tail` form, which Clang emits. Default `-O1` makes them of
    zero and copy loops (why `copy` and the writers are compiled with `-fno-builtin`), and of struct
    copies and zeroing of 16 bytes or more even with `-fno-builtin`.
13. **Calls of declared external functions**: no spec, so a function calling a library function
    (`str_len` without `-fno-builtin` calls `strlen`) is out of reach.
14. **`captures(ret: …)`**: `-O1` infers `captures(ret: address, provenance)` on a function that
    returns one of its pointer parameters (a `push` that returns the node), and the front end
    rejects it with the whole module.
15. **`llvm.lifetime.start`/`end`**: no spec, and Clang's `-O1` brackets every `alloca` it keeps
    with them, so a caller with a local array is checked by executable checks only
    (`LLVM2Lean/Tests/IR/Logic/O1Effects.lean`, `local_sum`).
16. **`initializes` and `ptrtoint`, partly**: a load after marked stores has a spec for integers
    and pointers only; the out-parameter proofs are blocks under unrestricting callers, and one
    setter (`mkpt`) at the call level; `ptrtoint` has specs on a scalar pointer with provenance
    (`Spec.castVal_ptrtoint`, and `ltripleL_ptrtoint` over owned memory) and on an address-only
    pointer (`Spec.castVal_ptrtoint_noprov`). `push` has no contract: `list_len`'s rooted lists
    rest on the executable check.
