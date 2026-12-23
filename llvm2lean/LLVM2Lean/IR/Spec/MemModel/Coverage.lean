import LLVM2Lean.IR.Spec.MemModel.ToOp
import LLVM2Lean.IR.Spec.MemModel.Init
import LLVM2Lean.IR.Spec.MemModel.Printf
import LLVM2Lean.IR.Spec.MemModel.Global
import LLVM2Lean.IR.Spec.MemModel.Policy

/-!
# Which memory accesses of the semantics are lawful operations

Every place in `IR/Sem/` and `IR/Gpu/` where the semantics touches its memory is either a request
through the heap (`LHeap.access ‹Who› r`, `r : CReq β`, `IR/Sem/Access.lean`) that the one map makes an
operation of the instance, or a row of the tables below, with its lemma or its class (namespace
`LLVM2Lean.IR.MemInst`; docs: what LLVM2Lean takes from FVM, "Memory steps outside the layer").
The request `actExit` (`popFrame`, `exitLimits`, `freeThreadStack`) and the writes of the copy list
on the thread's stack (`Stack.noteCopy`, `Stack.dropCopy`) have rows too, though neither is an
operation of the instance: `actExit` accesses no memory, and a write of the copy list writes the
memory's list of copies alone.

**The one map** (`IR/Spec/MemModel/ToOp.lean`). A request `r` with `r.toOp = some o` is, at the
whole memory, the instance's operation `o` through the lens (`memAccess_toOp`, `access_toOp`), so a
site that issues it needs no lemma of its own. That covers:
* the content requests `load`, `store`, `rmw`, `copy` (`memcpy`, `memmove`), `memset`, `readCStr`
  (`cStr`) and `byvalBytes` with no offset the access policy masks, `calloc`, `realloc`,
  `allocCopy` whose bytes fit the block (at `makeCopies`, whose source read gives them: `byval_copy_read_eq`),
  `lifetime` and `initGlobal`: the instructions, the intrinsics, the built-ins, the exception
  header's fields (`Eh.getField`, `Eh.setField`), module initialisation (`initModule_eq`) and a
  launch's (`initLaunchModule`);
* the record reads `fixedOf` and `liveOf` and the activation mark `actMark`, with the sites that
  issue them: the pointer readers `PPtr.fixedR`, `PPtr.addrR`, `PPtr.toIntR`, `PPtr.castR`
  (`ptrtoint`, constants, `addrspacecast`), `ptrIcmp`, value metadata (`ValMd.applyLeaf`),
  `ptrPoisonCause`, `blockSize?`, `Eh.excBlock`, `assume align`, `memcpy.inline`'s ranges,
  `isspacep`, `realloc`'s old block, `poisonInitializes`' block, `checkDerefBytes`, the record check
  `checkR` (`abiCheck`'s checks, the interpreter's caps, `Libc.cArea`), `pushAct` and `withLimits`.
  What they answer is the global part's but for the lifecycle state (`fixedOf_glob`, `count_glob`):
  the fixed fields are settled where the block exists (`settled_statRd`), the liveness and the block
  count are not (`not_settled_live`, `not_settled_count`), which a scheduler orders with the other
  threads' operations (`IR/Memory/Model/Settled.lean`). A site that goes on from the answer for a
  block that does not exist (`gep`'s poison, the flags' `getD false`) is that operation and a pure
  test of its answer;
* the record writes `alloca`, `malloc`, `allocGlobal` and `allocFunc` (`Op.alloc` at their kind,
  with the flags, the space and the region: a group's block of a launch, `allocShared`), `free`,
  `popFrame`, `stacksave`, `stackrestore`, `setHidden`, `setFrameHidden`, `setNoModRef` and the
  escape mark `expose` (`Op.escape`: `ptrtoint`'s exposure, `exposeR_eq`, and a launch's
  `externInit` global).

The classes of what the map leaves out:
* **4(a)**: the access-policy wrapper (`checkEffect`, `accessVerdict`, `maskUnread`, `maskCopied`,
  the `initializes` shadow, `storeBackRead`, the held pointers `St.envHeld`, the other threads'
  activations through the heap's hooks): LLVM's access policy, an instance of the Core's `Policy`
  (`MemInst.pol`, `IR/Spec/MemModel/Policy.lean`). Its state is the
  thread-local `PolSt` (the activations with their shadows, the held pointers, the roots' counter
  and flag) behind the lens `polA`; its observer reads the fixed fields of the block a request
  names (`fixedOf`). At `St` the checks are the observed policy step, request by request:
  `accessCheck` (`pol_check`), `checkEffect` (`checkEffect_eq_policy`), `checkRead`
  (`checkRead_eq_policy`), an atomic or volatile `store`'s `checkAtomicWrite` with its
  `initializes` UB (`checkAtomicWrite_eq_policy`), a `writable` argument's store-back read `storeBackRead`
  (`storeBackRead_eq_policy`), `checkFree` at an unknown family (`checkFree_eq_policy`, the
  `fam := none` form; every call site passes the deallocator's family, with which a free that only
  a function's `nofree` forbids is noted and left to the free request, its UB thrown after
  (`StG.fnNofreeOnly`, `fnNofreeWhy`), outside the policy), `checkStackFree`
  (`checkStackFree_eq_policy`) and the shadow `finalizeInit` writes (`finalizeInit_eq_policy`);
  `checkAtomicRmw` (an `atomicrmw`'s) is `checkRead`, a test of its answer (UB), then
  `checkEffect`; `checkRmw` (a `cmpxchg`'s) is `checkRead` and its answer's `poisonInits`, the
  write's `checkEffect` coming after the memory operation, once it succeeded (`checkCasWrite`,
  `Step.lean`). So each check followed by
  the operation its answer selects is a policed access (`LTriple.policedObs`; the rows
  `LTriple.checkEffect_policed`, `checkRead_policed`, `checkAtomicWrite_policed`,
  `storeBackRead_policed`, `checkFree_policed`, `checkStackFree_policed`, and a store under a
  predicate on the policy state and the stored block's fixed fields, `LTriple.policedStore`).
  The policy's requests have no operation (`toOp` answers `none`). The writes its answers select
  that are not operations of the instance (`maskCopied`, `poisonAt`, `finalize`,
  `storeBack`) stay requests. Not policy steps yet: the policy state's writes outside the checks.
  `StG.noteHeld` (`exposeR`, an external call's captures) writes `envHeld` from the escape mark,
  which is not settled and which the observer `fixedOf` does not read, so a `noteHeld` request
  needs a wider observer; `pushAct`, `bindRoots` and `popFrame` write `acts`, `nextAct` and
  `tagged`. A proof that carries a fact on `polA.get s` across `ptrtoint`, a capturing external
  call or a call needs them, or, for a call, the ownership logic's call rule, which carries a fact
  on the policy state across a callee whose contract leaves `KeptG` when the fact reads the
  activations exactly and the root flag and the next id only monotonically (`keptGStable_pol`,
  `IR/Own/PolicyCall.lean`). Over the
  other heaps the checks still read the block records through the interim reader `HeapReg.recsOf`;
* **2b**: the environment step (an external call's or a callback's effects on memory): left to
  stage 2b, which must first return its effects as data; it runs only over a heap that offers the
  whole memory (`LHeap.wholeL`, matched by `LHeap.wholeMem`), and is `unsupported` over another;
* **not an operation as it stands**: a stack charge (`Stack.charge` on the thread's stack lens,
  `stackWrite`: an `alloca`'s, a call's copies'; `charge` after a frame push), the copies' release
  (`Stack.uncharge`, which the instance has no operation for), the stack's list of the pending
  calls' copies (`Stack.noteCopy`, `Stack.dropCopy`, `Stack.dropCopiesAt`), `freeCopy` (its guard
  reads the memory), `freeStack` (the free of a thread's whole stack at `pthread_exit`,
  `Mem.freeAll` of a list of blocks) and a launched thread's `setRegion`;
* **the whole memory**: `printf`'s format reads every block, through `LHeap.wholeMem`; over a heap
  that does not offer it, it is `unsupported`;
* **outside the monad**: the thread library's wake-up conditions;
* **out of scope**, with the reason.

Sites are named by their declarations, in the files of `IR/Sem/` (`Concurrency/` and `Gpu/` are
`IR/`'s, `Interp.lean` the package root's).

## Requests the map leaves out

| site | request | lemma or class |
|---|---|---|
| `Inst.lean` (`Inst.exec`) | `fence` | no access of memory (`memAccess_fence`: `pure ()`); the heaps that order threads log it (`CReq.labels`, `CReq.hbOps`) |
| `Step.lean` (`popFrame`), `Env.lean` (`exitLimits`), `Concurrency/ThreadLib.lean` (`freeThreadStack`) | `actExit`: an activation's exit | no access of memory (`memAccess_actExit`: `pure ()`); a heap that judges `nofree` on the graph logs a `nofree` activation's exit, with a verdict drawn from the oracle |
| `Inst.lean` (`Inst.exec`), `Frame.lean` (`byvalBytes`, `ur ≠ []`), `Libc/Base.lean` (`cStr`) | `load`, `byvalBytes`, `readCStr` with the offsets `ur` the access policy masks (a view for the read alone, `Mem.maskUnread`) | 4(a); with `ur = []` the one map |
| `Step.lean` (`makeCopies`) | `storeBack`: a `writable` argument's store-back, its masked bytes poison (a write) | 4(a) |
| `Libc/Stdlib.lean` (`execAlloc`), `Libc/String.lean` (`execString`), `Intrinsic.lean` (`Intrinsic.exec`) | `maskCopied` (`realloc`, `memcpy`, `memmove`, the intrinsics) | 4(a) |
| `Effect.lean` (`poisonInits`) | none: `poisonInits` writes nothing (the read's mask poisons the unmarked `initializes` bytes the read found), so these sites issue no request (`fnStep`'s loads and `makeCopies`' `byval` copy, `Step.lean`; `syncAcc`, `Concurrency/ThreadLib.lean`; the `memcpy`/`memmove` intrinsics, `Intrinsic.exec`; `Libc.exec`'s `memcpy`/`memmove`, `execString`, `Libc/String.lean`) | 4(a) |
| `Frame.lean` (`finalizeInit`, `exitParams`) | `finalizeInit`'s `finalize`, the `initializes` shadow at a return | 4(a): the shadow is the policy's answer (`finalizeInit_eq_policy`), the write a request |
| `Frame.lean` (`argAtExit`, `exitParams`) | `poisonArg`, `poisonParam` (`argAtExit`) | 4(a); the operation the policy's exit selects is the instance's `poisonArg` (`memWrite_poisonArg_eq`, `poisonParam_eq`: `poisonArg` or nothing) |
| `Frame.lean` (`poisonInitializes`) | `poisonInitializes`: an external call's `initializes` ranges, each run a `poisonRun`, a write of the calling thread (logged by the logging and poisoning heaps, noted by the registry's clocks) | 2b |
| `Frame.lean` (`argAtExit`) | `freeCopy` (`Frame.freeCopy`, every call's `byval` copies) | not an operation as it stands: its guard is the copy mark, `memWrite_freeCopy_of_grel` (the mark carried by `GRel.static` from `run_allocCopy_copyAt`; discharged at every call instruction, `runAt_callInst_freeCopy`) |
| `Concurrency/ThreadLib.lean` (`freeThreadStack`) | `freeStack`: the free of the thread's whole stack at `pthread_exit` (`Mem.freeAll` of its frames' blocks and its pending calls' copies, after the pops) | not an operation as it stands: the instance has no operation that frees a list of blocks through no pointer (its `free` takes a pointer and a family) |
| `Frame.lean` (`initFn`) | `pushFrame`: `pushFrameB`, the push then the stack charge | `pushFrame` then `charge` up to the state an error carries: `memWrite_pushFrameB_run`, `memWrite_pushFrameB_ltripleL` |
| `Libc/Base.lean` (`heapFits`) | `liveHeap`: the bytes of the live heap blocks, for the interpreter's heap cap | not an operation: an observer of every block the instance has no operation for; global, not settled (`liveHeap_glob`); never read in the reference semantics |
| `Gpu/Region.lean` (`claimCopy`) | `setRegion`: a launched thread's `byval` copy given region `thread t` after its allocation | not an operation: a write of a field the rely keeps (`stat`); the copy's region is to be given when the copy is made |

## Accesses that are not requests

| site | what | lemma or class |
|---|---|---|
| `Step.lean` (`allocaStep`) | `allocaStep`'s stack charge on the thread's stack (`stackWrite`, `Stack.charge`), before the request `alloca` | not an operation as it stands; at `Mem` it is `Mem.charge` (`stackWrite_charge`), the instance's `charge` (`memWrite_charge_eq`) |
| `Frame.lean` (`chargeCopies`, from `evalCallArgs`) | a call's `byval` copies' stack charge on the thread's stack (`stackWrite`, `Stack.charge`), after the arguments' checks, before the requests `allocCopy` | as `allocaStep`'s charge: at `Mem` it is `Mem.charge` (`stackWrite_charge`), the instance's `charge` (`memWrite_charge_eq`) |
| `Frame.lean` (`releaseCopies`, first in `fnResume`) | the copies' charge given back on the thread's stack (`stackWrite`, `Stack.uncharge`) when the call ends | not an operation of the instance: at `Mem` it is `Mem.uncharge` (`stackWrite_uncharge`), which moves `used` alone |
| `Step.lean` (`makeCopies`), `Frame.lean` (`freeCopy`), `Concurrency/ThreadLib.lean` (`freeThreadStack`) | the stack's list of the pending calls' `byval` copies (`stackWrite`): a copy noted after its `allocCopy` (`Stack.noteCopy`), dropped after its `freeCopy` (`Stack.dropCopy`; at `pthread_exit` a frame's copies at once, `Stack.dropCopiesAt`) | not an operation of the instance: at `Mem` a write of the memory's list of copies alone (`stackWrite_noteCopy`, `stackWrite_dropCopy`) |
| `HeapClass.lean` (`exposeR`), `Callback.lean` (`StG.noteEnvStep`, `EnvFrame.resume`) | `StG.noteHeld`: the pointers the environment holds, the policy's state, from the block records through the interim reader `HeapReg.recsOf` (`rootSetsIn`, `heldAdd`: the escape mark, and the blocks the environment can name, `Addrs.named`), before the request `expose` | 4(a), not a policy step yet: it writes the policy state (`envHeld`) from the escape mark, which the observer `fixedOf` does not read (global, not settled: `noteHeld_glob`, `not_settled_escapedBool`), so its request needs a wider observer; `Callback.lean`'s sites 2b |
| `State.lean` (`accessCheck`, through `accessVerdict`, `Effect.lean`'s `checkEffect`, and `checkEnvAccess`, `Effect.lean`) | the accessed block's record through the interim reader `HeapReg.recsOf`: whether it exists, its kind (`Act.exempt`) and its size (the `initializes` offsets `StG.unmarkedInits` returns, part of the read's mask); and `memory(...)`'s mark test (`Act.exempt`, `unreadBytes`) through the heap hook `HeapReg.since`: at `Mem` the block id against the mark (`Mem.since`); at a heap that knows the threads share its blocks, in a module that spawns, the running thread's frames (`HeapView.ownSince`, through `HeapView.stackL`; `LogHeap.ownFrames`, `WithReg.ownFrames`); at the guessing heap, its own count (`BlockId.since`) | 4(a): at `St` the policy's `check` and `access` (`pol_check`, `checkEffect_eq_policy`, `checkRead_eq_policy`), the record read the observer `fixedOf`, the mark test `Mem.since` (`checkEnvAccess` 2b); kind and size settled where the block exists (`settled_statRd`); the mark test a hook of the heap, the frames the thread's own |
| `Frame.lean` (`storeBackRead`) | `accessVerdict` (`State.lean`) called directly | 4(a): at `St` the policy's `storeBack` (`storeBackRead_eq_policy`; the verdict `accessVerdict_eq_verdictAt`): every byte stored back poison on a refused read, never UB itself |
| `Effect.lean` (`checkAtomicWrite`, an atomic or volatile `store`'s check, from `checkInstEffect`, `Step.lean`) | `StG.unmarkedInits` read off the state (`accessVerdict`, through `HeapReg.recsOf`) before the write's check: an atomic or volatile write to an unmarked `initializes` byte is UB | 4(a): at `St` the policy's `atomicWrite` (`checkAtomicWrite_eq_policy`) |
| `Effect.lean` (`checkRmw`, a `cmpxchg`'s check; `checkAtomicRmw`, an `atomicrmw`'s; both from `checkInstEffect`, `Step.lean`), `Step.lean` (`checkCasWrite`, a `cmpxchg`'s write check after its memory operation) | `checkAtomicRmw`: `checkRead`, then a test of the unmarked `initializes` bytes it returned (UB), then the write's `checkEffect`; `checkRmw`: `checkRead`, then its `poisonInits` (UB for a read only a right `none` forbids); `checkCasWrite`: the write's `checkEffect` (`checkWrite`), once the `cmpxchg` succeeded | 4(a): at `St` the policy's `read` then `access` (`checkRead_eq_policy`, `checkEffect_eq_policy`) |
| `State.lean` (`checkFree`; `Libc/Base.lean`'s `freeGuard`, `Eh.release`), through `StG.rootSets` (`State.lean`) | the `nofree` check's root sets (`heldIn`: the escape mark, through `HeapReg.recsOf`), then the note of the free for the other threads' activations (`HeapReg.freeNote`) | 4(a) at an unknown family only: at `St` the policy's `free` (`checkFree_eq_policy`, `fam := none`), which reads no escape mark: the root sets do not depend on the records (`rootSetsIn_records`); escape read as a Boolean is not settled (`not_settled_escapedBool`). The call sites pass the family: outside the policy |
| `State.lean` (`StG.fnNofreeOnly`, `checkFree` with a family; `Libc.freeGuard`'s result, `fnNofreeWhy`) | the rules forbidding the free (`StG.freeForbiddenVia`, `StG.freeRuleForbids`) read before the free request; the UB thrown after it (`unsupported` noted for the step's end where the heap cannot place the block) | not a policy step: the policy's `free` throws UB for every forbidden free; a request `free b via fam` answering a deferred reason would make it one |
| `Effect.lean` (`checkEffect`, `checkEnvAccess`; `checkForeign`, `State.lean`) | the other threads' activations judge an access (`HeapReg.foreignAccess`), which may give a heap with their `noalias` shadows updated (`checkForeign`) | 4(a): a hook of the heap; nothing at `Mem` (`checkForeign_mem`), so part of the policy's `access` at `St` |
| `Concurrency/ThreadLib.lean` (`freeThreadStack`; `checkStackFree`, `State.lean`) | the other threads' activations judge the free of the thread's stack at `pthread_exit` (`HeapReg.foreignFree` of its frames' blocks and its pending calls' copies, read off the thread's stack, `HeapView.stackL`), then the note of the frees; the other stack ends (a frame's pop, `llvm.stackrestore`, `llvm.lifetime.end`, a copy's end) are not frees and are not judged | 4(a): a hook of the heap; nothing at `Mem` (`checkStackFree_mem`): the policy's `stackFree` (`checkStackFree_eq_policy`) |
| `Gpu/Region.lean` (`regionCheckReq`, through `regionCheckAll`) | the region check of a launched thread's content request, the launch heap's own code on its base's whole memory (`HeapMem`): each touched block's region, and whether it is another thread's `alloca` (`foreignStack`: kind, copy mark, liveness, this thread's frames) | the region: global, settled where the block exists (`regionAt_glob`, `settled_region`); `foreignStack`: global, not settled (liveness, `not_settled_live`; the frames are the thread's own) |
| `Libc/Format.lean` (`format`, `conv`, `storeCount`), `Libc/Stdio.lean` (`execStdio`) | `printf`'s `format`: `%s` reads (`Mem.readCStr`) and `%n` stores on the memory it reads, then `setMem` of the memory it returns | the whole memory (`LHeap.wholeMem`): a relation, not a program of operations. The memory set is reached from the one read by successful `store`s (`format_stores`; `%n`, `Libc.storeCount`), which gives `Mem.Wf` and `GRel` (`Stores.wf`, `Stores.grel`), no frame. Each `%s` read is `Mem.readCStr` at the memory `format` holds then, the function `cStr` answers with (`run_cStr`, `format_go_stores`); no lemma identifies the reads with runs of `cStr` |
| `Callback.lean` (`freshEnvBlock`) | `freshEnvBlock`: `allocGlobal`/`malloc`, then zero bytes when asked (`writeBytes`, an allocator's `zeroed` result) and `escape` unless off (an allocator's result), environment memory | 2b (each step an operation of the instance [inferred]) |
| `Callback.lean` (`EnvFrame.resume`, `envModel`) | `escapeVal` at a callback's return to the environment | 2b (a fold of `escape`, `Havoc.lean`) |
| `Callback.lean` (`Mem.markEnvFrags`, `envExcEffects`), `Havoc.lean` (`envEscape`, `envApply`) | `markEnvFrags`, `envExcEffects`, `envEscape`, `envApply` | 2b |
| `Callback.lean` (`envPtr`, `envArgOk`, `envVal`, `envResult`, `exportedFns`, `checkEnvStep`) | the environment step's reads: an environment pointer's block (`isEscaped`), `envArgOk` (`envVal`, `envResult`), the memory before and after the step (`checkEnvStep`), the exported functions | 2b |
| `Concurrency/ThreadLib.lean` (`syncWordAt`, the threads' `wordAt`) | the thread library's wake-up conditions: a mutex's or condition's word read off the shared heap | outside the monad: the scheduler's test of whether a waiting thread may run, not a step of a thread |
| `Concurrency/ThreadLib.lean` (`syncZero` and `syncKindWhy`, through `syncNote`; `syncKindWord`, through `syncMutexKind`) | the registry's zero test at a mutex or condition call's first step: whether the object's words are all zero, and a mutex's kind word, read off the shared heap (`syncWordAt`), at the call's note and where a step reads the mutex's kind (a relock, an unlock, a condition wait's first step) | inside a thread's step, outside a request: the zero test decides only the registry of initialised objects' answer for an object it never held (`HeapReg.syncNote`, `Seen.zero`), and the kind word only the mutex's type, which a relock's, an unlock's and a condition wait's answers follow (`FVM.SyncObjects.MutexKind`), never a value the program reads; the words are the same the call's first access then reads |
| `Concurrency/Launch.lean` (`launchBuffer`) | the host's buffer for a kernel argument: `allocGlobal` then `writeBytes`, on the whole memory a heap holds (`HeapMem`) | out of scope: the host's setup of a launch, not a step of a thread |

## `modify`s that do not touch the memory

`Eh.lean` (`setCaught`, `atexit`), `Env.lean` (`exitLimits`, `withLimits`), `Run.lean`
(`initModule`), `Callback.lean` (`envHold`, `envRelease`, `checkEnvStep`, `beginExit`, `exitStep`,
`EnvFrame.step`, `EnvFrame.resume`, `envModel`), `Operand.lean` (`Const.eval`), `Frame.lean`
(`pushAct`, `bindRoots`, `enterActive`, `vaInit`), `Effect.lean` (`checkEffect`, `checkEnvAccess`
but its `setMem`), `Step.lean` (`popFrame`, `nosyncLate`): the caught exceptions, exit handlers,
activations, address table, held pointers, the `tagged` flag, the active stack, the deferred notes;
the `modify` of `setMem` itself (`State.lean`, through `StG.setView`) is `setMem`.
-/
