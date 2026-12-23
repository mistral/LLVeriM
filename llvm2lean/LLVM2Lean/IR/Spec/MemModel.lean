import LLVM2Lean.IR.Spec.MemModel.Lens
import LLVM2Lean.IR.Spec.MemModel.Ops
import LLVM2Lean.IR.Spec.MemModel.Init
import LLVM2Lean.IR.Spec.MemModel.Printf
import LLVM2Lean.IR.Spec.MemModel.Global
import LLVM2Lean.IR.Spec.MemModel.Coverage
import LLVM2Lean.IR.Spec.MemModel.Split
import LLVM2Lean.IR.Spec.MemModel.ToOp
import LLVM2Lean.IR.Spec.MemModel.OS

/-!
# The generic program logic on LLVM's semantic state

* `MemModel.Lens`: the lens `stL : Lens St Mem` (docs: what LLVM2Lean takes from FVM, "The
  semantics' memory steps through the lens"), LLVM2Lean's memory adapters `liftMem`, `memWrite` of a
  store and `memRead` of a load as the generic `memOp`, and `pushFrameB` as `pushFrame` then
  `charge` at the memory level. Separate from `IR/Memory/Model` because it imports the semantics
  (`IR/Sem/RunSimp.lean`).
* `MemModel.Ops`: the general forms (`liftMem`, `memWrite`, `memRead` of the handler are
  `memOp`) and the accesses the one map leaves out: `allocaStep`'s `charge`, the dead arguments'
  `poisonArg`/`poisonParam` (the access policy's), `freeCopy` under its guard, `ptrtoint`'s
  exposure at `Mem` as `escape`, and `pushFrameB` as two operations up to the state an error
  carries, which a `kindQE` triple does not see (`ltripleL_of_errAt`). `freeCopy`'s guard, the
  copy mark (`Mem.copyAt`), is discharged at every call instruction of the reference run
  (`callInst_freeCopy`, `IR/CallKept/Steps.lean`; `runAt_callInst_freeCopy`,
  `IR/CallKept/Owned.lean`).
* `MemModel.ToOp`: **one map from the semantics' requests to the instance's operations**
  (`CReq.toOp`, `none` on the access policy's requests, the masked reads, `fence`, `actExit`,
  `since`, `freeCopy`, `pushFrame`, `setRegion`, `freeStack`, `liveHeap` and an `allocCopy` larger
  than its block) and **one theorem**: a request with an operation is that operation
  through the lens (`memAccess_toOp`, `access_toOp`); the `byval` copy with its guard discharged
  by the read (`byval_copy_read_eq`), and `ptrtoint`'s exposure (`exposeR_eq`).
* `MemModel.Init`: module initialisation's memory steps are operations: its allocations and
  initialiser writes are `memOp` of `alloc` with flags and `initGlobal` (`initModule_eq`), with
  `ptrtoint`'s exposure in constant evaluation by `exposeR_eq`.
* `MemModel.Printf`: the memory `printf`'s `format` returns is reached from the one it reads by
  successful `store`s (`format_stores`): a relation, which gives `Wf` and `GRel`, no frame.
* `MemModel.Global`: the reads of the global part: a read through `getMem` of the global part is
  the operation `readGlob` (`getMem_bind_glob`); the sites whose reads the rely does not settle
  (an exception object's liveness, the block count, the heap cap) factor through the global part.
* `MemModel.Coverage`: what the one map covers, and every memory access it leaves out, site by
  site, with its lemma or its class (access policy, environment step, not an operation as it
  stands, the whole memory, outside the monad, out of scope).
* `MemModel.Split`: the heap lens `heapL` and the stack lens `stackL` (docs: what LLVM2Lean takes
  from FVM, "A stack per thread beside the shared part"), disjoint; the semantics' steps over the
  heap: a plain operation through `heapL` (`memOpL_stL_plain`), a threaded one through
  `memOpT heapL stackL` (`memOpL_stL_thr`).
* `MemModel.OS`: the OS state as a second memory (`FVM.OS.Model`): the lens `osL`, the pairs
  `stOsL` and `heapOsL` onto the product (`Memory.Product`'s `Lens.pair`), and the lifts of a
  triple whose program keeps the OS state (`LTriple.withOs`, `LTriple.withOsH`).
-/
