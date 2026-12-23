import LLVM2Lean.Tests.IR.Logic.MemModel.Frame
import LLVM2Lean.Tests.IR.Logic.MemModel.Lens
import LLVM2Lean.Tests.IR.Logic.MemModel.Init
import LLVM2Lean.Tests.IR.Logic.MemModel.Ops
import LLVM2Lean.Tests.IR.Logic.MemModel.Printf
import LLVM2Lean.Tests.IR.Logic.MemModel.Integration
import LLVM2Lean.Tests.IR.Logic.MemModel.Global
import LLVM2Lean.Tests.IR.Logic.MemModel.Split
import LLVM2Lean.Tests.IR.Logic.MemModel.ToOp
import LLVM2Lean.Tests.IR.Logic.MemModel.Policy
import LLVM2Lean.Tests.IR.Logic.MemModel.OS
import LLVM2Lean.Tests.IR.Logic.MemModel.KeepsSig

/-!
# Tests for the generic program logic on LLVM's memory and semantic state

* `MemModel.Frame`: `IntArr.writesOnly` for one store, re-derived from the generic layer
  (`IntArr_store_frame`);
* `MemModel.Lens`: a store then a load on `St` through `memOp` (`store_then_load`);
* `MemModel.Init`: `initModule` and `initModuleL` end in the same memory, and constant evaluation's
  `escape` (`initModule_eq`);
* `MemModel.Ops`: the semantics' steps through the lens (the request `memset` with `wf_run`, the
  `freeCopy` guard carried by the rely, `expose_eq`) and the accesses the one map leaves out
  (`allocaStep`'s `charge` then `alloca`, `pushFrameB` up to the error state, the record check,
  the `byval` copy, `memWrite_freeCopy_of_grel`);
* `MemModel.ToOp`: which requests are operations (`CReq.toOp`), the one theorem on a load, a record
  read, an allocation with its region and the exposure, run against the request on a concrete
  state; the new operations' laws (`fixedOf`, `liveOf`, `actMark`);
* `MemModel.Printf`: `format_stores` gives `Mem.Wf` and `GRel`; a `%n` writes as one `store`;
* `MemModel.Integration`: an oracle-chosen `alloca` then a guarded store into the new block, the
  LLVM instance of the Core integration shape (`alloca_then_store`);
* `MemModel.Global`: the semantics' reads of the global part as unknown code: `gep`'s size read
  as a settled read (`ViaRunOk.settled`) or through `readGlob`, a policy that reads the alive set
  through `readGlob` (`ViaRun.ofPolicyObs`), the Boolean reads.
* `MemModel.Split`: the heap and stack lenses on concrete memories, and the split of `Wf`.
* `MemModel.Policy`: LLVM's access policy: exact `noalias` refused in the mode on and not in the
  mode off (also through `bindRoots`), `readonly`, the effect check as the observed policy step on
  a concrete state, policed stores on the fast path and off it, where the store changes the policy
  state (an `initializes` mark, an exact `noalias` shadow; `LTriple.policedStore`,
  `LTriple.checkEffect_policed`), an atomic write's `initializes` UB and the store-back read.
* `MemModel.OS`: the OS state's lens and the pairs on concrete states, `HeapKit`'s triples and a
  call contract lifted into the product with the OS state, and a run through the C library that
  ends with the OS state it started with.
* `MemModel.KeepsSig`: every call keeps the thread's signal state in every module, with no
  hypothesis on its calls, and runs through the C library, `write` and the raw entry that end with
  the signal state they started with.
-/
