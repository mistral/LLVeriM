import LLVM2Lean.Tests.IR.Memory.Model.Instance
import LLVM2Lean.Tests.IR.Memory.Model.Frame
import LLVM2Lean.Tests.IR.Memory.Model.Ops
import LLVM2Lean.Tests.IR.Memory.Model.Sep
import LLVM2Lean.Tests.IR.Memory.Model.SepBulk
import LLVM2Lean.Tests.IR.Memory.Model.Heap

/-!
# Tests for LLVM's memory as an instance of the generic memory layer

* `Model.Instance`: the handler and the observers on concrete runs (`#guard`), the error
  classes, and the three law classes found by instance search;
* `Model.Frame`: a load outside a store keeps its outcome (`load_kept_by_store`), from the
  ownership split of the view, `store_localG` and `transport`, without byte-level lemmas;
* `Model.Ops`: the operations past `load` and `store` on concrete runs (bulk intrinsics,
  `stacksave`/`stackrestore`, flags, poison writes, compositions, guards, observers);
* `Model.Sep`: two `alloca`s, a store and a load chained through the program logic
  (`two_allocas_store_load`, `alloca_localG`'s `AllocaG`), and `free_localG` through the lens;
* `Model.SepBulk`: `memset_localG` and `memmove_localG` through the lens.
* `Model.Heap`: the instance over the heap with threaded stack operations: concrete runs, the law
  classes, the semantics' steps through `heapL`/`stackL`, and the joint invariant kept by a body
  through `ViaRunT.keepsJ` (`body_via`).
-/
