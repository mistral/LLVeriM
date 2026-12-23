import LLVM2Lean.IR.Memory.Model.Instance
import LLVM2Lean.IR.Memory.Model.Steps
import LLVM2Lean.IR.Memory.Model.Bulk
import LLVM2Lean.IR.Memory.Model.Stack
import LLVM2Lean.IR.Memory.Model.Effects
import LLVM2Lean.IR.Memory.Model.LawsBulk
import LLVM2Lean.IR.Memory.Model.LawsMeta
import LLVM2Lean.IR.Memory.Model.LawsStack
import LLVM2Lean.IR.Memory.Model.LawsAlloc
import LLVM2Lean.IR.Memory.Model.LawsRealloc
import LLVM2Lean.IR.Memory.Model.LawsInit
import LLVM2Lean.IR.Memory.Model.Laws
import LLVM2Lean.IR.Memory.Model.Sep
import LLVM2Lean.IR.Memory.Model.SepBulk
import LLVM2Lean.IR.Memory.Model.Settled
import LLVM2Lean.IR.Memory.Split
import LLVM2Lean.IR.Memory.Model.Heap
import LLVM2Lean.IR.Memory.Model.HeapLaws
import LLVM2Lean.IR.Memory.Model.HeapPlain
import LLVM2Lean.IR.Memory.Model.HeapThread
import LLVM2Lean.IR.Memory.Model.HeapSep

/-!
# LLVM's memory as an instance of the generic memory layer

LLVM2Lean's `Mem` (`IR/Memory/Mem.lean`), unchanged, viewed as a `FVM.Memory.MemModel`
(docs: what LLVM2Lean takes from FVM, "The memory as an instance of the generic layer").
Namespace `LLVM2Lean.IR.MemInst`. Not imported by the umbrella `LLVM2Lean.IR.Memory`, which the
program logic imports.

* `Model.Instance`: the data: cells `Option Byte`, records `Live`, the global part `Glob` (with
  the alive set), the operations `Op` (the semantics' memory operations; every other access is
  classified in `IR/Spec/MemModel/Coverage.lean`) and their handler `run` (the `Mem.*` functions),
  footprints `fp`, error classes `kind`, `instMemModel`; the observers through the global part.
* `Model.Steps`: how the operations move the observers, inversion of successful steps, and the
  two-run agreement of `load`, `store`, `alloc`, `alloca`, `malloc`, `free`.
* `Model.Bulk`: the same for `lifetime` and `memcpy`.
* `Model.Stack`: the same for `charge`, `pushFrame`, `popFrame`, `setFrameHidden`.
* `Model.Effects`: footprint shapes and agreeing effects shared by the laws.
* `Model.LawsBulk`, `Model.LawsMeta`, `Model.LawsStack`, `Model.LawsAlloc`, `Model.LawsRealloc`,
  `Model.LawsInit`: the step facts and per-law lemmas of `memset`, `memmove`, `check`,
  `byvalBytes`; `escape`, `setHidden`, the poison writes; `stacksave`, `stackrestore`;
  `allocCopy`, `calloc`, `realloc`, `freeCopy`; `alloc` with flags and `initGlobal` (module
  initialisation). `Model.LawsCStr`: read determinism of `cStr`, the read of a C string
  (`readCStr_congr`).
* `Model.Laws`: the laws: `instLawful`, `instReadDet`, `instCoherent`.
* `Model.Sep`: guarded locality (`LocalG`) of `load`, `store`, `free` and `alloca`, with the
  points-to `blockPt`, the guard `AccessOK` and `alloca`'s move of the global part `AllocaG`;
  `Model.SepBulk`: of `memset` and `memmove`.
* `Model.Settled`: which reads of the global part the rely settles (`settled_statRd`: the static
  fields; `settled_escapedRd`) and which it does not (`not_settled_live`, `not_settled_count`, the
  stack state).

**Over the heap, with per-thread stacks** (`IR/Memory/Split.lean` splits `Mem` into
`Heap` and `Stack`, and `Mem.Wf` into the heap clauses `Mem.HWf` and the frame clauses
`Mem.FWf`; docs: what LLVM2Lean takes from FVM, "A stack per thread beside the shared part"). The
laws above assume only the heap clauses, apart from `wf_run`.

* `Model.Heap`: the instance over the heap (`instHeapModel`): global part `HGlob`, rely `HGRel`,
  invariant `Heap.Wf`, operations `HOp` (the threaded ones take the thread's stack and answer the
  new one), each lowered to an operation of `Model.Instance` at a stack (`HOp.low`).
* `Model.HeapLaws`: its laws (`instHeapLawful`, `instHeapReadDet`, `instHeapCoherent`), from
  those above; the heap clauses kept by the stack operations at any stack.
* `Model.HeapPlain`: the plain operations neither read nor write the stack (`stackFree`).
* `Model.HeapThread`: the joint invariant `HJ` of a heap and a stack (the frame clauses), kept by
  threaded families (`keepsJ_thr`) and by plain operations at every stack (`keepsJAll_plain`);
  the stack's rely: `peak` grows (`grows_peak`), unowned blocks stay unowned (`HUnowned`,
  `keepsJ_unowned`).
* `Model.HeapSep`: a plain operation's `LocalG` over the heap from the one above (`LocalG.heap`).

The lens from the semantic state `St` is in `IR/Spec/MemModel` (`heapL` and `stackL` in
`IR/Spec/MemModel/Split.lean`).
-/
