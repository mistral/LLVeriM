import LLVM2Lean.IR.Refine.Val
import LLVM2Lean.IR.Refine.Mem
import LLVM2Lean.IR.Refine.State
import LLVM2Lean.IR.Refine.Inst
import LLVM2Lean.IR.Refine.Frame
import LLVM2Lean.IR.Refine.Reloc
import LLVM2Lean.IR.Refine.Errno

/-!
# Refinement for LLVM (docs: refinement, "Refinement between LLVM programs")

* `Refine.Val`: block injections `Inj` and value refinement through them (`Val.InjRefines`).
* `Refine.Mem`: the memory relation `MemRel` (CompCert's `inject`, with equal block metadata and
  addresses, bitwise byte refinement) and one simulation law per memory operation.
* `Refine.State`: the state relation `StRel`.
* `Refine.Inst`: `Outcome.IsUB`, `Reloc` for the state primitives, memory operations under
  `StRel`, resolving and dropping internal choices.
* `Refine.Frame`: `Module.call_refines` (the main theorem), function-body replacement through the
  block view (`Module.call_fn_refines`).
* `Refine.Reloc`: the frame semantics is relocatable, one walk per family of definitions
  (`walk_with`, its `Reloc` instance `rwalk`): calls and returns discharge the first and third
  hypotheses of `Module.reloc_call` (`reloc_init`, `reloc_resume`).
* `Refine.Errno`: `ErrEqv`, `IntEqv` up to the running thread's `errno` object's bytes, for a
  source that stores into the object where the target does not; the steps blind to those bytes
  (`ErrBlind`) refine themselves under it (`refines_refl_errno`).

The five optimisations proved are in `LLVM2Lean/Tests/IR/Refine` (`Freeze`, `MallocElision`, `Odr`,
`FmulAdd`, `Contract`), beside the unit tests of `Refine.Val` and `Refine.Mem` (`Val`, `Mem`) and
their shared `Support`. `malloc_elision` is stated with `Excused` (UB, or the `unsupported` of a
read its `memory(…)` forbids) where the others use `Outcome.IsUB`: under a caller whose `memory(…)`
forbids the read it claims nothing. It is stated under `ErrEqv`: the failing `malloc` its source
takes stores `ENOMEM` into `errno`.

A source run that ends in UB admits any target run under the same environment answers
(`Outcome.IsUB`), whatever events came before: LLVM's "time travel" (`UndefinedBehavior.rst`),
which erases earlier behaviour only where the UB is certain once it is reached. The environment
answers decide that: an external call may exit, abort or never return unless it is `willreturn`
(`FnAttrs.envDecode`), and a C library built-in that writes (`puts`, `putchar`, `printf`) may be
ended by a signal or never return unless it is `willreturn` (`IR/Sem/Libc/Base.lean`'s `outAct`),
so a target that drops such a call before the UB does not refine the source.
-/
