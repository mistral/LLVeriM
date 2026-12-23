import LLVM2Lean.IR.Refine.Reloc.Walk
import LLVM2Lean.IR.Refine.Reloc.Kit
import LLVM2Lean.IR.Refine.Reloc.Call
import LLVM2Lean.IR.Refine.Reloc.Ops
import LLVM2Lean.IR.Refine.Reloc.Step
import LLVM2Lean.IR.Refine.Reloc.Env

/-!
# The frame semantics is relocatable (docs: refinement, "Calls refine")

`Module.reloc_call` (`IR/Refine/Frame.lean`) asks that `sem`'s three fields be relocatable
(`Reloc`): every user of `Module.call_refines` needs it of the source, through
`FrameRefinedBy`'s fields. The walk proves it one definition at a time, in
`IR/Concurrency/Bind/TicksSem.lean`'s order.

* `Reloc.Walk`: the walk generic in the property it proves (`walk_with`, `walk_have`, `walk_hyp`).
* `Reloc.Kit`: its `Reloc` instance (`rwalk`), the commuting lemmas (`noteEnvStep_atInt`), the
  rules FVM does not register.
* `Reloc.Call`: calls and returns. `reloc_init` and `reloc_resume` discharge the first and third
  hypotheses of `Module.reloc_call`, with operand evaluation on the way.
* `Reloc.Ops`: the instruction arms (`Inst.exec`), `alloca`, the effect checks before an
  instruction.
* `Reloc.Step`: a defined function's step (`fnStep`): the intrinsics, the start of a call,
  leaving a function. `reloc_fstepFn` is the `.fn` half of `Module.reloc_call`'s second
  hypothesis.
* `Reloc.Env`: the environment's step (`envStep`): the C library, the havoc, the environment
  frame's step and its check. `Module.reloc_call'` is `Module.reloc_call` without hypotheses.
-/
