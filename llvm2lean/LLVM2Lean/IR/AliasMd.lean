import LLVM2Lean.IR.AliasMd.Rec
import LLVM2Lean.IR.AliasMd.Judge
import LLVM2Lean.IR.AliasMd.Tiers

/-!
# The alias judgement (docs: metadata, "The alias judgement"; metadata, "Alias metadata")

The meaning of a module's alias metadata, kept beside the module in its table (`AATable`,
`IR/Syntax/AliasMd.lean`, which the front end builds with the module, `Elab.elabModuleAA`): a
predicate on the runs of the base machine, which never reads the table.

| module | content |
|---|---|
| `Rec` | the record of a step, read off the statement at its position over its pre-state (`AARec.of`): the tagged accesses (`AAAcc`, footprints `AALoc.of q t`, the memory intrinsics' ranges) and the triggers (`AATrig`) |
| `Judge` | the state (`AAState`: the tags each byte has seen, the violations), its step, the runs (`AAReach`), the judgement `AAOkAt`, and its rules (`aaOk_of_noTags`, `AAOk.of_inv`, `AAOk.of_clean`) |
| `Tiers` | the interpreter's side (`llvm2lean-run`'s default, exact run): the fold over a tree map, proved the judgement's on a run (`AATap.loopP_done`), the last writes, and the tiers of the verdict (UB, pending and terminal `unsupported`) |

The safety claim that includes the judgement is `SafeCall` (`IR/Progress/AliasMd.lean`).
-/
