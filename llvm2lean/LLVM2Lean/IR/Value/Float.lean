import LLVM2Lean.IR.Value.Float.Ops
import LLVM2Lean.IR.Value.Float.Cfg
import LLVM2Lean.IR.Value.Float.Basic

/-!
# Floating-point values (docs: floating point, "Operations and rounding")

The IEEE arithmetic is the side library `FVM.IEEEFloat`'s; this layer adds LLVM's rules on top of it.

* `Value.Float.Ops`: the names shared with the syntax: `FBinOp`, `FCmpPred`, `FRound`,
  `NanDefault`.
* `Value.Float.Cfg`: the floating-point configuration of the semantics (`FpCfg`, `FpReads`).
* `Value.Float.Basic`: LLVM's formats over the library's (`FTy.fmt`), the codec, the classes, the
  bit operations, the NaN result as a non-empty candidate list (`FP.Res`), and the operations.
-/
