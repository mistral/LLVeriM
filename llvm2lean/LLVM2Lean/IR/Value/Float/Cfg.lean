import LLVM2Lean.IR.Value.Float.Ops

/-!
# The floating-point configuration (docs: floating point, "NaNs")

A parameter of the semantics, not state: which candidate of a NaN result comes first (`FpCfg.nan`)
and when floating-point results read the internal oracle (`FpReads`). The memory's configuration
(`SemCfg.fp`, `IR/Memory/Budget.lean`) carries it.
-/

namespace LLVM2Lean.IR

/-- When a floating-point result reads the internal oracle (an open choice; docs: floating point,
"Floating-point results as choices"). Both modes give the same set of behaviours: a read decodes
onto the result's candidates (`IR.decCand`), index 0 the default. -/
inductive FpReads where
  /-- One read per floating-point operation whose result goes through `IR.pick`: the math
  operations (`fptrunc`, `fpext`, the binary operations, `fma`, `sqrt`, the round-to-integral, the
  minimum and the maximum intrinsics), `fneg` (with or without flags), and `uitofp`/`sitofp` with
  `nsz`; whatever its operands, poison ones included, as `freeze` reads one per leaf
  (`Val.freezeWith`). `fmuladd` reads one more, its fused-or-not choice, and so does an
  instruction with contractions, plus one for the contraction (`pickAlt`) when it has two or more.
  `fcmp`, `fptoui`, `fptosi`, and `uitofp`/`sitofp` without `nsz` are exact and never read. Two
  programs of the same shape read the same positions, so refinement proofs keep the source's and
  the target's counters in step. Every run that executes one counts an internal choice, so the
  differential tests cannot decide its values (`internal_choices`, `Interp.lean`). -/
  | always
  /-- A read only when the result set has two elements or more: a NaN result, an `nsz` zero
  operand that changes the result (or the input `0` of `uitofp nsz`/`sitofp nsz`), an `fmuladd`
  whose fused and unfused results differ, an instruction with a contraction whose results differ
  from its own. A run without them reads nothing and stays decidable by
  the differential tests. A source with a poison operand (no read) and a target with a NaN result
  (one read) are out of step, so refinement proofs of floating-point instructions go through the
  splicing congruences (`refines_bind`, `refines_choose_left`, `refines_drop_choose`), not position
  by position. -/
  | several
  deriving DecidableEq, Repr, Inhabited

/-- The floating-point configuration (docs: floating point, "NaNs"): which NaN candidate comes first
(`nan`) and when results read the oracle (`reads`, an open choice). Neither changes the set of
behaviours, only what the zero oracle picks and which oracle positions are read.

`nan` is `preferred`: the positive quiet NaN with an all-zero payload is
what llubi returns in its deterministic mode (all 1577 NaN cases of the value layer's reference
tables, `LLVM2Lean/Validations/Value/Float/`), what Lean core's `pack` gives (`packedNaN`) and
what WebAssembly's deterministic profile gives; `propagate` reproduces `APFloat`, LLVM's constant
folder. -/
structure FpCfg where
  nan : NanDefault := .preferred
  reads : FpReads := .several
  deriving DecidableEq, Repr, Inhabited

end LLVM2Lean.IR
