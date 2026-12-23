import LLVM2Lean.Tests.IR.Value.Float.Edge

/-!
# Tests of the floating-point value library

* `Float.Edge`: edge cases per format (signed zeros, infinities, NaNs and their candidates,
  subnormals, overflow, ties, `frem` signs, conversion bounds, classes).

The reference tables generated from llubi, LLVM's `APFloat` and LangRef's NaN rules are a
validation: `LLVM2Lean.Validations.Value.Float.Ref`.
-/
