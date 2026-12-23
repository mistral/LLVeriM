import LLVM2Lean.Kit.Values.Overflow
import Std.Tactic.Do

/-!
# Tests of `LLVM2Lean.Kit.Values.Overflow`

A spec on defined operands (`ssub` at `i8`), the intrinsic on a poison operand, and the flags on
literals. `LLVM2Lean/Tests/Kit/Values/Body.lean` walks a block that calls the intrinsic and reads both
fields, through the `@[lspec_pres]` specifications.
-/

open Lean.Order Std.WP LLVM2Lean FVM LLVM2Lean.IR LLVMKit.Values

namespace LLVMKitTests.Values.Overflow

section
variable {w : Who}

/-- The spec at another width and operation, on defined operands. -/
example (x y : BitVec 8) (ps : List Ty) (cfg : SemCfg) (Q : Val → SemM.Assn St Event)
    (E : SemM.EPost Outcome St Event) :
    Triple (Intrinsic.exec .ssubWithOverflow [.int 8 (.val x), .int 8 (.val y)]
        ⟨ps, .struct false [.int 8, .int 1], false⟩ cfg)
      (Q (.agg [.int 8 (.val (x - y)), .int 1 (.val (BitVec.ofBool (x.ssubOverflow y)))])) Q E :=
  Spec.exec_ssubWithOverflow_val

/-- On a poison operand, both fields are poison. -/
example (y : BitVec 64) :
    (Intrinsic.exec .saddWithOverflow [.int 64 .poison, .int 64 (.val y)]
        ⟨[], .struct false [.int 64, .int 1], false⟩ {} : M Val) =
      pure (.agg [.int 64 .poison, .int 1 .poison]) := by
  rw [show Intrinsic.saddWithOverflow = ovfIntrinsic .sadd from rfl, exec_withOverflow_eq]
  simp

/-- The six flags on literals: `46341 * 46341` overflows `i32` (signed), `1000 * 1000` does not. -/
example : (46341#32).smulOverflow 46341#32 = true ∧ (1000#32).smulOverflow 1000#32 = false ∧
    (0xFFFFFFFF#32).uaddOverflow 1#32 = true ∧ (0#32).usubOverflow 1#32 = true := by decide

end

end LLVMKitTests.Values.Overflow
