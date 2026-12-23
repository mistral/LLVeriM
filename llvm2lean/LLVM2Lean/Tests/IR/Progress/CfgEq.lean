import LLVM2Lean.IR.Progress.CfgEq

/-!
# Tests for `LLVM2Lean.IR.Progress.CfgEq`

`Const.beq` on nested aggregates and constant expressions: equal on equal constants, and it tells
apart constants that differ deep inside (a lane, a field, a list length, a nested operand).
-/

namespace LLVM2Lean.Tests.IR.Progress.CfgEq

open LLVM2Lean FVM LLVM2Lean.IR

/-- `{ [2 x i8] [1, 2], ptr null }`. -/
def agg (b : Nat) : Const := .struct false [.arr (.int 8) [.int 8 1, .int 8 b], .null]

#guard Const.beq (agg 2) (agg 2)
#guard !Const.beq (agg 2) (agg 3)
#guard !Const.beq (agg 2) (.struct true [.arr (.int 8) [.int 8 1, .int 8 2], .null])
#guard !Const.beq (agg 2) (.struct false [.arr (.int 8) [.int 8 1, .int 8 2]])
#guard !Const.beq (.arr (.int 8) [.int 8 1]) (.arr (.int 8) [.int 8 1, .int 8 1])
#guard Const.beq (.vec (.int 32) [.int 32 7, .poison (.int 32)]) (.vec (.int 32) [.int 32 7, .poison (.int 32)])
#guard !Const.beq (.vec (.int 32) [.int 32 7, .poison (.int 32)]) (.vec (.int 32) [.int 32 7, .undef (.int 32)])
#guard Const.beq (.struct false [agg 1, .zero (.int 64)]) (.struct false [agg 1, .zero (.int 64)])
#guard !Const.beq (.struct false [agg 1, .zero (.int 64)]) (.struct false [agg 4, .zero (.int 64)])
-- Integer literals compare by width and value.
#guard !Const.beq (.int 8 1) (.int 16 1)
-- The decidable equality agrees with `Const.beq`.
#guard decide (agg 2 = agg 2)
#guard !decide (agg 2 = agg 5)

end LLVM2Lean.Tests.IR.Progress.CfgEq
