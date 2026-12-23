import LLVM2Lean.IR.Value.Lanes

/-! # Tests for `LLVM2Lean.IR.Value.Lanes`: vectors lane by lane, any lane UB ⇒ UB -/

namespace LLVM2Lean.Tests.IR.Value.Lanes
open FVM

open LLVM2Lean.IR PVal

abbrev E := Except Outcome

-- `add nsw` poisons only the overflowing lane (llubi: `{ poison, i32 2 }`)
#guard IBinOp.evalLanes .add { nsw := true } [val (0x7FFFFFFF#32), val 1] [val 1, val 1] ==
  [poison, val 2]
-- `or disjoint`: only the lane with the common bit is poison (LangRef c46feed:11886)
#guard IBinOp.evalLanes .or { disjoint := true } [val (1#8), val 2] [val 1, val 1] == [poison, val 3]
-- a poison lane stays in its lane
#guard IBinOp.evalLanes .mul {} [poison, val (3#8)] [val 2, val 2] == [poison, val 6]
-- any lane UB ⇒ UB (LangRef c46feed:11435-11436): a zero divisor lane
#guard IBinOp.ubDecLanes .udiv [val (1#8), val 2] [val 1, val 0]
#guard !IBinOp.ubDecLanes .udiv [val (1#8), val 2] [val 1, val 1]
-- a poison divisor lane, and a poison dividend lane against -1 (llubi agrees on both)
#guard IBinOp.ubDecLanes .urem [val (1#32), val 2] [val 1, poison]
#guard IBinOp.ubDecLanes .sdiv [poison, val (4#8)] [val (-1), val 2]
#guard !IBinOp.ubDecLanes .sdiv [poison, val (4#8)] [val 3, val 2]
#guard (IBinOp.runLanes (m := E) .sdiv {} [poison, val (4#8)] [val (-1), val 2]).toBool == false
#guard (IBinOp.runLanes (m := E) .sdiv {} [poison, val (4#8)] [val 3, val 2]).toOption ==
  some [poison, val 2]
-- icmp, casts, select lane-wise (llubi vec.ll)
#guard ICmpPred.evalLanes .ult true [val (-1#8), val 3] [val 1, val 4] == [poison, val 1]
#guard CastOp.evalLanes .trunc { nsw := true } 8 [val (255#16), val (-1)] == [poison, val (-1)]
#guard CastOp.evalLanes .zext {} 32 [val (8#16), val 7] == [val 8, val 7]   -- LangRef example
#guard selectLanes [poison, val 1] [val (1#8), val 2] [val 3, val 4] == [poison, val 2]
#guard selectLanes [val 0, val 1] [poison, val (2#8)] [val 3, poison] == [val 3, val 2]

/-! ## Theorems on instances -/

example (as bs : List (PVal 8)) (h : PVal.LanesRefine as bs) :
    PVal.LanesRefine (IBinOp.evalLanes .shl { nuw := true } as as)
      (IBinOp.evalLanes .shl { nuw := true } bs bs) :=
  IBinOp.evalLanes_mono _ _ h h

/-- A vector division whose divisor lanes are all poison-free and non-zero, refined from one with
a poison lane: if the refined vector is UB, so is the original. -/
example (x : BitVec 32) :
    IBinOp.UBLanes .udiv [val (1#32), val 2] [val x, val 0] →
      IBinOp.UBLanes .udiv [val (1#32), val 2] [poison, val 0] :=
  IBinOp.UBLanes_anti (PVal.LanesRefine.refl _) (.cons (poison_refines _) (.cons (refines_refl _) .nil))

example : IBinOp.UBLanes .udiv [val (1#8), val 2] [val 1, val 0] :=
  (IBinOp.ubDecLanes_iff _ _ _).mp (by decide)

end LLVM2Lean.Tests.IR.Value.Lanes
