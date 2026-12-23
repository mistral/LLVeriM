import LLVM2Lean.IR.Value.Refine

/-!
# Tests for `LLVM2Lean.IR.Value.Refine`

The refinement theorems on instances: replacing a poison operand (an undef in the source, after
undef → poison) by any value keeps the step's behaviour inside the source's.
-/

namespace LLVM2Lean.Tests.IR.Value.Refine
open FVM

open LLVM2Lean.IR PVal

abbrev E := Except Outcome

/-- `sdiv poison, -1` is UB in the source, so any target dividend refines it. -/
example (x : BitVec 32) :
    ExRefines Val.Refines (Val.binOp (m := E) .sdiv {} 32 (.int 32 poison) (.int 32 (val (-1))))
      (Val.binOp .sdiv {} 32 (.int 32 (val x)) (.int 32 (val (-1)))) :=
  Val.binOp_refines _ _ (.int (poison_refines _)) (Val.Refines.refl _)

/-- The source's result is what the theorem says it is: UB. -/
example : (Val.binOp (m := E) .sdiv {} 32 (.int 32 poison) (.int 32 (val (-1)))) matches
    .error (.ub _) := by decide

/-- `add nsw` on a vector with a poison lane: the target with that lane filled in refines. -/
example (x : BitVec 8) :
    ExRefines Val.Refines
      (Val.binOp (m := E) .add { nsw := true } 8 (.vec [.int 8 poison, .int 8 (val 1)])
        (.vec [.int 8 (val 1), .int 8 (val 1)]))
      (Val.binOp .add { nsw := true } 8 (.vec [.int 8 (val x), .int 8 (val 1)])
        (.vec [.int 8 (val 1), .int 8 (val 1)])) :=
  Val.binOp_refines _ _ (.vec (.cons (.int (poison_refines _)) (.cons (Val.Refines.refl _) .nil)))
    (Val.Refines.refl _)

/-- A branch on a poison condition is UB; on a refined defined condition both sides agree. -/
example (b : BitVec 1) :
    ExRefines Eq (Val.asCond (m := E) 1 "br" (.int 1 poison)) (Val.asCond 1 "br" (.int 1 (val b))) :=
  Val.asCond_refines _ (.int (poison_refines _))

/-- Every instruction on `Val` refines itself on the same operands. -/
example (v₁ v₂ : Val) :
    ExRefines Val.Refines (Val.icmp (m := E) .slt true 64 v₁ v₂) (Val.icmp .slt true 64 v₁ v₂) :=
  Val.icmp_refines _ _ (Val.Refines.refl _) (Val.Refines.refl _)

example (v : Val) (o : FreezeChoice) :
    ExRefines Val.Refines (Val.cast (m := E) .zext { nneg := true } 8 32 v)
      (Val.cast .zext { nneg := true } 8 32 (v.freeze o)) :=
  Val.cast_refines _ _ _ (Val.refines_freezeWith o 0 v)

/-- `select` on a poison condition (an undef condition after undef → poison) is refined by
choosing either arm. -/
example (c : BitVec 1) :
    ExRefines Val.Refines
      (Val.select1 (m := E) (.vec 2 (.int 8)) (.int 1 poison) (.vec [.int 8 (val 1), .int 8 (val 2)])
        (.vec [.int 8 (val 3), .int 8 poison]))
      (Val.select1 (.vec 2 (.int 8)) (.int 1 (val c)) (.vec [.int 8 (val 1), .int 8 (val 2)])
        (.vec [.int 8 (val 3), .int 8 poison])) :=
  Val.select1_refines _ (.int (poison_refines _)) (Val.Refines.refl _) (Val.Refines.refl _)
    (by decide) (by decide)

/-- The poison of a type is below every value of the type. -/
example : Val.poisonOf (.struct false [.int 8, .ptr]) ⊑ .agg [.int 8 (val 3), .ptr (.val Ptr.null)] :=
  Val.poisonOf_refines _ _ (by decide)

example (t : Ty) : (Val.zeroOf t).hasTy t = true := Val.zeroOf_hasTy t

end LLVM2Lean.Tests.IR.Value.Refine
