import LLVM2Lean.IR.Value.Dyn

/-! # Tests for `LLVM2Lean.IR.Value.Dyn`: typing, the `asInt` bridge, ops on `Val`, `freeze` -/

namespace LLVM2Lean.Tests.IR.Value.Dyn
open FVM

open LLVM2Lean.IR PVal

abbrev E := Except Outcome

def ok? (r : E Val) : Option Val := r.toOption
def isUB (r : E Val) : Bool := match r with | .error (.ub _) => true | _ => false
def isIllFormed (r : E Val) : Bool := match r with | .error (.illFormed _) => true | _ => false

/-! ## Typing -/

#guard (Val.int 8 (val 3)).hasTy (.int 8)
#guard !(Val.int 8 (val 3)).hasTy (.int 32)
#guard (Val.int 64 poison).hasTy (.fp .double)                 -- FP values are bits (docs: floating point, "Values are their bits")
#guard (Val.int 80 poison).hasTy (.fp .x86_fp80)
#guard !(Val.int 32 poison).hasTy (.fp .double)
#guard (Val.ptr .poison).hasTy .ptr
#guard (Val.vec [.int 8 (val 3), .int 8 poison]).hasTy (.vec 2 (.int 8))
#guard !(Val.vec [.int 8 (val 3)]).hasTy (.vec 2 (.int 8))
#guard (Val.agg [.int 32 (val 1), .ptr .poison]).hasTy (.struct false [.int 32, .ptr])
#guard !(Val.agg [.int 32 (val 1)]).hasTy (.struct false [.int 32, .ptr])
#guard (Val.agg [.agg [.int 1 (val 1)], .agg [.int 1 poison]]).hasTy (.arr 2 (.arr 1 (.int 1)))
#guard Val.unit.hasTy .void
#guard !Val.unit.hasTy (.int 1)

-- `poisonOf` and `zeroOf` have their type
#guard (Val.poisonOf (.struct false [.int 8, .vec 4 (.int 32), .ptr, .fp .float])).hasTy
  (.struct false [.int 8, .vec 4 (.int 32), .ptr, .fp .float])
#guard (Val.zeroOf (.arr 3 (.struct true [.int 1, .fp .half]))).hasTy
  (.arr 3 (.struct true [.int 1, .fp .half]))
#guard Val.zeroOf (.vec 2 (.int 8)) == .vec [.int 8 (val 0), .int 8 (val 0)]
#guard Val.poisonOf (.fp .double) == .int 64 poison
#guard Val.zeroOf .ptr == .ptr (.val Ptr.null)

/-- Typing is decided by the kernel. -/
example : (Val.agg [.int 32 (val 1), .vec [.int 1 poison, .int 1 (val 0)]]).hasTy
    (.struct false [.int 32, .vec 2 (.int 1)]) = true := by decide

/-! ## The bridge -/

#guard (Val.asInt (m := E) 8 (.int 8 (val 3))).toOption == some (val 3)
#guard (Val.asInt (m := E) 8 (.int 32 (val 3))).toBool == false     -- width mismatch: ill-formed
#guard (Val.asInt (m := E) 8 (.ptr .poison)).toBool == false

/-- The bridge lemma: no width-check VC on a well-typed read (docs: types and values, "Dynamic
values and typed operations"). -/
example (x : PVal 32) : Val.asInt (m := E) 32 (.int 32 x) = pure x := by simp

/-- A two-operand instruction on well-typed registers reduces to the typed step by `simp`. -/
example (x y : PVal 32) :
    Val.binOp (m := E) .add {} 32 (.int 32 x) (.int 32 y) = (Val.int 32 ·) <$> IBinOp.run .add {} x y := by
  simp

/-! ## Instructions on `Val` -/

#guard ok? (Val.binOp .add { nsw := true } 32 (.int 32 (val 0x7FFFFFFF)) (.int 32 (val 1))) ==
  some (.int 32 poison)
#guard isUB (Val.binOp .sdiv {} 32 (.int 32 poison) (.int 32 (val (-1))))
#guard isUB (Val.binOp .udiv {} 64 (.int 64 (val 1)) (.int 64 poison))
#guard ok? (Val.binOp .sdiv {} 32 (.int 32 poison) (.int 32 (val 2))) == some (.int 32 poison)
#guard isIllFormed (Val.binOp .add {} 32 (.int 8 (val 1)) (.int 32 (val 1)))
-- vectors: lane-wise, any lane UB ⇒ UB
#guard ok? (Val.binOp .add { nsw := true } 8 (.vec [.int 8 (val 127), .int 8 (val 1)])
  (.vec [.int 8 (val 1), .int 8 (val 1)])) == some (.vec [.int 8 poison, .int 8 (val 2)])
#guard isUB (Val.binOp .sdiv {} 8 (.vec [.int 8 (val 4), .int 8 poison])
  (.vec [.int 8 (val 2), .int 8 (val (-1))]))
#guard isUB (Val.binOp .udiv {} 8 (.vec [.int 8 (val 4), .int 8 (val 4)])
  (.vec [.int 8 (val 2), .int 8 (val 0)]))
#guard isIllFormed (Val.binOp .add {} 8 (.vec [.int 8 (val 4)]) (.vec [.int 8 (val 2), .int 8 (val 0)]))
#guard ok? (Val.icmp .ult true 8 (.vec [.int 8 (val (-1)), .int 8 (val 3)])
  (.vec [.int 8 (val 1), .int 8 (val 4)])) == some (.vec [.int 1 poison, .int 1 (val 1)])
#guard ok? (Val.icmp .eq false 64 (.int 64 (val 5)) (.int 64 (val 5))) == some (.int 1 (val 1))
#guard ok? (Val.cast .zext { nneg := true } 8 16 (.int 8 (val (-1)))) == some (.int 16 poison)
#guard ok? (Val.cast .trunc {} 16 8 (.vec [.int 16 (val 8), .int 16 (val 7)])) ==
  some (.vec [.int 8 (val 8), .int 8 (val 7)])
-- select: scalar condition picks a whole vector; poison condition gives the type's poison
#guard ok? (Val.select (.vec 2 (.int 8)) (.int 1 (val 1)) (.vec [.int 8 (val 1), .int 8 poison])
  (.vec [.int 8 (val 3), .int 8 (val 4)])) == some (.vec [.int 8 (val 1), .int 8 poison])
#guard ok? (Val.select (.vec 2 (.int 8)) (.int 1 poison) (.vec [.int 8 (val 1), .int 8 (val 2)])
  (.vec [.int 8 (val 3), .int 8 (val 4)])) == some (.vec [.int 8 poison, .int 8 poison])
#guard ok? (Val.select (.vec 2 (.int 8)) (.vec [.int 1 poison, .int 1 (val 1)])
  (.vec [.int 8 (val 1), .int 8 (val 2)]) (.vec [.int 8 (val 3), .int 8 (val 4)])) ==
  some (.vec [.int 8 poison, .int 8 (val 2)])
#guard ok? (Val.select .ptr (.int 1 (val 0)) (.ptr .poison) (.ptr (.val Ptr.null))) ==
  some (.ptr (.val Ptr.null))
#guard ok? (Val.select (.struct false [.int 8]) (.int 1 poison) (.agg [.int 8 (val 1)])
  (.agg [.int 8 (val 2)])) == some (.agg [.int 8 poison])
-- branch conditions
#guard ((Val.asCond (m := E) 1 "br" (.int 1 poison)) matches .error (.ub _))
#guard (Val.asCond (m := E) 1 "br" (.int 1 (val 1))).toOption == some 1

/-! ## Refinement and `freeze` -/

/-- Element-wise freeze, choices taken left to right. -/
def counting : FreezeChoice := fun k w => BitVec.ofNat w (k + 10)

#guard Val.freeze counting (.agg [.int 8 poison, .vec [.int 32 (val 5), .int 32 poison], .ptr .poison]) ==
  .agg [.int 8 (val 10), .vec [.int 32 (val 5), .int 32 (val 12)], .ptr (.noprov 13)]
#guard Val.freeze (fun _ _ => 0) (.int 8 (val 3)) == .int 8 (val 3)

example : Val.int 8 poison ⊑ Val.int 8 (val 3) := .int (poison_refines _)
example (v : Val) : v ⊑ v := Val.Refines.refl v

/-- `freeze` refines its operand, at every leaf, for every choice. -/
example (o : FreezeChoice) (v : Val) : v ⊑ v.freeze o := Val.refines_freezeWith o 0 v

/-- `freeze` never returns poison (`LangRef c46feed:5603-5604`). -/
example (o : FreezeChoice) (v : Val) : (v.freeze o).Defined := Val.freezeWith_defined o 0 v

example (as bs : List (PVal 8)) (h : PVal.LanesRefine as bs) : Val.ofLanes 8 as ⊑ Val.ofLanes 8 bs :=
  Val.refines_ofLanes h

/-- Every choice source gives a legal `freeze` result (soundness). -/
example (o : FreezeChoice) (v : Val) : v.FreezeRel (v.freeze o) := Val.freezeWith_rel o 0 v

/-- Every legal result is reached by some choice source (completeness): here the frozen
`{i8 poison, ptr poison}` = `{i8 42, ptr noprov 7}`. -/
example : ∃ o : FreezeChoice, Val.freeze o (.agg [.int 8 poison, .ptr .poison]) =
    .agg [.int 8 (val 42), .ptr (.noprov 7)] := by
  obtain ⟨o, -, h⟩ := Val.freezeRel_complete (v := .agg [.int 8 poison, .ptr .poison])
    (.agg (.cons (.int (concr_poison 42)) (.cons (.ptr ⟨7, rfl⟩) .nil))) (fun _ _ => 0) 0
  exact ⟨o, h⟩

/-- A defined value has exactly one legal `freeze` result: itself. -/
example (r : Val) (h : Val.FreezeRel (.int 8 (val 3)) r) : r = .int 8 (val 3) := by
  cases h with | int h => simp [PVal.FreezeRel] at h; simp [h]

-- `freeze` reads one oracle position per scalar leaf, poison or not.
#guard ((Val.agg [.int 8 poison, .vec [.int 32 (val 5), .int 32 poison], .ptr .poison]).freezeWith
  (fun _ _ => 0) 3).2 == 3 + 4

end LLVM2Lean.Tests.IR.Value.Dyn
