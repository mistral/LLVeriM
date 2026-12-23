import LLVM2Lean.IR.Value.Aggregate

/-!
# Tests for `LLVM2Lean.IR.Value.Aggregate`

Every `#guard` below was also run through llubi (LLVM 23.1.3) with the same result.
-/

namespace LLVM2Lean.Tests.IR.Value.Aggregate
open FVM

open LLVM2Lean.IR PVal

abbrev E := Except Outcome

def v12 : Val := .vec [.int 8 (val 1), .int 8 (val 2)]
def ok? (r : E Val) : Option Val := r.toOption

-- extractelement: out of range or poison index gives poison (LangRef c46feed:12074-12076)
#guard ok? (Val.extractElement (.vec 2 (.int 8)) 64 v12 (.int 64 (val 1))) == some (.int 8 (val 2))
#guard ok? (Val.extractElement (.vec 2 (.int 8)) 64 v12 (.int 64 (val 5))) == some (.int 8 poison)
#guard ok? (Val.extractElement (.vec 2 (.int 8)) 64 v12 (.int 64 poison)) == some (.int 8 poison)
-- the index is unsigned at any width: `i1 true` is index 1
#guard ok? (Val.extractElement (.vec 2 (.int 8)) 1 v12 (.int 1 (val 1))) == some (.int 8 (val 2))
-- insertelement: out of range or poison index gives a poison vector (LangRef c46feed:12115-12116)
#guard ok? (Val.insertElement (.vec 2 (.int 8)) 64 v12 (.int 8 (val 7)) (.int 64 (val 0))) ==
  some (.vec [.int 8 (val 7), .int 8 (val 2)])
#guard ok? (Val.insertElement (.vec 2 (.int 8)) 64 v12 (.int 8 (val 7)) (.int 64 (val 5))) ==
  some (.vec [.int 8 poison, .int 8 poison])
#guard ok? (Val.insertElement (.vec 2 (.int 8)) 32 v12 (.int 8 (val 7)) (.int 32 (val (-1)))) ==
  some (.vec [.int 8 poison, .int 8 poison])
#guard ok? (Val.insertElement (.vec 2 (.int 8)) 64 v12 (.int 8 (val 7)) (.int 64 poison)) ==
  some (.vec [.int 8 poison, .int 8 poison])
-- shufflevector: lanes of the concatenation, poison mask element gives a poison lane
#guard ok? (Val.shuffle (.int 8) v12 (.vec [.int 8 (val 3), .int 8 poison]) [some 3, some 0, none, some 2]) ==
  some (.vec [.int 8 poison, .int 8 (val 1), .int 8 poison, .int 8 (val 3)])
-- extractvalue/insertvalue (LangRef examples, LangRef c46feed:12264-12266)
#guard ok? (Val.extractValue (.agg [.int 8 (val 1), .agg [.int 32 poison, .int 1 (val 1)]]) [1, 0]) ==
  some (.int 32 poison)
#guard ok? (Val.insertValue (Val.poisonOf (.struct false [.int 32, .fp .float])) (.int 32 (val 1)) [0]) ==
  some (.agg [.int 32 (val 1), .int 32 poison])
#guard ok? (Val.insertValue (Val.poisonOf (.struct false [.int 32, .struct false [.fp .float]]))
  (.int 32 (val 9)) [1, 0]) == some (.agg [.int 32 poison, .agg [.int 32 (val 9)]])
#guard (Val.extractValue (m := E) (.agg [.int 8 (val 1)]) [3]).toBool == false   -- ill-formed

/-- `extractelement` with a poison index is refined by any in-range index. -/
example (vs : List Val) (j : BitVec 64) (ht : ∀ v ∈ vs, v.hasTy (.int 8) = true) :
    Val.extractLane (.int 8) vs (poison : PVal 64) ⊑ Val.extractLane (.int 8) vs (val j) :=
  Val.extractLane_mono _ (ListRel.refl Val.Refines.refl vs) (poison_refines _) ht

end LLVM2Lean.Tests.IR.Value.Aggregate
