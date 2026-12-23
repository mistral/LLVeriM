import LLVM2Lean.IR.Own.Float
import LLVM2Lean.IR.Own.Concrete

/-!
# Tests for `IR/Own/Float.lean`: the steps that may return several values apply

Each local specification of a floating-point step that may return several values applies at a
concrete state with a well-formed memory (`Applies`): one frame pushed on the empty memory, its
state fact `True`, nothing owned. The walks that use them are `LLVM2Lean/Tests/IR/Logic/Float.lean`'s.
-/

namespace LLVM2Lean.Tests.IR.Own.Float

open LLVM2Lean FVM LLVM2Lean.IR LLVM2Lean.IR.Own FVM.Memory LLVM2Lean.IR.MemInst MProp

/-- The tests run as the main thread of a sequential run. -/
local instance : Who := Who.main

/-- One frame pushed on the empty memory. -/
def st1 : St := { mem := globalsMem [] 1 }

/-- The default configuration's floating-point settings. -/
abbrev fp : FpCfg := ({} : SemCfg).fp

/-- A specification whose precondition is a fact `True` on the state and nothing owned applies at
`st1`. -/
theorem applies_true {α : Type} {x : M α}
    {Q : α → SAssn BlockId (BlockId × Nat) (Option Byte) Live St Event}
    {QE : SEAssn BlockId (BlockId × Nat) (Option Byte) Live Outcome St Event} {D : DivPost Event}
    (h : LTriple stL x (fun _ _ _ r => True ∧ emp r) Q QE D) : Applies h st1 :=
  fun _ _ => ⟨globalsMem_wf _ _, own_mono (fun _ hr => ⟨trivial, hr⟩) (own_emp _)⟩

theorem hT : ∀ (_ : St) (_ : Ticks), True → True := fun _ _ h => h

example (cs : List (BitVec 64)) :
    Applies (ltripleL_retsIn ((RetsIn.pick fp cs).map (Val.int 64)) (fun _ => True) hT emp
      (fun _ _ _ _ => False) DivPost.total) st1 := applies_true _
example (cs : List (BitVec 64)) :
    Applies (ltripleL_pick_int fp cs (fun _ => True) hT emp (fun _ _ _ _ => False) DivPost.total)
      st1 := applies_true _
example :
    Applies (ltripleL_pick_cands fp (FP.Res.bits (0 : BitVec 64)) (fun _ => True) hT emp
      (fun _ _ _ _ => False) DivPost.total) st1 := applies_true _
example (x y : BitVec 64) :
    Applies (ltripleL_fbinVal_double fp .fadd ⟨true, false, false⟩ x y (fun _ => True) hT emp
      (fun _ _ _ _ => False) DivPost.total) st1 := applies_true _
example (x y : BitVec 64) :
    Applies (ltripleL_fbinVal_double_none fp .fdiv x y (fun _ => True) hT emp
      (fun _ _ _ _ => False) DivPost.total) st1 := applies_true _
example (x : BitVec 64) :
    Applies (ltripleL_fnegVal_double_none fp x (fun _ => True) hT emp
      (fun _ _ _ _ => False) DivPost.total) st1 := applies_true _
example (x y z : BitVec 64) :
    Applies (ltripleL_fma_double (w := Who.main) [] false {} x y z (fun _ => True) hT emp
      (fun _ _ _ _ => False) DivPost.total) st1 := applies_true _
example (x y z : BitVec 64) :
    Applies (ltripleL_fmuladd_double (w := Who.main) [] false {} x y z (fun _ => True) hT emp
      (fun _ _ _ _ => False) DivPost.total) st1 := applies_true _
example (x : BitVec 32) :
    Applies (ltripleL_fpcastVal_none fp (s := .float) (d := .double) (op := .fpext) rfl rfl
      (Or.inr rfl) false x (fun _ => True) hT emp (fun _ _ _ _ => False) DivPost.total) st1 :=
  applies_true _

/-- `fadd nnan` on a NaN operand: no candidate, so the step's only result is poison. -/
example : fbinCands fp.nan .fadd ⟨true, false, false⟩ .double 0x7FF8000000000000 0 = [] := by
  decide

end LLVM2Lean.Tests.IR.Own.Float
