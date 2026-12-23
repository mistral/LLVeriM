import Equiv.Whole.UBFreeF4ConversePuts

/-!
# Layer 2: `converse4_stmt`

This is the assembly of the converse at a lock-related head.
A `BadPutsByte` head goes to `converse4_puts`. Every other `BadUB4` kind goes to
`converse4_nonPuts`. `converse4_stmt`'s `¬ BadIntrRange F x` premise is not used: `BadUB4`'s
intrinsic disjunct already carries it.
-/

namespace Equiv.Whole.UBFreeF4Converse4

/-- **`converse4_stmt`** (layer 2). -/
theorem converse4 : converse4_stmt := by
  intro q ws m F genv o hC hD hL μ x w d cv cl hH hS hG hGLog hLib hM hbad hnR _hnI
  by_cases hP : Equiv.Whole.GlueF4.BadPutsByte F x
  · exact converse4_puts q ws m F genv o hC hD hL hH hS hG hGLog hLib hM hP
  · exact converse4_nonPuts q ws m F genv o hC hD hL hH hS hG hGLog hLib hM hbad hP hnR

end Equiv.Whole.UBFreeF4Converse4
