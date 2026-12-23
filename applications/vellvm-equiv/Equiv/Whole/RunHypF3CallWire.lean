import Equiv.Whole.RunHypF3CallPairs
import Equiv.Whole.RunHypF3CallStruct
import Equiv.Whole.RunHypF3Callee

/-!
# `RunHypF3` on the call pairs `ptr_arg.ll` and `call_struct.ll`

The caller sides (`RunHypF3CallPairs.runHypF3_ptr_arg_of_callee`,
`RunHypF3CallStruct.runHypF3_call_struct_of_callee`) take the callee's part as a premise
(`IncCallee`, `SwapCallee`); the callee frames (`RunHypF3Callee.inc_callee`,
`swap_callee`) close it by projection. `ExamplesRunF3`'s `agree_F3_ptr_arg` and
`agree_F3_call_struct` then take no `hrun`.
-/

open Equiv.Whole.RunHypF3 Equiv.Examples.P3dF3
set_option autoImplicit false

namespace Equiv.Whole.RunHypF3CallWire

/-- `@inc`'s frame (`inc_callee`) is the callee's part of `ptr_arg.ll`. -/
theorem incCallee_holds : RunHypF3CallPairs.IncCallee := by
  intro F va cs s log addr aid le hp hlog h0 hhi hin hal h4 y hy
  rcases RunHypF3Callee.inc_callee hp hlog h0 hhi hin hal h4 hy with h | ⟨s', -, -, w, hw, hwy⟩
  · exact .inl h
  · exact .inr ⟨s', w, hw, hwy⟩

/-- `@swap`'s frame (`swap_callee`) is the callee's part of `call_struct.ll`. -/
theorem swapCallee_holds : RunHypF3CallStruct.SwapCallee := by
  intro F va cs s log addr aid le hp hlog h0 hhi hin hal h4 y hy
  rcases RunHypF3Callee.swap_callee hp hlog h0 hhi hin hal h4 hy with h | ⟨s', -, -, w, hw, hwy⟩
  · exact .inl h
  · exact .inr ⟨s', w, hw, hwy⟩

/-- **`RunHypF3` holds on `ptr_arg.ll`.** -/
theorem runHypF3_ptr_arg : GlueF3.RunHypF3 F3_ptr_argP :=
  RunHypF3CallPairs.runHypF3_ptr_arg_of_callee incCallee_holds

/-- **`RunHypF3` holds on `call_struct.ll`.** -/
theorem runHypF3_call_struct : GlueF3.RunHypF3 F3_call_structP :=
  RunHypF3CallStruct.runHypF3_call_struct_of_callee swapCallee_holds

end Equiv.Whole.RunHypF3CallWire
