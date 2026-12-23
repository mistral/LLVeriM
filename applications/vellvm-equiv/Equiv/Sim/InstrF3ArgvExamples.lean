import Equiv.Sim.InstrF3

/-!
# `ArgvFree`: an instance and a mutation

`LocalsLive μ mem ex l` exempts the local `ex` (`argv`), whose pointer is not related. The
premise `ArgvFree ex pre` of `prefix_sim3` keeps that pointer out of every operand, so no step
reads it.
- Instance: `select i1 true, ptr %1, ptr null` with `ex = %argv` is `ArgvFree`.
- Mutation: `select i1 true, ptr %argv, ptr null` is not. Its result would be the unrelated
  pointer, so the code is excluded and `op_sim3`'s premise `hxa` fails.
-/

namespace Equiv.Sim.InstrF3.ArgvExamples

open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes

/-- `%argv` (`%0`). -/
def argv : local_id := .Anon 0

/-- `%r = select i1 true, ptr %a, ptr null`. -/
def selCode (a : local_id) : code dtyp :=
  [((.IId (.Anon 2), .INSTR_Op (.OP_Select []
      (.DTYPE_Base (.DTYPE_I 1), .EXP_Bool true)
      (.DTYPE_Base .DTYPE_Pointer, .EXP_Ident (.ID_Local a))
      (.DTYPE_Base .DTYPE_Pointer, .EXP_Null))), [])]

/-- Instance: an operand other than `argv`. -/
theorem selCode_q_argvFree : ArgvFree (some argv) (selCode (.Anon 1)) := by
  intro y hy; cases hy; decide +kernel

/-- Mutation: a `select` that can return `argv` is excluded. -/
theorem selCode_argv_not_argvFree : ¬ ArgvFree (some argv) (selCode argv) := by
  intro h; have := h argv rfl; revert this; decide +kernel

/-- Without an exempt local, every code is `ArgvFree`. -/
theorem selCode_none_argvFree : ArgvFree none (selCode argv) := by
  intro y hy; cases hy

end Equiv.Sim.InstrF3.ArgvExamples
