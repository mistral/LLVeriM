import Equiv.Sim.VDenote

/-!
# A defined function's denotation is never a library denotation

For every definition `dg`, `denote_function dg` is neither `puts_denotation` nor
`putchar_denotation`. No premise on the module is needed, so the
library's `LibCallStep.io` step can only be taken at an address whose function table entry is not a
definition's denotation.

The proof compares the first visible event at zero arguments and a calling convention that
`dg` does not declare (`exists_cconv_ne`). `denote_function` first checks the calling convention
(`check_cconv`), which raises `ThrowUB` (a `UBE` event). The libraries first check their arity,
which raises `Throw` (a `FailureE` event). These are different summands of `CFGEtop`.
-/

namespace Equiv.Sim.VDenoteLibNe

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.LLVMEvents Vellvm.Semantics.EOU Vellvm.Semantics.Denotation
open Vellvm.Semantics.Attributes Vellvm.Semantics.Libraries Vellvm.Utils.ITreeUtil
open Vellvm.Semantics.Interfaces.Params

/-- Every calling convention has another one that does not match it (`CC_Fastcc` (8) when
`fcc`'s number is 0, else `CC_Ccc` (0)). -/
theorem exists_cconv_ne (fcc : cconv) : ∃ cc, cconv_eqb cc fcc = false := by
  unfold cconv_eqb
  cases cconv_number fcc with
  | Z0 => exact ⟨CC_Fastcc, rfl⟩
  | Zpos _ => exact ⟨CC_Ccc, rfl⟩
  | Zneg _ => exact ⟨CC_Ccc, rfl⟩

/-- `denote_function dg` is not `puts_denotation`. -/
theorem denote_function_ne_puts [Params] (dg : definition dtyp (cfg dtyp)) :
    denote_function dg ≠ puts_denotation := by
  intro h
  obtain ⟨cc, hcc⟩ := exists_cconv_ne (anns_cconv (dc_annotations (df_prototype dg)))
  have := congrArg (fun (f : function_denotation) => observe (f cc DTYPE_Void [])) h
  simp only [denote_function_eq, puts_denotation, check_cconv, hcc] at this
  simp [EOU_to_itree, raiseUB, raise, trigger_cast', bind_trigger] at this
  generalize print_msg _ = u1 at this
  generalize print_msg _ = u2 at this
  simp only [subevent, ReSum.resum] at this
  cases this with
  | intro hl _ => simp at hl

/-- `denote_function dg` is not `putchar_denotation`. -/
theorem denote_function_ne_putchar [Params] (dg : definition dtyp (cfg dtyp)) :
    denote_function dg ≠ putchar_denotation := by
  intro h
  obtain ⟨cc, hcc⟩ := exists_cconv_ne (anns_cconv (dc_annotations (df_prototype dg)))
  have := congrArg (fun (f : function_denotation) => observe (f cc DTYPE_Void [])) h
  simp only [denote_function_eq, putchar_denotation, check_cconv, hcc] at this
  simp [EOU_to_itree, raiseUB, raise, trigger_cast', bind_trigger] at this
  generalize print_msg _ = u1 at this
  generalize print_msg _ = u2 at this
  simp only [subevent, ReSum.resum] at this
  cases this with
  | intro hl _ => simp at hl

/-- Both library denotations differ from every definition's denotation. -/
theorem denote_function_ne_lib [Params] (dg : definition dtyp (cfg dtyp)) :
    denote_function dg ≠ puts_denotation ∧ denote_function dg ≠ putchar_denotation :=
  ⟨denote_function_ne_puts dg, denote_function_ne_putchar dg⟩

end Equiv.Sim.VDenoteLibNe
