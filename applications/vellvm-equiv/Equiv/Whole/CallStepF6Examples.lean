import Equiv.Whole.CallStepF6
import Equiv.Whole.F6Corpus
import Equiv.FragmentXExamples

/-!
# Rule 6 for `CallStepF6`

Each branch of `callStep6`'s dispatch is reached by a program of F6, through the proved fragment
facts.
* **Definition** (`CallDef6`): `dangle_stack.ll` calls its definition `@f`, so
  `callOkD5_of_inF6` puts `@f` in `defNamesD`.
* **`puts`** (`CallPuts6`): `putscall.ll`, which is F4 and therefore F6.
* **`putchar`** (`CallPutchar6`): `F4/putchar.ll`.

The mutation `malloc_declared_not_lib` shows that `libName_of_decl6`'s `intrinsic_exp = none` is
needed. `dangle_load.ll` declares `@malloc`, which is neither `puts` nor `putchar`, and
`intrinsic_exp` excludes it.

`CallDef6`, `CallPuts6` and `CallPutchar6` are named hypotheses (`Prop` definitions). Their
instances wait for the F6 ports of `call_step5_def_gen`, `call_step5_puts` and
`call_step5_putchar`.
-/

namespace Equiv.Whole.CallStepF6Examples

open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes
open Equiv.Whole.CallStepF6 Equiv.Whole.F6Corpus

/-! ## The definition branch: `dangle_stack.ll` -/

/-- `dangle_stack.ll`'s `@main` calls `@f` (`%p = call ptr @f()`). -/
theorem dangle_stack_callF : ∃ d ∈ (Equiv.Corr.lower dangle_stackP).m_definitions,
    ∃ vb ∈ d.df_instrs.blks, ∃ id dt args anns obs md,
      ((id, INSTR_Call (dt, EXP_Ident (ID_Global (Equiv.FragX.nm "f"))) args anns obs), md) ∈
        vb.blk_code := by
  rw [lower_dangle_stack]
  simp [dangle_stackV, Equiv.FragX.nm]
  decide +kernel

/-- **Instance of `callOkD5_of_inF6`**: the callee of `dangle_stack.ll`'s call is a definition, so
`callStep6` takes the `CallDef6` branch there. -/
theorem dangle_stack_callee_def :
    Equiv.FragX.nm "f" ∈ Equiv.Corr.defNamesD (Equiv.Corr.lower dangle_stackP) := by
  obtain ⟨d, hd, vb, hvb, id, dt, args, anns, obs, md, hi⟩ := dangle_stack_callF
  have h := callOkD5_of_inF6 inF6_dangle_stack hd hvb hi ⟨_, _, _, _, rfl⟩
  simp only [Equiv.Corr.callOkD5, Bool.and_eq_true, List.contains_iff_mem, List.mem_append] at h
  rcases h.1.1.1.1.1.1.1.1 with h | h
  · exact h
  · exact absurd h (by decide +kernel)

/-! ## The library branches: `putscall.ll` and `putchar.ll` -/

/-- `putscall.ll` (F4) is in F6. -/
theorem inF6_putsCall : Equiv.Fragment.InF6 Equiv.FragmentXExamples.putsCallP :=
  Equiv.Fragment.InF5.inF6 (Equiv.Fragment.InF4.inF5 Equiv.FragmentXExamples.inF4_putsCall)

/-- **Instance of `libName_of_decl6`, `puts`**: `putscall.ll` declares `@puts`, which is not an
intrinsic. -/
theorem putsCall_lib : Equiv.FragX.nm "puts" = Equiv.FragX.nm "puts" ∨
    Equiv.FragX.nm "puts" = Equiv.FragX.nm "putchar" :=
  libName_of_decl6 inF6_putsCall (by decide +kernel) (by decide +kernel)

/-- `data/p3d-programs/F4/putchar.ll`: three `putchar` calls. -/
def putcharP : Equiv.Fragment.Prog := vellvm_ast% "data/p3d-programs/F4/putchar.ll.v.ast"
theorem inF6_putchar : Equiv.Fragment.InF6 putcharP := by decide +kernel

/-- **Instance of `libName_of_decl6`, `putchar`**. -/
theorem putchar_lib : Equiv.FragX.nm "putchar" = Equiv.FragX.nm "puts" ∨
    Equiv.FragX.nm "putchar" = Equiv.FragX.nm "putchar" :=
  libName_of_decl6 inF6_putchar (by decide +kernel) (by decide +kernel)

/-! ## Mutation -/

/-- **Mutation of `libName_of_decl6`**: without `intrinsic_exp = none` the conclusion fails.
`dangle_load.ll` (F6) declares `@malloc`, which is neither `puts` nor `putchar`. `intrinsic_exp`
excludes it, because Vellvm handles `malloc` as an intrinsic. -/
theorem malloc_declared_not_lib :
    Equiv.Fragment.InF6 dangle_loadP ∧
    Equiv.FragX.nm "malloc" ∈ Equiv.Corr.declNamesD (Equiv.Corr.lower dangle_loadP) ∧
    ¬ (Equiv.FragX.nm "malloc" = Equiv.FragX.nm "puts" ∨
      Equiv.FragX.nm "malloc" = Equiv.FragX.nm "putchar") ∧
    Vellvm.Semantics.IntrinsicsDefinitions.intrinsic_exp
      (.EXP_Ident (.ID_Global (Equiv.FragX.nm "malloc")) : exp dtyp) ≠ none :=
  ⟨inF6_dangle_load, by decide +kernel, by decide +kernel, by decide +kernel⟩

end Equiv.Whole.CallStepF6Examples
