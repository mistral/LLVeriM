import Equiv.Whole.RelF1fr
import Equiv.Whole.ExamplesRun

/-!
# `equiv_F1fr` on a kernel instance (rule 6)

`freezepoison.ll` (`ExamplesRun.frzP`/`frzM`: `freeze i32 poison`, `and 7`, `ret`) lies in F1fr
(`inF1fr_frz`, by `decide +kernel`) but not in F1 (`not_inF1_frz`: `freeze` is what F1fr adds).
`entry_of_F1fr` (proved) applies to it, and `equiv_F1fr'` gives `E2` on it; `ExamplesRun.E2_frz`
proves the same `E2` directly on the real runs. The mutation is `not_E1_frz`: on this F1fr
program `E1` fails, so `equiv_F1fr'`'s conclusion cannot be strengthened to `E1`.

The instance with a `freeze` inside a callee (F1fr, not F1, not F0fr) is in `F1frCallFrz.lean`.
-/

namespace Equiv.Whole.F1frExamples

open Equiv.Whole.ExamplesRun

/-- `freezepoison.ll` is in F1fr. -/
theorem inF1fr_frz : Equiv.Fragment.InF1fr frzP := by decide +kernel

/-- ... and not in F1. -/
theorem not_inF1_frz : ¬ Equiv.Fragment.InF1 frzP := by decide +kernel

/-- `entry_of_F1fr`'s facts on the instance (fully proved). -/
theorem entry_frz : ∃ (df : Vellvm.Syntax.LLVMAst.definition Vellvm.Syntax.DynamicTypes.dtyp
      (Vellvm.Syntax.CFG.cfg Vellvm.Syntax.DynamicTypes.dtyp)) (f : LLVM2Lean.IR.FnId)
      (fn : LLVM2Lean.IR.Func),
    (Equiv.Corr.lower frzP).m_definitions[f]? = some df ∧ frzM.funcs[f]? = some fn := by
  obtain ⟨df, f, fn, -, -, hdf, -, -, -, -, -, -, -, -, -, hf, -⟩ :=
    F1fr.entry_of_F1fr frzP frzM inF1fr_frz corrP_frz (Equiv.Corr.lower_F1fr frzP inF1fr_frz)
  exact ⟨df, f, fn, hdf, hf⟩

/-- `equiv_F1fr'` instantiated on `freezepoison.ll`. -/
theorem E2_frz_of_F1fr (ι : Equiv.Bridge.PtrMap) : E2 ι frzP frzM "freezepoison.ll" :=
  F1fr.equiv_F1fr' ι frzP frzM "freezepoison.ll" inF1fr_frz corrP_frz fileOk_frz

/-- The instance lies in F1fr but not in F1, and `E1` fails on it (mutation: the stronger
conclusion is false). -/
theorem frz_instance_F1fr (ι : Equiv.Bridge.PtrMap) :
    Equiv.Fragment.InF1fr frzP ∧ ¬ Equiv.Fragment.InF1 frzP ∧
      E2 ι frzP frzM "freezepoison.ll" ∧ ¬ E1 ι frzP frzM "freezepoison.ll" :=
  ⟨inF1fr_frz, not_inF1_frz, E2_frz ι, not_E1_frz ι⟩

end Equiv.Whole.F1frExamples
