import Equiv.Whole.Rel
import Equiv.Corr.FragmentExamples

/-!
# `Rel.lock_main0` on a real program

`poison_br.ll` (`add nsw` overflow, `icmp` on poison, `br` on poison; UB on both sides):

* the block lock `lock_main0` holds for it with Rel's relation `R`, discharged only from
  `inF0_poisonBr` and `corrP_poisonBr` (no hand-written relation, unlike
  `GlueExamples.e1_poisonBr`);
* `e1_poisonBr_rel`: `E1` through `Glue.e1_main0`, i.e. the composition `equiv_F0` performs,
  with every syntactic premise checked by the kernel.
-/

namespace Equiv.Whole.RelExamples
open Equiv.Corr.Examples Equiv.Corr.FragmentExamples Equiv.Whole.Rel Equiv.Whole
open Vellvm.Syntax.CFG Vellvm.Syntax.LLVMAst

def poisonBrDf := poisonBrV.m_definitions.head (by decide +kernel)

theorem poisonBr_defs : (Equiv.Corr.lower poisonBrP).m_definitions = [poisonBrDf] := by
  rw [lower_poisonBr]; rfl

/-- The block lock for `poison_br.ll`, from `Rel.lock_main0`. -/
example (ι : Equiv.Bridge.PtrMap) := lock_main0 ι poisonBrP poisonBrM inF0_poisonBr corrP_poisonBr poisonBrDf 0 _
  poisonBr_defs (by decide +kernel) rfl rfl (by decide +kernel)

open Equiv.Whole.Glue in
/-- `E1` for `poison_br.ll` from `Rel.lock_main0` and `Glue.e1_main0`. -/
theorem e1_poisonBr_rel (ι : Equiv.Bridge.PtrMap) (file : String) : E1 ι poisonBrP poisonBrM file := by
  have hq := lower_poisonBr
  refine e1_main0 ι poisonBrP poisonBrM file _ poisonBrDf hq (by rfl) (by rfl) (by rw [← hq]; exact poisonBr_defs)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by rfl) (by rfl) (by decide +kernel) rfl
    0 _ (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (lock_main0 ι poisonBrP poisonBrM inF0_poisonBr corrP_poisonBr poisonBrDf 0 _
      poisonBr_defs (by decide +kernel) rfl rfl (by decide +kernel))
end Equiv.Whole.RelExamples
