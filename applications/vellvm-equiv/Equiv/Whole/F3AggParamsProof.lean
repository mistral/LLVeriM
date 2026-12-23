import Equiv.Whole.F3AggParams
import Equiv.Whole.RelF3Lock
import Equiv.Corr.FragmentAggSig

/-!
# proofs of `equiv_F3_aggp_stmt` and `equiv_F3fr_aggp_stmt`

`equiv_F3`'s assembly (`Whole/F3.lean`) with the LLVM2Lean fragment `InF3aL`
(`Corr/FragmentAggSig.lean`, from `inF3aL_of_corrP` on `aggParamsD`) and the locks
`RelF3.lock_main0_F3_a` / `lock_main_argc_F3_a`, which are `RelF3Lock`'s locks over `InF3aL`
(their call step relates aggregate/vector arguments through `agg_shape`). F3fr likewise with
`InF3afrL` and `RelF3fr`'s `_a` locks (`RelF3frLock`'s `_a` chain).
-/

namespace Equiv.Whole.F3AggParams

open Equiv.Corr (InF3D lower)

set_option autoImplicit false

/-- **F3 with aggregate and vector parameters**: `equiv_F3_aggp_stmt`.
LLVM2Lean side: llvm2lean 0.4.1 on FVM 0.6.0. -/
theorem equiv_F3_aggp : equiv_F3_aggp_stmt := by
  intro ι p m file hp hc hf hav hs hrun
  have hd := Equiv.Corr.lower_F3 p hp
  obtain ⟨df, f, fn, hg, hdc, hdf, hmain, hnd, hn, hba, hcc, hra, hpa, hfa, hmi, hfn, hgl, hk, -,
    ⟨b0, hb0⟩, hcase⟩ := entry_of_F3 p m hp hc hd
  obtain ⟨ws, hcw⟩ := hc.1
  have hL : Equiv.Corr.InF3aL m := Equiv.Corr.inF3aL_of_corrP hd hp hs hc
  have hni := HniFX.hni_of_F3 p hp
  have hnd' : ((lower p).m_definitions.map fun d =>
      Vellvm.Syntax.LLVMAst.dc_name (Vellvm.Syntax.LLVMAst.df_prototype d)).Nodup := hnd
  rcases hcase with ⟨hargs, hty, hok⟩ | ⟨hlen, hty, hlpa, hnr, hsp, hmem⟩
  · exact GlueF3.e1_main0_F3 ι p m file _ df b0 rfl hg hdc hmain hn hba hni hnd' hcc hra hpa hfa
      hargs hb0 f fn hmi hfn hty hok hgl hk hrun
      (RelF3.lock_main0_F3_a _ ws m hcw hd hL df b0 f fn hdf hfn hb0 hargs hty)
  · exact GlueF3.e1_main_argc_F3 ι p m file _ df b0 rfl hg hdc hmain hn hba hni hnd' hcc hra hpa
      hfa hlen hb0 f fn hf (hav f fn hmi hfn hty) hmi hfn hty hlpa hnr hsp hmem hgl hk hrun
      (RelF3.lock_main_argc_F3_a _ ws m hcw hd hL df b0 f fn hdf hfn hb0 hlen hty hn)

open Equiv.Fragment (InF3fr) in
/-- **F3fr with aggregate and vector parameters**: `equiv_F3fr_aggp_stmt`.
`RelF3fr.equiv_F3fr`'s assembly with `InF3afrL` (`inF3afrL_of_corrP` on `aggParamsD`) and the locks
`RelF3fr.lock_main0_F3fr_a` / `lock_main_argc_F3fr_a`.
LLVM2Lean side: llvm2lean 0.4.1 on FVM 0.6.0. -/
theorem equiv_F3fr_aggp : equiv_F3fr_aggp_stmt := by
  intro ι p m file hp hi hc hf hav hrun
  have hd := Equiv.Corr.lower_F3fr p hp
  obtain ⟨df, f, fn, hg, hdc, hdf, hmain, hnd, hn, hba, hcc, hra, hpa, hfa, hmi, hfn, hgl, hk, -,
    ⟨b0, hb0⟩, hcase⟩ := RelF3fr.entry_of_F3fr p m hp hc hd
  obtain ⟨ws, hcw⟩ := hc.1
  have hL : Equiv.Corr.InF3afrL m := Equiv.Corr.inF3afrL_of_corrP hd hp hi hc
  have hni := HniFX.hni_of_F3fr p hp
  have hnd' : ((lower p).m_definitions.map fun d =>
      Vellvm.Syntax.LLVMAst.dc_name (Vellvm.Syntax.LLVMAst.df_prototype d)).Nodup := hnd
  rcases hcase with ⟨hargs, hty, hok⟩ | ⟨hlen, hty, hlpa, hnr, hsp, hmem⟩
  · exact GlueF3fr.e2_main0_F3fr ι p m file _ df b0 rfl hg hdc hmain hn hba hni hnd' hcc hra hpa hfa
      hargs hb0 f fn hmi hfn hty hok hgl hk hrun
      (RelF3fr.lock_main0_F3fr_a _ ws m hcw hd hL df b0 f fn hdf hfn hb0 hargs hty)
  · exact GlueF3fr.e2_main_argc_F3fr ι p m file _ df b0 rfl hg hdc hmain hn hba hni hnd' hcc hra hpa
      hfa hlen hb0 f fn hf (hav f fn hmi hfn hty) hmi hfn hty hlpa hnr hsp hmem hgl hk hrun
      (RelF3fr.lock_main_argc_F3fr_a _ ws m hcw hd hL df b0 f fn hdf hfn hb0 hlen hty hn)

end Equiv.Whole.F3AggParams
