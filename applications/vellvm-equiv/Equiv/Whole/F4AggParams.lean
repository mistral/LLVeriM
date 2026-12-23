import Equiv.Whole.F3AggParams
import Equiv.Corr.FragmentAggSig

/-!
# F4/F4fr half: the proofs of `equiv_F4_aggp_stmt` and `equiv_F4fr_aggp_stmt`

`F4.equiv_F4` and `RelF4fr.equiv_F4fr` take `hi : Corr.scalarParamsD p = true` only to build the
LLVM2Lean-side fragment fact `InF4L m` / `InF4frL m` (`Corr.inF4L_of_corrP`). With
`hi : Corr.aggParamsD p = true` the same pair gives `InF4aL m` / `InF4afrL m`
(`Corr.inF4aL_of_corrP`, `Corr/FragmentAggSig.lean`), whose signature half `sigL4a?` admits
parameters of type `aggTyL` (`ptr 0` or an F2 register type).

The locks `RelF4.lock_main0_F4_a`, `RelF4.lock_main_argc_F4_a`, `RelF4fr.lock_main0_F4fr_a` and
`RelF4fr.lock_main_argc_F4fr_a` are the existing locks with `hL` over `sigL4a?`. Their proofs are
the old ones: the signature half is read only by `RelF4.inF4L_ret_a` (the return clause, which
`sigL4a?` keeps) and `RelF4.inF4L_params_a`, whose single use is the `ArgsOKrP` conjunct of the
call step (`RelF4.call_step4_def_gen_a`). There an argument of an `aggTyL` parameter is an
integer, a pointer into a block with metadata, a poison pointer (`RelF3.scalar_shape`), or a
pointer-free value (`RelF3.agg_shape`), which `GlueF3.ArgsOKrP`'s third alternative admits
(`RelF3.argsOKrP_aggP`). Each old lemma is now the `_a` lemma at `sigL4a?_of_sigL4?`; its
statement is unchanged.

The assembly below is `equiv_F4`'s and `equiv_F4fr`'s, word for word, with `inF4aL_of_corrP` and
the `_a` locks.
-/

namespace Equiv.Whole.F3AggParams

open Equiv.Bridge (PtrMap)
open Equiv.Corr (CorrP)

set_option autoImplicit false

/-- **F4 with aggregate and vector parameters** (`equiv_F4_aggp_stmt`): `E1ok`
under `RunHypF4`, with `hi : Corr.aggParamsD p = true` in place of `scalarParamsD`.
LLVM2Lean side: llvm2lean 0.4.1 on FVM 0.6.0. -/
theorem equiv_F4_aggp : equiv_F4_aggp_stmt := by
  intro ι p m file hp hi hc hf hav hrun
  have hd := Equiv.Corr.lower_F4 p hp
  obtain ⟨df, f, fn, hdf, hmain, hnd, hn, hba, hcc, hra, hpa, hfa, hmi, hfn, hk,
    ⟨b0, hb0⟩, hcase⟩ := entry_of_F4 p m hp hc hd
  obtain ⟨ws, hcw⟩ := hc.1
  have hL : Equiv.Corr.InF4aL m := Equiv.Corr.inF4aL_of_corrP hd hp hi hc
  have hni := HniFX.hni_of_F4 p hp
  rcases hcase with ⟨hargs, hty, hok⟩ | ⟨hlen, hty, hlpa, hnr, hsp, hmem⟩
  · exact GlueF4.e1ok_main0_F4 ι p m file _ df b0 rfl hd hc.1 hp hc hmain hn hba hni hnd hcc hra hpa hfa
      hargs hb0 f fn hmi hfn hty hok hk hrun
      (RelF4.lock_main0_F4_a _ ws m hcw hd hL df b0 f fn hdf hfn hb0 hargs hty)
  · exact GlueF4.e1ok_main_argc_F4 ι p m file _ df b0 rfl hd hc.1 hp hc hmain hn hba hni hnd hcc hra hpa
      hfa hlen hb0 f fn hf (hav f fn hmi hfn hty) hmi hfn hty hlpa hnr hsp hmem hk hrun
      (RelF4.lock_main_argc_F4_a _ ws m hcw hd hL df b0 f fn hdf hfn hb0 hlen hty hn)

/-- **F4fr with aggregate and vector parameters** (`equiv_F4fr_aggp_stmt`):
`E2` at `Orc.zero` under `RunHypF4fr`, with `hi : Corr.aggParamsD p = true` in place of
`scalarParamsD`.
LLVM2Lean side: llvm2lean 0.4.1 on FVM 0.6.0. -/
theorem equiv_F4fr_aggp : equiv_F4fr_aggp_stmt := by
  intro ι p m file hp hi hc hf hav hrun
  have hd := Equiv.Corr.lower_F4fr p hp
  obtain ⟨df, f, fn, hdf, hmain, hnd, hn, hba, hcc, hra, hpa, hfa, hmi, hfn, hk,
    ⟨b0, hb0⟩, hcase⟩ := RelF4fr.entry_of_F4fr p m hp hc hd
  obtain ⟨ws, hcw⟩ := hc.1
  have hL : Equiv.Corr.InF4afrL m := Equiv.Corr.inF4afrL_of_corrP hd hp hi hc
  have hni := HniFX.hni_of_F4fr p hp
  rcases hcase with ⟨hargs, hty, hok⟩ | ⟨hlen, hty, hlpa, hnr, hsp, hmem⟩
  · exact GlueF4fr.e2_main0_F4fr ι p m file _ df b0 rfl hd hp hc hmain hn hba hni hnd hcc hra hpa hfa
      hargs hb0 f fn hmi hfn hty hok hk hrun
      (RelF4fr.lock_main0_F4fr_a _ ws m hcw hd hL df b0 f fn hdf hfn hb0 hargs hty)
  · exact GlueF4fr.e2_main_argc_F4fr ι p m file _ df b0 rfl hd hp hc hmain hn hba hni hnd hcc hra hpa
      hfa hlen hb0 f fn hf (hav f fn hmi hfn hty) hmi hfn hty hlpa hnr hsp hmem hk hrun
      (RelF4fr.lock_main_argc_F4fr_a _ ws m hcw hd hL df b0 f fn hdf hfn hb0 hlen hty hn)

/-- `equiv_F4` from `equiv_F4_aggp` (`equiv_F4_of_aggp`): a check that the new theorem covers the
old one. -/
example : ∀ (ι : PtrMap) (p : Equiv.Fragment.Prog) (m : LLVM2Lean.IR.Module) (file : String),
    Equiv.Fragment.InF4 p → Equiv.Corr.scalarParamsD p = true → CorrP p m → FileOk file →
    GlueF3.ArgcFileOk m file → GlueF4.RunHypF4 p → E1ok ι p m file :=
  equiv_F4_of_aggp equiv_F4_aggp

end Equiv.Whole.F3AggParams
