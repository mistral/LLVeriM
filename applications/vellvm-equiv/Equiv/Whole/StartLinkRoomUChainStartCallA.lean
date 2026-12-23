import Equiv.Whole.StartLinkRoomUChainStart
import Equiv.Whole.RelF4MainEntry0At

/-!
# `CallA4OfFacts` (shape A's start call)

`StartLinkRoomUChainStart.CallA4OfFacts`: from `ChainSetting4` and shape A's entry facts
(`EntryFactsA4`), the call `main()` at the set-up state `s` is `CallF4c`-related at link `.base`.

* `AtF4R` at block 0: `RelF4.R_F4_main_entry0_atBlock` at the facts gives `SegAt`, `HeadF1`,
  `GlobalsInv`, `GlobalsLogInv`, `LibTable` and the pinned `AtBlockF4At` at `#[]` and
  `enterSt {} f (fn.attrs.meet {}) s`; the os is unstarted (`enterSt` keeps it) and `Reach4` is the
  facts' own.
* The call checks: `entryOKr` (inert attributes, `fn.ty`), `RelF3.rootsNeeded_F3` (F4's parameter
  attributes are empty), `ArgsOKrP` at no argument (vacuous), `NorecOK.of_not_mem` (`s.active = []`).
* `InF4D`/`InF4aL` come from `ChainSetting4`'s `Hyp` (`lower_F4`, `inF4aL_of_corrP`); no new premise.
-/

open LLVM2Lean FVM LLVM2Lean.IR

set_option autoImplicit false

namespace Equiv.Whole.StartLinkRoomUChain

open Equiv.Bridge (MemMap)
open Equiv.Corr (FnWit)
open Equiv.Whole.RunHypF3 (FTab VPos)
open Equiv.Whole (mainIdx)
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

/-- **Shape A's call from the entry facts** (`CallA4OfFacts`). -/
theorem callA4OfFacts : CallA4OfFacts := by
  intro p ws m lm file f args o F genv hS oU fn s _hmi hf hty hE
  letI : Who := Who.main
  obtain ⟨hHyp, -, hC, -⟩ := hS
  have hD : Equiv.Corr.InF4D (Equiv.Corr.lower p) := Equiv.Corr.lower_F4 p hHyp.inF4
  have hL : Equiv.Corr.InF4aL m :=
    Equiv.Corr.inF4aL_of_corrP hD hHyp.inF4 (Equiv.Corr.aggParamsD_of_scalarParamsD hHyp.sp) hHyp.corr
  have hfa : Equiv.Corr.inertAttrsL fn.attrs = true := Equiv.Whole.RelF4.inF4L_attrs_a hL hf
  have hpa : fn.paramAttrs.all (· == {}) = true := (Equiv.Whole.RelF4.hM_of_InF4L_a hL f fn hf).1
  obtain ⟨df, b0, s0, σ2, va, f', μ0, hdf, hb0, hargs, rfl, hT, hLib, hσ, hMF, hPG, hG, hGL, hGLog,
    hMLG, hCG, hBK, hPd, hact, hacts, hAF, hos, hNS, hNH, hNFG, hR4⟩ := hE
  obtain ⟨n, hSA, d, w, b, hH, hG', hGL', hLib', hAt⟩ :=
    Equiv.Whole.RelF4.R_F4_main_entry0_atBlock (Equiv.Corr.lower p) ws m hC hD hL df b0 f fn hdf hf
      hb0 hargs hty oU F s0 σ2 va f' s μ0 hT hact hσ hMF hfa hAF hNS hNH hPG hLib hG hGL hGLog hMLG
      hCG hNFG hBK hPd hacts
  refine ⟨μ0, Equiv.Whole.GlueF3.mainPos0 df b0 s0 σ2 va, ?_⟩
  show _ ∧ _
  refine ⟨rfl, fn, hf, ?_, Equiv.Whole.RelF3.rootsNeeded_F3 fn [] hfa hpa, ?_,
    NorecOK.of_not_mem (by simp [hact]), _,
    _, trivial, rfl, hSA, d, w, b, hH, hG', hGL', hLib',
    hAt, ?_, hR4⟩
  · simp [entryOKr, FnAttrs.unchecked, Equiv.Corr.inertAttrsL.meet_speculatable hfa, hty]
  · intro x hx; simp [argPairs] at hx
  · simpa [enterSt, StG.setMem, StG.setActive, StG.setActs] using hos

example : CallA4OfFacts := callA4OfFacts

end Equiv.Whole.StartLinkRoomUChain
