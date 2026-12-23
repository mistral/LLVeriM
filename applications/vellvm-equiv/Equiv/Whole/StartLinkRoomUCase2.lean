import Equiv.Whole.StartLinkRoomUPlain
import Equiv.Whole.StartLinkRoomUChain
import Equiv.Whole.StartLinkRoomUCase2Intr

/-!
# `ChainStep2Plain4` and `ChainStep2Intr4` proved

Case 2 of the chain `ChainF4` at a non-call instruction (`ChainCase2Plain`), the F4 form of F6's
`ArgvStrEq.chainStep2_of_stackMove`:

* `ChainF4`'s frame clause `FrameF4At` gives `MidF4R` pinned at the frame (`MidBlockF4At` at
  `fr.blk`, prefix of length `fr.pc`, registers `fr.env`), `ChainCtx4` gives `CorrWith` and `InF4 p`
  (so `InF4D (lower p)` by `lower_F4`, and `InF4aL m` by `inF4aL_of_corrP` from `Hyp`'s `CorrP` and
  `scalarParamsD`), and `RunHypF4 p` with `Reach4 p F x` refutes the excuse
  (`GlueF4.runHypF4_not_excused`).
* `chainBlock4_plain` (`StartLinkRoomUPlain`) makes the machine step the frame's own
  (`pc + 1`, registers `ρ'`, state `s'`) and gives the new pinned position `x'` at `μ' ≥ μ`.
* The new frame clause keeps `GlobalsInv`/`GlobalsLogInv` (monotone in `μ`), `LibTable`, and
  `Reach4` (`Reach4.steps`); the stack moves by `stackMove4`.

`chainStep2Intr4` is the same wrapper at a memory-intrinsic call (`ChainCase2Intr`), over
`chainBlock_intr4` (`StartLinkRoomUCase2Intr`).

Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace Equiv.Whole.StartLinkRoomUChain

open LLVM2Lean FVM LLVM2Lean.IR

set_option autoImplicit false

/-- **Case 2 of `ChainF4`, non-call instructions** (module docstring). -/
theorem chainStep2Plain4 : ChainStep2Plain4 := by
  intro p ws m lm file f args o F genv hSet oU _hLibOk y y' l' _hReach hChain _hAF hK hstep
  obtain ⟨fr, st, i, hy1, hhd, hcL⟩ := hK
  obtain ⟨μ, x, lk, hCtx, hAt⟩ := hChain
  obtain ⟨y1, s⟩ := y
  simp only at hy1
  subst hy1
  obtain ⟨⟨cv, cl, isp, hLS, hfn, hlen, hS, d, w, b, isr, hH, hG, hGL, hLib, hM, hos, hR⟩, hSt⟩ := hAt
  obtain ⟨hCW, hp, hrun⟩ := hCtx
  have hD : Equiv.Corr.InF4D (Equiv.Corr.lower p) := Equiv.Corr.lower_F4 p hp
  have hL : Equiv.Corr.InF4aL m :=
    Equiv.Corr.inF4aL_of_corrP hD hp (Equiv.Corr.aggParamsD_of_scalarParamsD hSet.1.sp) hSet.1.corr
  have hiL : ∀ b', cl.fn.blocks[fr.blk]? = some b' → b'.insts[fr.pc]? = some i := by
    intro b' hb'
    simpa [Equiv.Whole.ArgvStrEq.headInst, ← hfn, hH.1, hb'] using hhd
  obtain ⟨μ', x', isr', ρ', s', -, hle, hVS, hcal, hlog, hS', -, hy', hM', hos'⟩ :=
    chainBlock4_plain (Equiv.Corr.lower p) ws m F genv oU hCW hD hL hH hS hG hGL hLib
      (Equiv.Whole.GlueF4.runHypF4_not_excused hrun hR) hM hos hfn hlen hiL hcL hstep
  subst hy'
  exact ⟨μ', x', lk, ⟨hCW, hp, hrun⟩,
    ⟨⟨cv, cl, isp ++ [i], hLS, hfn, by simp [hlen], hS', d, w, b, isr', hH,
      RelF4.globalsInv_mono hle hG, Equiv.Whole.GlueF4.globalsLogInv_mono hle hGL, hLib, hM', hos',
      hR.steps hVS⟩,
    stackMove4 p ws m F genv oU μ μ' x x' lk st hSt hle hVS hcal hlog⟩⟩

/-- **Case 2 of `ChainF4`, memory-intrinsic calls** (module docstring): the same wrapper over
`chainBlock_intr4` (`StartLinkRoomUCase2Intr`); the head's block `b` is
`MidBlockF4At`'s. -/
theorem chainStep2Intr4 : ChainStep2Intr4 := by
  intro p ws m lm file f args o F genv hSet oU _hLibOk y y' l' _hReach hChain _hAF hK hstep
  obtain ⟨fr, st, c, ii, hy1, hhd, hci⟩ := hK
  obtain ⟨μ, x, lk, hCtx, hAt⟩ := hChain
  obtain ⟨y1, s⟩ := y
  simp only at hy1
  subst hy1
  obtain ⟨⟨cv, cl, isp, hLS, hfn, hlen, hS, d, w, b, isr, hH, hG, hGL, hLib, hM, hos, hR⟩, hSt⟩ := hAt
  obtain ⟨hCW, hp, hrun⟩ := hCtx
  have hD : Equiv.Corr.InF4D (Equiv.Corr.lower p) := Equiv.Corr.lower_F4 p hp
  have hL : Equiv.Corr.InF4aL m :=
    Equiv.Corr.inF4aL_of_corrP hD hp (Equiv.Corr.aggParamsD_of_scalarParamsD hSet.1.sp) hSet.1.corr
  have hb : cl.fn.blocks[fr.blk]? = some b := by
    obtain ⟨_, _, _, _, _, hb, -⟩ := hM
    exact hb
  have hiL : b.insts[fr.pc]? = some (.call c) := by
    simpa [Equiv.Whole.ArgvStrEq.headInst, ← hfn, hH.1, hb] using hhd
  obtain ⟨μ', x', ρ', s', hle, hVS, hcal, hlog, hS', -, hy', hM', hos'⟩ :=
    chainBlock_intr4 (Equiv.Corr.lower p) ws m F genv oU hCW hD hL hH hS hG hGL hLib
      (Equiv.Whole.GlueF4.runHypF4_not_excused hrun hR) hM hfn hlen hiL hci hstep hos
  subst hy'
  exact ⟨μ', x', lk, ⟨hCW, hp, hrun⟩,
    ⟨⟨cv, cl, isp ++ [.call c], hLS, hfn, by simp [hlen], hS', d, w, b, isr.tail, hH,
      RelF4.globalsInv_mono hle hG, Equiv.Whole.GlueF4.globalsLogInv_mono hle hGL, hLib, hM', hos',
      hR.steps hVS⟩,
    stackMove4 p ws m F genv oU μ μ' x x' lk st hSt hle hVS hcal hlog⟩⟩

end Equiv.Whole.StartLinkRoomUChain
