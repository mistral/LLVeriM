import Equiv.Whole.StartLinkRoomUCall
import Equiv.Whole.StartLinkRoomUChain

/-!
# Case 4's entry arm (`ChainStep4Enter4`)

`StartLinkRoomUChain.ChainStep4Enter4` (K = `ChainCase4Enter`): a related pending call of a defined
function `g` steps to the callee's running frame `runFr g 0 0 vs.toArray` at `enterSt`.

* `CallF4c`'s `.fn` arm gives the entry checks (`c.site = {}`, `entryOKr`, `rootsNeeded`,
  `ArgsOKrP`, `NorecOK`), the link's segments `cv`/`cl` with `cl.f = g`, and `AtF4R` at block 0.
* `ChainCall.chainStep4F4_enter_core` at `AtF4R`'s `AtF4P` part gives the step's result,
  no event, and `MidF4P` at block 0 with the empty prefix; `Reach4` is `AtF4R`'s (same position), so
  this is `MidF4R`, i.e. `FrameF4At` at the same `μ`, `x`, link.
* The stack is unchanged (`StackF4` at the same `μ`, `x`, link).
-/

open LLVM2Lean FVM LLVM2Lean.IR

set_option autoImplicit false

namespace Equiv.Whole.StartLinkRoomUEnter

open Equiv.Bridge (MemMap)
open Equiv.Corr (CorrWith FnWit)
open Equiv.Whole.RunHypF3 (VPos)
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

/-- **Case 4, the entry arm (`ChainStep4Enter4`)** (F6 `chainStep4_enter`). -/
theorem chainStep4Enter4 : StartLinkRoomUChain.ChainStep4Enter4 := by
  intro p ws m lm file f args o F genv _hS oU _hLib y y' l' _hy hC _hA hk hstep
  obtain ⟨c, st, g, hy1, hcg⟩ := hk
  obtain ⟨y1, s⟩ := y
  simp only at hy1
  subst hy1
  obtain ⟨μ, x, lk, hCtx, hCall, hSt⟩ := hC
  obtain ⟨code, vs, tys, site⟩ := c
  simp only at hcg
  subst hcg
  obtain ⟨hsite, fng, hg, hok, hrn, hA, hnr, cv, cl, hLS, hclf, hAt⟩ := hCall
  simp only at hsite
  subst hsite
  obtain ⟨hSA, d, w, b, hH, hG, hGL, hLT, hAB, hos, hR4⟩ := hAt
  obtain ⟨hy, -, hfn, hpc, hMid⟩ :=
    StartLinkRoomUCall.ChainCall.chainStep4F4_enter_core (Equiv.Corr.lower p) ws m F genv oU
      (tys := tys) (st := st) hg hok hrn hA hnr hclf
      ⟨hSA, d, w, b, hH, hG, hGL, hLT, hAB, hos⟩ hstep
  subst hy
  obtain ⟨hSA', d', w', b', isr, hH', hG', hGL', hLT', hMB, hos'⟩ := hMid
  exact ⟨μ, x, lk, hCtx, ⟨cv, cl, [], hLS, hfn, hpc,
    hSA', d', w', b', isr, hH', hG', hGL', hLT', hMB, hos', hR4⟩, hSt⟩

example : StartLinkRoomUChain.ChainStep4Enter4 := chainStep4Enter4

end Equiv.Whole.StartLinkRoomUEnter
