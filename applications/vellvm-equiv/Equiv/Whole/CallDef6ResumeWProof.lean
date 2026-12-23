import Equiv.Whole.CallRetWildF6
import Equiv.Whole.CallDefF6RetProof

/-!
# `CallDef6ResumeW wild`, proved at every `wild`

`CallRetWildF6.CallDef6ResumeW wild` is CallDef6 part (c), the resume after a call of a
definition, with the caller's block invariant `InvF6 … wild` and the callee's return facts
`RetLive6 … wild`, `RetValOk6 · wild` and `RetMemPtrs6 … wild`. `callDef6ResumeW` proves it for
every `wild` with the helpers of `CallDefF6RetProof`, which take `{wild}`:

* (A1) `liveF6_resume6`: (L0) of the pushed result is `LiveValF6`'s first clause at `wild`
  (`LeafProv6 wild`); (L4) of `ρ.push w` is `NoprovOk6 wild`, which at `true` is `True` and at
  `false` is the caller's (L4) plus `RetValOk6 w false`; `MemPtrsLive6 … wild` is
  `memPtrs_resume6` (the resumed memory is a byte subset of the returning one). The other
  conjuncts read no provenance.
* (A2) `invF6_resume6_mem`, (B) `rootsF4_resume6` and (C) `localsInLogG_resume6` have no `wild`.
* (D) `plainVS_resume6`: `PlainVS` reads only the allocation ids of `v` (`blocks_of_liveValF6`,
  `LiveValF6`'s second clause, the same at every `wild`); a `noprov` leaf is kept by
  `applyLeaf` (`CallDefF6RetPlain.run_applyLeaf_self`), so `RetValOk6` is not read.

`callDef6ResumeW_false'` recovers `CallDefF6Ret.callDef6Resume` through
`CallRetWildF6.callDef6ResumeW_false`.
-/

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
open LLVM2Lean.IR FVM
open Equiv.Whole.GlueF6Step (LiveValF6)

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

namespace Equiv.Whole.CallDef6ResumeWProof

open Equiv.Whole.CallDefF6Ret (liveF6_resume6 invF6_resume6_mem rootsF4_resume6
  localsInLogG_resume6 plainVS_resume6)

/-- **CallDef6 part (c) at every `wild`**: `CallDefF6Ret.callDef6Resume`'s assembly over the
`{wild}` helpers. -/
theorem callDef6ResumeW (wild : Bool) : Equiv.Whole.CallRetWildF6.CallDef6ResumeW wild := by
  intro q F o μ μ' d x y x2 cl ρ s s2 sc0 pre rest' id dt' v w st2 fm hInv hfr hRt hlen hmr hLG
    hb0 hle hv hterm hgl hfb hSK hFK hCK hlog hLM hSL hAI hHR hPG hRL hwk hSV hRM hx2
  subst hx2
  have hval : LiveValF6 q μ' y s2.mem v wild := hRL v st2 hterm
  obtain ⟨hL, hSK0, hFK0, hCK0, -⟩ := hInv
  refine ⟨⟨liveF6_resume6 q hL hle hval hwk hlog hFK hCK.1.2.1 hSV hLM hSL hAI hPG hHR.1
      ((hRM v st2 hterm).congr rfl rfl),
      invF6_resume6_mem hSK0 hFK0 hCK0 hfr hSK hFK hCK.1 hHR.2.2.2⟩,
    rootsF4_resume6 hRt hlen hmr hle hFK hfb.2.1,
    localsInLogG_resume6 q F hLG hlog hterm hgl hval.2.2.2,
    plainVS_resume6 q hv hval hwk
      (Nat.lt_of_lt_of_le hb0 (Equiv.Whole.RelF4.blocks_le_of_fixedKept hFK))⟩

/-- **The full-F6 resume** (`wild := true`), the instance `callDef6W` consumes. -/
theorem callDef6ResumeW_true : Equiv.Whole.CallRetWildF6.CallDef6ResumeW true :=
  callDef6ResumeW true

/-- At `false` it is F6a's `CallDef6Resume` (`callDef6ResumeW_false`). -/
theorem callDef6ResumeW_false' : Equiv.Whole.CallDefF6Ret.CallDef6Resume :=
  (Equiv.Whole.CallRetWildF6.callDef6ResumeW_false).1 (callDef6ResumeW false)

end Equiv.Whole.CallDef6ResumeWProof
