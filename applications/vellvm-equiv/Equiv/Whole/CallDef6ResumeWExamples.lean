import Equiv.Whole.CallDef6ResumeWProof
import Equiv.Whole.CallRetWildF6Examples

/-!
# `CallDef6ResumeWProof`: instances and mutations (rule 6)

At `wild_inside.ll`'s leaf (`fixtures/f6/`), a callee that returns
`inttoptr i64 %b to ptr`: Vellvm returns `(a, none)` (`CallRetWildF6Examples.vW`), LLVM2Lean a
`noprov` pointer, related by `PtrRel.noprovWild`. This is the returned value that
`CallDef6ResumeW true` admits and `CallDef6ResumeW false` excludes.

* `plainVS_resume_wild`: **instance** of helper (D) at `true`: `plainVS_resume6`'s chain
  (`plainVS_of_liveValF6` over `LiveValF6 … true`) gives `PlainVS` of the returned `noprov`.
* `noprovOk_push_wild`: **instance** of helper (A1)'s (L4) at `true`: the caller's environment with
  the returned `noprov` pushed meets `NoprovOk6 true`.
* `not_noprovOk_push_false`: **mutation**: at `false` it does not (`NoprovOk6 false`), so the resumed
  `InvF6 … false` cannot hold with this result; `wild` is load-bearing in the conclusion.
* `not_liveValF6_false_wild`: **mutation**: the premise `RetLive6 … false` excludes the wildcard
  returned value (`CallRetWildF6Examples.not_liveValW_wild`), so `CallDef6ResumeW false` is never
  applied to it.
-/

open Vellvm.Semantics.DynamicValues Vellvm.Syntax.DynamicTypes
open LLVM2Lean.IR FVM
open Equiv.Bridge (MemMap)
open Equiv.Whole.RunHypF3 (VPos)
open Equiv.Whole.CallRetWildF6Examples (vW)
open Vellvm.Semantics.Implementations.IPtrInfinite (IPZ IPZTheory)
open Vellvm.Semantics.Implementations.Memory (MemoryModelPrimitivesV)

set_option autoImplicit false

attribute [local instance] IPZ IPZTheory MemoryModelPrimitivesV

namespace Equiv.Whole.CallDef6ResumeWExamples

/-- LLVM2Lean's returned value: `PtrRel.noprovWild`'s `noprov` at Vellvm's address `a`. -/
def wR (a : Z) : Val := .ptr (.noprov (BitVec.ofInt 64 a.toInt) none false)

theorem valRel_wild (ι : Equiv.Bridge.PtrMap) (a : Z) :
    Equiv.Bridge.ValRel ι (.DTYPE_Base .DTYPE_Pointer) (vW a) (wR a) :=
  .ptr _ _ (.noprovWild a none false)

/-- **Instance (D) at `true`**: the returned wildcard pointer passes the caller's empty attribute
checks unchanged (`PlainVS`), from `LiveValF6 … true` alone. -/
theorem plainVS_resume_wild (q : Vellvm.Syntax.CFG.mcfg dtyp) (o : Orc) (μ' : MemMap) (y : VPos)
    (s2 : St) (a : Z) (hb : 0 < s2.mem.blocks.size) :
    (haveI : Who := Who.main; Equiv.Sim.CallF3.PlainVS (o := o) s2 (wR a)) :=
  Equiv.Whole.CallDefF6Ret.plainVS_resume6 q (valRel_wild μ'.ι a)
    (Equiv.Whole.CallRetWildF6Examples.liveValW_wild q μ' y s2.mem a)
    (show Equiv.Whole.GlueF6Step.RetValOk6 (wR a) true from trivial) hb

/-- **Instance (A1)'s (L4) at `true`**: the pushed `noprov` result is admitted. -/
theorem noprovOk_push_wild (ρ : Env) (a : Z) :
    Equiv.Whole.RelF6.NoprovOk6 true (ρ.push (wR a)) := trivial

/-- **Mutation**: at `false` the pushed `noprov` result breaks (L4). -/
theorem not_noprovOk_push_false (ρ : Env) (a : Z) :
    ¬ Equiv.Whole.RelF6.NoprovOk6 false (ρ.push (wR a)) := fun h => by
  have := h (wR a) (by simp)
  simp [wR, RelF3.valNoprov] at this

/-- **Mutation**: `LiveValF6 … false` (the premise `RetLive6 … false` reads it) excludes the
wildcard returned value. -/
theorem not_liveValF6_false_wild (q : Vellvm.Syntax.CFG.mcfg dtyp) (μ : MemMap) (y : VPos)
    (mem : Mem) (a : Z) : ¬ Equiv.Whole.GlueF6Step.LiveValF6 q μ y mem (vW a) :=
  Equiv.Whole.CallRetWildF6Examples.not_liveValW_wild q μ y mem a

end Equiv.Whole.CallDef6ResumeWExamples
