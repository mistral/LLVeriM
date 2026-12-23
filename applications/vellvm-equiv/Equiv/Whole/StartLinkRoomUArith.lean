import Equiv.Whole.StartLinkRoomULock

/-!
# `RoomU`'s route (the arithmetic)

`allocaRoom_of_lock` (to prove) turns the conclusion of `StartLinkRoomULock.reachL_lockPair_stmt`
(and of its any-oracle `At` form in `StartLinkRoomUChain`) into `StartLinkStepMem.AllocaRoom` at the
reached unlinked `alloca`:

* `RunHypF4 p`'s `MemBound4` (`UBFreeF4.runF3On4_iff`) at `Reach4 p F x`, instantiated at `n = 1`
  (`AllocaCount F anns x.st 1`), refutes `BadBound`. That gives `AllocOk`:
  `vlive x.st.1 + Store_size dt ≤ BV` and `declAlign dt anns ≤ B` (RunHypF3.lean:539).
* `cw = 32`, `count = .const (.int 32 1)`: `allocaCount`'s only result is `n = 1`.
* `LiveBound.liveBytes_le` (`MemRel μ`, `Wf`, `SizeBound`, `NoCopy`) gives `liveBytes ≤ 2·VLive`
  (`VLive = vlive`, `StartLinkRoomULock.vLive_eq_vlive`); `allocSize_le_two_mul_storeSize`
  (`StoreSizeAgree`) and `two_mul_BV` give `liveBytes + allocSize t ≤ B`, as in
  `LiveBound.alloca_ne_oom_of_V` (LiveBound.lean:304).
* The align link with `declAlign ≤ B` gives `alignOr t al ≤ B`.

The oracle `oU` is arbitrary: `allocaCount` at a constant count does not read it.
-/

open LLVM2Lean LLVM2Lean.IR FVM
open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes

set_option autoImplicit false

namespace Equiv.Whole.StartLinkRoomUChain

open Equiv.Whole.StartLinkStepMem (AllocaRoom)
open Equiv.Whole.RunHypF3 (FTab VPos AllocaCount declAlign)

/-- **Steps 2-3 of `RoomU`'s route**: the facts of a lock pair at a reached unlinked `alloca`
(`reachL_lockPair_stmt`'s conclusion, with LLVM2Lean's state `s`) give `AllocaRoom` at any oracle. -/
def AllocaRoomOfLock : Prop :=
  ∀ (p : Equiv.Fragment.Prog) (F : FTab) (x : VPos) (μ : Equiv.Bridge.MemMap) (id : raw_id)
    (dt : dtyp) (anns : List (annotation dtyp)) (md : List (metadata dtyp)) (c : code dtyp)
    (oU : Orc) (s : St) (ρ : Env) (t : Ty) (cw : Nat) (count : Opd) (al : Nat),
    GlueF4.RunHypF4 p → GlueF4.Reach4 p F x →
    x.top.code = ((IId id, INSTR_Alloca dt anns), md) :: c →
    AllocaCount F anns x.st 1 → cw = 32 → count = .const (.int 32 1) →
    Equiv.Ops.StoreSizeAgree dt t →
    ((declAlign dt anns).toNat ≤ Equiv.Ops.PlaceOk.B → IR.alignOr t al ≤ Equiv.Ops.PlaceOk.B) →
    Equiv.Bridge.MemRel μ x.st.1 s.mem → s.mem.Wf →
    Equiv.Ops.LiveBound.SizeBound μ s.mem → Equiv.Ops.LiveBound.NoCopy s.mem →
    AllocaRoom oU s ρ t cw count al

/-- **`AllocaRoomOfLock` holds.** `RunHypF4`'s `MemBound4` (its `RunF3On4` conjunct's `BadBound`
disjunct) at `n = 1` gives `AllocOk`; the constant count reads `1` at any oracle; `liveBytes_le`,
`allocSize_le_two_mul_storeSize` and `two_mul_BV` give the size bound, as in
`LiveBound.alloca_ne_oom_of_V`; the align link gives `alignOr t al ≤ B`. -/
theorem allocaRoom_of_lock : AllocaRoomOfLock := by
  intro p F x μ id dt anns md c oU s ρ t cw count al hrun hreach hcode hcnt hcw hcount hss halign
    hmem hw hsb hnc
  subst hcw hcount
  intro l n s1 h
  have e : (Equiv.Whole.StartLinkStepMem.allocaCount ρ 32 (.const (.int 32 1))) = pure 1 := rfl
  rw [e, SemM.run_pure] at h
  simp only [FVM.T.ret.injEq, Prod.mk.injEq, Except.ok.injEq] at h
  obtain ⟨-, rfl, -⟩ := h
  have hok : Equiv.Whole.RunHypF3.AllocOk (Equiv.Whole.RunHypF3.vlive x.st.1)
      (1 * Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp dt).toNat
      (declAlign dt anns).toNat
      (Equiv.Whole.RunHypF3.nextAddr x.st.1 (declAlign dt anns).toNat) := by
    refine Classical.byContradiction fun hno => hrun.1 F x hreach (.inr (.inr (.inr ?_)))
    exact ⟨id, dt, anns, md, c, 1, hcode, hcnt, hno⟩
  obtain ⟨-, hV, hA, -⟩ := hok
  have h1 := Equiv.Ops.LiveBound.liveBytes_le μ x.st.1 s.mem hmem hw hsb hnc
  have h2 := Equiv.Ops.LiveBound.allocSize_le_two_mul_storeSize t
  have h3 := Equiv.Ops.LiveBound.two_mul_BV
  rw [StartLinkRoomULock.vLive_eq_vlive] at h1
  unfold Equiv.Ops.StoreSizeAgree at hss
  refine ⟨?_, halign hA⟩
  have hBV : Equiv.Whole.RunHypF3.BV = Equiv.Ops.LiveBound.BV := rfl
  have h1m : (1 * Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp dt).toNat =
      (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp dt).toNat := by simp
  rw [hBV, h1m, hss] at hV
  have hn : (1 : BitVec 32).toNat = 1 := rfl
  rw [hn, Nat.one_mul]
  omega

end Equiv.Whole.StartLinkRoomUChain
