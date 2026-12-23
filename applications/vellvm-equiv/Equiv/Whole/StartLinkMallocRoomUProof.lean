import Equiv.Whole.StartLinkMallocRoomU
import Equiv.Whole.StartLinkRoomULock

/-!
# `MallocRoomU`'s discharge: the arithmetic half

`MallocRoomU` (`StartLinkMallocRoomU.lean`) asks, at every reached unlinked `malloc(nb)` frame
that has not started, for `liveBytes + nb ≤ PlaceOk.B`. The route:

1. the caller's lock pair at the call (`reachL_lockPairMallocAt_stmt`, through
   case 6's env arm) gives a Vellvm `Reach4` position `x` at the `malloc` call, LLVM2Lean's
   memory related to `x.st.1` (`MemRel`, `Wf`, `SizeBound`, `NoCopy`) and the argument;
2. `MallocBound p` (a field of `RunHypF4`) refutes `BadBoundMalloc F x`, so
   `vlive x.st.1 + req ≤ BV` (`vbound_of_mallocBound`);
3. `LiveBound.liveBytes_le` and `2 * BV = B` give the room (`room_of_vbound`).

This file proves steps 2 and 3.
-/

open LLVM2Lean LLVM2Lean.IR FVM
open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes
open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory

namespace Equiv.Whole.StartLinkMallocRoomUProof
open Equiv.Whole.RunHypF3 (FTab VPos vlive EvalTo)
set_option autoImplicit false
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

/-- **Step 3: the room from Vellvm's budget.** If Vellvm's live bytes plus `n` are within `BV`,
LLVM2Lean's live bytes plus `n` are within `PlaceOk.B` (`liveBytes_le`: `liveBytes ≤ 2 · VLive`). -/
theorem room_of_vbound (μ : Equiv.Bridge.MemMap) (σ : Equiv.Bridge.VState) (m : Mem)
    (hmem : Equiv.Bridge.MemRel μ σ m) (hw : m.Wf) (hsb : Equiv.Ops.LiveBound.SizeBound μ m)
    (hnc : Equiv.Ops.LiveBound.NoCopy m) (n : Nat) (h : vlive σ + n ≤ Equiv.Whole.RunHypF3.BV) :
    Equiv.Ops.PlaceOk.liveBytes m + n ≤ Equiv.Ops.PlaceOk.B := by
  have hl := Equiv.Ops.LiveBound.liveBytes_le μ σ m hmem hw hsb hnc
  have h2 := Equiv.Ops.LiveBound.two_mul_BV
  have hBV : Equiv.Whole.RunHypF3.BV = Equiv.Ops.LiveBound.BV := rfl
  rw [Equiv.Whole.StartLinkRoomULock.vLive_eq_vlive] at hl
  omega

/-- **Step 2: Vellvm's budget at a reachable `malloc`.** `MallocBound p` refutes `BadBoundMalloc`
at a `Reach4` position whose head is a `malloc` call: its request fits within `BV`. -/
theorem vbound_of_mallocBound {p : Equiv.Fragment.Prog} {F : FTab} {x : VPos} {t : dtyp}
    {e : exp dtyp} {v : dvalue} {vb : dvalue_base} (hmb : GlueF4.MallocBound p)
    (hR : GlueF4.Reach4 p F x) (hh : GlueF4.headMalloc x = some (t, e))
    (hev : EvalTo F (some t) e x.st v)
    (hvb : dvalue_to_dvalue_base v = Vellvm.Semantics.EOU.raise_ret vb) :
    vlive x.st.1 + (Z.to_N (dvalue_base_int_unsigned vb)).toNat ≤ Equiv.Whole.RunHypF3.BV := by
  have hok : Equiv.Whole.RunHypF3.AllocOk (vlive x.st.1)
      (Z.to_N (dvalue_base_int_unsigned vb)).toNat GlueF4.mallocAlign.toNat
      (Equiv.Whole.RunHypF3.nextAddr x.st.1 GlueF4.mallocAlign.toNat) := by
    refine Classical.byContradiction fun hno => ?_
    exact hmb F x hR ⟨t, e, v, vb, hh, hev, hvb, hno⟩
  exact hok.2.1

/-- Steps 2 and 3 together: at a reachable `malloc` position related to LLVM2Lean's memory, the
room for Vellvm's request. -/
theorem room_of_mallocBound {p : Equiv.Fragment.Prog} {F : FTab} {x : VPos} {t : dtyp}
    {e : exp dtyp} {v : dvalue} {vb : dvalue_base} (hmb : GlueF4.MallocBound p)
    (hR : GlueF4.Reach4 p F x) (hh : GlueF4.headMalloc x = some (t, e))
    (hev : EvalTo F (some t) e x.st v)
    (hvb : dvalue_to_dvalue_base v = Vellvm.Semantics.EOU.raise_ret vb)
    (μ : Equiv.Bridge.MemMap) (m : Mem) (hmem : Equiv.Bridge.MemRel μ x.st.1 m) (hw : m.Wf)
    (hsb : Equiv.Ops.LiveBound.SizeBound μ m) (hnc : Equiv.Ops.LiveBound.NoCopy m) :
    Equiv.Ops.PlaceOk.liveBytes m + (Z.to_N (dvalue_base_int_unsigned vb)).toNat ≤
      Equiv.Ops.PlaceOk.B :=
  room_of_vbound μ x.st.1 m hmem hw hsb hnc _ (vbound_of_mallocBound hmb hR hh hev hvb)

/-- **The request is the LLVM2Lean argument.** A Vellvm integer value related (`ValRel`, at an
integer type) to the i64 `nb` has unsigned value `nb`: Vellvm's `malloc` request is `nb.toNat`. -/
theorem req_of_valRel {ι : Equiv.Bridge.PtrMap} {sz : positive} {v : dvalue} {vb : dvalue_base}
    {nb : BitVec 64} (hv : Equiv.Bridge.ValRel ι (DTYPE_Base (DTYPE_I sz)) v (.int 64 (.val nb)))
    (hvb : dvalue_to_dvalue_base v = Vellvm.Semantics.EOU.raise_ret vb) :
    (Z.to_N (dvalue_base_int_unsigned vb)).toNat = nb.toNat := by
  generalize hdt : (DTYPE_Base (DTYPE_I sz) : dtyp) = dt at hv
  generalize hw : (Val.int 64 (.val nb) : Val) = w at hv
  cases hv with
  | int sz' x =>
    simp only [dvalue_to_dvalue_base] at hvb
    cases hvb
    have hu := Equiv.Bridge.Int.unsigned_toInt sz' x
    rw [dvalue_base_int_unsigned, Equiv.Bridge.Num.Z_to_N_toNat]
    refine (congrArg Int.toNat hu).trans ?_
    rw [Int.toNat_natCast]
    generalize Equiv.Bridge.Int.toBV sz' x = b at hw ⊢
    generalize sz'.toNat = n at b hw ⊢
    cases hw
    rfl
  | poison dt t _ =>
    exfalso
    have hk := congrArg (fun w : Val => match w with | .int _ (.val _) => true | _ => false) hw
    cases t <;> simp [Val.poisonOf, Val.fill] at hk
  | _ => first | cases hdt | cases hw

/-- **Steps 2 and 3 at LLVM2Lean's argument `nb`**: the form `MallocRoomU` concludes, from the
lock-pair data at a reachable `malloc` (the argument's Vellvm value related to `nb` at an integer
type). -/
theorem room_nb_of_mallocBound {p : Equiv.Fragment.Prog} {F : FTab} {x : VPos} {t : dtyp}
    {e : exp dtyp} {v : dvalue} {vb : dvalue_base} {ι : Equiv.Bridge.PtrMap} {sz : positive}
    {nb : BitVec 64} (hmb : GlueF4.MallocBound p)
    (hR : GlueF4.Reach4 p F x) (hh : GlueF4.headMalloc x = some (t, e))
    (hev : EvalTo F (some t) e x.st v)
    (hvb : dvalue_to_dvalue_base v = Vellvm.Semantics.EOU.raise_ret vb)
    (hv : Equiv.Bridge.ValRel ι (DTYPE_Base (DTYPE_I sz)) v (.int 64 (.val nb)))
    (μ : Equiv.Bridge.MemMap) (m : Mem) (hmem : Equiv.Bridge.MemRel μ x.st.1 m) (hw : m.Wf)
    (hsb : Equiv.Ops.LiveBound.SizeBound μ m) (hnc : Equiv.Ops.LiveBound.NoCopy m) :
    Equiv.Ops.PlaceOk.liveBytes m + nb.toNat ≤ Equiv.Ops.PlaceOk.B := by
  rw [← req_of_valRel hv hvb]
  exact room_of_mallocBound hmb hR hh hev hvb μ m hmem hw hsb hnc

end Equiv.Whole.StartLinkMallocRoomUProof
