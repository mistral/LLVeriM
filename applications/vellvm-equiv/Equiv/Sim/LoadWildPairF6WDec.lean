import Equiv.Sim.InstrF6MemW
import Equiv.Whole.WildPairsF6

/-!
# The pairing clause of a decoded load, byte level

`load_wildPairV6W` (`LoadWildPairF6W`) gives `WildPairsF6.WildPairV` between Vellvm's and LLVM2Lean's
values of one `load` at `MemF6 … true`. This file states it on the bytes read, with no memory:

* `LeafRuns vbs lbs L`: under each `ptr` leaf of `L`, Vellvm's bytes `vbs` are one pointer `pp`'s
  eight bytes in order, and LLVM2Lean's bytes `lbs` are one pointer's fragments if `pp` has a
  provenance, or `pp`'s address bytes if it has the wildcard provenance. This is the per-leaf
  output of `InstrF6MemW.ptr_leaf_run6W`.
* `WildDec r dt t`: bytes with `LeafRuns` decode on both sides to values that meet `WildPairV`.
* `wildDec_base`: `WildDec` at every base type of an F6 memory type (`memTyD6`). At an integer or
  floating-point type `WildPairV` holds for any pair; at `ptr` Vellvm decodes the run as `pp`
  (`ptr_run_decodeW`), and LLVM2Lean decodes the fragments as `.val q` and the address bytes as
  `.noprov`.

The aggregate types are `LoadWildPairF6WAgg.wildDec6`.
-/

open Vellvm.Semantics.MemoryBytes
open Vellvm.Semantics.DynamicValues
open Vellvm.Semantics.EOU
open Vellvm.Semantics.Implementations.IPtrInfinite (IPZ IPZTheory)
open Vellvm.Semantics.Implementations.ParamsV (ParamsV)
open Vellvm.Semantics.Implementations.Memory
attribute [local instance] IPZ IPZTheory MemoryModelPrimitivesV
open Vellvm.Syntax.DynamicTypes (dtyp dtyp_base)
open Equiv.Whole.WildPairsF6 (WildPair WildPairV)
set_option autoImplicit false

namespace Equiv.Sim.LoadWildPairF6W
open LLVM2Lean.IR
open Equiv.Bridge Equiv.Ops

/-- **The `ptr` leaves of a load's bytes** (`InstrF6MemW.ptr_leaf_run6W`'s output, per leaf): under
each `ptr` leaf `ol` of `L`, the address space is 0, and Vellvm's eight bytes from `ol.1` are one
pointer `pp`'s in order. LLVM2Lean's eight bytes from `ol.1` are one pointer's fragments when `pp` has
a provenance, and `pp`'s address bytes when it has the wildcard provenance. -/
def LeafRuns (vbs : List memory_byte) (lbs : List Byte) (L : List (Nat × Ty)) : Prop :=
  ∀ ol ∈ L, ∀ as, ol.2 = .ptr as → as = 0 ∧ ∃ pp : VPtr,
    (∀ k, k < 8 → vbs[ol.1 + k]? = some (.BYTE_Pointer pp (N.ofNat k))) ∧
    ((pp.2 ≠ none ∧ ∃ q : Ptr, (lbs.drop ol.1).take 8 = q.frags 0) ∨
     (pp.2 = none ∧ (lbs.drop ol.1).take 8 = Bytes.ofRaw 8 (BitVec.ofInt 64 pp.1.toInt).toNat 0))

/-- **Decoding keeps the pairing clause** at `dt`/`t`: Vellvm's and LLVM2Lean's bytes of `t`'s size
with `LeafRuns` at every leaf decode (LLVM2Lean's through `resolveMask r`, `loadBytesBy` at an
aggregate) to values that meet `WildPairV`. -/
def WildDec (r : Byte → Byte) (dt : dtyp) (t : Ty) : Prop :=
  ∀ (vbs : List memory_byte) (lbs : List Byte) (v' : dvalue),
    vbs.length = t.storeSize → lbs.length = t.storeSize → LeafRuns vbs lbs (Ty.leaves t 0) →
    memory_bytes_to_dvalue vbs dt = raise_ret v' →
    WildPairV v' (decode t (resolveMask r (Ty.intMask t) lbs))

/-- `LeafRuns` on a sub-list of leaves. -/
theorem LeafRuns.sub {vbs : List memory_byte} {lbs : List Byte} {L L' : List (Nat × Ty)}
    (h : LeafRuns vbs lbs L) (hs : ∀ x ∈ L', x ∈ L) : LeafRuns vbs lbs L' :=
  fun ol hm => h ol (hs ol hm)

/-- `WildPairV` against an integer value holds, whatever Vellvm's value. -/
theorem wildPairV_int (v : dvalue) (w : Nat) (x : PVal w) : WildPairV v (.int w x) := by
  unfold WildPairV; split <;> trivial

/-- **Vellvm decodes a run of `p`'s eight bytes as `p`** (`MemLoad.ptr_run_decode` without its
`PtrRel` premise, which its proof does not read: a wildcard `p` has no `.val` partner here). -/
theorem ptr_run_decodeW {p : VPtr} (vbs : List memory_byte) (hl : vbs.length = 8)
    (hrun : ∀ k (hk : k < vbs.length), vbs[k] = .BYTE_Pointer p (N.ofNat k)) :
    memory_bytes_to_dvalue vbs (.DTYPE_Base .DTYPE_Pointer) =
      raise_ret (.DVALUE_Base (.DVALUE_Pointer p)) := by
  have hss : StoreSizeAgree (.DTYPE_Base .DTYPE_Pointer) (.ptr 0) := Equiv.Sim.InstrF6Mem.ptr_lay.1
  have htk : Vellvm.Utils.ListUtil.take (Vellvm.Semantics.Interfaces.Sizeof.store_size_dtyp
      (Vellvm.Syntax.DynamicTypes.DTYPE_Base .DTYPE_Pointer)) vbs = vbs := by
    apply take_all; rw [hl, store_size_base, hss]; decide
  have h8 : N.ofNat 8 = Vellvm.Semantics.Interfaces.Sizeof.store_size_dtyp
      (Vellvm.Syntax.DynamicTypes.DTYPE_Base .DTYPE_Pointer) := by
    rw [store_size_base, ← Equiv.Bridge.Num.N_ofNat_toNat
      (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp _), hss]; rfl
  unfold memory_bytes_to_dvalue; rw [htk]
  have hv := vpbytes_run p vbs 0 (by intro k hk; rw [hrun k hk]; simp)
  rw [hl] at hv
  match vbs, hl, hrun, hv with
  | mb :: rest, hl, hrun, hv =>
    have h0 := hrun 0 (by simp)
    simp only [List.getElem_cons_zero] at h0
    subst h0
    have e : memory_bytes_to_dvalue_base (.BYTE_Pointer p (N.ofNat 0) :: rest) .DTYPE_Pointer =
        absorb_pois (memory_bytes_to_pointer (.BYTE_Pointer p (N.ofNat 0) :: rest))
          (fun p => pure (DVALUE_Pointer p)) := rfl
    have e2 : memory_bytes_to_pointer (Pa := ParamsV) (.BYTE_Pointer p (N.ofNat 0) :: rest) =
        bind (m := EOUP) (valid_pointer_bytes p 0 (.BYTE_Pointer p (N.ofNat 0) :: rest))
          (fun v => if v then pure p else
            memory_bytes_to_address_ptr (.BYTE_Pointer p (N.ofNat 0) :: rest)) := rfl
    rw [e, e2, hv, eoup_bind_some]
    simp only [show N.toNat 0 + 8 = 8 from rfl, h8, Equiv.Bridge.Num.N_eqb_toNat, beq_self_eq_true,
      ite_true]
    rfl

/-- **`WildDec` at a `ptr` load**: Vellvm's eight bytes are `pp`'s run, so its value is `pp`;
LLVM2Lean's are a pointer's fragments (`.val q`) when `pp.2 ≠ none`, and `pp`'s address bytes
(`.noprov`) when `pp.2 = none`. -/
theorem wildDec_ptr (r : Byte → Byte) : WildDec r (.DTYPE_Base .DTYPE_Pointer) (.ptr 0) := by
  intro vbs lbs v' hvl hll hL hd
  have h8 : (Ty.ptr 0).storeSize = 8 := rfl
  rw [h8] at hvl hll
  rw [show Ty.intMask (.ptr 0) = List.replicate 8 false from rfl, resolveMask_false]
  obtain ⟨-, pp, hrun, hw⟩ := hL (0, .ptr 0) (by simp [Ty.leaves]) 0 rfl
  simp only [Nat.zero_add, List.drop_zero, List.take_of_length_le (show lbs.length ≤ 8 by omega)]
    at hrun hw
  rw [ptr_run_decodeW (p := pp) vbs hvl (fun k hk => by
    have := hrun k (by omega)
    rw [List.getElem?_eq_getElem hk, Option.some.injEq] at this
    exact this)] at hd
  cases hd
  show WildPair pp (PPtr.decode lbs 0)
  rcases hw with ⟨hn, q, rfl⟩ | ⟨hn, rfl⟩
  · rw [PPtr.decode_frags]
    simp [WildPair, hn]
  · rw [PPtr.decode_of_raw (Bytes.raw_ofRaw_of_lt
      (by have := (BitVec.ofInt 64 pp.1.toInt).isLt; omega) (by decide))]
    simp [WildPair, hn]

/-- **`WildDec` at the base types of an F6 memory type** (`memTyD6`): `int`, `float`, `double`
and `ptr`. -/
theorem wildDec_base (r : Byte → Byte) (dtb : dtyp_base) (t : Ty)
    (ht : toTy? (.DTYPE_Base dtb) = some t) (hd : Equiv.Sim.InstrF6Mem.memTyD6 (.DTYPE_Base dtb) = true) :
    WildDec r (.DTYPE_Base dtb) t := by
  cases dtb with
  | DTYPE_I sz =>
    simp only [toTy?, Option.some.injEq] at ht; subst ht
    intro _ _ _ _ _ _ _; exact wildPairV_int _ _ _
  | DTYPE_FP f =>
    cases f <;> simp [Equiv.Sim.InstrF6Mem.memTyD6] at hd <;> simp [toTy?, fpTy?] at ht <;> subst ht <;>
      intro _ _ _ _ _ _ _ <;> exact wildPairV_int _ _ _
  | DTYPE_Pointer =>
    simp only [toTy?, Option.some.injEq] at ht; subst ht
    exact wildDec_ptr r
  | _ => simp [Equiv.Sim.InstrF6Mem.memTyD6] at hd

end Equiv.Sim.LoadWildPairF6W
