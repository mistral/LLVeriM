import Equiv.Ops.PtrFragCanonRange
import Equiv.Ops.PtrRunExamples

/-!
# `PtrFragCanon.of_ptrBytes` on a real pair of states (rule 6)

Checkers for the two premises of `PtrFragCanon.of_ptrBytes`, `fragsIn?` (`FragsIn`) and
`ptrBytesOk?` (`PtrBytesOk`), with their soundness.

* Instance: `PtrRunExamples`' `store ptr p, q` (`ptrV`, `ptrL 0 0`, `μP`). Both premises hold, so
  `PtrFragCanon` follows from the lemma (`ptr_canon_of_bytes`), not from the pairwise checker.
* Mutation: `PtrRunExamples.ptrV2`, which forges fragment 1 of `(4, none)`, the wildcard
  provenance of `PtrRel.nullBlockWild`. `PtrBytesOk` fails there (`not_ptrBytesOk_V2`), as it must:
  `PtrFragCanon` fails too (`PtrRunExamples.ptr_not_canon`).
-/

namespace Equiv.Ops.PtrFragCanonRangeExamples

open Equiv.Bridge Equiv.Ops Equiv.Ops.LoadExamples Equiv.Bridge.MemExamples Equiv.Ops.PtrRunExamples
open Vellvm.Semantics.Implementations.IPtrInfinite (IPZ IPZTheory)
open Vellvm.Semantics.Implementations.Memory
open Vellvm.Semantics.MemoryBytes (memory_byte)
open LLVM2Lean.IR (Mem)

attribute [local instance] IPZ IPZTheory MemoryModelPrimitivesV

/-- The checker of `FragsIn`, over LLVM2Lean's stored bytes. -/
def fragsIn? (m : Mem) : Bool :=
  m.contents.toList.all fun e => match e.2 with
    | .frag .. => match m.meta? e.1.1 with
      | some k => decide (e.1.2 < k.size)
      | none => true
    | _ => true

theorem fragsIn?_sound {m : Mem} (h : fragsIn? m = true) : FragsIn m := by
  intro b k o q j as hk hby
  have hc : m.contents[(b, o)]? = some (.frag q j as) := by
    unfold Mem.byteAt at hby
    rw [Std.ExtTreeMap.getD_eq_getD_getElem?] at hby
    cases hx : m.contents[(b, o)]? with
    | none => rw [hx] at hby; cases hby
    | some x => rw [hx] at hby; simp only [Option.getD_some] at hby; rw [hby]
  have hm := Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mpr hc
  have := List.all_eq_true.1 h _ hm
  simp only [hk] at this
  simpa using this

/-- The checker of `PtrBytesOk`, over Vellvm's bytes. -/
def ptrBytesOk? (μ : MemMap) (s : VState) : Bool :=
  (Vellvm.Utils.IntMaps.IM.elements (memV s)).all fun e => match e.2.1, e.2.2 with
    | .BYTE_Pointer p _, some aid =>
      (μ.ι.blockOf aid).isNone ||
        (decide (0 ≤ p.1.toInt) && decide (p.1.toInt < 2 ^ 64) && p.2.isSome)
    | _, _ => true

theorem ptrBytesOk?_sound {μ : MemMap} {s : VState} (h : ptrBytesOk? μ s = true) :
    PtrBytesOk μ s := by
  intro x p i aid e hr hb
  have hm : (x, (Vellvm.Semantics.DynamicValues.BYTE_Pointer p i, some aid)) ∈
      Vellvm.Utils.IntMaps.IM.elements (memV s) :=
    (Std.TreeMap.mem_toList_iff_getElem?_eq_some
      (t := ((memV s) : Std.TreeMap Vellvm.Utils.IntMaps.IM.key _ Vellvm.Utils.IntMaps.IM.cmp))).mpr hr
  have := List.all_eq_true.1 h _ hm
  simp only [hb, Option.isNone_some, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq,
    Option.isSome_iff_ne_none] at this
  exact ⟨⟨this.1.1, this.1.2⟩, this.2⟩

/-- **The instance**: after `store ptr p, q`, both premises hold, and `of_ptrBytes` gives the
invariant. -/
theorem ptr_canon_of_bytes : PtrFragCanon μP (final ptrV) (ptrL 0 0) :=
  PtrFragCanon.of_ptrBytes ptr_rel0 (fragsIn?_sound (by decide +kernel))
    (ptrBytesOk?_sound (by decide +kernel))

/-- Not vacuous: the instance has Vellvm pointer bytes owned by a mapped allocation. -/
example : ((Vellvm.Utils.IntMaps.IM.elements (memV (final ptrV))).filter fun e =>
    match e.2.1, e.2.2 with
    | .BYTE_Pointer _ _, some aid => (μP.ι.blockOf aid).isSome
    | _, _ => false).length = 8 := by decide +kernel

/-- **The mutation**: with the forged `(4, none)` byte, `PtrBytesOk` fails. -/
theorem not_ptrBytesOk_V2 : ¬ PtrBytesOk μP ptrV2 := by
  intro h
  have hr : read_byte_raw_mem (memV ptrV2) (Z.ofInt 9) =
      some (.BYTE_Pointer (Z.ofInt 4, none) (N.ofNat 1), some (N.ofNat 2)) := by
    simp only [ptrV2, VState.setMem, memV, read_byte_raw_mem, set_byte_raw_mem, Equiv.Bridge.IM_find_add', ite_true]
  exact (h _ _ _ _ _ hr (by decide +kernel : μP.ι.blockOf (N.ofNat 2) = some (2, Z.ofInt 8))).2 rfl

/-! ## `PtrBytesFrag` (rule 6)

* Instance: after `store ptr p, q`, each of Vellvm's 8 pointer bytes of `p` faces a fragment of
  LLVM2Lean's `p` (`ptrBytesFrag_ptr`).
* Mutation: LLVM2Lean stores an address without provenance (`.noprov`), so its bytes are `.bits`
  against Vellvm's `BYTE_Pointer`s (the shape of `ByteRel.noprov`). `PtrBytesFrag` fails
  (`not_ptrBytesFrag_noprov`), and its checker is complete (`ptrBytesFrag?_complete`), so the
  failure is the checker's `false`. -/

/-- Whether the Vellvm byte `mb` (owner `o`) at `x` meets `PtrBytesFrag`'s cell condition. -/
def ptrFragCell (μ : MemMap) (m : Mem) (x : Z) (mb : memory_byte) (o : Option N) : Bool :=
  match mb, o with
  | .BYTE_Pointer _ _, some aid =>
    match μ.ι.blockOf aid with
    | some (b, base) =>
      match m.meta? b with
      | some k =>
        if k.live = .alive then
          match m.byteAt b (x.toInt - base.toInt).toNat with
          | .frag .. => true
          | _ => false
        else true
      | none => true
    | none => true
  | _, _ => true

/-- The checker of `PtrBytesFrag`, over Vellvm's bytes. -/
def ptrBytesFrag? (μ : MemMap) (s : VState) (m : Mem) : Bool :=
  (Vellvm.Utils.IntMaps.IM.elements (memV s)).all fun e => ptrFragCell μ m e.1 e.2.1 e.2.2

theorem ptrBytesFrag?_sound {μ : MemMap} {s : VState} {m : Mem} (h : ptrBytesFrag? μ s m = true) :
    PtrBytesFrag μ s m := by
  intro x p i aid b base k hr hb hk hal
  have hm : (x, (Vellvm.Semantics.DynamicValues.BYTE_Pointer p i, some aid)) ∈
      Vellvm.Utils.IntMaps.IM.elements (memV s) :=
    (Std.TreeMap.mem_toList_iff_getElem?_eq_some
      (t := ((memV s) : Std.TreeMap Vellvm.Utils.IntMaps.IM.key _ Vellvm.Utils.IntMaps.IM.cmp))).mpr hr
  have := List.all_eq_true.1 h _ hm
  simp only [ptrFragCell, hb, hk, hal, ↓reduceIte] at this
  split at this
  · exact ⟨_, _, _, by assumption⟩
  · cases this

/-- **The instance**: a stored pointer is written as fragments. -/
theorem ptrBytesFrag_ptr : PtrBytesFrag μP (final ptrV) (ptrL 0 0) :=
  ptrBytesFrag?_sound (by decide +kernel)

/-- Not vacuous: 8 Vellvm pointer bytes, owned by a mapped allocation whose block is alive, face a
fragment. -/
example : ((Vellvm.Utils.IntMaps.IM.elements (memV (final ptrV))).filter fun e =>
    match e.2.1, e.2.2 with
    | .BYTE_Pointer _ _, some aid => match μP.ι.blockOf aid with
      | some (b, _) => match (ptrL 0 0).meta? b with
        | some k => decide (k.live = .alive)
        | none => false
      | none => false
    | _, _ => false).length = 8 := by decide +kernel

/-- `ptrL` with `p`'s address stored without provenance: 8 `.bits` bytes, no fragment. -/
def ptrLNoprov : Mem := ok do
  let (_, m) ← Mem.empty.pushFrame.alloca 4 4 false 0
  let (q, m) ← m.alloca 8 8 false 0
  m.store (.ptr 0) (.val q) (.ptr (.noprov (BitVec.ofNat 64 16))) 8

/-- Completeness of `ptrBytesFrag?`, so that the checker's `false` refutes the invariant. -/
theorem ptrBytesFrag?_complete {μ : MemMap} {s : VState} {m : Mem} (h : PtrBytesFrag μ s m) :
    ptrBytesFrag? μ s m = true := by
  refine List.all_eq_true.2 fun ⟨x, mb, o⟩ hm => ?_
  have hr : read_byte_raw_mem (memV s) x = some (mb, o) :=
    (Std.TreeMap.mem_toList_iff_getElem?_eq_some
      (t := ((memV s) : Std.TreeMap Vellvm.Utils.IntMaps.IM.key _ Vellvm.Utils.IntMaps.IM.cmp))).mp hm
  cases mb with
  | BYTE_Pointer p i =>
    cases o with
    | none => rfl
    | some aid =>
      simp only [ptrFragCell]
      cases hb : μ.ι.blockOf aid with
      | none => rfl
      | some e =>
        obtain ⟨b, base⟩ := e
        cases hk : m.meta? b with
        | none => simp only [hk]
        | some k =>
          by_cases hal : k.live = .alive
          · obtain ⟨q, j, as, hq⟩ := h _ _ _ _ _ _ _ hr hb hk hal
            simp only [hk, hal, ↓reduceIte, hq]
          · simp only [hk, hal, ↓reduceIte]
  | _ => cases o <;> rfl

/-- **The mutation**: Vellvm's `BYTE_Pointer`s against LLVM2Lean's `.bits`. -/
theorem not_ptrBytesFrag_noprov : ¬ PtrBytesFrag μP (final ptrV) ptrLNoprov := fun h =>
  absurd (ptrBytesFrag?_complete h) (by decide +kernel)

end Equiv.Ops.PtrFragCanonRangeExamples
