import Equiv.Ops.PtrFragCanonRangeExamples

/-!
# The lock at `wild := true` on real pairs of states (rule 6)

`PtrBytesOk … true` and `PtrBytesFrag … true` (`Ops/PtrFragCanonRange.lean`) admit a mapped Vellvm
pointer byte with the wildcard provenance `(a, none)`, the serialisation of a stored `inttoptr`
result, and ask that it face LLVM2Lean's data byte `.bits (addrByte a i) 0` (byte `i` of
`PPtr.encode (.noprov a ..)`). Checkers for both, sound and (for `PtrBytesFrag … true`) complete.

* **Instance** (`wildV`, `ptrLNoprov`): Vellvm stores the wildcard pointer `(16, none)` in `q`'s
  slot; LLVM2Lean stores `.noprov 16`, eight `.bits` bytes. `MemRel` holds (`wild_rel`), both
  `wild := true` premises hold, so `PtrFragCanon` follows from `PtrFragCanon.of_ptrBytesW`
  (`wild_canon`) and the lock is `LockF6 … true` (`wild_lockW`, in `RelF6Examples`-free form:
  the three conjuncts). The pair is not vacuous: 8 mapped wildcard bytes face `.bits`.
* **Mutation (the flag)**: the same pair fails both `wild := false` premises
  (`not_ptrBytesOk_wild_false`, `not_ptrBytesFrag_wild_false`), which is why F6a's lock excludes it.
* **Mutation (the facing)**: `PtrRunExamples.ptrV2`'s forged `(4, none)` byte faces a *fragment*
  of LLVM2Lean's `p`; `PtrBytesFrag … true` fails there (`not_ptrBytesFragW_V2`), as it must, since
  `PtrFragCanon` fails there too (`PtrRunExamples.ptr_not_canon`). And a wildcard byte against a
  fragment, `wildV` against `ptrL 0 0`, fails it as well (`not_ptrBytesFragW_wild_frag`).
* **Mutation (provenance kept)**: `ptrV` (a provenance-carrying pointer) against `ptrLNoprov`
  (`.bits`) still fails at `wild := true` (`not_ptrBytesFragW_noprov`): the flag admits only
  wildcard bytes facing data.
-/

namespace Equiv.Ops.PtrFragCanonRangeWildExamples

open Equiv.Bridge Equiv.Ops Equiv.Ops.LoadExamples Equiv.Bridge.MemExamples Equiv.Ops.PtrRunExamples
open Equiv.Ops.PtrFragCanonRangeExamples
open Vellvm.Semantics.Implementations.IPtrInfinite (IPZ IPZTheory)
open Vellvm.Semantics.Implementations.Memory
open Vellvm.Semantics.Interfaces.Memory (memM)
open Vellvm.Semantics.LLVMEvents (MemPush Alloca Store)
open Vellvm.Syntax.DynamicTypes (dtyp)
open Vellvm.Semantics.DynamicValues (dvalue)
open Vellvm.Semantics.MemoryBytes (memory_byte)
open LLVM2Lean.IR (Mem)

attribute [local instance] IPZ IPZTheory MemoryModelPrimitivesV

/-! ## Checkers -/

/-- The checker of `PtrBytesOk … true`, over Vellvm's bytes. -/
def ptrBytesOkW? (μ : MemMap) (s : VState) : Bool :=
  (Vellvm.Utils.IntMaps.IM.elements (memV s)).all fun e => match e.2.1, e.2.2 with
    | .BYTE_Pointer p _, some aid =>
      (μ.ι.blockOf aid).isNone || (decide (0 ≤ p.1.toInt) && decide (p.1.toInt < 2 ^ 64))
    | _, _ => true

theorem ptrBytesOkW?_sound {μ : MemMap} {s : VState} (h : ptrBytesOkW? μ s = true) :
    PtrBytesOk μ s true := by
  intro x p i aid e hr hb
  have hm : (x, (Vellvm.Semantics.DynamicValues.BYTE_Pointer p i, some aid)) ∈
      Vellvm.Utils.IntMaps.IM.elements (memV s) :=
    (Std.TreeMap.mem_toList_iff_getElem?_eq_some
      (t := ((memV s) : Std.TreeMap Vellvm.Utils.IntMaps.IM.key _ Vellvm.Utils.IntMaps.IM.cmp))).mpr hr
  have := List.all_eq_true.1 h _ hm
  simp only [hb, Option.isNone_some, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at this
  exact ⟨this.1, this.2⟩

/-- What `PtrBytesFrag … true` asks of LLVM2Lean's byte `c` facing the Vellvm pointer byte
`BYTE_Pointer p i`. -/
def facesW (p : VPtr) (i : N) (c : LLVM2Lean.IR.Byte) : Bool :=
  match p.2, c with
  | none, .bits v pm => decide (v = addrByte (BitVec.ofInt 64 p.1.toInt) i.toNat) && decide (pm = 0)
  | none, _ => false
  | some _, .frag .. => true
  | some _, _ => false

/-- Whether the Vellvm byte `mb` (owner `o`) at `x` meets `PtrBytesFrag … true`'s cell condition. -/
def ptrFragCellW (μ : MemMap) (m : Mem) (x : Z) (mb : memory_byte) (o : Option N) : Bool :=
  match mb, o with
  | .BYTE_Pointer p i, some aid =>
    match μ.ι.blockOf aid with
    | some (b, base) =>
      match m.meta? b with
      | some k => if k.live = .alive then facesW p i (m.byteAt b (x.toInt - base.toInt).toNat) else true
      | none => true
    | none => true
  | _, _ => true

/-- The checker of `PtrBytesFrag … true`, over Vellvm's bytes. -/
def ptrBytesFragW? (μ : MemMap) (s : VState) (m : Mem) : Bool :=
  (Vellvm.Utils.IntMaps.IM.elements (memV s)).all fun e => ptrFragCellW μ m e.1 e.2.1 e.2.2

theorem facesW_sound {p : VPtr} {i : N} {c : LLVM2Lean.IR.Byte} (h : facesW p i c = true) :
    (p.2 ≠ none → ∃ q j as, c = .frag q j as) ∧
      (p.2 = none → c = .bits (addrByte (BitVec.ofInt 64 p.1.toInt) i.toNat) 0) := by
  obtain ⟨a, pr⟩ := p
  cases pr with
  | none =>
    cases c with
    | bits v pm =>
      simp only [facesW, Bool.and_eq_true, decide_eq_true_eq] at h
      exact ⟨fun hn => absurd rfl hn, fun _ => by rw [h.1, h.2]⟩
    | frag => simp [facesW] at h
    | unspec => simp [facesW] at h
  | some l =>
    cases c with
    | frag q j as => exact ⟨fun _ => ⟨q, j, as, rfl⟩, fun hn => by cases hn⟩
    | bits => simp [facesW] at h
    | unspec => simp [facesW] at h

theorem facesW_complete {p : VPtr} {i : N} {c : LLVM2Lean.IR.Byte}
    (h : (p.2 ≠ none → ∃ q j as, c = .frag q j as) ∧
      (p.2 = none → c = .bits (addrByte (BitVec.ofInt 64 p.1.toInt) i.toNat) 0)) :
    facesW p i c = true := by
  obtain ⟨a, pr⟩ := p
  cases pr with
  | none => rw [h.2 rfl]; simp [facesW]
  | some l =>
    obtain ⟨q, j, as, hc⟩ := h.1 (by simp)
    rw [hc]; rfl

theorem ptrBytesFragW?_sound {μ : MemMap} {s : VState} {m : Mem}
    (h : ptrBytesFragW? μ s m = true) : PtrBytesFrag μ s m true := by
  intro x p i aid b base k hr hb hk hal
  have hm : (x, (Vellvm.Semantics.DynamicValues.BYTE_Pointer p i, some aid)) ∈
      Vellvm.Utils.IntMaps.IM.elements (memV s) :=
    (Std.TreeMap.mem_toList_iff_getElem?_eq_some
      (t := ((memV s) : Std.TreeMap Vellvm.Utils.IntMaps.IM.key _ Vellvm.Utils.IntMaps.IM.cmp))).mpr hr
  have := List.all_eq_true.1 h _ hm
  simp only [ptrFragCellW, hb, hk, hal, ↓reduceIte] at this
  exact facesW_sound this

/-- Completeness of `ptrBytesFragW?`, so that the checker's `false` refutes the invariant. -/
theorem ptrBytesFragW?_complete {μ : MemMap} {s : VState} {m : Mem} (h : PtrBytesFrag μ s m true) :
    ptrBytesFragW? μ s m = true := by
  refine List.all_eq_true.2 fun ⟨x, mb, o⟩ hm => ?_
  have hr : read_byte_raw_mem (memV s) x = some (mb, o) :=
    (Std.TreeMap.mem_toList_iff_getElem?_eq_some
      (t := ((memV s) : Std.TreeMap Vellvm.Utils.IntMaps.IM.key _ Vellvm.Utils.IntMaps.IM.cmp))).mp hm
  cases mb with
  | BYTE_Pointer p i =>
    cases o with
    | none => rfl
    | some aid =>
      simp only [ptrFragCellW]
      cases hb : μ.ι.blockOf aid with
      | none => rfl
      | some e =>
        obtain ⟨b, base⟩ := e
        cases hk : m.meta? b with
        | none => simp only [hk]
        | some k =>
          by_cases hal : k.live = .alive
          · simp only [hk, hal, ↓reduceIte]
            exact facesW_complete (h _ _ _ _ _ _ _ hr hb hk hal)
          · simp only [hk, hal, ↓reduceIte]
  | _ => cases o <;> rfl

/-! ## The pair -/

private def ptrT : dtyp := .DTYPE_Base .DTYPE_Pointer
private def i32 : dtyp := .DTYPE_Base (.DTYPE_I 32)

/-- Vellvm: `p = alloca i32`, `q = alloca ptr`, `store ptr (inttoptr 16), q`: the stored pointer
has the wildcard provenance (`int_to_ptr … wildcard_prov`, `Memory.lean:169`). -/
def wildV : memM dvalue := do
  handle_memoryM MemPush
  let _ ← handle_memoryM (Alloca i32 (N.ofNat 1) none)
  let q ← handle_memoryM (Alloca ptrT (N.ofNat 1) none)
  handle_memoryM (Store ptrT q (.DVALUE_Base (.DVALUE_Pointer (Z.ofInt 16, none))))
  pure q

/-- **`MemRel` relates the pair**: Vellvm's 8 wildcard bytes against LLVM2Lean's `.bits` of
`.noprov 16` (`ByteRel.noprov`). -/
theorem wild_rel : MemRel μP (final wildV) ptrLNoprov :=
  (memRel?_sound (gs := []) (by decide +kernel)).1

/-- **Instance**: both `wild := true` premises hold. -/
theorem ptrBytesOkW_wild : PtrBytesOk μP (final wildV) true := ptrBytesOkW?_sound (by decide +kernel)

theorem ptrBytesFragW_wild : PtrBytesFrag μP (final wildV) ptrLNoprov true :=
  ptrBytesFragW?_sound (by decide +kernel)

/-- **Instance**: the lock's three conjuncts at `wild := true`. -/
theorem wild_lockW :
    PtrBytesOk μP (final wildV) true ∧ FragsIn ptrLNoprov ∧ PtrBytesFrag μP (final wildV) ptrLNoprov true :=
  ⟨ptrBytesOkW_wild, fragsIn?_sound (by decide +kernel), ptrBytesFragW_wild⟩

/-- **`PtrFragCanon` from the `wild := true` premises** (`PtrFragCanon.of_ptrBytesW`). -/
theorem wild_canon : PtrFragCanon μP (final wildV) ptrLNoprov :=
  PtrFragCanon.of_ptrBytesW wild_rel wild_lockW.2.1 ptrBytesOkW_wild ptrBytesFragW_wild

/-- Not vacuous: 8 Vellvm wildcard pointer bytes, owned by a mapped allocation whose block is
alive, face LLVM2Lean `.bits`. -/
example : ((Vellvm.Utils.IntMaps.IM.elements (memV (final wildV))).filter fun e =>
    match e.2.1, e.2.2 with
    | .BYTE_Pointer (_, none) _, some aid => match μP.ι.blockOf aid with
      | some (b, base) => match ptrLNoprov.meta? b with
        | some k => decide (k.live = .alive) &&
            (match ptrLNoprov.byteAt b (e.1.toInt - base.toInt).toNat with
              | .bits .. => true
              | _ => false)
        | none => false
      | none => false
    | _, _ => false).length = 8 := by decide +kernel

/-! ## Mutations -/

/-- Completeness of `PtrFragCanonRangeExamples.ptrBytesOk?` (the `wild := false` checker), so that
its `false` refutes `PtrBytesOk`. -/
theorem ptrBytesOk?_complete {μ : MemMap} {s : VState} (h : PtrBytesOk μ s) : ptrBytesOk? μ s = true := by
  refine List.all_eq_true.2 fun ⟨x, mb, o⟩ hm => ?_
  have hr : read_byte_raw_mem (memV s) x = some (mb, o) :=
    (Std.TreeMap.mem_toList_iff_getElem?_eq_some
      (t := ((memV s) : Std.TreeMap Vellvm.Utils.IntMaps.IM.key _ Vellvm.Utils.IntMaps.IM.cmp))).mp hm
  cases mb with
  | BYTE_Pointer p i =>
    cases o with
    | none => rfl
    | some aid =>
      cases hb : μ.ι.blockOf aid with
      | none => simp [hb]
      | some e =>
        obtain ⟨hg, hn⟩ := h _ _ _ _ _ hr hb
        have h2 : p.1.toInt < 18446744073709551616 := hg.2
        simp [hb, hg.1, h2, Option.isSome_iff_ne_none, hn]
  | _ => cases o <;> rfl

/-- **Mutation (the flag)**: at `wild := false`, `PtrBytesOk` fails on the pair (a wildcard byte). -/
theorem not_ptrBytesOk_wild_false : ¬ PtrBytesOk μP (final wildV) := fun h =>
  absurd (ptrBytesOk?_complete h) (by decide +kernel)

/-- **Mutation (the flag)**: at `wild := false`, `PtrBytesFrag` fails on the pair (a wildcard byte
faces `.bits`, not a fragment). -/
theorem not_ptrBytesFrag_wild_false : ¬ PtrBytesFrag μP (final wildV) ptrLNoprov := fun h =>
  absurd (ptrBytesFrag?_complete h) (by decide +kernel)

/-- **Mutation (the facing)**: `ptrV2`'s forged wildcard byte faces a fragment of `p`. -/
theorem not_ptrBytesFragW_V2 : ¬ PtrBytesFrag μP ptrV2 (ptrL 0 0) true := fun h =>
  absurd (ptrBytesFragW?_complete h) (by decide +kernel)

/-- **Mutation (the facing)**: Vellvm's wildcard bytes against LLVM2Lean's fragments of `p`. -/
theorem not_ptrBytesFragW_wild_frag : ¬ PtrBytesFrag μP (final wildV) (ptrL 0 0) true := fun h =>
  absurd (ptrBytesFragW?_complete h) (by decide +kernel)

/-- **Mutation (provenance kept)**: a provenance-carrying pointer's bytes against `.bits` still fail
at `wild := true`. -/
theorem not_ptrBytesFragW_noprov : ¬ PtrBytesFrag μP (final ptrV) ptrLNoprov true := fun h =>
  absurd (ptrBytesFragW?_complete h) (by decide +kernel)

end Equiv.Ops.PtrFragCanonRangeWildExamples
