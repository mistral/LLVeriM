import Equiv.Ops.PtrBytesFragStep

/-!
# `PtrBytesFrag … true` kept by a copy and by a fill

`PtrBytesFrag μ s m true` (`Ops/PtrFragCanonRange.lean`): a mapped Vellvm
pointer byte whose LLVM2Lean block is alive faces a fragment when it has a provenance, and the data
byte `.bits (addrByte a i) 0` when it has the wildcard provenance `(a, none)`. These are the
`wild := true` twins of `PtrBytesFragStep`'s copy and write lemmas that the memory intrinsics use:

* `PtrBytesFrag.copy_coreW`: `PtrBytesFrag.copy_core` at `true`. A copied Vellvm byte is the source
  allocation's byte at the same distance, and LLVM2Lean's `bytesOf` copies the source cell it faces
  (the source block is not `dead`, `hsd`), so whatever the source byte faces (a fragment, or the
  wildcard data bits), the destination byte faces the same cell. Outside the range a byte facing the
  destination block would be `daid`'s at an offset in the range (injectivity of `μ.ι`), so its cell
  is unchanged.
* `PtrBytesFrag.write_noPtrW`/`fill_noPtrW`: a Vellvm write of no pointer byte (a `memset`) against
  any LLVM2Lean bytes at the same offset of the same block. Every Vellvm pointer byte after the
  write was there before and lies outside the written range, so it faces its old cell.

New names only; `PtrBytesFragStep` and `PtrBytesFragStepW` (store) are unchanged.

Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace Equiv.Ops
open Equiv.Bridge
open Vellvm.Semantics.Implementations.IPtrInfinite (IPZ IPZTheory)
open Vellvm.Semantics.Implementations.ParamsV (ParamsV)
open Vellvm.Semantics.Implementations.Memory
open Vellvm.Semantics.MemoryBytes (memory_byte)
open LLVM2Lean.IR (Mem)

attribute [local instance] IPZ IPZTheory MemoryModelPrimitivesV

set_option autoImplicit false

/-! ## Copy -/

/-- **A copy at `wild := true`** (`copy_core`'s premises): a Vellvm pointer byte in the destination
range faces the cell its source byte faced, and one outside the range faces its old cell. -/
theorem PtrBytesFrag.copy_coreW {μ : MemMap} {s s' : VState} {m m' : Mem} (hmem : MemRel μ s m)
    (h : PtrBytesFrag μ s m true)
    (da : Z) (daid : N) (db : LLVM2Lean.IR.BlockId) (dbase : Z)
    (hdι : μ.ι.blockOf daid = some (db, dbase)) (hdlo : dbase.toInt ≤ da.toInt)
    (hdoff : da.toInt - dbase.toInt < 2 ^ 64)
    (sa : Z) (said : N) (sb : LLVM2Lean.IR.BlockId) (sbase : Z)
    (hsι : μ.ι.blockOf said = some (sb, sbase)) (hslo : sbase.toInt ≤ sa.toInt)
    (hsoff : sa.toInt - sbase.toInt < 2 ^ 64)
    (n : Nat)
    (hV : ∀ x mb o, read_byte_raw_mem (memV s') x = some (mb, o) →
      (da.toInt ≤ x.toInt ∧ x.toInt < da.toInt + n ∧ o = some daid ∧
        read_byte_raw_mem (memV s) (Z.ofInt (sa.toInt + ((x.toInt - da.toInt).toNat : Nat)))
          = some (mb, some said)) ∨
      (¬ (da.toInt ≤ x.toInt ∧ x.toInt < da.toInt + n) ∧ read_byte_raw_mem (memV s) x = some (mb, o)))
    (hsd : ∀ ks, m.meta? sb = some ks → ks.live ≠ .dead)
    (hL : (n = 0 ∧ m' = m) ∨ ∃ ks, m.meta? sb = some ks ∧ ks.live ≠ .freed ∧
      m' = m.writeBytes db (blockPtr db da dbase).off.toNat
        (m.bytesOf ks (blockPtr sb sa sbase) n)) :
    PtrBytesFrag μ s' m' true := by
  have hdo := blockPtr_off_toNat db da dbase (by omega) hdoff
  have hso := blockPtr_off_toNat sb sa sbase (by omega) hsoff
  intro x p i aid b base k hr hb hk hal
  rcases hV x _ _ hr with ⟨hx1, hx2, hown, hsrc⟩ | ⟨hnx, hold⟩
  · cases hown
    rw [hdι] at hb; cases hb
    rcases hL with ⟨h0, -⟩ | ⟨ks, hks, hfr, rfl⟩
    · omega
    · have hks' := hsd ks hks
      have hal' : ks.live = .alive := by
        cases h' : ks.live <;> simp_all
      have hcell : (m.writeBytes db (blockPtr db da dbase).off.toNat
            (m.bytesOf ks (blockPtr sb sa sbase) n)).byteAt db (x.toInt - dbase.toInt).toNat =
          m.byteAt sb ((Z.ofInt (sa.toInt + ((x.toInt - da.toInt).toNat : Nat))).toInt
            - sbase.toInt).toNat := by
        rw [LLVM2Lean.IR.Mem.byteAt_writeBytes]
        rw [dite_eq_left_of_eq_true (eq_true ⟨rfl, by rw [hdo]; omega,
          by rw [hdo, length_bytesOf]; omega⟩)]
        simp only [Mem.bytesOf, hks', ite_false, LLVM2Lean.IR.Mem.readBytes, List.getElem_map,
          List.getElem_range]
        rw [hso, hdo, Z.toInt_ofInt]
        congr 1
        omega
      rw [hcell]
      exact h _ p i said sb sbase ks hsrc hsι hks hal'
  · rcases hL with ⟨-, rfl⟩ | ⟨ks, hks, hfr, rfl⟩
    · exact h x p i aid b base k hold hb hk hal
    · rw [LLVM2Lean.IR.Mem.meta?_writeBytes] at hk
      have hcell : (m.writeBytes db (blockPtr db da dbase).off.toNat
            (m.bytesOf ks (blockPtr sb sa sbase) n)).byteAt b (x.toInt - base.toInt).toNat =
          m.byteAt b (x.toInt - base.toInt).toNat := by
        rw [LLVM2Lean.IR.Mem.byteAt_writeBytes]
        split
        · rename_i hin
          obtain ⟨hbd, h1, h2⟩ := hin
          rw [length_bytesOf, hdo] at h2
          rw [hdo] at h1
          obtain ⟨aid0, b0, base0, k0, e1, e2, -, e4, -⟩ := hmem.bytesV' _ _ _ hold (VOnly.not_mapped hb)
          cases e1
          rw [hb] at e2; cases e2
          have hb' : μ.ι.blockOf daid = some (b, dbase) := by rw [hdι, hbd]
          have := hmem.inj.2 _ _ _ _ _ hb hb'
          subst this
          rw [hdι] at hb; cases hb
          exact absurd ⟨by omega, by omega⟩ hnx
        · rfl
      rw [hcell]
      exact h x p i aid b base k hold hb hk hal

/-! ## Fill -/

/-- **A write of no Vellvm pointer byte at `wild := true`**, in `setRange` form: Vellvm's `vbs`
over `aid`'s addresses from `addr` (none a pointer byte), LLVM2Lean's `lbs` (any bytes) at the
same offset of `aid`'s block. -/
theorem PtrBytesFrag.write_noPtrW {μ : MemMap} {s : VState} {m : Mem} (hmem : MemRel μ s m)
    (h : PtrBytesFrag μ s m true)
    (addr : Z) (aid : N) (db : LLVM2Lean.IR.BlockId) (base : Z)
    (hι : μ.ι.blockOf aid = some (db, base)) (h0 : base.toInt ≤ addr.toInt)
    (vbs : List memory_byte) (lbs : List LLVM2Lean.IR.Byte) (hlen : vbs.length = lbs.length)
    (hnp : ∀ v ∈ vbs, ∀ p i, v ≠ .BYTE_Pointer p i) :
    PtrBytesFrag μ (VState.setMem s (setRange (memV s) aid addr.toInt vbs))
      (m.writeBytes db (addr.toInt - base.toInt).toNat lbs) true := by
  intro x p i aid' b base' k hr hb hk hal
  change read_byte_raw_mem (setRange (memV s) aid addr.toInt vbs) x = _ at hr
  rw [find_setRange] at hr
  rw [LLVM2Lean.IR.Mem.meta?_writeBytes] at hk
  split at hr
  · simp only [Option.some.injEq, Prod.mk.injEq] at hr
    exact absurd hr.1 (hnp _ (List.getElem_mem _) p i)
  · rename_i hno
    have hcell : (m.writeBytes db (addr.toInt - base.toInt).toNat lbs).byteAt b
        (x.toInt - base'.toInt).toNat = m.byteAt b (x.toInt - base'.toInt).toNat := by
      rw [LLVM2Lean.IR.Mem.byteAt_writeBytes]
      split
      · rename_i hin'
        obtain ⟨hbe, h1, h2⟩ := hin'
        obtain ⟨aid0, b0, base0, k0, e1, e2, -, e4, -⟩ := hmem.bytesV' _ _ _ hr (VOnly.not_mapped hb)
        cases e1
        rw [hb] at e2; cases e2
        subst hbe
        have := hmem.inj.2 _ _ _ _ _ hb hι
        subst this
        rw [hι] at hb; cases hb
        exact absurd ⟨by omega, by omega⟩ hno
      · rfl
    rw [hcell]
    exact h x p i aid' b base' k hr hb hk hal

/-- **A successful `write_bytes` of no pointer byte keeps `PtrBytesFrag … true`** (`write_noPtrW`
through `runMemE_write_bytes`; a write over an address not owned by `aid` is UB). -/
theorem PtrBytesFrag.fill_noPtrW {μ : MemMap} {s s' : VState} {m : Mem} (hmem : MemRel μ s m)
    (h : PtrBytesFrag μ s m true)
    (addr : Z) (aid : N) (db : LLVM2Lean.IR.BlockId) (base : Z)
    (hι : μ.ι.blockOf aid = some (db, base)) (h0 : base.toInt ≤ addr.toInt)
    (vbs : List memory_byte) (lbs : List LLVM2Lean.IR.Byte) (hlen : vbs.length = lbs.length)
    (hnp : ∀ v ∈ vbs, ∀ p i, v ≠ .BYTE_Pointer p i) {u : Unit}
    (hw : runMemE (write_bytes (addr, some [aid]) vbs) s = .raise_ret (s', u)) :
    PtrBytesFrag μ s' (m.writeBytes db (addr.toInt - base.toInt).toNat lbs) true := by
  by_cases hall : ∀ i < vbs.length, OwnedAt (memV s) aid (Z.ofInt (addr.toInt + i))
  · rw [runMemE_write_bytes s addr aid vbs hall] at hw
    cases hw
    exact h.write_noPtrW hmem addr aid db base hι h0 vbs lbs hlen hnp
  · obtain ⟨i, hi, hno⟩ : ∃ i < vbs.length, ¬ OwnedAt (memV s) aid (Z.ofInt (addr.toInt + i)) := by
      simpa using hall
    obtain ⟨e, he⟩ := runMemE_write_bytes_ub s addr aid vbs
      (fun i _ => hmem.owned_or_not aid _) ⟨i, hi, (hmem.owned_or_not aid _).resolve_left hno⟩
    rw [he] at hw; cases hw

end Equiv.Ops
