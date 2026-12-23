import Equiv.Ops.PtrRun
import Equiv.Ops.MemInv
import Equiv.Ops.HeapNotDeadF4

/-!
# `llvm.memmove` under `MemRel μ` and `MemInv μ`

`memcpy_core` (`MemRead.lean`) without the overlap condition. Vellvm's `handle_memmove` is
`read_bytes` then `write_bytes` (`runMemE_memmove`, `PtrRun.lean`), LLVM2Lean's `Mem.memmove` the
destination's write check, the source's read check, then the write of the source's bytes
(`Mem.lean:1451`). Both read every source byte before writing any, so overlapping ranges, in one
allocation or not, are the same copy: there is no overlap UB on either side.

* `memmove_core`: both sides' UB, or a related write (`MemResultRel.Strict`, `MemRel μ`).
* `memmove_agree_strict_prov`: with `ProvBound μ` kept.
* `MemInv.memmove`: `MemInv μ` kept.

The success-side facts of the two runs are in `PtrRun.lean`: `memmove_okV` (Vellvm's
`handle_memmove` is `read_bytes` then `write_bytes`), `memmove_okL` (LLVM2Lean's `Mem.memmove`
is its two checks then `writeBytes`), and `PtrFragCanon.memmove` (the pointer-fragment
invariant of the locks kept by a related memmove). This file adds only what they do not give:
both sides' UB alternatives and the `MemResultRel.Strict`/`MemInv` packaging (as
`memcpy_core`/`MemInv.memcpy` do for `memcpy`).
-/

open Equiv.Bridge Equiv.Ops
open Vellvm.Semantics.Implementations.IPtrInfinite (IPZ IPZTheory)
open Vellvm.Semantics.Implementations.ParamsV (ParamsV)
open Vellvm.Semantics.Implementations.Memory
open Vellvm.Semantics.Handlers.Intrinsics
open Vellvm.Semantics.MemoryBytes (memory_byte)
attribute [local instance] IPZ IPZTheory MemoryModelPrimitivesV

namespace Equiv.Ops

section MemmoveL
open LLVM2Lean.IR (Mem Ptr BlockMeta Outcome)

theorem memmove_L_dst_ub (m : Mem) (d s : Ptr) (L : Nat) (hL : L ≠ 0) (w : String)
    (h : m.check d L 1 .write = .error (.ub w)) :
    m.memmove (.val d) (.val s) L = .error (.ub w) := by
  unfold Mem.memmove; simp only [hL, ↓reduceIte, Mem.deref, h]; rfl

theorem memmove_L_src_ub (m : Mem) (d s : Ptr) (L : Nat) (hL : L ≠ 0) (kd : BlockMeta) (w : String)
    (hd : m.check d L 1 .write = .ok kd) (h : m.check s L 1 .read = .error (.ub w)) :
    m.memmove (.val d) (.val s) L = .error (.ub w) := by
  unfold Mem.memmove; simp only [hL, ↓reduceIte, Mem.deref, hd, h, bind, Except.bind]

theorem memmove_L_ok (m : Mem) (d s : Ptr) (L : Nat) (hL : L ≠ 0) (kd ks : BlockMeta)
    (hd : m.check d L 1 .write = .ok kd) (hs : m.check s L 1 .read = .ok ks) :
    m.memmove (.val d) (.val s) L = .ok (m.writeBytes d.blk d.off.toNat (m.bytesOf ks s L)) := by
  unfold Mem.memmove; simp only [hL, ↓reduceIte, Mem.deref, hd, hs, bind, Except.bind]; rfl

end MemmoveL

/-- **Vellvm's `memmove`** is UB when a byte of either range is not one of its allocation. -/
theorem runMemE_memmove_ub {μ : MemMap} {m : LLVM2Lean.IR.Mem} (s : VState) (hmem : MemRel μ s m)
    (da sa : Z) (daid said : N)
    (lsz : positive) (len : Vellvm.Numeric.Integers.bit_int lsz) (vsz : positive)
    (vol : Vellvm.Numeric.Integers.bit_int vsz) (L : Nat)
    (hL : L = (Vellvm.Numeric.Integers.unsigned lsz len).toInt.toNat)
    (hex : (∃ i < L, NotOwned (memV s) daid (Z.ofInt (da.toInt + i))) ∨
      (∃ i < L, NotOwned (memV s) said (Z.ofInt (sa.toInt + i)))) :
    ∃ e, runMemE (handle_memmove [.DVALUE_Pointer (da, some [daid]), .DVALUE_Pointer (sa, some [said]),
        .DVALUE_I lsz len, .DVALUE_I vsz vol]) s = .raise_ub e := by
  have hNL : (N.ofNat L).toNat = L := Equiv.Bridge.Num.N_toNat_ofNat L
  rw [runMemE_memmove s da sa (some [daid]) (some [said]) lsz len vsz vol L hL, runMemE_bind]
  by_cases hall : ∀ i < L, OwnedAt (memV s) said (Z.ofInt (sa.toInt + i))
  · obtain ⟨vbs, hl, -, hr⟩ := runMemE_read_bytes s sa said (N.ofNat L) (by rw [hNL]; exact hall)
    rw [hr]
    show ∃ e, runMemE (write_bytes (da, some [daid]) vbs) s = _
    rw [hNL] at hl
    refine runMemE_write_bytes_ub s da daid vbs (fun i _ => hmem.owned_or_not daid _) ?_
    rcases hex with ⟨i, hi, h⟩ | ⟨i, hi, h⟩
    · exact ⟨i, by omega, h⟩
    · exact absurd (owned_notOwned_false (hall i hi) h) id
  · have : ∃ i < L, NotOwned (memV s) said (Z.ofInt (sa.toInt + i)) := by
      refine Classical.byContradiction fun hn => hall fun i hi => ?_
      rcases hmem.owned_or_not said (Z.ofInt (sa.toInt + i)) with h | h
      · exact h
      · exact absurd ⟨i, hi, h⟩ hn
    obtain ⟨e, he⟩ := runMemE_read_bytes_ub s sa said (N.ofNat L)
      (fun i _ => hmem.owned_or_not said _) (by rw [hNL]; exact this)
    rw [he]; exact ⟨e, rfl⟩

open LLVM2Lean.IR (Mem) in
/-- **The core of `memmove`**: both sides' UB, or a related write of the source's bytes, the ranges
being allowed to overlap. As `memcpy_core`, without `Mem.Wf` (no overlap check to relate). -/
theorem memmove_core (μ : MemMap) (s : VState) (m : Mem) (hmem : MemRel μ s m)
    (da : Z) (daid : N) (db : LLVM2Lean.IR.BlockId) (dbase : Z)
    (hdι : μ.ι.blockOf daid = some (db, dbase)) (hdlo : dbase.toInt ≤ da.toInt)
    (hdoff : da.toInt - dbase.toInt < 2 ^ 64)
    (sa : Z) (said : N) (sb : LLVM2Lean.IR.BlockId) (sbase : Z)
    (hsι : μ.ι.blockOf said = some (sb, sbase)) (hslo : sbase.toInt ≤ sa.toInt)
    (hsoff : sa.toInt - sbase.toInt < 2 ^ 64)
    (lsz : positive) (len : Vellvm.Numeric.Integers.bit_int lsz) (vsz : positive)
    (vol : Vellvm.Numeric.Integers.bit_int vsz) (n : Nat)
    (hn : n = (Vellvm.Numeric.Integers.unsigned lsz len).toInt.toNat)
    (hdacc : 0 < n → AccessOk m (blockPtr db da dbase) n 1 (μ.size daid) true)
    (hsacc : 0 < n → AccessOk m (blockPtr sb sa sbase) n 1 (μ.size said) false)
    (hnopad : ∀ i < n, μ.pad sb ((blockPtr sb sa sbase).off.toNat + i) = false) :
    MemResultRel.Strict (fun (s', _) (_, m') => MemRel μ s' m')
      (runMemE (handle_memmove [.DVALUE_Pointer (da, some [daid]), .DVALUE_Pointer (sa, some [said]),
        .DVALUE_I lsz len, .DVALUE_I vsz vol]) s)
      ((Mem.memmove m (.val (blockPtr db da dbase)) (.val (blockPtr sb sa sbase)) n).map
        ((), ·)) := by
  have hM := runMemE_memmove s da sa (some [daid]) (some [said]) lsz len vsz vol n hn
  have hNL : (N.ofNat n).toNat = n := Equiv.Bridge.Num.N_toNat_ofNat n
  by_cases h0 : n = 0
  · have eL : Mem.memmove m (.val (blockPtr db da dbase)) (.val (blockPtr sb sa sbase)) n = .ok m := by
      unfold Mem.memmove; rw [ite_eq_left h0]
    rw [eL, hM, runMemE_bind]
    obtain ⟨vbs, hl, -, hr⟩ := runMemE_read_bytes s sa said (N.ofNat n) (by intro i hi; omega)
    rw [hr]
    have : vbs = [] := List.eq_nil_of_length_eq_zero (by rw [hl, hNL, h0])
    subst this
    show MemResultRel.Strict _ (runMemE (write_bytes (da, some [daid]) []) s) _
    rw [runMemE_write_bytes s da daid [] (fun i h => absurd h (Nat.not_lt_zero _))]
    simp only [setRange, setMem_memV]
    exact .val _ _ hmem
  have hpos : 0 < n := Nat.pos_of_ne_zero h0
  rcases check_cases μ s m hmem da daid db dbase hdι hdlo hdoff n hpos .write (hdacc hpos) with
    ⟨kd, hkd, hdal, hdc, hdsz, hdμ, hdown⟩ | ⟨⟨w, hdc⟩, hdno⟩
  rotate_left
  · obtain ⟨e, he⟩ := runMemE_memmove_ub s hmem da sa daid said lsz len vsz vol n hn (.inl hdno)
    rw [he, memmove_L_dst_ub m _ (blockPtr sb sa sbase) n h0 w hdc]; exact .ub e w
  rcases check_cases μ s m hmem sa said sb sbase hsι hslo hsoff n hpos .read (hsacc hpos) with
    ⟨ks, hks, hsal, hsc, hssz, hsμ, hsown⟩ | ⟨⟨w, hsc⟩, hsno⟩
  rotate_left
  · obtain ⟨e, he⟩ := runMemE_memmove_ub s hmem da sa daid said lsz len vsz vol n hn (.inr hsno)
    rw [he, memmove_L_src_ub m _ _ n h0 kd w hdc hsc]; exact .ub e w
  have hdo := blockPtr_off_toNat db da dbase (by omega) hdoff
  have hso := blockPtr_off_toNat sb sa sbase (by omega) hsoff
  have hnopad' : ∀ i < n, μ.pad sb ((sa.toInt - sbase.toInt).toNat + i) = false := by
    intro i hi; rw [← hso]; exact hnopad i hi
  generalize hD : blockPtr db da dbase = D at hdc hdo
  generalize hS : blockPtr sb sa sbase = S at hsc hso
  have hDb : D.blk = db := by rw [← hD]
  have hSb : S.blk = sb := by rw [← hS]
  rw [memmove_L_ok m D S n h0 kd ks hdc hsc, hM, runMemE_bind]
  obtain ⟨vbs, hl, hv', hr⟩ := runMemE_read_bytes s sa said (N.ofNat n) (by rw [hNL]; exact hsown)
  rw [hNL] at hl
  rw [hr]
  show MemResultRel.Strict _ (runMemE (write_bytes (da, some [daid]) vbs) s) _
  rw [runMemE_write_bytes s da daid vbs (by rw [hl]; exact hdown)]
  have hbo : m.bytesOf ks S n = m.readBytes sb (sa.toInt - sbase.toInt).toNat n := by
    simp only [Mem.bytesOf, hsal, hSb, hso]; rfl
  rw [hbo, hDb, hdo]
  refine .val _ _ ?_
  have hw' := hmem.writeRange hdι hkd hdal (da.toInt - dbase.toInt).toNat vbs
    (m.readBytes sb (sa.toInt - sbase.toInt).toNat n) (by simp [hl])
    (by simp; omega) (by simp; omega) (by
      intro i hi
      simp only [LLVM2Lean.IR.Mem.length_readBytes] at hi
      have hr1 := hv' i (by rw [hNL]; exact hi)
      obtain ⟨aid', b', base', k', e1, e2, e3, e4, e5, e6, -, -⟩ := hmem.bytesV' _ _ _ hr1 (VOnly.not_mapped hsι)
      cases e1; rw [hsι] at e2; cases e2; rw [hks] at e3; cases e3
      have e7 := e6 hsal
      rw [Z.toInt_ofInt] at e7
      have eo : (sa.toInt + (i : Int) - sbase.toInt).toNat = (sa.toInt - sbase.toInt).toNat + i := by omega
      rw [eo, ite_eq_left (by omega)] at e7
      simp only [LLVM2Lean.IR.Mem.readBytes, List.getElem_map, List.getElem_range]
      rcases e7 with h | ⟨hp, -⟩
      · exact .inl h
      · rw [hnopad' i hi] at hp; cases hp)
  have e : dbase.toInt + ((da.toInt - dbase.toInt).toNat : Int) = da.toInt := by omega
  rw [e] at hw'; exact hw'

/-- Vellvm's successful `memmove` is a `write_bytes` at the destination (after a read that does not
change the state). -/
theorem runMemE_memmove_write {μ : MemMap} {s : VState} {m : LLVM2Lean.IR.Mem} (hmem : MemRel μ s m)
    (da sa : Z) (daid said : N)
    (lsz : positive) (len : Vellvm.Numeric.Integers.bit_int lsz) (vsz : positive)
    (vol : Vellvm.Numeric.Integers.bit_int vsz) {s' : VState} {u : Unit}
    (hr : runMemE (handle_memmove [.DVALUE_Pointer (da, some [daid]), .DVALUE_Pointer (sa, some [said]),
      .DVALUE_I lsz len, .DVALUE_I vsz vol]) s = .raise_ret (s', u)) :
    ∃ bs, runMemE (write_bytes (da, some [daid]) bs) s = .raise_ret (s', u) := by
  rw [runMemE_memmove s da sa (some [daid]) (some [said]) lsz len vsz vol _ rfl, runMemE_bind] at hr
  by_cases hall : ∀ i < (N.ofNat (Vellvm.Numeric.Integers.unsigned lsz len).toInt.toNat).toNat,
      OwnedAt (memV s) said (Z.ofInt (sa.toInt + i))
  · obtain ⟨vbs, -, -, hrd⟩ := runMemE_read_bytes s sa said _ hall
    rw [hrd] at hr
    exact ⟨vbs, hr⟩
  · obtain ⟨i, hi, hno⟩ : ∃ i < (N.ofNat (Vellvm.Numeric.Integers.unsigned lsz len).toInt.toNat).toNat,
        ¬ OwnedAt (memV s) said (Z.ofInt (sa.toInt + i)) := by simpa using hall
    obtain ⟨e, he⟩ := runMemE_read_bytes_ub s sa said _
      (fun i _ => hmem.owned_or_not said _) ⟨i, hi, (hmem.owned_or_not said _).resolve_left hno⟩
    rw [he] at hr; cases hr

open LLVM2Lean.IR (Mem) in
/-- `memmove_core` with `ProvBound μ` kept. -/
theorem memmove_agree_strict_prov (μ : MemMap) (s : VState) (m : Mem) (hmem : MemRel μ s m)
    (hprov : ProvBound μ s)
    (da : Z) (daid : N) (db : LLVM2Lean.IR.BlockId) (dbase : Z)
    (hdι : μ.ι.blockOf daid = some (db, dbase)) (hdlo : dbase.toInt ≤ da.toInt)
    (hdoff : da.toInt - dbase.toInt < 2 ^ 64)
    (sa : Z) (said : N) (sb : LLVM2Lean.IR.BlockId) (sbase : Z)
    (hsι : μ.ι.blockOf said = some (sb, sbase)) (hslo : sbase.toInt ≤ sa.toInt)
    (hsoff : sa.toInt - sbase.toInt < 2 ^ 64)
    (lsz : positive) (len : Vellvm.Numeric.Integers.bit_int lsz) (vsz : positive)
    (vol : Vellvm.Numeric.Integers.bit_int vsz) (n : Nat)
    (hn : n = (Vellvm.Numeric.Integers.unsigned lsz len).toInt.toNat)
    (hdacc : 0 < n → AccessOk m (blockPtr db da dbase) n 1 (μ.size daid) true)
    (hsacc : 0 < n → AccessOk m (blockPtr sb sa sbase) n 1 (μ.size said) false)
    (hnopad : ∀ i < n, μ.pad sb ((blockPtr sb sa sbase).off.toNat + i) = false) :
    MemResultRel.Strict (fun (s', _) (_, m') => MemRel μ s' m' ∧ ProvBound μ s')
      (runMemE (handle_memmove [.DVALUE_Pointer (da, some [daid]), .DVALUE_Pointer (sa, some [said]),
        .DVALUE_I lsz len, .DVALUE_I vsz vol]) s)
      ((Mem.memmove m (.val (blockPtr db da dbase)) (.val (blockPtr sb sa sbase)) n).map
        ((), ·)) :=
  (memmove_core μ s m hmem da daid db dbase hdι hdlo hdoff sa said sb sbase hsι
    hslo hsoff lsz len vsz vol n hn hdacc hsacc hnopad).and_left
    (fun a => ProvBound μ a.1) fun ⟨s', u⟩ h => by
      obtain ⟨bs, hw⟩ := runMemE_memmove_write hmem da sa daid said lsz len vsz vol h
      exact ProvBound.of_prov hprov (runMemE_write_bytes_prov s hmem da daid bs s' u hw)

open LLVM2Lean.IR (Mem) in
/-- **`memmove` keeps `MemInv`** (`memmove_agree_strict_prov`), the ranges being allowed to
overlap. -/
theorem MemInv.memmove (μ : MemMap) (s : VState) (m : Mem) (h : MemInv μ s m)
    (da : Z) (daid : N) (db : LLVM2Lean.IR.BlockId) (dbase : Z)
    (hdι : μ.ι.blockOf daid = some (db, dbase)) (hdlo : dbase.toInt ≤ da.toInt)
    (hdoff : da.toInt - dbase.toInt < 2 ^ 64)
    (sa : Z) (said : N) (sb : LLVM2Lean.IR.BlockId) (sbase : Z)
    (hsι : μ.ι.blockOf said = some (sb, sbase)) (hslo : sbase.toInt ≤ sa.toInt)
    (hsoff : sa.toInt - sbase.toInt < 2 ^ 64)
    (lsz : positive) (len : Vellvm.Numeric.Integers.bit_int lsz) (vsz : positive)
    (vol : Vellvm.Numeric.Integers.bit_int vsz) (n : Nat)
    (hn : n = (Vellvm.Numeric.Integers.unsigned lsz len).toInt.toNat)
    (hdacc : 0 < n → AccessOk m (blockPtr db da dbase) n 1 (μ.size daid) true)
    (hsacc : 0 < n → AccessOk m (blockPtr sb sa sbase) n 1 (μ.size said) false)
    (hnopad : ∀ i < n, μ.pad sb ((blockPtr sb sa sbase).off.toNat + i) = false) :
    MemResultRel.Strict (fun (s', _) (_, m') => MemInv μ s' m')
      (runMemE (handle_memmove [.DVALUE_Pointer (da, some [daid]), .DVALUE_Pointer (sa, some [said]),
        .DVALUE_I lsz len, .DVALUE_I vsz vol]) s)
      ((Mem.memmove m (.val (blockPtr db da dbase)) (.val (blockPtr sb sa sbase)) n).map
        ((), ·)) :=
  (memmove_agree_strict_prov μ s m h.rel h.prov da daid db dbase hdι hdlo hdoff sa said
    sb sbase hsι hslo hsoff lsz len vsz vol n hn hdacc hsacc hnopad).imp
    fun ⟨s', u⟩ ⟨_, m'⟩ hr hL ⟨hrel, hpb⟩ => by
    obtain ⟨_, hL', he⟩ := except_map_ok hL; cases he
    obtain ⟨bs, hw⟩ := runMemE_memmove_write h.rel da sa daid said lsz len vsz vol hr
    exact ⟨hrel, hpb, (write_bytes_inv h.rel _ _ _ hw h.vframes).1,
      h.vheap.of_write_bytes h.rel _ _ _ hw, h.wf.memmove hL',
      h.heapNotDead.memmove hL', write_bytes_globs h.rel _ _ _ hw h.globs,
      h.copyStack.memmove hL'⟩

end Equiv.Ops
