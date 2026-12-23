import Equiv.Whole.RelF6
import Equiv.Whole.RelF6AdCarry
import Equiv.Ops.MemIntrF3
import Equiv.Sim.LocalsLive4
import Equiv.Ops.PtrBytesFragStep
import Equiv.Ops.PtrBytesFragCopyW

/-!
# `llvm.memcpy`/`llvm.memmove` at F6, without a source premise

F4's call sites `memcpySite_sim4X`/`memmoveSite_sim4X` (`Sim/MemIntrSim4.lean`) keep `MemF3.nofrag`
(no stack byte is a pointer fragment), so they take a premise `hsrc` on the source: no fragment in the
copied range when the destination is a stack block. At F6 memory may hold
pointers, `MemF6` has no `nofrag`, and its lock is per byte
(`LockF6 = PtrBytesOk ∧ FragsIn ∧ PtrBytesFrag`). A copy keeps the lock with no premise on the
source's content:

* `PtrBytesOk` (Vellvm): a copied byte is the old byte at the source, owned by the mapped `said`
  (`memcpy_okV`/`memmove_okV`), so the old `PtrBytesOk` applies to it (`ptrBytesOk_copy`).
* `FragsIn` (LLVM2Lean): a written byte lies in `[off, off + n)` and the write check gives
  `off + n ≤ size` (`Mem.memcpy_eq_ok`/`memmove_eq_ok`, `check_eq_ok_iff`; `fragsIn_copy`).
* `PtrBytesFrag` (third conjunct, both sides): `CopyL` does not say where LLVM2Lean writes,
  so the builder `MemF6.copy` takes the new state's `PtrBytesFrag` as a premise `hF`. The op lemmas
  `MemF6.memcpy`/`memmove` discharge it (`ptrBytesFrag_copy`, by `PtrBytesFrag.copy_core`)
  from the destination/source geometry (`hdι hdlo hdoff`, `hslo hsoff`)
  and `hsd`: for `n > 0` the source block is not dead. `memcpy_step6`/`memmove_step6` already have
  the geometry and get `hsd` from `hsacc` (`notDead`), so their statements are unchanged.

The other fields of `MemF6` read the block records (`MetaSame`), the frames (unchanged) and Vellvm's
byte owners. Vellvm's write is `setRange` over addresses that already held a byte of the destination
(`write_shape`), so the owner of every address is unchanged (`owner_setRange`): this gives
`LiveAgree`, `VFrameCover` and `VAddrBound.zero`.

Results:

* `MemF6.copy`: the common part, for any write of this shape on both sides;
* `MemF6.memcpy`, `MemF6.memmove`: `MemF6` after a successful copy on both sides;
* `memcpy_step6`, `memmove_step6`: the F6 per-instruction form (`InstrF6Ptr.ptrtoint_step`'s shape):
  LLVM2Lean's run of `Intrinsic.exec .memcpy`/`.memmove` against Vellvm's `handle_memcpy`/
  `handle_memmove`, UB on both sides or `MemF6 ∧ LocalsLive4 ∧ GlobalsLive4` at the new states.
  The premises are `memcpyExec_agree`'s with `MemF6` for `MemInv`; there is no `hsrc`.

The rule-6 pair is in `MemIntrF6CopyExamples.lean`.

Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace Equiv.Sim.MemIntrF6Copy
set_option autoImplicit false

open Equiv.Bridge Equiv.Ops
open Vellvm.Semantics.Implementations.IPtrInfinite (IPZ IPZTheory)
open Vellvm.Semantics.Implementations.Memory
open Vellvm.Semantics.Handlers.Memory
open Vellvm.Semantics.Handlers.Intrinsics
open Vellvm.Semantics.MemoryBytes (memory_byte)
open LLVM2Lean.IR (Mem BlockId)
open Equiv.Whole.RelF6 (MemF6 LockF6 AdCarry)

attribute [local instance] IPZ IPZTheory MemoryModelPrimitivesV

/-! ## 1. Vellvm: a write over owned addresses -/

/-- **A successful `write_bytes`** through `(a, some [aid])` is `setRange`, and every written address
already held a byte of `aid` (otherwise it is UB, `runMemE_write_bytes_ub`). -/
theorem write_shape {μ : MemMap} {σ σ' : VState} {m : Mem} (hmem : MemRel μ σ m) (a : Z) (aid : N)
    (bs : List memory_byte) {u : Unit}
    (hw : runMemE (write_bytes (a, some [aid]) bs) σ = .raise_ret (σ', u)) :
    (∀ i < bs.length, OwnedAt (memV σ) aid (Z.ofInt (a.toInt + i))) ∧
      σ' = VState.setMem σ (setRange (memV σ) aid a.toInt bs) := by
  by_cases hall : ∀ i < bs.length, OwnedAt (memV σ) aid (Z.ofInt (a.toInt + i))
  · rw [runMemE_write_bytes σ a aid bs hall] at hw
    cases hw
    exact ⟨hall, rfl⟩
  · obtain ⟨i, hi, hno⟩ : ∃ i < bs.length, ¬ OwnedAt (memV σ) aid (Z.ofInt (a.toInt + i)) := by
      simpa using hall
    obtain ⟨e, he⟩ := runMemE_write_bytes_ub σ a aid bs
      (fun i _ => hmem.owned_or_not aid _) ⟨i, hi, (hmem.owned_or_not aid _).resolve_left hno⟩
    rw [he] at hw; cases hw

section SetRange
variable {σ : VState} {aid : N} {a : Z} {bs : List memory_byte}

/-- An address in the written range held a byte of `aid`. -/
theorem owned_in_range
    (hown : ∀ i < bs.length, OwnedAt (memV σ) aid (Z.ofInt (a.toInt + i))) (z : Z)
    (h : a.toInt ≤ z.toInt ∧ z.toInt < a.toInt + bs.length) :
    ∃ mb, read_byte_raw_mem (memV σ) z = some (mb, some aid) := by
  obtain ⟨mb0, h0⟩ := hown (z.toInt - a.toInt).toNat (by omega)
  have hz : Z.ofInt (a.toInt + ((z.toInt - a.toInt).toNat : Nat)) = z := by
    rw [show a.toInt + ((z.toInt - a.toInt).toNat : Nat) = z.toInt by omega]
    exact Equiv.Bridge.Num.Z_ofInt_toInt z
  rw [hz] at h0
  exact ⟨mb0, h0⟩

/-- **A write over owned addresses keeps every address's owner.** -/
theorem owner_setRange
    (hown : ∀ i < bs.length, OwnedAt (memV σ) aid (Z.ofInt (a.toInt + i))) (z : Z) (aid' : N) :
    (∃ mb, read_byte_raw_mem (setRange (memV σ) aid a.toInt bs) z = some (mb, some aid')) ↔
      ∃ mb, read_byte_raw_mem (memV σ) z = some (mb, some aid') := by
  rw [find_setRange]
  split
  · rename_i h
    obtain ⟨mb0, h0⟩ := owned_in_range hown z h
    constructor
    · rintro ⟨mb, hmb⟩
      cases hmb
      exact ⟨mb0, h0⟩
    · rintro ⟨mb, hmb⟩
      rw [h0] at hmb
      cases hmb
      exact ⟨_, rfl⟩
  · exact Iff.rfl

/-- An address without a byte stays without one. -/
theorem none_setRange
    (hown : ∀ i < bs.length, OwnedAt (memV σ) aid (Z.ofInt (a.toInt + i))) (z : Z)
    (hz : read_byte_raw_mem (memV σ) z = none) :
    read_byte_raw_mem (setRange (memV σ) aid a.toInt bs) z = none := by
  rw [find_setRange]
  split
  · rename_i h
    obtain ⟨mb0, h0⟩ := owned_in_range hown z h
    rw [h0] at hz; cases hz
  · exact hz

/-- Vellvm's liveness of every allocation is unchanged. -/
theorem vlive_setRange
    (hown : ∀ i < bs.length, OwnedAt (memV σ) aid (Z.ofInt (a.toInt + i))) (aid' : N) :
    Equiv.Whole.F6.VLiveAid (VState.setMem σ (setRange (memV σ) aid a.toInt bs)) aid' ↔
      Equiv.Whole.F6.VLiveAid σ aid' := by
  constructor
  · rintro ⟨z, mb, h⟩
    obtain ⟨mb', h'⟩ := (owner_setRange hown z aid').1 ⟨mb, h⟩
    exact ⟨z, mb', h'⟩
  · rintro ⟨z, mb, h⟩
    obtain ⟨mb', h'⟩ := (owner_setRange hown z aid').2 ⟨mb, h⟩
    exact ⟨z, mb', h'⟩

/-- `VFrameCover` is kept (the frames are unchanged and so is every address's owner). -/
theorem vcover_setRange (h : Equiv.Whole.RelF6.VFrameCover σ)
    (hown : ∀ i < bs.length, OwnedAt (memV σ) aid (Z.ofInt (a.toInt + i))) :
    Equiv.Whole.RelF6.VFrameCover (VState.setMem σ (setRange (memV σ) aid a.toInt bs)) := by
  intro f hf p hp aid' ha z mb hr
  obtain ⟨mb', hr'⟩ := (owner_setRange hown z aid').1 ⟨mb, hr⟩
  exact h f hf p hp aid' ha z mb' hr'

end SetRange

/-- **A copy keeps `PtrBytesOk`.** `hV` is `memcpy_okV`/`memmove_okV`'s description of `σ'`: a byte
in the destination range is the old byte at the source, owned by `said`, which is mapped. -/
theorem ptrBytesOk_copy {wild : Bool} {μ : MemMap} {σ σ' : VState} (h : PtrBytesOk μ σ wild)
    (da sa : Z) (daid said : N) (sb : BlockId) (sbase : Z)
    (hsι : μ.ι.blockOf said = some (sb, sbase)) (n : Nat)
    (hV : ∀ x mb o, read_byte_raw_mem (memV σ') x = some (mb, o) →
      (da.toInt ≤ x.toInt ∧ x.toInt < da.toInt + n ∧ o = some daid ∧
        read_byte_raw_mem (memV σ) (Z.ofInt (sa.toInt + ((x.toInt - da.toInt).toNat : Nat)))
          = some (mb, some said)) ∨
      (¬ (da.toInt ≤ x.toInt ∧ x.toInt < da.toInt + n) ∧ read_byte_raw_mem (memV σ) x = some (mb, o))) :
    PtrBytesOk μ σ' wild := by
  cases wild <;>
  · intro x p i aid e hx he
    rcases hV x _ _ hx with ⟨-, -, -, hs⟩ | ⟨-, hs⟩
    · exact h _ p i said _ hs hsι
    · exact h x p i aid e hs he

/-! ## 2. LLVM2Lean: a write inside the destination block -/

/-- **A write of bytes inside a block keeps `FragsIn`.** -/
theorem fragsIn_copy {m : Mem} (h : FragsIn m) {db : BlockId} {off : Nat}
    {lbs : List LLVM2Lean.IR.Byte} {kd : LLVM2Lean.IR.BlockMeta} (hkd : m.meta? db = some kd)
    (hsz : off + lbs.length ≤ kd.size) : FragsIn (m.writeBytes db off lbs) := by
  intro b k o q j as hk hby
  rw [LLVM2Lean.IR.Mem.meta?_writeBytes] at hk
  rw [LLVM2Lean.IR.Mem.byteAt_writeBytes] at hby
  split at hby
  · rename_i hr
    obtain ⟨rfl, -, h2⟩ := hr
    rw [hkd] at hk
    cases hk
    omega
  · exact h b k o q j as hk hby

/-- LLVM2Lean's successful `memcpy` (`memcpy_okL`) with the destination's write check:
the written range lies inside the destination block. -/
theorem memcpy_okLD {m m' : Mem} {D S : LLVM2Lean.IR.Ptr} {n : Nat}
    (h : Mem.memcpy m (.val D) (.val S) n = .ok m') :
    m' = m ∨ ∃ ks kd, m.meta? D.blk = some kd ∧ D.off.toNat + n ≤ kd.size ∧
      m' = m.writeBytes D.blk D.off.toNat (m.bytesOf ks S n) := by
  by_cases h0 : n = 0
  · unfold Mem.memcpy at h; simp only [h0, ↓reduceIte] at h; cases h; exact .inl rfl
  · obtain ⟨ks, kd, -, hd, -, -, rfl⟩ := LLVM2Lean.IR.Mem.memcpy_eq_ok h h0
    obtain ⟨-, hkd, -, -, -, hsz, -⟩ := LLVM2Lean.IR.Mem.check_eq_ok_iff.mp hd
    exact .inr ⟨ks, kd, hkd, hsz, rfl⟩

/-- LLVM2Lean's successful `memmove` (`memmove_okL`) with the destination's write check. -/
theorem memmove_okLD {m m' : Mem} {D S : LLVM2Lean.IR.Ptr} {n : Nat}
    (h : Mem.memmove m (.val D) (.val S) n = .ok m') :
    m' = m ∨ ∃ ks kd, m.meta? D.blk = some kd ∧ D.off.toNat + n ≤ kd.size ∧
      m' = m.writeBytes D.blk D.off.toNat (m.bytesOf ks S n) := by
  by_cases h0 : n = 0
  · unfold Mem.memmove at h; simp only [h0, ↓reduceIte] at h; cases h; exact .inl rfl
  · obtain ⟨ks, kd, -, hd, rfl⟩ := LLVM2Lean.IR.Mem.memmove_eq_ok h h0
    obtain ⟨-, hkd, -, -, -, hsz, -⟩ := LLVM2Lean.IR.Mem.check_eq_ok_iff.mp hd
    exact .inr ⟨ks, kd, hkd, hsz, rfl⟩

/-- The LLVM2Lean side of a copy: unchanged, or a write inside one block. -/
def CopyL (m m' : Mem) : Prop :=
  m' = m ∨ ∃ (db : BlockId) (off : Nat) (lbs : List LLVM2Lean.IR.Byte) (kd : LLVM2Lean.IR.BlockMeta),
    m.meta? db = some kd ∧ off + lbs.length ≤ kd.size ∧ m' = m.writeBytes db off lbs

theorem CopyL.metaSame {m m' : Mem} (h : CopyL m m') : MetaSame m m' := by
  rcases h with rfl | ⟨db, off, lbs, kd, -, -, rfl⟩
  · exact fun _ => rfl
  · exact fun b => LLVM2Lean.IR.Mem.meta?_writeBytes _ _ _ _ b

theorem CopyL.frames {m m' : Mem} (h : CopyL m m') : m'.frames = m.frames := by
  rcases h with rfl | ⟨db, off, lbs, kd, -, -, rfl⟩
  · rfl
  · exact LLVM2Lean.IR.Mem.frames_writeBytes _ _ _ _

theorem CopyL.fragsIn {m m' : Mem} (h : CopyL m m') (hf : FragsIn m) : FragsIn m' := by
  rcases h with rfl | ⟨db, off, lbs, kd, hkd, hsz, rfl⟩
  · exact hf
  · exact fragsIn_copy hf hkd hsz

theorem copyL_memcpy {m m' : Mem} {D S : LLVM2Lean.IR.Ptr} {n : Nat}
    (h : Mem.memcpy m (.val D) (.val S) n = .ok m') : CopyL m m' := by
  rcases memcpy_okLD h with rfl | ⟨ks, kd, hkd, hsz, rfl⟩
  · exact .inl rfl
  · exact .inr ⟨_, _, _, kd, hkd, by rw [length_bytesOf]; exact hsz, rfl⟩

theorem copyL_memmove {m m' : Mem} {D S : LLVM2Lean.IR.Ptr} {n : Nat}
    (h : Mem.memmove m (.val D) (.val S) n = .ok m') : CopyL m m' := by
  rcases memmove_okLD h with rfl | ⟨ks, kd, hkd, hsz, rfl⟩
  · exact .inl rfl
  · exact .inr ⟨_, _, _, kd, hkd, by rw [length_bytesOf]; exact hsz, rfl⟩

/-! ## 3. `MemF6` after a copy -/

/-- **The common part of `memcpy` and `memmove` at F6.** Vellvm writes `bs` over addresses of
`daid` (`write_shape`), each new byte in the range being the old byte at the source (`hV`); LLVM2Lean
writes inside one block (`CopyL`); `MemInv` holds after the step (`MemInv.memcpy`/`memmove`). No
premise on the source bytes. -/
theorem MemF6.copy {wild : Bool} {Ad : Equiv.Bridge.PtrMap → LLVM2Lean.IR.Mem → Prop} {E : N → Prop}
    {New : N → Z → LLVM2Lean.IR.BlockMeta → Prop} [Equiv.Whole.RelF6.AdCarry Ad E New]
    {μ : MemMap} {σ σ' : VState} {m m' : Mem} (hM : MemF6 μ σ m wild Ad)
    (hI : MemInv μ σ' m')
    (da sa : Z) (daid said : N) (sb : BlockId) (sbase : Z)
    (hsι : μ.ι.blockOf said = some (sb, sbase)) (n : Nat) (bs : List memory_byte)
    (hown : ∀ i < bs.length, OwnedAt (memV σ) daid (Z.ofInt (da.toInt + i)))
    (hσ : σ' = VState.setMem σ (setRange (memV σ) daid da.toInt bs))
    (hV : ∀ x mb o, read_byte_raw_mem (memV σ') x = some (mb, o) →
      (da.toInt ≤ x.toInt ∧ x.toInt < da.toInt + n ∧ o = some daid ∧
        read_byte_raw_mem (memV σ) (Z.ofInt (sa.toInt + ((x.toInt - da.toInt).toNat : Nat)))
          = some (mb, some said)) ∨
      (¬ (da.toInt ≤ x.toInt ∧ x.toInt < da.toInt + n) ∧ read_byte_raw_mem (memV σ) x = some (mb, o)))
    (hL : CopyL m m') (hF : PtrBytesFrag μ σ' m' wild) : MemF6 μ σ' m' wild Ad := by
  have hms := hL.metaSame
  have hfr := hL.frames
  have hback : ∀ b k, m'.meta? b = some k → m.meta? b = some k := fun b k hk => by
    rw [← hms b]; exact hk
  refine
    { inv := hI
      sb := hM.sb.of_metaSame hms
      nc := hM.nc.of_metaSame hms
      lock := ⟨ptrBytesOk_copy hM.lock.1 da sa daid said sb sbase hsι n hV, hL.fragsIn hM.lock.2.1, hF⟩
      vab := ⟨fun aid b base k hb hk => hM.vab.base aid b base k hb (hback b k hk), ?_⟩
      padG := fun b o hp => by
        obtain ⟨k, hk, hs⟩ := hM.padG b o hp
        exact ⟨k, by rw [hms b]; exact hk, hs⟩
      addr := AdCarry.of_addr hM.addr fun b k' hk' => ⟨k', hback b k' hk', rfl, rfl⟩
      place := hM.place.of_fixed fun b k' hk' => ⟨k', (hms b) ▸ hk', rfl, id⟩
      glue := ⟨Equiv.Whole.GlueF6NullBlk.nullBlk_of_meta hM.glue.1 (hms 0),
        hM.glue.2.fixedKept hM.inv.rel.mapped fun b k hk => ⟨k, (hms b).trans hk, rfl⟩⟩
      heap := hM.heap.congr hms
      stackSz := hM.stackSz.congr hms
      live := ?_
      owned := fun b k hk hs hl => by
        obtain ⟨fr, hf, hb⟩ := hM.owned b k (hback b k hk) hs hl
        exact ⟨fr, by rw [hfr]; exact hf, hb⟩
      vcover := ?_ }
  · subst hσ
    exact none_setRange hown _ hM.vab.zero
  · intro aid b base hb
    subst hσ
    rw [vlive_setRange hown aid, hM.live aid b base hb, hms b]
  · subst hσ
    exact vcover_setRange hM.vcover hown

/-- `PtrBytesFrag` over the same LLVM2Lean memory when every Vellvm pointer byte after the step was
there before (a write of no pointer byte, or an empty copy). -/
theorem ptrBytesFrag_of_old {wild : Bool} {μ : MemMap} {σ σ' : VState} {m : Mem}
    (h : PtrBytesFrag μ σ m wild)
    (hold : ∀ x p i o, read_byte_raw_mem (memV σ') x = some (.BYTE_Pointer p i, o) →
      read_byte_raw_mem (memV σ) x = some (.BYTE_Pointer p i, o)) : PtrBytesFrag μ σ' m wild := by
  cases wild
  · exact fun x p i aid b base k hr => h x p i aid b base k (hold x p i _ hr)
  · exact fun x p i aid b base k hr => h x p i aid b base k (hold x p i _ hr)

/-- `PtrBytesOk` when every Vellvm pointer byte after the step was there before. -/
theorem ptrBytesOk_of_old {wild : Bool} {μ : MemMap} {σ σ' : VState} (h : PtrBytesOk μ σ wild)
    (hold : ∀ x p i o, read_byte_raw_mem (memV σ') x = some (.BYTE_Pointer p i, o) →
      read_byte_raw_mem (memV σ) x = some (.BYTE_Pointer p i, o)) : PtrBytesOk μ σ' wild := by
  cases wild
  · exact fun x p i aid e hx he => h x p i aid e (hold x p i _ hx) he
  · exact fun x p i aid e hx he => h x p i aid e (hold x p i _ hx) he

/-- **`PtrBytesFrag` after a copy** (`PtrBytesFrag.copy_core` with the empty copy split off): the
source block is not `dead` when `n > 0` (`hsd`, the source's `AccessOk.notDead`). -/
theorem ptrBytesFrag_copy {wild : Bool} {Ad : Equiv.Bridge.PtrMap → LLVM2Lean.IR.Mem → Prop}
    {μ : MemMap} {σ σ' : VState} {m m' : Mem}
    (hM : MemF6 μ σ m wild Ad)
    (da : Z) (daid : N) (db : BlockId) (dbase : Z)
    (hdι : μ.ι.blockOf daid = some (db, dbase)) (hdlo : dbase.toInt ≤ da.toInt)
    (hdoff : da.toInt - dbase.toInt < 2 ^ 64)
    (sa : Z) (said : N) (sb : BlockId) (sbase : Z)
    (hsι : μ.ι.blockOf said = some (sb, sbase)) (hslo : sbase.toInt ≤ sa.toInt)
    (hsoff : sa.toInt - sbase.toInt < 2 ^ 64) (n : Nat)
    (hV : ∀ x mb o, read_byte_raw_mem (memV σ') x = some (mb, o) →
      (da.toInt ≤ x.toInt ∧ x.toInt < da.toInt + n ∧ o = some daid ∧
        read_byte_raw_mem (memV σ) (Z.ofInt (sa.toInt + ((x.toInt - da.toInt).toNat : Nat)))
          = some (mb, some said)) ∨
      (¬ (da.toInt ≤ x.toInt ∧ x.toInt < da.toInt + n) ∧ read_byte_raw_mem (memV σ) x = some (mb, o)))
    (hsd : 0 < n → ∀ ks, m.meta? sb = some ks → ks.live ≠ .dead)
    (hL : (n = 0 ∧ m' = m) ∨ ∃ ks, m.meta? sb = some ks ∧ ks.live ≠ .freed ∧
      m' = m.writeBytes db (blockPtr db da dbase).off.toNat
        (m.bytesOf ks (blockPtr sb sa sbase) n)) :
    PtrBytesFrag μ σ' m' wild := by
  by_cases h0 : n = 0
  · rcases hL with ⟨-, rfl⟩ | ⟨ks, -, -, rfl⟩
    · refine ptrBytesFrag_of_old hM.lock.2.2 fun x p i o hr => ?_
      rcases hV x _ _ hr with ⟨h1, h2, -⟩ | ⟨-, h⟩
      · omega
      · exact h
    · subst h0
      have hnil : m.bytesOf ks (blockPtr sb sa sbase) 0 = [] :=
        List.eq_nil_of_length_eq_zero (length_bytesOf _ _ _ _)
      rw [hnil]
      have hw : m.writeBytes db (blockPtr db da dbase).off.toNat [] = m := by
        simp only [LLVM2Lean.IR.Mem.writeBytes, LLVM2Lean.IR.Mem.writeList]
      rw [hw]
      refine ptrBytesFrag_of_old hM.lock.2.2 fun x p i o hr => ?_
      rcases hV x _ _ hr with ⟨h1, h2, -⟩ | ⟨-, h⟩
      · omega
      · exact h
  · cases wild
    · exact hM.lock.2.2.copy_core hM.inv.rel da daid db dbase hdι hdlo hdoff sa said sb sbase hsι hslo
        hsoff n hV (hsd (by omega)) hL
    · exact hM.lock.2.2.copy_coreW hM.inv.rel da daid db dbase hdι hdlo hdoff sa said sb sbase hsι hslo
        hsoff n hV (hsd (by omega)) hL

/-- **`MemF6` after `memcpy`** (successful on both sides), with no premise on the source. -/
theorem MemF6.memcpy {Ad E New} [Equiv.Whole.RelF6.AdCarry Ad E New] {wild : Bool} {μ : MemMap} {σ σ' : VState} {m m' : Mem}
    (hM : MemF6 μ σ m wild Ad)
    (hI : MemInv μ σ' m')
    (da : Z) (daid : N) (db : BlockId) (dbase : Z)
    (hdι : μ.ι.blockOf daid = some (db, dbase)) (hdlo : dbase.toInt ≤ da.toInt)
    (hdoff : da.toInt - dbase.toInt < 2 ^ 64)
    (sa : Z) (said : N) (sb : BlockId) (sbase : Z) (hsι : μ.ι.blockOf said = some (sb, sbase))
    (hslo : sbase.toInt ≤ sa.toInt) (hsoff : sa.toInt - sbase.toInt < 2 ^ 64)
    (lsz : positive) (len : Vellvm.Numeric.Integers.bit_int lsz) (vsz : positive)
    (vol : Vellvm.Numeric.Integers.bit_int vsz) (n : Nat)
    (hn : n = (Vellvm.Numeric.Integers.unsigned lsz len).toInt.toNat) {u : Unit}
    (hr : runMemE (handle_memcpy [.DVALUE_Pointer (da, some [daid]), .DVALUE_Pointer (sa, some [said]),
      .DVALUE_I lsz len, .DVALUE_I vsz vol]) σ = .raise_ret (σ', u))
    (hsd : 0 < n → ∀ ks, m.meta? sb = some ks → ks.live ≠ .dead)
    (hL : Mem.memcpy m (.val (blockPtr db da dbase)) (.val (blockPtr sb sa sbase)) n = .ok m') :
    MemF6 μ σ' m' wild Ad := by
  obtain ⟨bs, hw⟩ := runMemE_memcpy_write hM.inv.rel da sa daid said lsz len vsz vol hr
  obtain ⟨hown, hσ⟩ := write_shape hM.inv.rel da daid bs hw
  have hV := memcpy_okV hM.inv.rel da sa daid said lsz len vsz vol n hn hr
  exact MemF6.copy hM hI da sa daid said sb sbase hsι n bs hown hσ hV (copyL_memcpy hL)
    (ptrBytesFrag_copy hM da daid db dbase hdι hdlo hdoff sa said sb sbase hsι hslo hsoff n hV hsd
      (memcpy_okL hL))

/-- **`MemF6` after `memmove`** (successful on both sides), with no premise on the source. -/
theorem MemF6.memmove {Ad E New} [Equiv.Whole.RelF6.AdCarry Ad E New] {wild : Bool} {μ : MemMap} {σ σ' : VState} {m m' : Mem}
    (hM : MemF6 μ σ m wild Ad)
    (hI : MemInv μ σ' m')
    (da : Z) (daid : N) (db : BlockId) (dbase : Z)
    (hdι : μ.ι.blockOf daid = some (db, dbase)) (hdlo : dbase.toInt ≤ da.toInt)
    (hdoff : da.toInt - dbase.toInt < 2 ^ 64)
    (sa : Z) (said : N) (sb : BlockId) (sbase : Z) (hsι : μ.ι.blockOf said = some (sb, sbase))
    (hslo : sbase.toInt ≤ sa.toInt) (hsoff : sa.toInt - sbase.toInt < 2 ^ 64)
    (lsz : positive) (len : Vellvm.Numeric.Integers.bit_int lsz) (vsz : positive)
    (vol : Vellvm.Numeric.Integers.bit_int vsz) (n : Nat)
    (hn : n = (Vellvm.Numeric.Integers.unsigned lsz len).toInt.toNat) {u : Unit}
    (hr : runMemE (handle_memmove [.DVALUE_Pointer (da, some [daid]), .DVALUE_Pointer (sa, some [said]),
      .DVALUE_I lsz len, .DVALUE_I vsz vol]) σ = .raise_ret (σ', u))
    (hsd : 0 < n → ∀ ks, m.meta? sb = some ks → ks.live ≠ .dead)
    (hL : Mem.memmove m (.val (blockPtr db da dbase)) (.val (blockPtr sb sa sbase)) n = .ok m') :
    MemF6 μ σ' m' wild Ad := by
  obtain ⟨bs, hw⟩ := runMemE_memmove_write hM.inv.rel da sa daid said lsz len vsz vol hr
  obtain ⟨hown, hσ⟩ := write_shape hM.inv.rel da daid bs hw
  have hV := memmove_okV hM.inv.rel da sa daid said lsz len vsz vol n hn hr
  exact MemF6.copy hM hI da sa daid said sb sbase hsι n bs hown hσ hV (copyL_memmove hL)
    (ptrBytesFrag_copy hM da daid db dbase hdι hdlo hdoff sa said sb sbase hsι hslo hsoff n hV hsd
      (memmove_okL hL))

/-! ## 4. The per-instruction form -/

section Step
open LLVM2Lean LLVM2Lean.IR FVM
open Equiv.Sim.LocalsLive4 (LocalsLive4 GlobalsLive4 MetaKeep4)
open Vellvm.Semantics.Handlers.Local (local_env)
open Vellvm.Syntax.LLVMAst (local_id)

/-- After a copy on LLVM2Lean's side, `LocalsLive4` and `GlobalsLive4` are kept (no block record
and no frame changes; the address table is `s`'s). -/
theorem keep_copy {μ : MemMap} {m : Module} {genv} {ex : Option local_id} {l : local_env} {ρ : Env}
    {s : St} {m' : Mem} (hL : LocalsLive4 μ s.mem ex l ρ) (hG : GlobalsLive4 μ m genv s)
    (hc : CopyL s.mem m') :
    LocalsLive4 μ m' ex l ρ ∧ GlobalsLive4 μ m genv (s.setMem m') := by
  have hms := hc.metaSame
  refine ⟨hL.mono_kind (fun b k hk => ⟨k, by rw [hms b]; exact hk, rfl, fun _ => rfl⟩) hc.frames,
    hG.mono (MemMap.Le.refl μ) (MetaKeep4.of_eq fun b k hk => ?_) rfl⟩
  show m'.meta? b = some k
  rw [hms b]; exact hk

variable [Who]

/-- **F6's `llvm.memcpy` step.** `memcpyExec_agree`'s premises with `MemF6` for `MemInv` and no
premise on the source bytes: overlapping ranges are UB on both sides, otherwise `MemF6`,
`LocalsLive4` and `GlobalsLive4` hold at the new states. -/
theorem memcpy_step6 {Ad E New} [Equiv.Whole.RelF6.AdCarry Ad E New] {μ : MemMap} {σ : VState} {m : Module} {genv} {ex : Option local_id}
    {l : local_env} {ρ : Env} (gs) (s : St)
    (hM : MemF6 μ σ s.mem (Ad := Ad)) (hL : LocalsLive4 μ s.mem ex l ρ) (hG : GlobalsLive4 μ m genv s)
    (hpad : μ.PadOf gs)
    (da : Z) (daid : N) (db : BlockId) (dbase : Z)
    (hdι : μ.ι.blockOf daid = some (db, dbase)) (hdlo : dbase.toInt ≤ da.toInt)
    (hdoff : da.toInt - dbase.toInt < 2 ^ 64)
    (sa : Z) (said : N) (sb : BlockId) (sbase : Z)
    (hsι : μ.ι.blockOf said = some (sb, sbase)) (hslo : sbase.toInt ≤ sa.toInt)
    (hsoff : sa.toInt - sbase.toInt < 2 ^ 64)
    (lsz : positive) (len : Vellvm.Numeric.Integers.bit_int lsz) (vsz : positive)
    (vol : Vellvm.Numeric.Integers.bit_int vsz)
    (fty : FnTy) (w : Nat) (ta tb td : Ty) (hp : fty.params = [ta, tb, .int w, td])
    (nb : BitVec w) (hn : nb.toNat = (Vellvm.Numeric.Integers.unsigned lsz len).toInt.toNat)
    (hdacc : 0 < nb.toNat → AccessOk s.mem (blockPtr db da dbase) nb.toNat 1 (μ.size daid) true)
    (hsacc : 0 < nb.toNat → AccessOk s.mem (blockPtr sb sa sbase) nb.toNat 1 (μ.size said) false)
    (hnopad : ∀ i < nb.toNat, μ.pad sb ((blockPtr sb sa sbase).off.toNat + i) = false)
    (fp : FpCfg) (o : Orc) (hfree : s.accessFree = true) :
    ∃ r, (Intrinsic.exec .memcpy [.ptr (.val (blockPtr db da dbase)), .ptr (.val (blockPtr sb sa sbase)),
        .int w (.val nb), .int 1 (.val 0)] fty { bulkLimit := none, fp := fp } : M Val).run o s = memsetOut s r ∧
      MemResultRel.Strict (fun (σ', _) (_, m') =>
          MemF6 μ σ' m' (Ad := Ad) ∧ LocalsLive4 μ m' ex l ρ ∧ GlobalsLive4 μ m genv (s.setMem m'))
        (runMemE (handle_memcpy [.DVALUE_Pointer (da, some [daid]), .DVALUE_Pointer (sa, some [said]),
          .DVALUE_I lsz len, .DVALUE_I vsz vol]) σ) r := by
  refine ⟨_, copyExec_run .memcpy (.inl rfl) fty w ta tb td hp _ _ nb fp o s hfree, ?_⟩
  simp only [show (Intrinsic.memcpy = Intrinsic.memmove) = False from by simp, ite_false]
  exact (MemInv.memcpy μ gs σ s.mem hM.inv hpad da daid db dbase hdι hdlo hdoff sa said sb sbase hsι
    hslo hsoff lsz len vsz vol nb.toNat hn hdacc hsacc hnopad).imp fun ⟨σ', u⟩ ⟨_, m'⟩ hr hL' hI => by
      obtain ⟨_, hL'', he⟩ := except_map_ok hL'; cases he
      exact ⟨MemF6.memcpy hM hI da daid db dbase hdι hdlo hdoff sa said sb sbase hsι hslo hsoff lsz len
        vsz vol nb.toNat hn hr (fun hp => (hsacc hp).notDead) hL'',
        keep_copy hL hG (copyL_memcpy hL'')⟩

/-- **F6's `llvm.memmove` step.** As `memcpy_step6`; the ranges may overlap. -/
theorem memmove_step6 {Ad E New} [Equiv.Whole.RelF6.AdCarry Ad E New] {μ : MemMap} {σ : VState} {m : Module} {genv} {ex : Option local_id}
    {l : local_env} {ρ : Env} (s : St)
    (hM : MemF6 μ σ s.mem (Ad := Ad)) (hL : LocalsLive4 μ s.mem ex l ρ) (hG : GlobalsLive4 μ m genv s)
    (da : Z) (daid : N) (db : BlockId) (dbase : Z)
    (hdι : μ.ι.blockOf daid = some (db, dbase)) (hdlo : dbase.toInt ≤ da.toInt)
    (hdoff : da.toInt - dbase.toInt < 2 ^ 64)
    (sa : Z) (said : N) (sb : BlockId) (sbase : Z)
    (hsι : μ.ι.blockOf said = some (sb, sbase)) (hslo : sbase.toInt ≤ sa.toInt)
    (hsoff : sa.toInt - sbase.toInt < 2 ^ 64)
    (lsz : positive) (len : Vellvm.Numeric.Integers.bit_int lsz) (vsz : positive)
    (vol : Vellvm.Numeric.Integers.bit_int vsz)
    (fty : FnTy) (w : Nat) (ta tb td : Ty) (hp : fty.params = [ta, tb, .int w, td])
    (nb : BitVec w) (hn : nb.toNat = (Vellvm.Numeric.Integers.unsigned lsz len).toInt.toNat)
    (hdacc : 0 < nb.toNat → AccessOk s.mem (blockPtr db da dbase) nb.toNat 1 (μ.size daid) true)
    (hsacc : 0 < nb.toNat → AccessOk s.mem (blockPtr sb sa sbase) nb.toNat 1 (μ.size said) false)
    (hnopad : ∀ i < nb.toNat, μ.pad sb ((blockPtr sb sa sbase).off.toNat + i) = false)
    (fp : FpCfg) (o : Orc) (hfree : s.accessFree = true) :
    ∃ r, (Intrinsic.exec .memmove [.ptr (.val (blockPtr db da dbase)), .ptr (.val (blockPtr sb sa sbase)),
        .int w (.val nb), .int 1 (.val 0)] fty { bulkLimit := none, fp := fp } : M Val).run o s = memsetOut s r ∧
      MemResultRel.Strict (fun (σ', _) (_, m') =>
          MemF6 μ σ' m' (Ad := Ad) ∧ LocalsLive4 μ m' ex l ρ ∧ GlobalsLive4 μ m genv (s.setMem m'))
        (runMemE (handle_memmove [.DVALUE_Pointer (da, some [daid]), .DVALUE_Pointer (sa, some [said]),
          .DVALUE_I lsz len, .DVALUE_I vsz vol]) σ) r := by
  refine ⟨_, copyExec_run .memmove (.inr rfl) fty w ta tb td hp _ _ nb fp o s hfree, ?_⟩
  simp only [ite_true]
  exact (MemInv.memmove μ σ s.mem hM.inv da daid db dbase hdι hdlo hdoff sa said sb sbase hsι
    hslo hsoff lsz len vsz vol nb.toNat hn hdacc hsacc hnopad).imp fun ⟨σ', u⟩ ⟨_, m'⟩ hr hL' hI => by
      obtain ⟨_, hL'', he⟩ := except_map_ok hL'; cases he
      exact ⟨MemF6.memmove hM hI da daid db dbase hdι hdlo hdoff sa said sb sbase hsι hslo hsoff lsz len
        vsz vol nb.toNat hn hr (fun hp => (hsacc hp).notDead) hL'',
        keep_copy hL hG (copyL_memmove hL'')⟩

end Step

end Equiv.Sim.MemIntrF6Copy
