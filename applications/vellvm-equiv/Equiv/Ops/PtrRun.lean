import Equiv.Ops.MemLoad
import Equiv.Ops.VHeapPres

/-!
# Pointer runs are coherent

`load_agree_ptr` (`Equiv/Ops/MemLoad.lean`) takes `hrun : PtrRun (memV s) addr p`: Vellvm's eight
bytes at `addr` are the fragments `0..7` of one pointer `p`. `MemRel` alone does not give it: each
LLVM2Lean fragment `.frag q j` is related to *some* Vellvm `BYTE_Pointer p j` with `PtrRel p (.val q)`,
but two Vellvm pointers can be related to the same `q` (`PtrRel` is not injective), so the eight bytes
of one LLVM2Lean run could come from different Vellvm pointers.

`PtrFragCanon μ s m` closes that gap: every Vellvm pointer byte paired, through `MemRel`, with a
fragment of `q` holds the same Vellvm pointer. `PtrFragCanon.ptrRun` derives `PtrRun` from it for an
in-order run `q.frags 0`, which is the only case `load_agree_ptr` needs (a load of mixed fragments
is refused by LLVM2Lean, and a load with no fragments is `load_agree_scalar`'s).

Preservation is proved here for the heap operations: `malloc`, `free`, `memset`, `memcpy` and
`memmove` (`memcpy` and `memmove` share `PtrFragCanon.copy_core`).
-/

namespace Equiv.Ops
open Equiv.Bridge
open Vellvm.Semantics.Implementations.IPtrInfinite (IPZ IPZTheory)
open Vellvm.Semantics.Implementations.ParamsV (ParamsV)
open Vellvm.Semantics.Implementations.Memory
open Vellvm.Semantics.MemoryBytes (memory_byte)
open LLVM2Lean.IR (Mem)

attribute [local instance] IPZ IPZTheory MemoryModelPrimitivesV

/-- Vellvm's byte at `x` is a fragment of `p`, owned by an allocation whose block is alive in `m`,
and LLVM2Lean's byte at the same place is a fragment of `q`. -/
def FragAt (μ : MemMap) (s : VState) (m : Mem) (x : Z) (p : VPtr) (q : LLVM2Lean.IR.Ptr) : Prop :=
  ∃ (i : N) (aid : N) (b : LLVM2Lean.IR.BlockId) (base : Z) (k : LLVM2Lean.IR.BlockMeta)
    (j : Fin 8) (as : LLVM2Lean.IR.AddrSpace),
    read_byte_raw_mem (memV s) x = some (.BYTE_Pointer p i, some aid) ∧
    μ.ι.blockOf aid = some (b, base) ∧ m.meta? b = some k ∧ k.live = .alive ∧
    m.byteAt b (x.toInt - base.toInt).toNat = .frag q j as

/-- **The pointer-run invariant**: the fragments of one LLVM2Lean pointer are paired with fragments
of one Vellvm pointer. -/
def PtrFragCanon (μ : MemMap) (s : VState) (m : Mem) : Prop :=
  ∀ x1 x2 p1 p2 q, FragAt μ s m x1 p1 q → FragAt μ s m x2 p2 q → p1 = p2

/-- A cell whose LLVM2Lean byte is a fragment holds a Vellvm pointer byte of the same index. -/
theorem CellRel.frag {μ : MemMap} {b k o mb q j as}
    (h : CellRel μ b k o mb (.frag q j as)) :
    ∃ p i, mb = .BYTE_Pointer p i ∧ i.toNat = j.val ∧ PtrRel μ.ι p (.val q) := by
  rcases h with h | ⟨_, _, _, h⟩
  · cases h with
    | frag p q i hi hp => exact ⟨p, i, rfl, rfl, hp⟩
  · cases h

theorem frags_getElem (q : LLVM2Lean.IR.Ptr) (j : Nat) (hj : j < 8) :
    (q.frags 0)[j]? = some (.frag q ⟨j, hj⟩ 0) := by
  simp [LLVM2Lean.IR.Ptr.frags, hj]

theorem readBytes_getElem (m : Mem) (b o n j : Nat) (hj : j < n) :
    (m.readBytes b o n)[j]? = some (m.byteAt b (o + j)) := by
  simp [Mem.readBytes, hj]

/-- **`PtrRun` from the invariant**: an in-order run `q.frags 0` at offset `o` of an alive mapped
block gives Vellvm's eight bytes there as the run of one pointer. -/
theorem PtrFragCanon.ptrRun {μ : MemMap} {s : VState} {m : Mem} (hmem : MemRel μ s m)
    (hc : PtrFragCanon μ s m) {aid : N} {b : LLVM2Lean.IR.BlockId} {base : Z}
    {k : LLVM2Lean.IR.BlockMeta} {o : Nat} {q : LLVM2Lean.IR.Ptr}
    (hb : μ.ι.blockOf aid = some (b, base)) (hk : m.meta? b = some k) (hal : k.live = .alive)
    (hrd : m.readBytes b o 8 = q.frags 0) (hsz : o + 8 ≤ k.size) (hsz' : o + 8 ≤ μ.size aid) :
    ∃ p, PtrRun (memV s) (Z.ofInt (base.toInt + o)) p := by
  -- each of the eight places is a `FragAt` with index `j`
  have hat : ∀ j, j < 8 → ∃ p i, i.toNat = j ∧
      FragAt μ s m (Z.ofInt (base.toInt + (o + j : Nat))) p q ∧
      read_byte_raw_mem (memV s) (Z.ofInt (base.toInt + (o + j : Nat))) =
        some (.BYTE_Pointer p i, some aid) := by
    intro j hj
    obtain ⟨mb, hmb⟩ := hmem.bytesL aid b base k (o + j) hb hk hal (by omega)
    obtain ⟨aid', b', base', k', haid, hb', hk', -, -, hcell, -, -⟩ := hmem.bytesV' _ _ _ hmb (VOnly.not_mapped hb)
    cases haid
    rw [hb] at hb'; cases hb'
    rw [hk] at hk'; cases hk'
    have hoff : ((Z.ofInt (base.toInt + (o + j : Nat))).toInt - base.toInt).toNat = o + j := by
      rw [Z.toInt_ofInt]; omega
    have hcell := hcell hal
    simp only [hoff, show o + j < k.size from by omega, ↓reduceIte] at hcell
    have hbyte : m.byteAt b (o + j) = .frag q ⟨j, hj⟩ 0 := by
      have := readBytes_getElem m b o 8 j hj
      rw [hrd, frags_getElem q j hj] at this
      exact (Option.some.inj this).symm
    rw [hbyte] at hcell
    obtain ⟨p, i, rfl, hi, -⟩ := CellRel.frag hcell
    refine ⟨p, i, hi, ⟨i, aid, b, base, k, ⟨j, hj⟩, 0, hmb, hb, hk, hal, ?_⟩, hmb⟩
    rw [hoff, hbyte]
  obtain ⟨p0, -, -, h0, -⟩ := hat 0 (by omega)
  refine ⟨p0, fun j hj => ?_⟩
  obtain ⟨p, i, hi, hf, hrd'⟩ := hat j hj
  have hp : p = p0 := hc _ _ _ _ _ hf h0
  subst hp
  refine ⟨some aid, ?_⟩
  have hx : Z.ofInt ((Z.ofInt (base.toInt + o)).toInt + j) = Z.ofInt (base.toInt + (o + j : Nat)) := by
    rw [Z.toInt_ofInt]; congr 1; omega
  rw [hx, hrd', ← hi, Equiv.Bridge.Num.N_ofNat_toNat]

/-! ## Preservation

Each heap operation maps a `FragAt` of the new states back to a `FragAt` of the old states with the
same pair `(p, q)`, so the invariant transfers (`PtrFragCanon.of_back`). For `malloc`, `free` and
`memset`, the place is the same (`FragAt.back`: these operations write no pointer byte on either
side); for `memcpy`, a copied fragment maps back to its source. -/

/-- The invariant transfers along a map of `FragAt`s that keeps the pair `(p, q)`. -/
theorem PtrFragCanon.of_back {μ μ' : MemMap} {s s' : VState} {m m' : Mem}
    (hc : PtrFragCanon μ s m)
    (hb : ∀ x p q, FragAt μ' s' m' x p q → ∃ x', FragAt μ s m x' p q) : PtrFragCanon μ' s' m' := by
  intro x1 x2 p1 p2 q h1 h2
  obtain ⟨y1, g1⟩ := hb _ _ _ h1
  obtain ⟨y2, g2⟩ := hb _ _ _ h2
  exact hc _ _ _ _ _ g1 g2

/-- **The frame case**: an operation that writes no pointer byte on Vellvm's side (`hV`), no
fragment on LLVM2Lean's (`hF`), and makes no existing block alive (`hM`), with `μ` extended. -/
theorem FragAt.back {μ μ' : MemMap} {s s' : VState} {m m' : Mem} (hmem : MemRel μ s m)
    (hle : μ.Le μ')
    (hV : ∀ x p i o, read_byte_raw_mem (memV s') x = some (.BYTE_Pointer p i, o) →
      read_byte_raw_mem (memV s) x = some (.BYTE_Pointer p i, o))
    (hM : ∀ b k k', m.meta? b = some k → m'.meta? b = some k' → k'.live = .alive → k.live = .alive)
    (hF : ∀ b k o q j as, m.meta? b = some k → m'.byteAt b o = .frag q j as →
      m.byteAt b o = .frag q j as)
    {x p q} (h : FragAt μ' s' m' x p q) : FragAt μ s m x p q := by
  obtain ⟨i, aid, b, base, k', j, as, hr', hb', hk', hal', hby'⟩ := h
  have hr := hV _ _ _ _ hr'
  rcases hmem.bytesV _ _ _ hr with ⟨aid0, e0, hv⟩ | ⟨aid0, b0, base0, k0, e0, hb0, hk0, -⟩
  · cases e0; exact (VOnly.not_mapped hb' (hle.vo _ hv)).elim
  cases e0
  rw [hle.ι _ _ hb0] at hb'; cases hb'
  exact ⟨i, aid, b, base, k0, j, as, hr, hb0, hk0, hM _ _ _ hk0 hk' hal', hF _ _ _ _ _ _ hk0 hby'⟩

theorem PtrFragCanon.frame {μ μ' : MemMap} {s s' : VState} {m m' : Mem} (hmem : MemRel μ s m)
    (hc : PtrFragCanon μ s m) (hle : μ.Le μ')
    (hV : ∀ x p i o, read_byte_raw_mem (memV s') x = some (.BYTE_Pointer p i, o) →
      read_byte_raw_mem (memV s) x = some (.BYTE_Pointer p i, o))
    (hM : ∀ b k k', m.meta? b = some k → m'.meta? b = some k' → k'.live = .alive → k.live = .alive)
    (hF : ∀ b k o q j as, m.meta? b = some k → m'.byteAt b o = .frag q j as →
      m.byteAt b o = .frag q j as) : PtrFragCanon μ' s' m' :=
  hc.of_back fun x _ _ h => ⟨x, FragAt.back hmem hle hV hM hF h⟩

/-! ### `free` -/

/-- LLVM2Lean's successful `free` leaves the memory, or marks one block freed. -/
theorem free_ok_cases {m m' : Mem} {fam : LLVM2Lean.IR.Fam} {p : LLVM2Lean.IR.PPtr}
    (h : Mem.free m fam p = .ok m') : m' = m ∨ ∃ b, m' = m.setLive b .freed := by
  unfold Mem.free at h
  split at h
  · cases h
  · split at h
    · cases h; exact .inl rfl
    · cases h
  · rename_i q
    split at h
    · cases h; exact .inl rfl
    · split at h
      · cases h
      · split at h
        · cases h
        · split at h
          · cases h
          · split at h
            · cases h
            · cases h; exact .inr ⟨_, rfl⟩

/-- Vellvm's successful `free` leaves the state, or frees one heap root's bytes. -/
theorem free_okV {s s' : VState} {addr : Z} {pr} {u : Unit}
    (hr : runMemE (handle_free [.DVALUE_Pointer (addr, pr)]) s = .raise_ret (s', u)) :
    ∀ x v, read_byte_raw_mem (memV s') x = some v → read_byte_raw_mem (memV s) x = some v := by
  by_cases h0 : addr.toInt = 0
  · have : addr = (0 : Z) := Equiv.Bridge.Num.Z_toInt_inj (by rw [h0]; rfl)
    subst this
    have e : runMemE (handle_free [.DVALUE_Pointer ((0 : Z), pr)]) s = .raise_ret (s, ()) := rfl
    rw [e] at hr; cases hr
    exact fun _ _ h => h
  · cases hl : Vellvm.Utils.IntMaps.lookup addr (heapV s) with
    | none =>
      obtain ⟨e, he⟩ := runMemE_free_none s addr pr h0 hl
      rw [he] at hr; cases hr
    | some blk =>
      rw [runMemE_free_some s addr pr h0 blk hl] at hr
      cases hr
      intro x v hx
      have := read_free_frame_memory blk (memV s) x
      change read_byte_raw_mem (free_frame_memory blk (memV s)) x = some v at hx
      rw [this] at hx
      split at hx
      · cases hx
      · exact hx

/-- **`free` keeps the invariant.** -/
theorem PtrFragCanon.free {μ : MemMap} {s s' : VState} {m m' : Mem} (hmem : MemRel μ s m)
    (hc : PtrFragCanon μ s m) {addr : Z} {pr} {u : Unit}
    (hr : runMemE (handle_free [.DVALUE_Pointer (addr, pr)]) s = .raise_ret (s', u))
    {fam : LLVM2Lean.IR.Fam} {p : LLVM2Lean.IR.PPtr} (hL : Mem.free m fam p = .ok m') :
    PtrFragCanon μ s' m' := by
  refine hc.frame hmem (MemMap.Le.refl μ) (fun x _ _ _ h => free_okV hr x _ h) ?_ ?_
  · rcases free_ok_cases hL with rfl | ⟨b, rfl⟩
    · intro b k k' hk hk' hal; rw [hk] at hk'; cases hk'; exact hal
    · intro b' k k' hk hk' hal
      unfold Mem.setLive at hk'
      rw [LLVM2Lean.IR.Mem.meta?_modifyMeta] at hk'
      split at hk'
      · rw [hk] at hk'; cases hk'; simp at hal
      · rw [hk] at hk'; cases hk'; exact hal
  · rcases free_ok_cases hL with rfl | ⟨b, rfl⟩
    · exact fun _ _ _ _ _ _ _ h => h
    · exact fun _ _ _ _ _ _ _ h => h

/-! ### `malloc` -/

/-- **`malloc` keeps the invariant**, for any extension `μ'` of `μ` (`malloc_agree`'s): the new
Vellvm bytes are poison (`BYTE_Mixed`), the new LLVM2Lean block is fresh, contents unchanged. -/
theorem PtrFragCanon.malloc {μ μ' : MemMap} {s s' : VState} {m m' : Mem} (hmem : MemRel μ s m)
    (hc : PtrFragCanon μ s m) (hle : μ.Le μ') (hw : 0 < m.blocks.size)
    (sz : positive) (x : Vellvm.Numeric.Integers.bit_int sz) (al : N) {v : VPtr}
    (hr : runMemE (handle_malloc [.DVALUE_I sz x] al) s = .raise_ret (s', v))
    {fam : LLVM2Lean.IR.Fam} {size align c : Nat} {sc : Bool} {q : LLVM2Lean.IR.Ptr}
    (hL : m.malloc fam size align sc c = .ok (q, m')) : PtrFragCanon μ' s' m' := by
  rw [handle_malloc_I, runMemE_malloc_bytes] at hr
  cases hr
  refine hc.frame hmem hle (fun y p i o hy => ?_) ?_ ?_
  · rw [generate_num_poison_bytes_eq] at hy
    by_cases hin : ∃ j : Nat, j < (List.replicate (Z.to_N (Vellvm.Numeric.Integers.unsigned sz x)).toNat
        Vellvm.Semantics.MemoryBytes.poison_memory_byte).length ∧
        y = Z.ofInt ((Vellvm.Semantics.Handlers.Memory.next_key_with_alignment
          s.state_memory_stack.Memory_stack_memory al).toInt + j)
    · obtain ⟨j, hj, rfl⟩ := hin
      rw [read_allocHeap_in _ _ _ _ j hj] at hy
      simp [Vellvm.Semantics.MemoryBytes.poison_memory_byte] at hy
    · rw [read_allocHeap_out _ _ _ _ _ (fun j hj he => hin ⟨j, hj, he⟩)] at hy
      exact hy
  · by_cases hq : q = LLVM2Lean.IR.Ptr.null
    · subst hq
      have := LLVM2Lean.IR.Mem.malloc_null hL hw; subst this
      intro b k k' hk hk' hal; rw [hk] at hk'; cases hk'; exact hal
    · obtain ⟨-, hnone, -, hoth, -, -⟩ := LLVM2Lean.IR.Mem.malloc_fresh hL hq
      intro b k k' hk hk' hal
      have hne : b ≠ q.blk := by rintro rfl; rw [hnone] at hk; cases hk
      rw [hoth b hne, hk] at hk'; cases hk'; exact hal
  · by_cases hq : q = LLVM2Lean.IR.Ptr.null
    · subst hq
      have := LLVM2Lean.IR.Mem.malloc_null hL hw; subst this
      exact fun _ _ _ _ _ _ _ h => h
    · obtain ⟨-, -, -, -, -, hct⟩ := LLVM2Lean.IR.Mem.malloc_fresh hL hq
      intro b k o q' j as _ h
      simpa [Mem.byteAt, hct] using h

/-! ### `memset` -/

/-- Vellvm's successful `write_bytes` of bytes that are not pointer bytes keeps every pointer byte
and adds none. -/
theorem write_bytes_noPtr {μ : MemMap} {s s' : VState} {m : Mem} (hmem : MemRel μ s m)
    (a : Z) (aid : N) (bs : List memory_byte) {u : Unit}
    (hbs : ∀ b ∈ bs, ∀ p i, b ≠ .BYTE_Pointer p i)
    (hr : runMemE (write_bytes (a, some [aid]) bs) s = .raise_ret (s', u)) :
    ∀ x p i o, read_byte_raw_mem (memV s') x = some (.BYTE_Pointer p i, o) →
      read_byte_raw_mem (memV s) x = some (.BYTE_Pointer p i, o) := by
  by_cases hall : ∀ i < bs.length, OwnedAt (memV s) aid (Z.ofInt (a.toInt + i))
  · rw [runMemE_write_bytes s a aid bs hall] at hr
    cases hr
    intro x p i o hx
    change read_byte_raw_mem (setRange (memV s) aid a.toInt bs) x = _ at hx
    rw [find_setRange] at hx
    split at hx
    · rename_i h
      exact absurd (Prod.mk.inj (Option.some.inj hx)).1 (hbs _ (List.getElem_mem _) p i)
    · exact hx
  · obtain ⟨i, hi, hno⟩ : ∃ i < bs.length, ¬ OwnedAt (memV s) aid (Z.ofInt (a.toInt + i)) := by
      simpa using hall
    obtain ⟨e, he⟩ := runMemE_write_bytes_ub s a aid bs
      (fun i _ => hmem.owned_or_not aid _) ⟨i, hi, (hmem.owned_or_not aid _).resolve_left hno⟩
    rw [he] at hr; cases hr

/-- LLVM2Lean's successful `memset` writes only non-fragment bytes, and keeps every block's
metadata. -/
theorem writeBytes_noFrag (m : Mem) (b0 : LLVM2Lean.IR.BlockId) (o0 : Nat) (bs : List LLVM2Lean.IR.Byte)
    (hbs : ∀ x ∈ bs, ∀ q j as, x ≠ .frag q j as) (b o q j as)
    (h : (m.writeBytes b0 o0 bs).byteAt b o = .frag q j as) : m.byteAt b o = .frag q j as := by
  rw [LLVM2Lean.IR.Mem.byteAt_writeBytes] at h
  split at h
  · exact absurd h (hbs _ (List.getElem_mem _) q j as)
  · exact h

theorem memset_ok {m m' : Mem} {dst : LLVM2Lean.IR.PPtr} {v : LLVM2Lean.IR.PVal 8} {len : Nat}
    (h : Mem.memset m dst v len = .ok m') :
    (∀ b, m'.meta? b = m.meta? b) ∧
      ∀ b o q j as, m'.byteAt b o = .frag q j as → m.byteAt b o = .frag q j as := by
  unfold Mem.memset at h
  by_cases h0 : len = 0
  · simp only [h0, ite_true] at h; cases h; exact ⟨fun _ => rfl, fun _ _ _ _ _ h => h⟩
  · simp only [h0, ite_false, bind, Except.bind, pure, Except.pure] at h
    cases hd : LLVM2Lean.IR.Mem.deref dst len 1 with
    | error e => rw [hd] at h; cases h
    | ok d =>
      rw [hd] at h
      simp only at h
      cases hk : m.check d len 1 .write with
      | error e => rw [hk] at h; cases h
      | ok k =>
        rw [hk] at h
        cases h
        refine ⟨fun _ => rfl, writeBytes_noFrag m _ _ _ ?_⟩
        intro x hx q j as
        rw [List.eq_of_mem_replicate hx]
        cases v <;> exact fun h => by cases h

theorem PtrFragCanon.memset_core {μ : MemMap} {s s' : VState} {m m' : Mem} (hmem : MemRel μ s m)
    (hc : PtrFragCanon μ s m) (a : Z) (aid : N) (bs : List memory_byte) {u : Unit}
    (hbs : ∀ b ∈ bs, ∀ p i, b ≠ .BYTE_Pointer p i)
    (hr : runMemE (write_bytes (a, some [aid]) bs) s = .raise_ret (s', u))
    {dst : LLVM2Lean.IR.PPtr} {v : LLVM2Lean.IR.PVal 8} {len : Nat}
    (hL : Mem.memset m dst v len = .ok m') : PtrFragCanon μ s' m' := by
  obtain ⟨hmeta, hfr⟩ := memset_ok hL
  refine hc.frame hmem (MemMap.Le.refl μ) (write_bytes_noPtr hmem a aid bs hbs hr) ?_ ?_
  · intro b k k' hk hk' hal; rw [hmeta, hk] at hk'; cases hk'; exact hal
  · exact fun b _ o q j as _ h => hfr b o q j as h

/-- **`memset` with an `i8` fill value keeps the invariant.** -/
theorem PtrFragCanon.memset_i8 {μ : MemMap} {s s' : VState} {m m' : Mem} (hmem : MemRel μ s m)
    (hc : PtrFragCanon μ s m) (addr : Z) (aid : N) (x : Vellvm.Numeric.Integers.bit_int 8)
    (lsz : positive) (len : Vellvm.Numeric.Integers.bit_int lsz) (vsz : positive)
    (vol : Vellvm.Numeric.Integers.bit_int vsz) {u : Unit}
    (hr : runMemE (handle_memset [.DVALUE_Pointer (addr, some [aid]), .DVALUE_I 8 x,
      .DVALUE_I lsz len, .DVALUE_I vsz vol]) s = .raise_ret (s', u))
    {dst : LLVM2Lean.IR.PPtr} {v : LLVM2Lean.IR.PVal 8} {n : Nat}
    (hL : Mem.memset m dst v n = .ok m') : PtrFragCanon μ s' m' := by
  rw [runMemE_memset_i8] at hr
  exact hc.memset_core hmem _ _ _ (fun b hb p i => by
    rw [List.eq_of_mem_replicate hb]; exact fun h => by cases h) hr hL

/-- **`memset` with a poison fill value keeps the invariant.** -/
theorem PtrFragCanon.memset_poison {μ : MemMap} {s s' : VState} {m m' : Mem} (hmem : MemRel μ s m)
    (hc : PtrFragCanon μ s m) (addr : Z) (aid : N)
    (lsz : positive) (len : Vellvm.Numeric.Integers.bit_int lsz) (vsz : positive)
    (vol : Vellvm.Numeric.Integers.bit_int vsz) {u : Unit}
    (hr : runMemE (handle_memset [.DVALUE_Pointer (addr, some [aid]), .DVALUE_Poison,
      .DVALUE_I lsz len, .DVALUE_I vsz vol]) s = .raise_ret (s', u))
    {dst : LLVM2Lean.IR.PPtr} {v : LLVM2Lean.IR.PVal 8} {n : Nat}
    (hL : Mem.memset m dst v n = .ok m') : PtrFragCanon μ s' m' := by
  rw [runMemE_memset_poison] at hr
  exact hc.memset_core hmem _ _ _ (fun b hb p i => by
    rw [List.eq_of_mem_replicate hb]; exact fun h => by cases h) hr hL

/-! ### `memcpy` -/

/-- Vellvm's successful read of `n` bytes at `sa` followed by their write at `da` (the body of both
`memcpy` and `memmove`): a byte in the destination range is `daid`'s and holds the source byte at
the same distance in the *old* state; every other byte is unchanged. -/
theorem readWrite_okV {μ : MemMap} {s s' : VState} {m : Mem} (hmem : MemRel μ s m)
    (da sa : Z) (daid said : N)
    (n : Nat) {u : Unit}
    (hr : runMemE (Vellvm.Semantics.Interfaces.Memory.memS_bind
      (read_bytes (sa, some [said]) (N.ofNat n)) (write_bytes (da, some [daid]))) s = .raise_ret (s', u)) :
    ∀ x mb o, read_byte_raw_mem (memV s') x = some (mb, o) →
      (da.toInt ≤ x.toInt ∧ x.toInt < da.toInt + n ∧ o = some daid ∧
        read_byte_raw_mem (memV s) (Z.ofInt (sa.toInt + ((x.toInt - da.toInt).toNat : Nat)))
          = some (mb, some said)) ∨
      (¬ (da.toInt ≤ x.toInt ∧ x.toInt < da.toInt + n) ∧ read_byte_raw_mem (memV s) x = some (mb, o)) := by
  have hNL : (N.ofNat n).toNat = n := Equiv.Bridge.Num.N_toNat_ofNat n
  rw [runMemE_bind] at hr
  by_cases hall : ∀ i < (N.ofNat n).toNat, OwnedAt (memV s) said (Z.ofInt (sa.toInt + i))
  · obtain ⟨vbs, hl, hv, hrd⟩ := runMemE_read_bytes s sa said _ hall
    rw [hrd] at hr
    change runMemE (write_bytes (da, some [daid]) vbs) s = _ at hr
    rw [hNL] at hl
    by_cases hall2 : ∀ i < vbs.length, OwnedAt (memV s) daid (Z.ofInt (da.toInt + i))
    · rw [runMemE_write_bytes s da daid vbs hall2] at hr
      cases hr
      intro x mb o hx
      change read_byte_raw_mem (setRange (memV s) daid da.toInt vbs) x = _ at hx
      rw [find_setRange] at hx
      split at hx
      · rename_i h
        cases hx
        left
        refine ⟨h.1, by omega, rfl, ?_⟩
        have := hv (x.toInt - da.toInt).toNat (by rw [hNL]; omega)
        exact this
      · right
        exact ⟨by omega, hx⟩
    · obtain ⟨i, hi, hno⟩ : ∃ i < vbs.length, ¬ OwnedAt (memV s) daid (Z.ofInt (da.toInt + i)) := by
        simpa using hall2
      obtain ⟨e, he⟩ := runMemE_write_bytes_ub s da daid vbs
        (fun i _ => hmem.owned_or_not daid _) ⟨i, hi, (hmem.owned_or_not daid _).resolve_left hno⟩
      rw [he] at hr; cases hr
  · obtain ⟨i, hi, hno⟩ : ∃ i < (N.ofNat n).toNat,
        ¬ OwnedAt (memV s) said (Z.ofInt (sa.toInt + i)) := by simpa using hall
    obtain ⟨e, he⟩ := runMemE_read_bytes_ub s sa said _
      (fun i _ => hmem.owned_or_not said _) ⟨i, hi, (hmem.owned_or_not said _).resolve_left hno⟩
    rw [he] at hr; cases hr

/-- Vellvm's successful `memcpy` of `n` bytes from `sa` (allocation `said`) to `da` (allocation
`daid`): a byte in the destination range is `daid`'s and holds the source byte at the same distance;
every other byte is unchanged. -/
theorem memcpy_okV {μ : MemMap} {s s' : VState} {m : Mem} (hmem : MemRel μ s m)
    (da sa : Z) (daid said : N)
    (lsz : positive) (len : Vellvm.Numeric.Integers.bit_int lsz) (vsz : positive)
    (vol : Vellvm.Numeric.Integers.bit_int vsz) (n : Nat)
    (hn : n = (Vellvm.Numeric.Integers.unsigned lsz len).toInt.toNat) {u : Unit}
    (hr : runMemE (handle_memcpy [.DVALUE_Pointer (da, some [daid]), .DVALUE_Pointer (sa, some [said]),
      .DVALUE_I lsz len, .DVALUE_I vsz vol]) s = .raise_ret (s', u)) :
    ∀ x mb o, read_byte_raw_mem (memV s') x = some (mb, o) →
      (da.toInt ≤ x.toInt ∧ x.toInt < da.toInt + n ∧ o = some daid ∧
        read_byte_raw_mem (memV s) (Z.ofInt (sa.toInt + ((x.toInt - da.toInt).toNat : Nat)))
          = some (mb, some said)) ∨
      (¬ (da.toInt ≤ x.toInt ∧ x.toInt < da.toInt + n) ∧ read_byte_raw_mem (memV s) x = some (mb, o)) := by
  have hM := runMemE_memcpy s da sa (some [daid]) (some [said]) lsz len vsz vol n hn
  by_cases hc : da.toInt = sa.toInt ∨ ¬ (da.toInt ≤ sa.toInt + n - 1 ∧ sa.toInt ≤ da.toInt + n - 1)
  · rw [hM.1 hc] at hr
    exact readWrite_okV hmem da sa daid said n hr
  · obtain ⟨e, he⟩ := hM.2 hc
    rw [he] at hr; cases hr

/-- Vellvm's `handle_memmove` on two pointers and integer arguments is `read_bytes` then
`write_bytes`, with no overlap condition (`memmove`, Memory.lean:261). -/
theorem runMemE_memmove (s : VState) (da sa : Z) (dpr spr)
    (lsz : positive) (len : Vellvm.Numeric.Integers.bit_int lsz) (vsz : positive)
    (vol : Vellvm.Numeric.Integers.bit_int vsz) (L : Nat)
    (hL : L = (Vellvm.Numeric.Integers.unsigned lsz len).toInt.toNat) :
    runMemE (handle_memmove [.DVALUE_Pointer (da, dpr), .DVALUE_Pointer (sa, spr),
        .DVALUE_I lsz len, .DVALUE_I vsz vol]) s =
      runMemE (Vellvm.Semantics.Interfaces.Memory.memS_bind
        (read_bytes (sa, spr) (N.ofNat L)) (write_bytes (da, dpr))) s := by
  have hN : Z.to_N (Vellvm.Numeric.Integers.unsigned lsz len) = N.ofNat L := by
    apply Equiv.Bridge.Num.N_toNat_inj; rw [Equiv.Bridge.Num.Z_to_N_toNat, Equiv.Bridge.Num.N_toNat_ofNat, hL]
  rw [← hN]; rfl

/-- Vellvm's successful `memmove`: as `memcpy_okV`, the ranges being allowed to overlap. -/
theorem memmove_okV {μ : MemMap} {s s' : VState} {m : Mem} (hmem : MemRel μ s m)
    (da sa : Z) (daid said : N)
    (lsz : positive) (len : Vellvm.Numeric.Integers.bit_int lsz) (vsz : positive)
    (vol : Vellvm.Numeric.Integers.bit_int vsz) (n : Nat)
    (hn : n = (Vellvm.Numeric.Integers.unsigned lsz len).toInt.toNat) {u : Unit}
    (hr : runMemE (handle_memmove [.DVALUE_Pointer (da, some [daid]), .DVALUE_Pointer (sa, some [said]),
      .DVALUE_I lsz len, .DVALUE_I vsz vol]) s = .raise_ret (s', u)) :
    ∀ x mb o, read_byte_raw_mem (memV s') x = some (mb, o) →
      (da.toInt ≤ x.toInt ∧ x.toInt < da.toInt + n ∧ o = some daid ∧
        read_byte_raw_mem (memV s) (Z.ofInt (sa.toInt + ((x.toInt - da.toInt).toNat : Nat)))
          = some (mb, some said)) ∨
      (¬ (da.toInt ≤ x.toInt ∧ x.toInt < da.toInt + n) ∧ read_byte_raw_mem (memV s) x = some (mb, o)) := by
  rw [runMemE_memmove s da sa (some [daid]) (some [said]) lsz len vsz vol n hn] at hr
  exact readWrite_okV hmem da sa daid said n hr

/-- LLVM2Lean's successful `memcpy`: nothing for a zero length, otherwise the write of the source's
bytes (`bytesOf`, poison for a dead source) at the destination, the source block being present and
not freed. -/
theorem memcpy_okL {m m' : Mem} {D S : LLVM2Lean.IR.Ptr} {n : Nat}
    (h : Mem.memcpy m (.val D) (.val S) n = .ok m') :
    (n = 0 ∧ m' = m) ∨ ∃ ks, m.meta? S.blk = some ks ∧ ks.live ≠ .freed ∧
      m' = m.writeBytes D.blk D.off.toNat (m.bytesOf ks S n) := by
  by_cases h0 : n = 0
  · unfold Mem.memcpy at h; simp only [h0, ↓reduceIte] at h; cases h; exact .inl ⟨h0, rfl⟩
  · obtain ⟨ks, kd, hs, -, -, -, rfl⟩ := LLVM2Lean.IR.Mem.memcpy_eq_ok h h0
    obtain ⟨-, hk, hf, -⟩ := LLVM2Lean.IR.Mem.check_eq_ok_iff.mp hs
    exact .inr ⟨ks, hk, hf, rfl⟩

theorem length_bytesOf (m : Mem) (k : LLVM2Lean.IR.BlockMeta) (S : LLVM2Lean.IR.Ptr) (n : Nat) :
    (m.bytesOf k S n).length = n := by
  unfold Mem.bytesOf; split <;> simp

/-- The common part of `memcpy` and `memmove`: a step whose Vellvm side is `readWrite_okV`'s
copy and whose LLVM2Lean side writes the source's `bytesOf` at the destination keeps the
invariant. -/
theorem PtrFragCanon.copy_core {μ : MemMap} {s s' : VState} {m m' : Mem} (hmem : MemRel μ s m)
    (hc : PtrFragCanon μ s m)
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
    (hL : (n = 0 ∧ m' = m) ∨ ∃ ks, m.meta? sb = some ks ∧ ks.live ≠ .freed ∧
      m' = m.writeBytes db (blockPtr db da dbase).off.toNat
        (m.bytesOf ks (blockPtr sb sa sbase) n)) :
    PtrFragCanon μ s' m' := by
  have hdo := blockPtr_off_toNat db da dbase (by omega) hdoff
  have hso := blockPtr_off_toNat sb sa sbase (by omega) hsoff
  apply hc.of_back
  intro x p q ⟨i, aid, b, base, k, j, as, hr', hb, hk, hal, hby⟩
  rcases hV x _ _ hr' with ⟨hx1, hx2, hown, hsrc⟩ | ⟨hnx, hold⟩
  · cases hown
    rw [hdι] at hb; cases hb
    rcases hL with ⟨h0, -⟩ | ⟨ks, hks, hfr, rfl⟩
    · omega
    · rw [LLVM2Lean.IR.Mem.meta?_writeBytes] at hk
      rw [LLVM2Lean.IR.Mem.byteAt_writeBytes] at hby
      split at hby
      rotate_left
      · rename_i hno
        exact absurd ⟨rfl, by rw [hdo]; omega, by rw [hdo, length_bytesOf]; omega⟩ hno
      have hks' : ks.live ≠ .dead := by
        intro hd
        simp only [Mem.bytesOf, hd, ↓reduceIte] at hby
        simp [LLVM2Lean.IR.Byte.poisons, LLVM2Lean.IR.Byte.poison] at hby
      have hal' : ks.live = .alive := by
        cases h : ks.live <;> simp_all
      simp only [Mem.bytesOf, hks', ite_false, LLVM2Lean.IR.Mem.readBytes, List.getElem_map,
        List.getElem_range] at hby
      refine ⟨_, i, said, sb, sbase, ks, j, as, hsrc, hsι, hks, hal', ?_⟩
      rw [← hby, hso, hdo, Z.toInt_ofInt]
      congr 1
      omega
  · rcases hL with ⟨-, rfl⟩ | ⟨ks, hks, hfr, rfl⟩
    · exact ⟨x, i, aid, b, base, k, j, as, hold, hb, hk, hal, hby⟩
    · rw [LLVM2Lean.IR.Mem.meta?_writeBytes] at hk
      rw [LLVM2Lean.IR.Mem.byteAt_writeBytes] at hby
      split at hby
      · rename_i h
        obtain ⟨hbd, h1, h2⟩ := h
        rw [length_bytesOf, hdo] at h2
        rw [hdo] at h1
        obtain ⟨aid0, b0, base0, k0, e1, e2, -, e4, -⟩ := hmem.bytesV' _ _ _ hold (VOnly.not_mapped hb)
        cases e1
        rw [hb] at e2; cases e2
        have hbd' : db = b := hbd
        have hb' : μ.ι.blockOf daid = some (b, dbase) := by rw [hdι, hbd']
        have := hmem.inj.2 _ _ _ _ _ hb hb'
        subst this
        rw [hdι] at hb; cases hb
        exact absurd ⟨by omega, by omega⟩ hnx
      · exact ⟨x, i, aid, b, base, k, j, as, hold, hb, hk, hal, hby⟩

/-- **`memcpy` keeps the invariant.** A fragment in the destination range is the copy of the
source's fragment at the same distance, with Vellvm's byte the copy of the source's pointer byte;
every other fragment was already there. The hypotheses are `memcpy_agree`'s: both pointers are
`blockPtr`s of mapped allocations with in-range offsets. -/
theorem PtrFragCanon.memcpy {μ : MemMap} {s s' : VState} {m m' : Mem} (hmem : MemRel μ s m)
    (hc : PtrFragCanon μ s m)
    (da : Z) (daid : N) (db : LLVM2Lean.IR.BlockId) (dbase : Z)
    (hdι : μ.ι.blockOf daid = some (db, dbase)) (hdlo : dbase.toInt ≤ da.toInt)
    (hdoff : da.toInt - dbase.toInt < 2 ^ 64)
    (sa : Z) (said : N) (sb : LLVM2Lean.IR.BlockId) (sbase : Z)
    (hsι : μ.ι.blockOf said = some (sb, sbase)) (hslo : sbase.toInt ≤ sa.toInt)
    (hsoff : sa.toInt - sbase.toInt < 2 ^ 64)
    (lsz : positive) (len : Vellvm.Numeric.Integers.bit_int lsz) (vsz : positive)
    (vol : Vellvm.Numeric.Integers.bit_int vsz) (n : Nat)
    (hn : n = (Vellvm.Numeric.Integers.unsigned lsz len).toInt.toNat) {u : Unit}
    (hr : runMemE (handle_memcpy [.DVALUE_Pointer (da, some [daid]), .DVALUE_Pointer (sa, some [said]),
      .DVALUE_I lsz len, .DVALUE_I vsz vol]) s = .raise_ret (s', u))
    (hL : Mem.memcpy m (.val (blockPtr db da dbase)) (.val (blockPtr sb sa sbase)) n = .ok m') :
    PtrFragCanon μ s' m' := by
  have hl := memcpy_okL hL
  exact hc.copy_core hmem da daid db dbase hdι hdlo hdoff sa said sb sbase hsι hslo hsoff n
    (memcpy_okV hmem da sa daid said lsz len vsz vol n hn hr) hl

/-- LLVM2Lean's successful `memmove`: as `memcpy_okL` (`Mem.memmove`, Mem.lean:1451). -/
theorem memmove_okL {m m' : Mem} {D S : LLVM2Lean.IR.Ptr} {n : Nat}
    (h : Mem.memmove m (.val D) (.val S) n = .ok m') :
    (n = 0 ∧ m' = m) ∨ ∃ ks, m.meta? S.blk = some ks ∧ ks.live ≠ .freed ∧
      m' = m.writeBytes D.blk D.off.toNat (m.bytesOf ks S n) := by
  by_cases h0 : n = 0
  · unfold Mem.memmove at h; simp only [h0, ↓reduceIte] at h; cases h; exact .inl ⟨h0, rfl⟩
  · obtain ⟨ks, kd, hs, -, rfl⟩ := LLVM2Lean.IR.Mem.memmove_eq_ok h h0
    obtain ⟨-, hk, hf, -⟩ := LLVM2Lean.IR.Mem.check_eq_ok_iff.mp hs
    exact .inr ⟨ks, hk, hf, rfl⟩

/-- **`memmove` keeps the invariant** (`llvm.memmove`, admitted by F4). Both sides read every
source byte before writing, so overlapping ranges are the same copy as `memcpy`'s. -/
theorem PtrFragCanon.memmove {μ : MemMap} {s s' : VState} {m m' : Mem} (hmem : MemRel μ s m)
    (hc : PtrFragCanon μ s m)
    (da : Z) (daid : N) (db : LLVM2Lean.IR.BlockId) (dbase : Z)
    (hdι : μ.ι.blockOf daid = some (db, dbase)) (hdlo : dbase.toInt ≤ da.toInt)
    (hdoff : da.toInt - dbase.toInt < 2 ^ 64)
    (sa : Z) (said : N) (sb : LLVM2Lean.IR.BlockId) (sbase : Z)
    (hsι : μ.ι.blockOf said = some (sb, sbase)) (hslo : sbase.toInt ≤ sa.toInt)
    (hsoff : sa.toInt - sbase.toInt < 2 ^ 64)
    (lsz : positive) (len : Vellvm.Numeric.Integers.bit_int lsz) (vsz : positive)
    (vol : Vellvm.Numeric.Integers.bit_int vsz) (n : Nat)
    (hn : n = (Vellvm.Numeric.Integers.unsigned lsz len).toInt.toNat) {u : Unit}
    (hr : runMemE (handle_memmove [.DVALUE_Pointer (da, some [daid]), .DVALUE_Pointer (sa, some [said]),
      .DVALUE_I lsz len, .DVALUE_I vsz vol]) s = .raise_ret (s', u))
    (hL : Mem.memmove m (.val (blockPtr db da dbase)) (.val (blockPtr sb sa sbase)) n = .ok m') :
    PtrFragCanon μ s' m' := by
  exact hc.copy_core hmem da daid db dbase hdι hdlo hdoff sa said sb sbase hsι hslo hsoff n
    (memmove_okV hmem da sa daid said lsz len vsz vol n hn hr) (memmove_okL hL)

end Equiv.Ops
