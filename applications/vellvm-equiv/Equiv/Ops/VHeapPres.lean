import Equiv.Ops.MemHeap

/-!
# Vellvm's heap invariant `VHeapBytes` under `malloc`, `free`, `memset`, `memcpy`

`free_agree` (`Equiv/Ops/MemHeap.lean`) takes `hvh : VHeapBytes s`: every heap root has pointers,
each at a byte of its allocation, and the pointers of a root cover all bytes of their allocations.
This file proves that each of Vellvm's heap operations keeps it, given `MemRel μ s m` (and, for
`malloc`, `ProvBound μ s`, whose fresh allocation id owns no byte yet):

* `VHeapBytes.malloc`: `handle_malloc [i sz x] al` (the new root lists exactly the new bytes);
* `VHeapBytes.freeHeap`: the state of `free` of a root (other roots keep their bytes: two roots
  never share an allocation, `HeapRel.toL`);
* `VHeapBytes.of_write_bytes`: any `write_bytes` through an allocation's pointer (the bytes it sets
  keep their owner), so `store`'s write as well; `VHeapBytes.memset_i8`, `memset_poison`,
  `memcpy` are its instances.

These are assembled with the initial state and the stack operations (`alloca`, frame pop) into one
lemma per kind of Vellvm memory event: `vheap_step_mem`, `vheap_step_intrinsic` and `vheap_init_F4`
(`Equiv/Ops/VHeap.lean`).
-/

namespace Equiv.Ops
open Equiv.Bridge
open Vellvm.Semantics.Implementations.IPtrInfinite (IPZ IPZTheory)
open Vellvm.Semantics.Implementations.ParamsV (ParamsV)
open Vellvm.Semantics.Implementations.Memory
open Vellvm.Semantics.MemoryBytes (memory_byte)
open LLVM2Lean.IR (Mem)

attribute [local instance] IPZ IPZTheory MemoryModelPrimitivesV

namespace VHeapBytes

/-- A byte map with the same owner at every address keeps `VHeapBytes`. -/
theorem setMem {s : VState} (h : VHeapBytes s) (M : @memory ParamsV)
    (hown : ∀ a, (read_byte_raw_mem M a).map Prod.snd = (read_byte_raw_mem (memV s) a).map Prod.snd) :
    VHeapBytes (VState.setMem s M) := by
  have key : ∀ a aid, (∃ mb, read_byte_raw_mem M a = some (mb, some aid)) ↔
      ∃ mb, read_byte_raw_mem (memV s) a = some (mb, some aid) := by
    intro a aid
    have e := hown a
    constructor
    · rintro ⟨mb, hm⟩
      rw [hm] at e
      cases h' : read_byte_raw_mem (memV s) a with
      | none => rw [h'] at e; cases e
      | some x =>
        obtain ⟨mb', al⟩ := x
        rw [h'] at e
        simp only [Option.map_some, Option.some.injEq] at e
        subst e; exact ⟨mb', rfl⟩
    · rintro ⟨mb, hm⟩
      rw [hm] at e
      cases h' : read_byte_raw_mem M a with
      | none => rw [h'] at e; cases e
      | some x =>
        obtain ⟨mb', al⟩ := x
        rw [h'] at e
        simp only [Option.map_some, Option.some.injEq] at e
        subst e; exact ⟨mb', rfl⟩
  refine ⟨fun r ps hl => h.nonempty r ps hl, fun r ps hl p hp => ?_,
    fun r ps hl p hp aid ha a mb hb => ?_⟩
  · obtain ⟨aid, mb, ha, hr⟩ := h.bytes r ps hl p hp
    obtain ⟨mb', h'⟩ := (key _ _).2 ⟨mb, hr⟩
    exact ⟨aid, mb', ha, h'⟩
  · obtain ⟨mb', h'⟩ := (key _ _).1 ⟨mb, hb⟩
    exact h.cover r ps hl p hp aid ha a mb' h'

/-- Writing over bytes of `aid` only keeps every byte's owner. -/
theorem setRange_owners (M : @memory ParamsV) (aid : N) (a : Z) (bs : List memory_byte)
    (hown : ∀ i < bs.length, OwnedAt M aid (Z.ofInt (a.toInt + i))) (z : Z) :
    (read_byte_raw_mem (setRange M aid a.toInt bs) z).map Prod.snd =
      (read_byte_raw_mem M z).map Prod.snd := by
  rw [find_setRange]
  split
  · rename_i hz
    obtain ⟨mb, hm⟩ := hown (z.toInt - a.toInt).toNat (by omega)
    have e : Z.ofInt (a.toInt + ((z.toInt - a.toInt).toNat : Int)) = z := by
      rw [← Equiv.Bridge.Num.Z_ofInt_toInt z]; congr 1; rw [Z.toInt_ofInt]; omega
    rw [e] at hm; rw [hm]; rfl
  · rfl

/-- **`write_bytes` through a pointer of `aid` keeps `VHeapBytes`** (`store`, `memset`,
`memcpy`'s destination): when it returns, it set bytes of `aid` only (`runMemE_write_bytes`,
`runMemE_write_bytes_ub`). -/
theorem of_write_bytes {μ : MemMap} {s : VState} {m : Mem} (hmem : MemRel μ s m) (h : VHeapBytes s)
    (a : Z) (aid : N) (bs : List memory_byte) {s' : VState} {u : Unit}
    (hr : runMemE (write_bytes (a, some [aid]) bs) s = .raise_ret (s', u)) : VHeapBytes s' := by
  by_cases hall : ∀ i < bs.length, OwnedAt (memV s) aid (Z.ofInt (a.toInt + i))
  · rw [runMemE_write_bytes s a aid bs hall] at hr
    cases hr
    exact h.setMem _ (setRange_owners _ _ _ _ hall)
  · obtain ⟨i, hi, hno⟩ : ∃ i < bs.length, ¬ OwnedAt (memV s) aid (Z.ofInt (a.toInt + i)) := by
      simpa using hall
    obtain ⟨e, he⟩ := runMemE_write_bytes_ub s a aid bs
      (fun i _ => hmem.owned_or_not aid _) ⟨i, hi, (hmem.owned_or_not aid _).resolve_left hno⟩
    rw [he] at hr; cases hr

theorem memset_i8 {μ : MemMap} {s : VState} {m : Mem} (hmem : MemRel μ s m) (h : VHeapBytes s)
    (addr : Z) (aid : N) (v : Vellvm.Numeric.Integers.bit_int 8)
    (lsz : positive) (len : Vellvm.Numeric.Integers.bit_int lsz) (vsz : positive)
    (vol : Vellvm.Numeric.Integers.bit_int vsz) {s' : VState} {u : Unit}
    (hr : runMemE (handle_memset [.DVALUE_Pointer (addr, some [aid]), .DVALUE_I 8 v,
      .DVALUE_I lsz len, .DVALUE_I vsz vol]) s = .raise_ret (s', u)) : VHeapBytes s' := by
  rw [runMemE_memset_i8] at hr
  exact of_write_bytes hmem h _ _ _ hr

theorem memset_poison {μ : MemMap} {s : VState} {m : Mem} (hmem : MemRel μ s m) (h : VHeapBytes s)
    (addr : Z) (aid : N)
    (lsz : positive) (len : Vellvm.Numeric.Integers.bit_int lsz) (vsz : positive)
    (vol : Vellvm.Numeric.Integers.bit_int vsz) {s' : VState} {u : Unit}
    (hr : runMemE (handle_memset [.DVALUE_Pointer (addr, some [aid]), .DVALUE_Poison,
      .DVALUE_I lsz len, .DVALUE_I vsz vol]) s = .raise_ret (s', u)) : VHeapBytes s' := by
  rw [runMemE_memset_poison] at hr
  exact of_write_bytes hmem h _ _ _ hr

/-- **`memcpy` keeps `VHeapBytes`**: its read does not change the state, its write is
`of_write_bytes`. -/
theorem memcpy {μ : MemMap} {s : VState} {m : Mem} (hmem : MemRel μ s m) (h : VHeapBytes s)
    (da sa : Z) (daid said : N)
    (lsz : positive) (len : Vellvm.Numeric.Integers.bit_int lsz) (vsz : positive)
    (vol : Vellvm.Numeric.Integers.bit_int vsz) {s' : VState} {u : Unit}
    (hr : runMemE (handle_memcpy [.DVALUE_Pointer (da, some [daid]), .DVALUE_Pointer (sa, some [said]),
      .DVALUE_I lsz len, .DVALUE_I vsz vol]) s = .raise_ret (s', u)) : VHeapBytes s' := by
  have hM := runMemE_memcpy s da sa (some [daid]) (some [said]) lsz len vsz vol _ rfl
  by_cases hc : da.toInt = sa.toInt ∨ ¬ (da.toInt ≤ sa.toInt + ((Vellvm.Numeric.Integers.unsigned lsz len).toInt.toNat : Int) - 1 ∧
      sa.toInt ≤ da.toInt + ((Vellvm.Numeric.Integers.unsigned lsz len).toInt.toNat : Int) - 1)
  · rw [hM.1 hc, runMemE_bind] at hr
    by_cases hall : ∀ i < (N.ofNat (Vellvm.Numeric.Integers.unsigned lsz len).toInt.toNat).toNat,
        OwnedAt (memV s) said (Z.ofInt (sa.toInt + i))
    · obtain ⟨vbs, -, -, hrd⟩ := runMemE_read_bytes s sa said _ hall
      rw [hrd] at hr
      exact of_write_bytes hmem h _ _ _ hr
    · obtain ⟨i, hi, hno⟩ : ∃ i < (N.ofNat (Vellvm.Numeric.Integers.unsigned lsz len).toInt.toNat).toNat,
          ¬ OwnedAt (memV s) said (Z.ofInt (sa.toInt + i)) := by simpa using hall
      obtain ⟨e, he⟩ := runMemE_read_bytes_ub s sa said _
        (fun i _ => hmem.owned_or_not said _) ⟨i, hi, (hmem.owned_or_not said _).resolve_left hno⟩
      rw [he] at hr; cases hr
  · obtain ⟨e, he⟩ := hM.2 hc
    rw [he] at hr; cases hr

/-- **`free` of a root keeps `VHeapBytes`**: the other roots keep their pointers, and their bytes,
since two roots never point into one allocation (`HeapRel.toL` maps an allocation to its root). -/
theorem freeHeap {μ : MemMap} {s : VState} {m : Mem} (hmem : MemRel μ s m) (h : VHeapBytes s)
    {base : Z} {ps : List VPtr} (hl : Vellvm.Utils.IntMaps.lookup base (heapV s) = some ps) :
    VHeapBytes (VState.freeHeap s base ps) := by
  have hM : ∀ a, read_byte_raw_mem (memV (VState.freeHeap s base ps)) a =
      if ∃ p ∈ ps, p.1 = a then none else read_byte_raw_mem (memV s) a :=
    fun a => read_free_frame_memory ps _ a
  have hH : ∀ r, Vellvm.Utils.IntMaps.lookup r (heapV (VState.freeHeap s base ps)) =
      if base = r then none else Vellvm.Utils.IntMaps.lookup r (heapV s) :=
    fun r => lookup_delete _ _ _
  have hsep : ∀ r ps', Vellvm.Utils.IntMaps.lookup r (heapV s) = some ps' → r ≠ base →
      ∀ p ∈ ps', ∀ q ∈ ps, p.1 ≠ q.1 := by
    intro r ps' hr hne p hp q hq he
    obtain ⟨aid, mb, ha, hrd⟩ := h.bytes r ps' hr p hp
    obtain ⟨aid', mb', ha', hrd'⟩ := h.bytes base ps hl q hq
    rw [he, hrd'] at hrd
    cases hrd
    obtain ⟨_, b, _, _, e1, e2, -⟩ := hmem.heap.toL r ps' hr p hp
    obtain ⟨_, b', _, _, e1', e2', -⟩ := hmem.heap.toL base ps hl q hq
    rw [ha] at e1; cases e1
    rw [ha'] at e1'; cases e1'
    rw [e2] at e2'; cases e2'
    exact hne rfl
  refine ⟨fun r ps' hr => ?_, fun r ps' hr p hp => ?_, fun r ps' hr p hp aid ha a mb hb => ?_⟩
  · rw [hH] at hr
    split at hr
    · cases hr
    · exact h.nonempty r ps' hr
  · rw [hH] at hr
    split at hr
    · cases hr
    rename_i hne
    obtain ⟨aid, mb, ha, hrd⟩ := h.bytes r ps' hr p hp
    refine ⟨aid, mb, ha, ?_⟩
    rw [hM, ite_eq_right]
    · exact hrd
    · rintro ⟨q, hq, hqe⟩
      exact hsep r ps' hr (Ne.symm hne) p hp q hq hqe.symm
  · rw [hH] at hr
    split at hr
    · cases hr
    rw [hM] at hb
    split at hb
    · cases hb
    exact h.cover r ps' hr p hp aid ha a mb hb

/-- **A fresh heap allocation keeps `VHeapBytes`**: `allocHeap` of bytes at addresses without a
byte, for an id that owns no byte; the new root lists exactly the new bytes. -/
theorem allocHeap {s : VState} (h : VHeapBytes s) (aid : N) (addr : Z) (bytes : List memory_byte)
    (hfree : ∀ i < bytes.length, read_byte_raw_mem (memV s) (Z.ofInt (addr.toInt + i)) = none)
    (hnew : ∀ a mb, read_byte_raw_mem (memV s) a ≠ some (mb, some aid)) :
    VHeapBytes (s.allocHeap aid addr bytes) := by
  obtain ⟨-, -, hH⟩ := allocHeap_eq s aid addr bytes
  have hin := read_allocHeap_in s aid addr bytes
  have hout := read_allocHeap_out s aid addr bytes
  have hold : ∀ a x, read_byte_raw_mem (memV s) a = some x →
      ∀ j : Nat, j < bytes.length → a ≠ Z.ofInt (addr.toInt + j) := fun a x hx j hj he => by
    rw [he, hfree j hj] at hx; cases hx
  have hpold : ∀ r ps, Vellvm.Utils.IntMaps.lookup r (heapV s) = some ps → ∀ p ∈ ps,
      ∃ aid' mb, VPtr.aid? p = some aid' ∧ aid' ≠ aid ∧
        read_byte_raw_mem (memV (s.allocHeap aid addr bytes)) p.1 = some (mb, some aid') := by
    intro r ps hl p hp
    obtain ⟨aid', mb, ha, hr⟩ := h.bytes r ps hl p hp
    refine ⟨aid', mb, ha, fun e => hnew _ _ (e ▸ hr), ?_⟩
    rw [hout _ (hold _ _ hr)]; exact hr
  have hmemA : ∀ p ∈ allocPtrs aid addr bytes.length,
      ∃ j, j < bytes.length ∧ p = (Z.ofInt (addr.toInt + j), some [aid]) := by
    intro p hp
    simp only [allocPtrs, List.mem_map, List.mem_range] at hp
    obtain ⟨j, hj, rfl⟩ := hp
    exact ⟨j, hj, rfl⟩
  have hinA : ∀ j, j < bytes.length → (Z.ofInt (addr.toInt + j), some [aid]) ∈ allocPtrs aid addr bytes.length := by
    intro j hj
    simp only [allocPtrs, List.mem_map, List.mem_range]
    exact ⟨j, hj, rfl⟩
  refine ⟨fun r ps hl => ?_, fun r ps hl p hp => ?_, fun r ps hl p hp aid' ha a mb hb => ?_⟩
  · rw [hH r] at hl
    split at hl
    · rename_i hc
      cases hl
      intro he
      have := List.mem_append_left ((Vellvm.Utils.IntMaps.lookup r (heapV s)).getD [])
        (List.mem_reverse.2 (hinA 0 hc.2))
      rw [he] at this; simp at this
    · exact h.nonempty r ps hl
  · rw [hH r] at hl
    split at hl
    · cases hl
      rcases List.mem_append.1 hp with hp | hp
      · obtain ⟨j, hj, rfl⟩ := hmemA p (List.mem_reverse.1 hp)
        exact ⟨aid, _, rfl, hin j hj⟩
      · cases hlr : Vellvm.Utils.IntMaps.lookup r (heapV s) with
        | none => rw [hlr] at hp; simp at hp
        | some ps0 =>
          rw [hlr] at hp
          obtain ⟨a', mb, ha, -, h1⟩ := hpold r ps0 hlr p hp
          exact ⟨a', mb, ha, h1⟩
    · obtain ⟨a', mb, ha, -, h1⟩ := hpold r ps hl p hp
      exact ⟨a', mb, ha, h1⟩
  · by_cases hj : ∃ j, j < bytes.length ∧ a = Z.ofInt (addr.toInt + j)
    · obtain ⟨j, hj, rfl⟩ := hj
      rw [hin j hj] at hb
      cases hb
      rw [hH r] at hl
      split at hl
      · cases hl
        exact ⟨_, List.mem_append_left _ (List.mem_reverse.2 (hinA j hj)), rfl⟩
      · obtain ⟨a', mb, ha2, hne, -⟩ := hpold r ps hl p hp
        rw [ha] at ha2; cases ha2
        exact absurd rfl hne
    · have hj' : ∀ j : Nat, j < bytes.length → a ≠ Z.ofInt (addr.toInt + j) :=
        fun j h1 h2 => hj ⟨j, h1, h2⟩
      rw [hout a hj'] at hb
      rw [hH r] at hl
      split at hl
      · cases hl
        rcases List.mem_append.1 hp with hp | hp
        · obtain ⟨j, -, rfl⟩ := hmemA p (List.mem_reverse.1 hp)
          simp only [VPtr.aid?, Option.some.injEq] at ha
          subst ha
          exact absurd hb (hnew _ _)
        · cases hlr : Vellvm.Utils.IntMaps.lookup r (heapV s) with
          | none => rw [hlr] at hp; simp at hp
          | some ps0 =>
            rw [hlr] at hp
            obtain ⟨p', hp', e⟩ := h.cover r ps0 hlr p hp aid' ha a mb hb
            exact ⟨p', List.mem_append_right _ (by simpa using hp'), e⟩
      · exact h.cover r ps hl p hp aid' ha a mb hb

/-- **`malloc` keeps `VHeapBytes`** (`handle_malloc`, any alignment): the fresh id
`next_provenance` owns no byte (`ProvBound.fresh` and `MemRel.bytesV`), and the new addresses
above `next_key_with_alignment` hold none (`AllocaAux.next_key_fresh`). -/
theorem malloc {μ : MemMap} {s : VState} {m : Mem} (hmem : MemRel μ s m) (hprov : ProvBound μ s)
    (h : VHeapBytes s) (sz : positive) (x : Vellvm.Numeric.Integers.bit_int sz) (al : N)
    {s' : VState} {v : VPtr}
    (hr : runMemE (handle_malloc [.DVALUE_I sz x] al) s = .raise_ret (s', v)) : VHeapBytes s' := by
  rw [handle_malloc_I, runMemE_malloc_bytes] at hr
  cases hr
  have h' : VHeapBytes { s with state_provenance :=
      Vellvm.Semantics.Interfaces.Provenance.next_provenance s.state_provenance } :=
    ⟨h.nonempty, h.bytes, h.cover⟩
  refine allocHeap h' _ _ _ (fun i _ => ?_) (fun a mb hb => ?_)
  · exact AllocaAux.next_key_fresh _ _ i
  · rcases hmem.bytesV a mb _ hb with ⟨aid, e1, hv⟩ | ⟨aid, b, base, k, e1, e2, -⟩
    · cases e1; exact hprov.fresh_not_vonly hv
    cases e1
    rw [hprov.fresh] at e2; cases e2

end VHeapBytes

end Equiv.Ops
