import Equiv.Ops.PtrRun
import Equiv.Ops.MemAgg

/-!
# `PtrFragCanon` kept by push, pop, alloca and store

`Equiv/Ops/PtrRun.lean` defines the pointer-run invariant `PtrFragCanon` and proves it is kept by the
heap operations (`malloc`, `free`, `memset`, `memcpy`). This file covers the other memory events:

* `MemPush` / `pushFrame` (`PtrFragCanon.push`): neither side's bytes or block records change.
* `MemPop` / `popFrame` (`PtrFragCanon.pop`): Vellvm deletes the frame's bytes, and LLVM2Lean marks
  the frame's blocks dead. Neither adds a pointer byte or a fragment, and no block becomes alive.
* `Alloca` / `Mem.alloca` (`PtrFragCanon.alloca`): Vellvm's new bytes are poison (`BYTE_Mixed`), and
  LLVM2Lean's block is fresh with unchanged contents. It holds for any extension `μ'` (`alloca_agree`'s).
* `Store` / `Mem.store` (`PtrFragCanon.store`). This is the one event that writes pointer bytes.
  A written pair `(p, q)` is a Vellvm byte `BYTE_Pointer p _` and the LLVM2Lean fragment `.frag q _ _`
  at the same index of the two written byte lists (`WPair`). Two hypotheses keep the invariant
  (`WriteCanon`):
  - `new`: two written pairs with the same `q` have the same `p`;
  - `old`: a fragment of `q` that the store does not overwrite is paired with the written `p`.
  `PtrRel` is not injective (null block `(a, none)` vs `(a, some [])`), so neither
  hypothesis follows from `MemRel`.
  `WriteCanon` is vacuous for a store that writes no fragment, i.e. any non-pointer scalar.
  For a scalar `store ptr p` of a `q` (`PtrFragCanon.store_ptr`), `new` holds outright and `old` is
  `∀ x p', FragAt μ s m x p' q → p' = p`.
* `Load`: both states are unchanged (`load_agree_scalar`, `load_agree_ptr`, `load_agree_leaves` all
  conclude `s' = s` and `m' = m`), so there is nothing to prove.
-/

namespace Equiv.Ops
open Equiv.Bridge
open Vellvm.Semantics.Implementations.IPtrInfinite (IPZ IPZTheory)
open Vellvm.Semantics.Implementations.ParamsV (ParamsV)
open Vellvm.Semantics.Implementations.Memory
open Vellvm.Semantics.MemoryBytes (memory_byte)
open LLVM2Lean.IR (Mem)

attribute [local instance] IPZ IPZTheory MemoryModelPrimitivesV

/-! ## Push and pop -/

/-- **`MemPush` keeps the invariant.** -/
theorem PtrFragCanon.push {μ : MemMap} {s : VState} {m : Mem} (hc : PtrFragCanon μ s m) :
    PtrFragCanon μ s.push m.pushFrame := hc

/-- **`MemPop` keeps the invariant**: Vellvm's pop only deletes bytes (`read_free_frame_memory`),
LLVM2Lean's only kills blocks and keeps the contents (`popFrame_eq_ok`, `meta?_popFrame`). -/
theorem PtrFragCanon.pop {μ : MemMap} {s s' : VState} {m m' : Mem} (hmem : MemRel μ s m)
    (hc : PtrFragCanon μ s m) (hp : s.pop = some s') (hL : m.popFrame = .ok m') :
    PtrFragCanon μ s' m' := by
  obtain ⟨fr, frs, hf, -, -, -, hcont, -⟩ := LLVM2Lean.IR.Mem.popFrame_eq_ok hL
  refine hc.frame hmem (MemMap.Le.refl μ) ?_ ?_ ?_
  · intro x p i o hx
    obtain ⟨⟨M, fs, H⟩, pr⟩ := s
    cases fs with
    | Singleton f => simp [VState.pop] at hp
    | Snoc fs f =>
      simp only [VState.pop, Option.some.injEq] at hp
      subst hp
      change read_byte_raw_mem (free_frame_memory f M) x = _ at hx
      rw [read_free_frame_memory] at hx
      split at hx
      · cases hx
      · exact hx
  · intro b k k' hk hk' hal
    rw [LLVM2Lean.IR.Mem.meta?_popFrame hf hL, hk] at hk'
    simp only [Option.map_some, Option.some.injEq] at hk'
    split at hk'
    · subst hk'; simp at hal
    · subst hk'; exact hal
  · intro b k o q j as _ h
    simpa only [Mem.byteAt, hcont] using h

/-! ## Alloca -/

/-- **`alloca` keeps the invariant**, for any extension `μ'` of `μ`: Vellvm's new bytes are poison,
LLVM2Lean's new block is fresh and its contents are unchanged. -/
theorem PtrFragCanon.alloca {μ μ' : MemMap} {s s' : VState} {m m' : Mem} (hmem : MemRel μ s m)
    (hc : PtrFragCanon μ s m) (hle : μ.Le μ')
    (dt : Vellvm.Syntax.DynamicTypes.dtyp) (n : N) (align : Option N)
    (hv : Vellvm.Syntax.DynamicTypes.dtyp_eqb dt (.DTYPE_Base .DTYPE_Void) = false)
    {v : Vellvm.Semantics.DynamicValues.dvalue}
    (hr : runMemE (handle_memoryM (Vellvm.Semantics.LLVMEvents.Alloca dt n align)) s = .raise_ret (s', v))
    {size al c : Nat} {d : Bool} {q : LLVM2Lean.IR.Ptr}
    (hL : m.alloca size al d c = .ok (q, m')) : PtrFragCanon μ' s' m' := by
  rw [AllocaAux.alloca_run dt n align s hv, AllocaAux.bytes_eq] at hr
  generalize Vellvm.Semantics.Handlers.Memory.next_key_with_alignment _ _ = addr at hr
  generalize hbs : List.replicate _ Vellvm.Semantics.MemoryBytes.poison_memory_byte = bytes at hr
  cases hr
  refine hc.frame hmem hle (fun y p i o hy => ?_) ?_ ?_
  · by_cases hin : ∃ j : Nat, j < bytes.length ∧ y = Z.ofInt (addr.toInt + j)
    · obtain ⟨j, hj, rfl⟩ := hin
      rw [read_allocStack_in _ _ _ _ j hj] at hy
      subst hbs
      simp [Vellvm.Semantics.MemoryBytes.poison_memory_byte] at hy
    · rw [read_allocStack_out _ _ _ _ _ (fun j hj he => hin ⟨j, hj, he⟩)] at hy
      exact hy
  · obtain ⟨-, hnone, -, -⟩ := LLVM2Lean.IR.Mem.alloca_fresh hL
    intro b k k' hk hk' hal
    have hne : b ≠ q.blk := by rintro rfl; rw [hnone] at hk; cases hk
    rw [LLVM2Lean.IR.Mem.meta?_alloca hL hne, hk] at hk'; cases hk'; exact hal
  · intro b k o q' j as _ h
    rwa [LLVMKit.MemOps.byteAt_alloca hL] at h

/-! ## Store -/

/-- A written pair: index `i` of the two written byte lists holds a pointer byte of `p` on Vellvm's
side and a fragment of `q` on LLVM2Lean's. -/
def WPair (vbs : List memory_byte) (lbs : List LLVM2Lean.IR.Byte) (p : VPtr) (q : LLVM2Lean.IR.Ptr) :
    Prop :=
  ∃ i n j as, ∃ (h1 : i < vbs.length) (h2 : i < lbs.length),
    vbs[i] = .BYTE_Pointer p n ∧ lbs[i] = .frag q j as

/-- **The store's side condition**: the written pairs agree among
themselves (`new`), and with every fragment that the write at `[addr, addr + |vbs|)` leaves in place
(`old`). -/
structure WriteCanon (μ : MemMap) (s : VState) (m : Mem) (addr : Z) (vbs : List memory_byte)
    (lbs : List LLVM2Lean.IR.Byte) : Prop where
  new : ∀ p1 p2 q, WPair vbs lbs p1 q → WPair vbs lbs p2 q → p1 = p2
  old : ∀ p q, WPair vbs lbs p q → ∀ x p', FragAt μ s m x p' q →
    ¬ (addr.toInt ≤ x.toInt ∧ x.toInt < addr.toInt + vbs.length) → p' = p

/-- A `FragAt` after the write is a written pair, or a `FragAt` before it outside the range. -/
theorem FragAt.write_cases {μ : MemMap} {s : VState} {m : Mem} (hmem : MemRel μ s m)
    (addr : Z) (aid : N) (b : LLVM2Lean.IR.BlockId) (base : Z)
    (hι : μ.ι.blockOf aid = some (b, base)) (h0 : base.toInt ≤ addr.toInt)
    (vbs : List memory_byte) (lbs : List LLVM2Lean.IR.Byte) (hlen : vbs.length = lbs.length)
    {x p q} (h : FragAt μ (VState.setMem s (setRange (memV s) aid addr.toInt vbs))
      (m.writeBytes b (addr.toInt - base.toInt).toNat lbs) x p q) :
    WPair vbs lbs p q ∨
      (FragAt μ s m x p q ∧ ¬ (addr.toInt ≤ x.toInt ∧ x.toInt < addr.toInt + vbs.length)) := by
  obtain ⟨i, aid', b', base', k, j, as, hr, hb, hk, hal, hby⟩ := h
  change read_byte_raw_mem (setRange (memV s) aid addr.toInt vbs) x = _ at hr
  rw [find_setRange] at hr
  rw [LLVM2Lean.IR.Mem.meta?_writeBytes] at hk
  rw [LLVM2Lean.IR.Mem.byteAt_writeBytes] at hby
  split at hr
  · rename_i hin
    simp only [Option.some.injEq, Prod.mk.injEq] at hr
    obtain ⟨hv, he⟩ := hr
    cases he
    rw [hι] at hb; cases hb
    split at hby
    · rename_i hin'
      left
      refine ⟨(x.toInt - addr.toInt).toNat, i, j, as, by omega, by omega, hv, ?_⟩
      rw [← hby]
      congr 1
      omega
    · rename_i hno
      exact absurd ⟨rfl, by omega, by omega⟩ hno
  · rename_i hno
    right
    refine ⟨?_, hno⟩
    split at hby
    · rename_i hin'
      obtain ⟨hbe, h1, h2⟩ := hin'
      obtain ⟨aid0, b0, base0, k0, e1, e2, -, e4, -⟩ := hmem.bytesV' _ _ _ hr (VOnly.not_mapped hb)
      cases e1
      rw [hb] at e2; cases e2
      have hb' : μ.ι.blockOf aid = some (b', base) := by rw [hι, hbe]
      have := hmem.inj.2 _ _ _ _ _ hb hb'
      subst this
      rw [hι] at hb; cases hb
      exact absurd ⟨by omega, by omega⟩ hno
    · exact ⟨i, aid', b', base', k, j, as, hr, hb, hk, hal, hby⟩

/-- **A write of related byte lists keeps the invariant**, under `WriteCanon`. -/
theorem PtrFragCanon.write {μ : MemMap} {s s' : VState} {m : Mem} (hmem : MemRel μ s m)
    (hc : PtrFragCanon μ s m)
    (addr : Z) (aid : N) (b : LLVM2Lean.IR.BlockId) (base : Z)
    (hι : μ.ι.blockOf aid = some (b, base)) (h0 : base.toInt ≤ addr.toInt)
    (vbs : List memory_byte) (lbs : List LLVM2Lean.IR.Byte) (hlen : vbs.length = lbs.length)
    (hw : WriteCanon μ s m addr vbs lbs) {u : Unit}
    (hr : runMemE (write_bytes (addr, some [aid]) vbs) s = .raise_ret (s', u)) :
    PtrFragCanon μ s' (m.writeBytes b (addr.toInt - base.toInt).toNat lbs) := by
  by_cases hall : ∀ i < vbs.length, OwnedAt (memV s) aid (Z.ofInt (addr.toInt + i))
  · rw [runMemE_write_bytes s addr aid vbs hall] at hr
    cases hr
    intro x1 x2 p1 p2 q h1 h2
    rcases FragAt.write_cases hmem addr aid b base hι h0 vbs lbs hlen h1 with w1 | ⟨o1, n1⟩ <;>
      rcases FragAt.write_cases hmem addr aid b base hι h0 vbs lbs hlen h2 with w2 | ⟨o2, n2⟩
    · exact hw.new _ _ _ w1 w2
    · exact (hw.old _ _ w1 _ _ o2 n2).symm
    · exact hw.old _ _ w2 _ _ o1 n1
    · exact hc _ _ _ _ _ o1 o2
  · obtain ⟨i, hi, hno⟩ : ∃ i < vbs.length, ¬ OwnedAt (memV s) aid (Z.ofInt (addr.toInt + i)) := by
      simpa using hall
    obtain ⟨e, he⟩ := runMemE_write_bytes_ub s addr aid vbs
      (fun i _ => hmem.owned_or_not aid _) ⟨i, hi, (hmem.owned_or_not aid _).resolve_left hno⟩
    rw [he] at hr; cases hr

/-- `WriteCanon` is vacuous when LLVM2Lean writes no fragment (an integer, float or poison store). -/
theorem WriteCanon.of_noFrag {μ : MemMap} {s : VState} {m : Mem} {addr : Z}
    {vbs : List memory_byte} {lbs : List LLVM2Lean.IR.Byte}
    (h : ∀ x ∈ lbs, ∀ q j as, x ≠ .frag q j as) : WriteCanon μ s m addr vbs lbs := by
  have hw : ∀ p q, ¬ WPair vbs lbs p q := by
    rintro p q ⟨i, n, j, as, h1, h2, -, he⟩
    exact h _ (List.getElem_mem h2) q j as he
  exact ⟨fun _ _ _ h1 => absurd h1 (hw _ _), fun _ _ h1 => absurd h1 (hw _ _)⟩

/-- `WriteCanon` for a write of one pointer: every Vellvm pointer byte written is of `p`, every
LLVM2Lean fragment written is of `q`, and every fragment of `q` already in memory is paired with `p`. -/
theorem WriteCanon.of_single {μ : MemMap} {s : VState} {m : Mem} {addr : Z}
    {vbs : List memory_byte} {lbs : List LLVM2Lean.IR.Byte} (p : VPtr) (q : LLVM2Lean.IR.Ptr)
    (hV : ∀ x ∈ vbs, ∀ p' n, x = .BYTE_Pointer p' n → p' = p)
    (hL : ∀ x ∈ lbs, ∀ q' j as, x = .frag q' j as → q' = q)
    (hold : ∀ x p', FragAt μ s m x p' q → p' = p) : WriteCanon μ s m addr vbs lbs := by
  have hw : ∀ p' q', WPair vbs lbs p' q' → p' = p ∧ q' = q := by
    rintro p' q' ⟨i, n, j, as, h1, h2, hv, hl⟩
    exact ⟨hV _ (List.getElem_mem h1) _ _ hv, hL _ (List.getElem_mem h2) _ _ _ hl⟩
  refine ⟨fun p1 p2 q' h1 h2 => ?_, fun p' q' h1 x p'' hf _ => ?_⟩
  · rw [(hw _ _ h1).1, (hw _ _ h2).1]
  · obtain ⟨rfl, rfl⟩ := hw _ _ h1
    exact hold _ _ hf

section Store
open Vellvm.Semantics.LLVMEvents (Store)
open Vellvm.Syntax.DynamicTypes (dtyp)
open LLVM2Lean.IR (Ty Val Byte encode)

/-- **`store` keeps the invariant**, under `store_agree`'s hypotheses and `WriteCanon` on the bytes
that the two sides write: Vellvm's `dvalue_to_memory_bytes dt v none`, LLVM2Lean's `encode t w`. -/
theorem PtrFragCanon.store (μ : MemMap) (s : VState) (m : Mem) (hmem : MemRel μ s m)
    (hc : PtrFragCanon μ s m)
    (dt : dtyp) (t : Ty) (hlay : LayoutAgree dt t) (hbv : ByteVecs t) (hst : t.storable = true)
    (v : Vellvm.Semantics.DynamicValues.dvalue) (w : Val) (hv : ValRel μ.ι dt v w)
    (addr : Z) (aid : N) (b : LLVM2Lean.IR.BlockId) (base : Z)
    (hι : μ.ι.blockOf aid = some (b, base))
    (hoff : 0 ≤ addr.toInt - base.toInt ∧ addr.toInt - base.toInt < 2 ^ 64)
    (hcanon : ∀ vbs, Vellvm.Semantics.MemoryBytes.dvalue_to_memory_bytes dt v none = .raise_ret vbs →
      WriteCanon μ s m addr vbs (encode t w))
    {s' : VState} {u : Unit} {al : Nat} {m' : Mem}
    (hr : runMemE (handle_memoryM (Store dt (vptr (addr, some [aid])) v)) s = .raise_ret (s', u))
    (hL : Mem.store m t (.val (blockPtr b addr base)) w al = .ok m') :
    PtrFragCanon μ s' m' := by
  obtain ⟨vbs, c, hser, -, hbr⟩ := ser_ok μ.ι hv t hlay.1 hlay.2 hbv hst []
  have hdv : Vellvm.Semantics.MemoryBytes.dvalue_to_memory_bytes dt v none = .raise_ret vbs := by
    simp only [Vellvm.Semantics.MemoryBytes.dvalue_to_memory_bytes]
    rw [hser]
    show Vellvm.Semantics.EOU.EOU.raise_ret _ = _
    simp only [List.append_nil]; rw [List.reverseAux_eq, List.reverse_reverse, List.append_nil]
  have e1 : runMemE (handle_memoryM (Store dt (vptr (addr, some [aid])) v)) s =
      runMemE (write_bytes (addr, some [aid]) vbs) s := by
    simp only [handle_memoryM, write_dvalue, Equiv.Sim.memS_bind_eq, runMemE_bind, runMemE_lift]
    rw [hdv]
    rfl
  rw [e1] at hr
  obtain ⟨q, k, hq, -, -, -, rfl⟩ := LLVM2Lean.IR.Mem.store_eq_ok hL
  cases hq
  have ho := blockPtr_off_toNat b addr base hoff.1 hoff.2
  rw [ho]
  exact hc.write hmem addr aid b base hι (by omega) vbs (encode t w) hbr.length (hcanon vbs hdv) hr

/-- Vellvm's bytes of a stored pointer are pointer bytes of that pointer. -/
theorem ptr_bytes_of (p : VPtr) (vbs : List memory_byte)
    (h : Vellvm.Semantics.MemoryBytes.dvalue_to_memory_bytes (.DTYPE_Base .DTYPE_Pointer)
      (.DVALUE_Base (.DVALUE_Pointer p)) none = .raise_ret vbs) :
    ∀ x ∈ vbs, ∀ p' n, x = .BYTE_Pointer p' n → p' = p := by
  simp only [Vellvm.Semantics.MemoryBytes.dvalue_to_memory_bytes, base_acc] at h
  change Vellvm.Semantics.EOU.EOU.raise_ret _ = _ at h
  cases h
  intro x hx p' n he
  simp only [List.append_nil, List.reverseAux_eq, List.reverse_reverse, List.mem_map,
    List.mem_range] at hx
  obtain ⟨j, -, rfl⟩ := hx
  simp only [baseGen] at he
  cases he; rfl

/-- **A scalar `store ptr` keeps the invariant**, when every fragment of the stored LLVM2Lean pointer
`q` already in memory is paired with the stored Vellvm pointer `p` (`hold`). This is the case of
`store ptr p, x`. -/
theorem PtrFragCanon.store_ptr (μ : MemMap) (s : VState) (m : Mem) (hmem : MemRel μ s m)
    (hc : PtrFragCanon μ s m)
    (p : VPtr) (q : LLVM2Lean.IR.Ptr) (hpq : PtrRel μ.ι p (.val q))
    (hold : ∀ x p', FragAt μ s m x p' q → p' = p)
    (addr : Z) (aid : N) (b : LLVM2Lean.IR.BlockId) (base : Z)
    (hι : μ.ι.blockOf aid = some (b, base))
    (hoff : 0 ≤ addr.toInt - base.toInt ∧ addr.toInt - base.toInt < 2 ^ 64)
    {s' : VState} {u : Unit} {al : Nat} {m' : Mem}
    (hr : runMemE (handle_memoryM (Store (.DTYPE_Base .DTYPE_Pointer) (vptr (addr, some [aid]))
      (.DVALUE_Base (.DVALUE_Pointer p)))) s = .raise_ret (s', u))
    (hL : Mem.store m (.ptr 0) (.val (blockPtr b addr base)) (.ptr (.val q)) al = .ok m') :
    PtrFragCanon μ s' m' := by
  refine PtrFragCanon.store μ s m hmem hc _ (.ptr 0)
    ⟨by decide +kernel, by decide +kernel⟩ (by simp [ByteVecs]) (by decide) _ _
    (.ptr p (.val q) hpq) addr aid b base hι hoff (fun vbs hv => ?_) hr hL
  refine WriteCanon.of_single p q (ptr_bytes_of p vbs hv) ?_ hold
  intro x hx q' j as' he
  subst he
  simp only [encode, LLVM2Lean.IR.PPtr.encode, LLVM2Lean.IR.Ptr.frags_eq] at hx
  simp at hx
  rcases hx with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> rfl

end Store

end Equiv.Ops
