import Equiv.Bridge.MemLemmas
import Equiv.Sim.VMem

/-!
# Heap counterparts of the `MemRel` structural lemmas

Helper facts for `Equiv/Ops/MemHeap.lean`: Vellvm's address arithmetic in closed form
(`get_consecutive_ptrs` of an allocation is `allocPtrs`), and the pure instances of the list
monad loops it is built from. `MemRel.malloc_fresh`, the heap analogue of `MemRel.alloc_fresh`,
goes here as well.
-/

namespace Equiv.Bridge

open Vellvm.Semantics.Implementations.Memory
open Vellvm.Semantics.MemoryBytes (memory_byte poison_memory_byte)
open Vellvm.Semantics.Implementations.IPtrInfinite (IPZ IPZTheory)
attribute [local instance] IPZ IPZTheory MemoryModelPrimitivesV
open Vellvm.Utils.ListUtil
open Vellvm.Semantics.EOU (EOU)
open Equiv.Sim Vellvm.Semantics.Interfaces.Pointer

theorem nat_double_acc_eq (n acc : Nat) : nat_double_acc n acc = acc + 2 * n := by
  induction n generalizing acc with
  | zero => rfl
  | succ k ih => simp only [nat_double_acc, ih]; omega

theorem pos_to_nat_safe_eq (p : positive) : pos_to_nat_safe p = p.toNat := by
  induction p with
  | xH => rfl
  | xO p ih => simp [pos_to_nat_safe, nat_double, nat_double_acc_eq, ih]
  | xI p ih => simp [pos_to_nat_safe, nat_double, nat_double_acc_eq, ih]

theorem N_to_nat_safe_eq (n : N) : N_to_nat_safe n = n.toNat := by
  cases n with
  | N0 => rfl
  | Npos p => simp [N_to_nat_safe, pos_to_nat_safe_eq, N.toNat]

theorem N_succ_toNat (n : N) : (N.succ n).toNat = n.toNat + 1 := by
  cases n <;> simp [N.succ, N.toNat, Pos.toNat_succ]

theorem seq_go_pure {X : Type} (h : Nat → X) (acc : List X) (cur : N) (k : Nat) :
    seq_map_monad_acc_go (m := EOU) (fun n => Vellvm.Semantics.EOU.raise_ret (h n.toNat)) acc cur k =
      .raise_ret (acc.reverse ++ (List.range k).map (fun i => h (cur.toNat + i))) := by
  induction k generalizing acc cur with
  | zero => simp [seq_map_monad_acc_go, List.reverseAux_eq]; rfl
  | succ k ih =>
    simp only [seq_map_monad_acc_go]
    show seq_map_monad_acc_go _ _ _ _ = _
    rw [ih, N_succ_toNat]
    congr 1
    simp [List.range_succ_eq_map, Nat.add_comm, Nat.add_left_comm]

theorem map_loop_pure {A X : Type} (f : A → X) (acc : List X) (l : List A) :
    map_monad_acc.loop (m := EOU) (fun a => Vellvm.Semantics.EOU.raise_ret (f a)) acc l =
      .raise_ret (acc.reverse ++ l.map f) := by
  induction l generalizing acc with
  | nil => simp [map_monad_acc.loop, List.reverseAux_eq]; rfl
  | cons a l ih =>
    simp only [map_monad_acc.loop]
    show map_monad_acc.loop _ _ _ = _
    rw [ih]; simp

open Vellvm.Semantics.Implementations.Sizeof in
theorem byte_alloc_size : Vellvm.Semantics.Interfaces.Sizeof.alloc_size_dtyp
      (Vellvm.Syntax.DynamicTypes.dtyp.DTYPE_Base (.DTYPE_B 8)) = 1 := by
  simp [Vellvm.Semantics.Interfaces.Sizeof.alloc_size_dtyp, Vellvm.Semantics.Interfaces.Sizeof.pad_to_align,
    Vellvm.Semantics.Interfaces.Sizeof.store_size_dtyp, Vellvm.Semantics.Interfaces.Sizeof.dtyp_alignment,
    Store_size_dtyp, Sizeof_dtyp_base, Dtyp_alignment, Dtyp_base_alignment]
  decide +kernel

theorem Z_of_N_eq_ofInt (x : N) : Z.of_N x = Z.ofInt (x.toNat : Int) :=
  Z.toInt_inj (by rw [Z.toInt_of_N, Z.toInt_ofInt])

theorem get_consecutive_ptrs_eq (a : Z) (aid : N) (n : N) :
    get_consecutive_ptrs (a, some [aid]) n = .raise_ret (allocPtrs aid a n.toNat) := by
  simp only [get_consecutive_ptrs, Vellvm.Semantics.Interfaces.IPtr.intptr_seq, seq_map_monad_acc,
    N_to_nat_safe_eq, Function.comp_def, Vellvm.Semantics.Interfaces.IPtr.from_Z]
  have hf : (fun x : N => (pure (Z.of_N x) : EOU Z)) =
      fun x => Vellvm.Semantics.EOU.raise_ret ((fun i : Nat => Z.ofInt (i : Int)) x.toNat) := by
    funext x; rw [Z_of_N_eq_ofInt]; rfl
  rw [hf]
  have hs := seq_go_pure (X := Z) (fun i : Nat => Z.ofInt (i : Int)) [] 0 n.toNat
  erw [hs]
  simp only [List.reverse_nil, List.nil_append]
  simp only [EOU_bind_ret]
  show map_monad_acc.loop _ [] _ = _
  have hp : ptr_byte_offset (a, some [aid]) =
      fun i : Z => EOU.raise_ret ((fun i : Z => ((Z.ofInt (a.toInt + i.toInt) : Z), some [aid])) i) := by
    funext i
    simp only [ptr_byte_offset, byte_alloc_size]
    show EOU.raise_ret _ = _
    congr 2
    apply Z.toInt_inj
    simp [Z.toInt_ofInt, Z.toInt_of_N, Vellvm.Semantics.Interfaces.IPtr.to_Z]
    rfl
  rw [hp]
  have hl := map_loop_pure (fun i : Z => ((Z.ofInt (a.toInt + i.toInt) : Z), some [aid]))
    [] (List.map (fun i => Z.ofInt ↑(N.toNat 0 + i)) (List.range n.toNat))
  erw [hl]
  simp only [List.reverse_nil, List.nil_append, List.map_map, allocPtrs]
  congr 1
  apply List.map_congr_left
  intro i _
  have h0 : N.toNat 0 = 0 := by decide
  simp only [Function.comp_def, Z.toInt_ofInt, h0, Nat.zero_add]

/-! ## Vellvm's heap after `add_all_to_heap` -/

open Vellvm.Utils.IntMaps (lookup add_with)

theorem IM_find_add' {α} (k a : Z) (v : α) (M : Vellvm.Utils.IntMaps.IM.t α) :
    Vellvm.Utils.IntMaps.IM.find a (Vellvm.Utils.IntMaps.IM.add k v M) = if k = a then some v else Vellvm.Utils.IntMaps.IM.find a M := by
  have (M : Std.TreeMap Vellvm.Utils.IntMaps.IM.key α Vellvm.Utils.IntMaps.IM.cmp) :
      (M.insert k v).get? a = if k = a then some v else M.get? a := by
    rw [Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_insert, Std.TreeMap.get?_eq_getElem?]
    simp only [Std.LawfulEqCmp.compare_eq_iff_eq]
  exact this M

theorem lookup_add_with_cons {α} (k r : Z) (v : α) (h : Vellvm.Utils.IntMaps.IM.t (List α)) :
    lookup r (add_with k v pure List.cons h) =
      if k = r then some (v :: (lookup r h).getD []) else lookup r h := by
  unfold add_with
  split <;> rename_i hk
  · show Vellvm.Utils.IntMaps.IM.find r (Vellvm.Utils.IntMaps.IM.add k _ h) = _
    rw [IM_find_add']
    split
    · subst k; simp [lookup, hk]; rfl
    · rfl
  · show Vellvm.Utils.IntMaps.IM.find r (Vellvm.Utils.IntMaps.IM.add k _ h) = _
    rw [IM_find_add']
    split
    · subst k; simp [lookup, hk]
    · rfl

theorem add_all_to_heap'_eq (ms : Memory_stack) (root : VPtr) (ks : List VPtr) :
    Memory_stack_memory (add_all_to_heap' ms root ks) = Memory_stack_memory ms ∧
    Memory_stack_frame_stack (add_all_to_heap' ms root ks) = Memory_stack_frame_stack ms ∧
    ∀ r, lookup r (Memory_stack_heap (add_all_to_heap' ms root ks)) =
      if root.1 = r ∧ ks ≠ [] then some (ks.reverse ++ (lookup r (Memory_stack_heap ms)).getD [])
      else lookup r (Memory_stack_heap ms) := by
  induction ks generalizing ms with
  | nil => exact ⟨rfl, rfl, fun r => by simp only [ne_eq, not_true_eq_false, and_false, ite_false]; rfl⟩
  | cons k ks ih =>
    obtain ⟨h1, h2, h3⟩ := ih (add_to_heap ms root k)
    obtain ⟨M, st, H⟩ := ms
    refine ⟨h1, h2, fun r => ?_⟩
    show lookup r (Memory_stack_heap (add_all_to_heap' (add_to_heap _ root k) root ks)) = _
    rw [h3 r]
    have hpi : Vellvm.Semantics.Interfaces.Pointer.ptr_to_int root = root.1 := rfl
    simp only [add_to_heap, lookup_add_with_cons, hpi]
    by_cases hr : root.1 = r
    · by_cases hks : ks = []
      · subst hks; simp [hr]
      · simp [hks, hr]
    · simp [hr]

/-- Vellvm's state after `add_block_to_heap (some aid)` of `bytes` at `addr`: the bytes written at
`addr, addr + 1, …` with allocation `aid`, their addresses added to the heap under the root `addr`
(`malloc_bytes_with_pr`). The provenance counter is left as it is; `MemRel` does not read it. -/
def VState.allocHeap (s : VState) (aid : N) (addr : Z) (bytes : List memory_byte) : VState :=
  let ms := state_memory_stack s
  { state_memory_stack := add_all_to_heap (allocPtrs aid addr bytes.length)
      { Memory_stack_memory := Vellvm.Utils.IntMaps.add_all_index_acc
          (memory_bytes_to_bytes (some aid) bytes) addr (Memory_stack_memory ms)
        Memory_stack_frame_stack := Memory_stack_frame_stack ms
        Memory_stack_heap := Memory_stack_heap ms }
    state_provenance := s.state_provenance }

theorem allocPtrs_head (aid : N) (addr : Z) (n : Nat) (h : 0 < n) :
    allocPtrs aid addr n = (addr, some [aid]) :: (allocPtrs aid addr n).tail := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  simp only [allocPtrs, List.range_succ_eq_map, List.map_cons, List.tail_cons]
  congr
  exact Z.toInt_inj (by rw [Z.toInt_ofInt]; simp)

theorem allocHeap_eq (s : VState) (aid addr bytes) :
    Memory_stack_memory (state_memory_stack (s.allocHeap aid addr bytes)) =
      Vellvm.Utils.IntMaps.add_all_index_acc (memory_bytes_to_bytes (some aid) bytes) addr
        (Memory_stack_memory (state_memory_stack s)) ∧
    Memory_stack_frame_stack (state_memory_stack (s.allocHeap aid addr bytes)) =
      Memory_stack_frame_stack (state_memory_stack s) ∧
    ∀ r, lookup r (Memory_stack_heap (state_memory_stack (s.allocHeap aid addr bytes))) =
      if addr = r ∧ 0 < bytes.length then
        some ((allocPtrs aid addr bytes.length).reverse ++
          (lookup r (Memory_stack_heap (state_memory_stack s))).getD [])
      else lookup r (Memory_stack_heap (state_memory_stack s)) := by
  unfold VState.allocHeap
  simp only
  rcases Nat.eq_zero_or_pos bytes.length with h0 | hpos
  · have : allocPtrs aid addr bytes.length = [] := by simp [allocPtrs, h0]
    rw [this]
    exact ⟨rfl, rfl, fun r => by simp [h0]; rfl⟩
  · rw [allocPtrs_head aid addr _ hpos]
    obtain ⟨h1, h2, h3⟩ := add_all_to_heap'_eq
      { Memory_stack_memory := Vellvm.Utils.IntMaps.add_all_index_acc
          (memory_bytes_to_bytes (some aid) bytes) addr (Memory_stack_memory (state_memory_stack s))
        Memory_stack_frame_stack := Memory_stack_frame_stack (state_memory_stack s)
        Memory_stack_heap := Memory_stack_heap (state_memory_stack s) }
      (addr, some [aid]) ((addr, some [aid]) :: (allocPtrs aid addr bytes.length).tail)
    refine ⟨h1, h2, fun r => ?_⟩
    show lookup r (Memory_stack_heap (add_all_to_heap' _ _ _)) = _
    rw [h3 r, ← allocPtrs_head aid addr _ hpos]
    have hne : allocPtrs aid addr bytes.length ≠ [] := by
      rw [allocPtrs_head aid addr _ hpos]; exact List.cons_ne_nil _ _
    simp [hpos, hne]

theorem read_allocHeap_in (s : VState) (aid addr bytes) (j : Nat) (hj : j < bytes.length) :
    read_byte_raw_mem (Memory_stack_memory (state_memory_stack (s.allocHeap aid addr bytes)))
      (Z.ofInt (addr.toInt + j)) = some (bytes[j], some aid) := by
  rw [(allocHeap_eq s aid addr bytes).1]
  have := find_add_all_index_acc_in (memory_bytes_to_bytes (some aid) bytes) addr
    (Memory_stack_memory (state_memory_stack s)) j (by simpa [memory_bytes_to_bytes_eq] using hj)
  refine this.trans ?_
  simp [memory_bytes_to_bytes_eq]

theorem read_allocHeap_out (s : VState) (aid addr bytes) (a : Z)
    (ha : ∀ j : Nat, j < bytes.length → a ≠ Z.ofInt (addr.toInt + j)) :
    read_byte_raw_mem (Memory_stack_memory (state_memory_stack (s.allocHeap aid addr bytes))) a =
      read_byte_raw_mem (Memory_stack_memory (state_memory_stack s)) a := by
  rw [(allocHeap_eq s aid addr bytes).1]
  exact find_add_all_index_acc_out _ _ _ _ (by simpa [memory_bytes_to_bytes_eq] using ha)

open _root_.LLVM2Lean.IR (BlockMeta Mem BlockId Ptr ListRel) in
/-- **A heap allocation** (`malloc`): Vellvm adds `bytes` (poison, `n = bytes.length > 0` of
them) at a fresh address range `addr …` under a fresh allocation id `aid` and registers them in
its heap under the root `addr`; LLVM2Lean's successful `Mem.malloc` adds an alive heap block of
the same size. The map extended by `aid ↦ (q.blk, addr)` of size `n` relates the new states. -/
theorem MemRel.malloc_fresh {μ : MemMap} {s : VState} {m m' : Mem} (hmem : MemRel μ s m)
    (hw : m.Wf) (aid : N) (haid : μ.ι.blockOf aid = none) (hvo : μ.vo aid = false) (addr : Z)
    (bytes : List memory_byte) (hpois : ∀ mb ∈ bytes, mb = poison_memory_byte)
    (hfree : ∀ i < bytes.length,
      read_byte_raw_mem (Memory_stack_memory (state_memory_stack s)) (Z.ofInt (addr.toInt + i)) =
        none)
    {fam : LLVM2Lean.IR.Fam} {size align c : Nat} {sc : Bool} {q : Ptr}
    (hL : m.malloc fam size align sc c = .ok (q, m')) (hqn : q ≠ Ptr.null)
    (hsize : bytes.length = size) (hpos : 0 < size) :
    MemRel (μ.extend aid q.blk addr bytes.length) (s.allocHeap aid addr bytes) m' := by
  -- LLVM2Lean's side
  obtain ⟨hq, hfq, ⟨a0, hkq⟩, hmo, hfr, hct⟩ := Mem.malloc_fresh hL hqn
  have hq0 : q.blk ≠ 0 := by rw [hq]; exact Nat.ne_of_gt hw.nonnull
  have hne : ∀ b k, m.meta? b = some k → b ≠ q.blk := fun b k hk he => by
    rw [he, hfq] at hk; cases hk
  have hby : ∀ o, m'.byteAt q.blk o = LLVM2Lean.IR.Byte.poison := fun o => by
    unfold Mem.byteAt
    rw [hct]
    apply Std.ExtTreeMap.getD_eq_fallback
    intro hmem
    obtain ⟨k, hk, -⟩ := hw.contents _ _ hmem
    rw [hfq] at hk; cases hk
  have hby' : ∀ b o, m'.byteAt b o = m.byteAt b o := fun b o => by unfold Mem.byteAt; rw [hct]
  have hpb : 0 < bytes.length := hsize ▸ hpos
  obtain ⟨hVm, hVf, hVh⟩ := allocHeap_eq s aid addr bytes
  -- the map
  have hle := MemMap.le_extend haid hvo q.blk addr bytes.length
  have hιx : ∀ x, x ≠ aid → (μ.extend aid q.blk addr bytes.length).ι.blockOf x = μ.ι.blockOf x := fun x hx => by
    simp [MemMap.extend, hx]
  have hsx : ∀ x, x ≠ aid → (μ.extend aid q.blk addr bytes.length).size x = μ.size x := fun x hx => by
    simp [MemMap.extend, hx]
  have hιa : (μ.extend aid q.blk addr bytes.length).ι.blockOf aid = some (q.blk, addr) := by simp [MemMap.extend]
  have hsa : (μ.extend aid q.blk addr bytes.length).size aid = bytes.length := by simp [MemMap.extend]
  have hxa : ∀ x e, μ.ι.blockOf x = some e → x ≠ aid := fun x e hx he => by
    rw [he, haid] at hx; cases hx
  have hoff : ∀ j : Nat, (Z.ofInt (addr.toInt + j)).toInt - addr.toInt = j := fun j => by
    rw [Z.toInt_ofInt]; omega
  have hroot : (addr, some [aid]) ∈ allocPtrs aid addr bytes.length := by
    rw [allocPtrs_head aid addr _ hpb]; exact List.mem_cons_self
  obtain ⟨h1, h2, h3, h4, h5, ⟨fs, g, h6a, h6b, h6c⟩, h7⟩ := hmem
  refine ⟨⟨fun x b base hx => ?_, fun x x' b base base' hx hx' => ?_⟩, fun x b base hx => ?_,
    fun a mb aid' ha => ?_, fun x b base k o hx hk hl ho => ?_, fun b k hb0 hk hl hsz hcp => ?_,
    ?_, ?_⟩
  · -- inj: not the null block
    by_cases hxa' : x = aid
    · subst hxa'; rw [hιa] at hx; cases hx; exact hq0
    · rw [hιx x hxa'] at hx; exact h1.1 x b base hx
  · -- inj: injective
    by_cases e1 : x = aid <;> by_cases e2 : x' = aid
    · rw [e1, e2]
    · subst e1; rw [hιa] at hx; cases hx; rw [hιx x' e2] at hx'
      obtain ⟨k, hk⟩ := h2 x' _ _ hx'; rw [hfq] at hk; cases hk
    · subst e2; rw [hιa] at hx'; cases hx'; rw [hιx x e1] at hx
      obtain ⟨k, hk⟩ := h2 x _ _ hx; rw [hfq] at hk; cases hk
    · rw [hιx x e1] at hx; rw [hιx x' e2] at hx'; exact h1.2 x x' b base base' hx hx'
  · -- mapped
    by_cases hxa' : x = aid
    · subst hxa'; rw [hιa] at hx; cases hx; exact ⟨_, hkq⟩
    · rw [hιx x hxa'] at hx; obtain ⟨k, hk⟩ := h2 x b base hx
      exact ⟨k, (hmo b (hne b k hk)).trans hk⟩
  · -- bytesV
    by_cases hin : ∃ j : Nat, j < bytes.length ∧ a = Z.ofInt (addr.toInt + j)
    · obtain ⟨j, hj, rfl⟩ := hin
      rw [read_allocHeap_in s aid addr bytes j hj] at ha
      cases ha
      refine .inr ⟨aid, q.blk, addr, _, rfl, hιa, hkq, ?_, ?_, fun _ => ?_, (fun h => by cases h),
        (by simp)⟩
      · rw [Z.toInt_ofInt]; omega
      · rw [hoff, hsa]; simpa using hj
      · rw [hoff]; simp only [Int.toNat_natCast]
        rw [ite_eq_left_of_eq_true _ _ (eq_true (by omega))]
        left
        rw [hpois _ (List.getElem_mem hj), hby]
        exact ByteRel.poison _ 0
    · have hout : ∀ j : Nat, j < bytes.length → a ≠ Z.ofInt (addr.toInt + j) := fun j hj he => hin ⟨j, hj, he⟩
      rw [read_allocHeap_out s aid addr bytes a hout] at ha
      rcases h3 a mb aid' ha with ⟨x, e1, hvx⟩ | ⟨x, b, base, k, e1, e2, e3, e4, e5, e6, e7, e8⟩
      · exact .inl ⟨x, e1, hle.vo x hvx⟩
      have hx := hxa x _ e2
      have hb := hne b k e3
      refine .inr ⟨x, b, base, k, e1, (hιx x hx).trans e2, (hmo b hb).trans e3, e4, (by rw [hsx x hx]; exact e5),
        fun hl => ?_, e7, e8⟩
      have := e6 hl
      rw [hby']
      split at this
      · rename_i hc; rw [ite_eq_left_of_eq_true _ _ (eq_true hc)]; exact CellRel.mono hle this
      · rename_i hc; rw [ite_eq_right_of_eq_false _ _ (eq_false hc)]; exact this
  · -- bytesL
    by_cases hxa' : x = aid
    · subst hxa'; rw [hιa] at hx; cases hx; rw [hsa] at ho
      exact ⟨_, read_allocHeap_in s x addr bytes o ho⟩
    · rw [hιx x hxa'] at hx; rw [hsx x hxa'] at ho
      obtain ⟨k0, hk0⟩ := h2 x b base hx
      have hb := hne b k0 hk0
      rw [hmo b hb] at hk
      obtain ⟨mb, hmb⟩ := h4 x b base k o hx hk hl ho
      refine ⟨mb, ?_⟩
      rw [read_allocHeap_out]; · exact hmb
      intro j hj he; rw [he, hfree j hj] at hmb; cases hmb
  · -- alive
    by_cases hb : b = q.blk
    · subst hb; exact ⟨aid, addr, hιa⟩
    · rw [hmo b hb] at hk
      obtain ⟨x, base, hx⟩ := h5 b k hb0 hk hl hsz hcp
      exact ⟨x, base, hle.ι x _ hx⟩
  · -- frames: unchanged on both sides
    refine ⟨fs, g, by rw [hVf]; exact h6a, ?_, fun p hp => ?_⟩
    · rw [hfr]
      refine ListRel_frames_mono hle.ι hle.vo (fun fr' hfr' b hb ⟨k, hk, hsz⟩ => ?_) h6b
      obtain ⟨k0, hk0, -⟩ := hw.owned fr' hfr' b hb
      rw [hmo b (hne b k0 hk0)] at hk
      exact ⟨k, hk, hsz⟩
    · exact GlobalFrame.mono hle.ι hle.vo h6c p hp
  · -- heap
    obtain ⟨t1, t2⟩ := h7
    have hold : ∀ r ps0, lookup r (Memory_stack_heap (state_memory_stack s)) = some ps0 →
        ∀ p ∈ ps0, ∃ y b k fam, VPtr.aid? p = some y ∧
          (μ.extend aid q.blk addr bytes.length).ι.blockOf y = some (b, r) ∧
          m'.meta? b = some k ∧ k.kind = .heap fam ∧ k.live = .alive := by
      intro r ps0 hr0 p hp
      obtain ⟨x, b, k, fam', e1, e2, e3, e4, e5⟩ := t1 r ps0 hr0 p hp
      exact ⟨x, b, k, fam', e1, hle.ι _ _ e2, (hmo b (hne b k e3)).trans e3, e4, e5⟩
    refine ⟨fun r ps hr p hp => ?_, fun b k fam' hk hkind hl hsz => ?_⟩
    · rw [hVh r] at hr
      split at hr
      · rename_i hc
        obtain ⟨rfl, -⟩ := hc
        cases hr
        rcases List.mem_append.1 hp with hp | hp
        · rw [List.mem_reverse] at hp
          obtain ⟨i, -, rfl⟩ := List.mem_map.1 hp
          exact ⟨aid, q.blk, _, fam, rfl, hιa, hkq, rfl, rfl⟩
        · cases hr0 : lookup addr (Memory_stack_heap (state_memory_stack s)) with
          | none => rw [hr0] at hp; cases hp
          | some ps0 => rw [hr0] at hp; exact hold addr ps0 hr0 p hp
      · exact hold r ps hr p hp
    · by_cases hb : b = q.blk
      · subst hb
        refine ⟨aid, addr, _, hιa, (hVh addr).trans (ite_eq_left_of_eq_true _ _ (eq_true ⟨rfl, hpb⟩)), (addr, some [aid]), ?_, rfl⟩
        exact List.mem_append_left _ (List.mem_reverse.2 hroot)
      · rw [hmo b hb] at hk
        obtain ⟨x, r, ps, e1, e2, p, hp, e3⟩ := t2 b k fam' hk hkind hl hsz
        by_cases hc : addr = r ∧ 0 < bytes.length
        · refine ⟨x, r, _, hle.ι _ _ e1, (hVh r).trans (ite_eq_left_of_eq_true _ _ (eq_true hc)), p, ?_, e3⟩
          rw [e2]; exact List.mem_append_right _ hp
        · exact ⟨x, r, ps, hle.ι _ _ e1, (hVh r).trans ((ite_eq_right_of_eq_false _ _ (eq_false hc)).trans e2), p, hp, e3⟩

end Equiv.Bridge
