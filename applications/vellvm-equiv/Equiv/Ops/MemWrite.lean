import Equiv.Ops.Mem
import Equiv.Bridge.MemHeapLemmas
import Equiv.Bridge.Num

/-!
# Writing a byte range of one allocation (shared by `store`, `memset` and `memcpy`)

Vellvm's `write_bytes` through a pointer of allocation `aid` is a loop of `Write_byte`s. Each one
checks, through `access_allowed`, that the byte it overwrites belongs to `aid`
(Vellvm/Semantics/Implementations/Memory.lean, `write_byte`).

* `runMemE_write_bytes`: when every byte of the range is a byte of `aid`, the loop returns the
  state whose byte map is `setRange`, in closed form.
* `runMemE_loop_write_ub`: at the first byte that is not (absent, or of another allocation), the
  loop is UB.
* `MemRel.writeRange`: writing related bytes on both sides preserves `MemRel μ`. LLVM2Lean's side is
  `Mem.writeBytes b o lbs`. Its proof uses `MemRel.update_range`.
-/
open Equiv.Bridge Equiv.Ops
open Vellvm.Semantics.Implementations.IPtrInfinite (IPZ IPZTheory)
open Vellvm.Semantics.Implementations.ParamsV (ParamsV)
open Vellvm.Semantics.Implementations.Memory
open Vellvm.Semantics.MemoryBytes (memory_byte)
open Vellvm.Semantics.EOU (EOU)
attribute [local instance] IPZ IPZTheory MemoryModelPrimitivesV

namespace Equiv.Ops

theorem N_length_h_toNat {A : Type} (l : List A) (acc : N) :
    (Vellvm.Utils.ListUtil.N.length_h l acc).toNat = l.length + acc.toNat := by
  induction l generalizing acc with
  | nil => simp [Vellvm.Utils.ListUtil.N.length_h]
  | cons a l ih =>
    simp only [Vellvm.Utils.ListUtil.N.length_h, ih, List.length_cons]
    rw [Equiv.Bridge.Num.N_add_toNat]; have : (Npos xH).toNat = 1 := rfl; omega

theorem N_length_toNat {A : Type} (l : List A) : (Vellvm.Utils.ListUtil.N.length l).toNat = l.length := by
  have := N_length_h_toNat l N0; exact this

/-- Vellvm's state with its byte map replaced. -/
def VState.setMem (s : VState) (M : @memory ParamsV) : VState :=
  { state_memory_stack :=
      { Memory_stack_memory := M
        Memory_stack_frame_stack := Memory_stack_frame_stack (state_memory_stack s)
        Memory_stack_heap := Memory_stack_heap (state_memory_stack s) }
    state_provenance := s.state_provenance }

abbrev memV (s : VState) : @memory ParamsV := Memory_stack_memory (state_memory_stack s)

theorem write_byte_owned (s : VState) (a : Z) (aid : N) (b : memory_byte) (mb)
    (h : read_byte_raw_mem (memV s) a = some (mb, some aid)) :
    runMemE (Write_byte (a, some [aid]) b) s =
      .raise_ret (VState.setMem s (set_byte_raw_mem (memV s) a (b, some aid)), ()) := by
  simp only [read_byte_raw_mem] at h
  simp [Write_byte, read_byte_raw, set_byte_raw, read_byte_raw_mem, get_mem, upd_mem, app_mem, runMemE, h,
    Vellvm.Semantics.Interfaces.Memory.get, Vellvm.Semantics.Interfaces.Memory.put, bind, pure,
    Vellvm.Semantics.Interfaces.Memory.state_get_memory, Vellvm.Semantics.Interfaces.Pointer.ptr_provenance, Vellvm.Semantics.Interfaces.Provenance.access_allowed,
    Vellvm.Semantics.Interfaces.Pointer.ptr_to_int, Vellvm.Semantics.Interfaces.IPtr.to_Z]
  have hr : aid.eqb aid = true := by rw [Equiv.Bridge.Num.N_eqb_toNat]; simp
  rw [if_pos hr]; rfl


/-- Vellvm's byte map after writing `bs` at `a, a + 1, …` with allocation `aid`. -/
def setRange (M : @memory ParamsV) (aid : N) (a : Int) : List memory_byte → @memory ParamsV
  | [] => M
  | x :: xs => setRange (set_byte_raw_mem M (Z.ofInt a) (x, some aid)) aid (a + 1) xs

theorem find_setRange (aid : N) : ∀ (bs : List memory_byte) (M : @memory ParamsV) (a : Int) (z : Z),
    read_byte_raw_mem (setRange M aid a bs) z =
      if h : a ≤ z.toInt ∧ z.toInt < a + bs.length then some (bs[(z.toInt - a).toNat]'(by omega), some aid)
      else read_byte_raw_mem M z
  | [], M, a, z => by simp [setRange]; omega
  | x :: xs, M, a, z => by
    rw [setRange, find_setRange aid xs]
    simp only [read_byte_raw_mem, set_byte_raw_mem, IM_find_add']
    by_cases h1 : a + 1 ≤ z.toInt ∧ z.toInt < a + 1 + xs.length
    · rw [dif_pos h1, dif_pos (by simp; omega)]
      have : (z.toInt - a).toNat = (z.toInt - (a + 1)).toNat + 1 := by omega
      simp [this]
    · rw [dif_neg h1]
      by_cases h2 : z.toInt = a
      · have hz : Z.ofInt a = z := by rw [← h2]; exact Equiv.Bridge.Num.Z_ofInt_toInt z
        rw [if_pos hz, dif_pos (by simp; omega)]
        simp [h2]
      · have hz : Z.ofInt a ≠ z := by intro e; apply h2; rw [← e, Z.toInt_ofInt]
        rw [if_neg hz, dif_neg (by simp; omega)]

theorem zip_acc_go_eq {X Y : Type} : ∀ (acc : List (X × Y)) (xs : List X) (ys : List Y),
    Vellvm.Utils.ListUtil.zip_acc_go acc xs ys = acc.reverse ++ List.zip xs ys
  | acc, [], _ => by simp [Vellvm.Utils.ListUtil.zip_acc_go, List.reverseAux_eq]
  | acc, _ :: _, [] => by simp [Vellvm.Utils.ListUtil.zip_acc_go, List.reverseAux_eq]
  | acc, x :: xs, y :: ys => by
    rw [Vellvm.Utils.ListUtil.zip_acc_go, zip_acc_go_eq]; simp

theorem zip_acc_eq {X Y : Type} (xs : List X) (ys : List Y) :
    Vellvm.Utils.ListUtil.zip_acc xs ys = List.zip xs ys := by
  simp [Vellvm.Utils.ListUtil.zip_acc, zip_acc_go_eq]

theorem allocPtrs_succ (aid : N) (a : Z) (n : Nat) :
    allocPtrs aid a (n + 1) = (Z.ofInt a.toInt, some [aid]) :: allocPtrs aid (Z.ofInt (a.toInt + 1)) n := by
  simp only [allocPtrs, List.range_succ_eq_map, List.map_cons, List.map_map]
  congr 1
  · simp
  · refine List.map_congr_left fun i _ => ?_
    simp only [Z.toInt_ofInt, Function.comp_apply]; congr 2; push_cast; omega

/-- **Vellvm's write loop** over the pointers of allocation `aid` from `a`, every byte of the
range a byte of `aid`: the bytes set, nothing else changed. -/
theorem runMemE_loop_write (aid : N)
    (f : VPtr × memory_byte → Vellvm.Semantics.Interfaces.Memory.memM Unit)
    (hf : ∀ x, f x = Write_byte x.1 x.2) :
    ∀ (bs : List memory_byte) (a : Z) (s : VState),
    (∀ i < bs.length, ∃ mb, read_byte_raw_mem (memV s) (Z.ofInt (a.toInt + i)) = some (mb, some aid)) →
    runMemE (Vellvm.Utils.ListUtil.loop_monad f (List.zip (allocPtrs aid a bs.length) bs)) s =
      .raise_ret (VState.setMem s (setRange (memV s) aid a.toInt bs), ())
  | [], a, s, _ => by
    simp [allocPtrs, setRange, Vellvm.Utils.ListUtil.loop_monad, runMemE, VState.setMem]
  | x :: xs, a, s, hown => by
    rw [List.length_cons, allocPtrs_succ, List.zip_cons_cons]
    show runMemE (Vellvm.Semantics.Interfaces.Memory.memS_bind (f _) _) s = _
    rw [runMemE_bind, hf]
    obtain ⟨mb, hmb⟩ := hown 0 (by simp)
    have e0 : Z.ofInt (a.toInt + ((0 : Nat) : Int)) = Z.ofInt a.toInt := by simp
    rw [e0] at hmb
    rw [write_byte_owned s _ aid x mb hmb]
    show runMemE _ _ = _
    rw [runMemE_loop_write aid f hf xs _ _ ?_]
    · simp only [VState.setMem, setRange, Z.toInt_ofInt]
    · intro i hi
      obtain ⟨mb', h'⟩ := hown (i + 1) (by simp; omega)
      refine ⟨mb', ?_⟩
      simp only [VState.setMem, memV, read_byte_raw_mem, set_byte_raw_mem, IM_find_add', Z.toInt_ofInt]
      rw [if_neg]
      · simp only [read_byte_raw_mem] at h'; rw [← h']; congr 2; push_cast; omega
      · intro e; have := congrArg Z.toInt e; simp [Z.toInt_ofInt] at this; omega


/-- **Vellvm's `write_bytes`** through a pointer of allocation `aid`, every byte of the range a byte
of `aid` (the check of `Write_byte`): the bytes set with allocation `aid`; frames, heap and
provenance unchanged. -/
theorem runMemE_write_bytes (s : VState) (a : Z) (aid : N) (bs : List memory_byte)
    (hown : ∀ i < bs.length, ∃ mb, read_byte_raw_mem (memV s) (Z.ofInt (a.toInt + i)) = some (mb, some aid)) :
    runMemE (write_bytes (a, some [aid]) bs) s =
      .raise_ret (VState.setMem s (setRange (memV s) aid a.toInt bs), ()) := by
  simp only [write_bytes, Equiv.Sim.memS_bind_eq, runMemE_bind, runMemE_lift, get_consecutive_ptrs_eq,
    N_length_toNat]
  show runMemE _ s = _
  rw [zip_acc_eq]
  exact runMemE_loop_write aid _ (fun x => by cases x; rfl) bs a s hown


/-- The bytes of an alive mapped allocation are Vellvm bytes of that allocation (`MemRel.bytesL`). -/
theorem _root_.Equiv.Bridge.MemRel.own_range {μ : MemMap} {s : VState} {m : LLVM2Lean.IR.Mem} (hmem : MemRel μ s m)
    {aid : N} {b : LLVM2Lean.IR.BlockId} {base : Z} (hι : μ.ι.blockOf aid = some (b, base))
    {k : LLVM2Lean.IR.BlockMeta} (hk : m.meta? b = some k) (hal : k.live = .alive)
    (o n : Nat) (hsz : o + n ≤ μ.size aid) :
    ∀ i < n, ∃ mb, read_byte_raw_mem (memV s) (Z.ofInt ((Z.ofInt (base.toInt + o)).toInt + i)) = some (mb, some aid) := by
  intro i hi
  have := hmem.bytesL aid b base k (o + i) hι hk hal (by omega)
  rw [Z.toInt_ofInt]; push_cast at this ⊢; rw [Int.add_assoc]; exact this

/-- **A write of related byte lists at offset `o` of one alive allocation** (`store`, `memset`,
`memcpy`'s destination): Vellvm's bytes `vbs` set from `base + o` with allocation `aid`
(`runMemE_write_bytes`) against LLVM2Lean's `Mem.writeBytes b o lbs`, the lists related byte by byte
by `CellRel` (so a write over initialiser padding needs `ByteRel`, as `load_agree`'s `hnopad`). -/
theorem _root_.Equiv.Bridge.MemRel.writeRange {μ : MemMap} {s : VState} {m : LLVM2Lean.IR.Mem} (hmem : MemRel μ s m)
    {aid : N} {b : LLVM2Lean.IR.BlockId} {base : Z} (hι : μ.ι.blockOf aid = some (b, base))
    {k : LLVM2Lean.IR.BlockMeta} (hk : m.meta? b = some k) (hal : k.live = .alive)
    (o : Nat) (vbs : List memory_byte) (lbs : List LLVM2Lean.IR.Byte) (hlen : vbs.length = lbs.length)
    (hsz : o + lbs.length ≤ μ.size aid) (hksz : o + lbs.length ≤ k.size)
    (hrel : ∀ i (h : i < lbs.length), CellRel μ b k (o + i) (vbs[i]'(by omega)) lbs[i]) :
    MemRel μ (VState.setMem s (setRange (memV s) aid (base.toInt + o) vbs)) (m.writeBytes b o lbs) := by
  refine MemRel.update_range hmem hι hk hal o lbs hsz hksz ?_ ?_ ?_ rfl rfl
  · intro a h1 h2
    simp only [VState.setMem]
    rw [find_setRange, dif_pos ⟨by omega, by omega⟩]
    refine ⟨_, rfl, ?_⟩
    have hi : (a.toInt - base.toInt).toNat - o < lbs.length := by omega
    have e1 : (a.toInt - base.toInt).toNat = o + ((a.toInt - base.toInt).toNat - o) := by omega
    have e2 : (a.toInt - (base.toInt + o)).toNat = (a.toInt - base.toInt).toNat - o := by omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
    have := hrel _ hi
    rw [← e1] at this
    simp only [e2]; exact this
  · intro a h1 h2
    have := hmem.bytesL aid b base k (a.toInt - base.toInt).toNat hι hk hal (by omega)
    have ea : Z.ofInt (base.toInt + ((a.toInt - base.toInt).toNat : Int)) = a := by
      rw [← Equiv.Bridge.Num.Z_ofInt_toInt a]; congr 1; rw [Z.toInt_ofInt]; omega
    rw [ea] at this; exact this
  · intro a h
    simp only [VState.setMem]
    rw [find_setRange, dif_neg (by omega)]


/-- A byte Vellvm's `Write_byte` through a pointer of `aid` refuses: absent, or of another
allocation. -/
def NotOwned (M : @memory ParamsV) (aid : N) (a : Z) : Prop :=
  read_byte_raw_mem M a = none ∨ ∃ mb aid', read_byte_raw_mem M a = some (mb, some aid') ∧ aid' ≠ aid

theorem write_byte_notOwned (s : VState) (a : Z) (aid : N) (b : memory_byte)
    (h : NotOwned (memV s) aid a) : ∃ e, runMemE (Write_byte (a, some [aid]) b) s = .raise_ub e := by
  rcases h with h | ⟨mb, aid', h, hne⟩
  · simp only [read_byte_raw_mem] at h
    simp [Write_byte, read_byte_raw, read_byte_raw_mem, runMemE, h,
      Vellvm.Semantics.Interfaces.Memory.get, bind, pure,
      Vellvm.Semantics.Interfaces.Memory.state_get_memory,
      Vellvm.Semantics.Interfaces.Pointer.ptr_to_int, Vellvm.Semantics.Interfaces.IPtr.to_Z]
  · simp only [read_byte_raw_mem] at h
    have hr : aid'.eqb aid = false := by rw [Equiv.Bridge.Num.N_eqb_toNat]; simp; intro e; exact hne (Equiv.Bridge.Num.N_toNat_inj e)
    simp [Write_byte, read_byte_raw, read_byte_raw_mem, runMemE, h,
      Vellvm.Semantics.Interfaces.Memory.get, bind, pure,
      Vellvm.Semantics.Interfaces.Memory.state_get_memory, Vellvm.Semantics.Interfaces.Pointer.ptr_provenance,
      Vellvm.Semantics.Interfaces.Provenance.access_allowed,
      Vellvm.Semantics.Interfaces.Pointer.ptr_to_int, Vellvm.Semantics.Interfaces.IPtr.to_Z]
    rw [hr]; exact ⟨_, rfl⟩

/-- **Vellvm's write loop is UB** at the first byte of the range that is not a byte of `aid`,
when every byte before it is one (bytes written keep their allocation). -/
theorem runMemE_loop_write_ub (aid : N)
    (f : VPtr × memory_byte → Vellvm.Semantics.Interfaces.Memory.memM Unit)
    (hf : ∀ x, f x = Write_byte x.1 x.2) :
    ∀ (bs : List memory_byte) (a : Z) (s : VState) (i : Nat), i < bs.length →
    (∀ j < i, ∃ mb, read_byte_raw_mem (memV s) (Z.ofInt (a.toInt + j)) = some (mb, some aid)) →
    NotOwned (memV s) aid (Z.ofInt (a.toInt + i)) →
    ∃ e, runMemE (Vellvm.Utils.ListUtil.loop_monad f (List.zip (allocPtrs aid a bs.length) bs)) s = .raise_ub e
  | [], _, _, _, hi, _, _ => absurd hi (Nat.not_lt_zero _)
  | x :: xs, a, s, i, hi, hpre, hno => by
    rw [List.length_cons, allocPtrs_succ, List.zip_cons_cons]
    show ∃ e, runMemE (Vellvm.Semantics.Interfaces.Memory.memS_bind (f _) _) s = _
    rw [runMemE_bind, hf]
    cases i with
    | zero =>
      rw [show ((0:Nat):Int) = 0 from rfl, Int.add_zero] at hno
      obtain ⟨e, he⟩ := write_byte_notOwned s _ aid x hno
      rw [he]; exact ⟨e, rfl⟩
    | succ j =>
      obtain ⟨mb, hmb⟩ := hpre 0 (Nat.succ_pos _)
      rw [show ((0:Nat):Int) = 0 from rfl, Int.add_zero] at hmb
      rw [write_byte_owned s _ aid x mb hmb]
      show ∃ e, runMemE _ _ = _
      have hne : ∀ k : Nat, Z.ofInt (a.toInt + 1 + (k : Int)) ≠ Z.ofInt a.toInt := by
        intro k e; have := congrArg Z.toInt e; simp [Z.toInt_ofInt] at this; omega
      have hsh : ∀ k : Nat, Z.ofInt (a.toInt + 1 + (k : Int)) = Z.ofInt (a.toInt + ((k + 1 : Nat) : Int)) := by
        intro k; congr 1; push_cast; omega
      apply runMemE_loop_write_ub aid f hf xs _ _ j (by simp at hi; omega)
      · intro k hk
        simp only [VState.setMem, memV, read_byte_raw_mem, set_byte_raw_mem, IM_find_add', Z.toInt_ofInt] at hpre ⊢
        rw [if_neg (Ne.symm (hne k)), hsh]; exact hpre (k+1) (by omega)
      · simp only [VState.setMem, memV, NotOwned, read_byte_raw_mem, set_byte_raw_mem, IM_find_add', Z.toInt_ofInt] at hno ⊢
        rw [if_neg (Ne.symm (hne j)), hsh]; exact hno


/-- An owned byte of `aid` at `a`. -/
abbrev OwnedAt (M : @memory ParamsV) (aid : N) (a : Z) : Prop :=
  ∃ mb, read_byte_raw_mem M a = some (mb, some aid)

theorem first_notOwned (P Q : Nat → Prop) (hd : ∀ i, P i ∨ Q i) :
    ∀ i0, Q i0 → ∃ i ≤ i0, Q i ∧ ∀ j < i, P j := by
  intro i0
  induction i0 using Nat.strongRecOn with
  | ind i0 ih =>
    intro hq
    by_cases h : ∀ j < i0, P j
    · exact ⟨i0, Nat.le_refl _, hq, h⟩
    · have : ∃ j < i0, ¬ P j := by
        apply Classical.byContradiction; intro hn; apply h; intro j hj
        exact Classical.byContradiction fun hp => hn ⟨j, hj, hp⟩
      obtain ⟨j, hj, hpj⟩ := this
      have hqj : Q j := (hd j).resolve_left hpj
      obtain ⟨i, hi, h1, h2⟩ := ih j hj hqj
      exact ⟨i, by omega, h1, h2⟩

/-- **Vellvm's `write_bytes` is UB** when a byte of the range is not one of `aid`, every byte of
the range being one of `aid` or `NotOwned` (no byte without an allocation, which `MemRel` gives). -/
theorem runMemE_write_bytes_ub (s : VState) (a : Z) (aid : N) (bs : List memory_byte)
    (hd : ∀ i < bs.length, OwnedAt (memV s) aid (Z.ofInt (a.toInt + i)) ∨
      NotOwned (memV s) aid (Z.ofInt (a.toInt + i)))
    (hex : ∃ i < bs.length, NotOwned (memV s) aid (Z.ofInt (a.toInt + i))) :
    ∃ e, runMemE (write_bytes (a, some [aid]) bs) s = .raise_ub e := by
  obtain ⟨i0, hi0, hq0⟩ := hex
  obtain ⟨i, hi, hq, hp⟩ := first_notOwned
    (fun i => i < bs.length → OwnedAt (memV s) aid (Z.ofInt (a.toInt + i)))
    (fun i => i < bs.length ∧ NotOwned (memV s) aid (Z.ofInt (a.toInt + i)))
    (fun i => by
      by_cases h : i < bs.length
      · rcases hd i h with h' | h'
        · exact .inl fun _ => h'
        · exact .inr ⟨h, h'⟩
      · exact .inl fun h' => absurd h' h) i0 ⟨hi0, hq0⟩
  simp only [write_bytes, Equiv.Sim.memS_bind_eq, runMemE_bind, runMemE_lift, get_consecutive_ptrs_eq,
    N_length_toNat]
  show ∃ e, runMemE _ s = _
  rw [zip_acc_eq]
  exact runMemE_loop_write_ub aid _ (fun x => by cases x; rfl) bs a s i hq.1
    (fun j hj => hp j hj (by omega)) hq.2


open LLVM2Lean.IR (Mem) in
theorem blockPtr_off_toNat (b : LLVM2Lean.IR.BlockId) (addr base : Z)
    (h0 : 0 ≤ addr.toInt - base.toInt) (h1 : addr.toInt - base.toInt < 2 ^ 64) :
    (blockPtr b addr base).off.toNat = (addr.toInt - base.toInt).toNat := by
  simp only [blockPtr, BitVec.toNat_ofInt]
  rw [Int.emod_eq_of_lt h0 (by omega)]

/-- Every byte of Vellvm's memory is one of `aid` or `NotOwned` (MemRel: each present byte has an
allocation). -/
theorem _root_.Equiv.Bridge.MemRel.owned_or_not {μ : MemMap} {s : VState} {m : LLVM2Lean.IR.Mem} (hmem : MemRel μ s m)
    (aid : N) (a : Z) : OwnedAt (memV s) aid a ∨ NotOwned (memV s) aid a := by
  cases h : read_byte_raw_mem (memV s) a with
  | none => exact .inr (.inl h)
  | some p =>
    obtain ⟨mb, aid'⟩ := p
    obtain ⟨aid'', e⟩ := hmem.bytesV_aid h
    subst e
    by_cases he : aid'' = aid
    · subst he; exact .inl ⟨mb, h⟩
    · exact .inr (.inr ⟨mb, aid'', h, he⟩)

/-- A byte of `aid` sits at an offset of `[0, μ.size aid)` from its base, in the block's bounds
when that is alive and not a function. -/
theorem _root_.Equiv.Bridge.MemRel.owned_offset {μ : MemMap} {s : VState} {m : LLVM2Lean.IR.Mem} (hmem : MemRel μ s m)
    {aid : N} {b : LLVM2Lean.IR.BlockId} {base : Z} (hι : μ.ι.blockOf aid = some (b, base))
    {k : LLVM2Lean.IR.BlockMeta} (hk : m.meta? b = some k) {a : Z}
    (ho : OwnedAt (memV s) aid a) :
    base.toInt ≤ a.toInt ∧ (a.toInt - base.toInt).toNat < μ.size aid ∧ k.live ≠ .freed ∧
      (k.live = .alive → k.kind ≠ .func → (a.toInt - base.toInt).toNat < k.size) := by
  obtain ⟨mb, h⟩ := ho
  obtain ⟨aid', b', base', k', e1, e2, e3, e4, e5, e6, -, e8⟩ :=
    hmem.bytesV' a mb aid h (VOnly.not_mapped hι)
  cases e1; rw [hι] at e2; cases e2; rw [hk] at e3; cases e3
  refine ⟨e4, e5, e8, fun hal hf => ?_⟩
  have := e6 hal
  split at this
  · assumption
  · exact absurd this hf


theorem setMem_memV (s : VState) : VState.setMem s (memV s) = s := by
  cases s with | mkState ms pr => cases ms; rfl

open LLVM2Lean.IR (Mem) in
/-- **The core of `memset`**: `n` copies of related bytes written through an allocation's pointer. -/
theorem memset_core (μ : MemMap) (s : VState) (m : Mem) (hmem : MemRel μ s m)
    (addr : Z) (aid : N) (b : LLVM2Lean.IR.BlockId) (base : Z)
    (hι : μ.ι.blockOf aid = some (b, base)) (hlo : base.toInt ≤ addr.toInt)
    (hoff : addr.toInt - base.toInt < 2 ^ 64) (n : Nat) (vb : memory_byte) (lb : LLVM2Lean.IR.Byte)
    (hrel : ByteRel μ.ι vb lb)
    (hacc : 0 < n → AccessOk m (blockPtr b addr base) n 1 (μ.size aid) true) :
    MemResultRel.Strict (fun (s', _) (_, m') => MemRel μ s' m')
      (runMemE (write_bytes (addr, some [aid]) (List.replicate n vb)) s)
      ((if n = 0 then (Except.ok m : Except LLVM2Lean.IR.Outcome Mem) else do
        let _ ← m.check (blockPtr b addr base) n 1 .write
        return m.writeBytes b (blockPtr b addr base).off.toNat (List.replicate n lb)).map ((), ·)) := by
  have hb0 : b ≠ 0 := hmem.inj.1 _ _ _ hι
  obtain ⟨k, hk⟩ := hmem.mapped _ _ _ hι
  have hofn := blockPtr_off_toNat b addr base (by omega) hoff
  generalize ho : (addr.toInt - base.toInt).toNat = o at hofn
  have hao : addr = Z.ofInt (base.toInt + o) := by
    rw [← Equiv.Bridge.Num.Z_ofInt_toInt addr]; congr 1; omega
  have hown := hmem.owned_or_not aid
  by_cases hn : n = 0
  · subst hn
    rw [if_pos rfl]
    have := runMemE_write_bytes s addr aid [] (fun i h => absurd h (Nat.not_lt_zero _))
    simp only [List.replicate] at this ⊢
    rw [this]
    simp only [setRange, setMem_memV]
    exact .val _ _ hmem
  rw [if_neg hn]
  have hA := hacc (Nat.pos_of_ne_zero hn)
  -- Vellvm is UB when a byte of the range is not one of `aid`
  have vub : ∀ i < n, NotOwned (memV s) aid (Z.ofInt (addr.toInt + i)) →
      ∃ e, runMemE (write_bytes (addr, some [aid]) (List.replicate n vb)) s = .raise_ub e :=
    fun i hi hno => runMemE_write_bytes_ub s addr aid _ (fun j _ => hown _)
      ⟨i, by simpa using hi, hno⟩
  -- the byte at offset `o + i` from `base` is `addr + i`
  have hoffs : ∀ i : Nat, OwnedAt (memV s) aid (Z.ofInt (addr.toInt + i)) →
      o + i < μ.size aid ∧ k.live ≠ .freed ∧ (k.live = .alive → k.kind ≠ .func → o + i < k.size) := by
    intro i hi
    obtain ⟨h1, h2, h3, h4⟩ := hmem.owned_offset hι hk hi
    rw [Z.toInt_ofInt] at h1 h2 h4
    have e : (addr.toInt + ↑i - base.toInt).toNat = o + i := by omega
    rw [e] at h2 h4
    exact ⟨h2, h3, h4⟩
  have ubL : ∀ (why : String) (x : Except LLVM2Lean.IR.Outcome Mem), x = .error (.ub why) →
      (∃ i < n, NotOwned (memV s) aid (Z.ofInt (addr.toInt + i))) →
      MemResultRel.Strict (fun (s', _) (_, m') => MemRel μ s' m')
        (runMemE (write_bytes (addr, some [aid]) (List.replicate n vb)) s) (x.map ((), ·)) := by
    rintro why x rfl ⟨i, hi, hno⟩
    obtain ⟨e, he⟩ := vub i hi hno
    rw [he]; exact .ub e why
  unfold LLVM2Lean.IR.Mem.check
  simp only [if_neg hb0, hk]
  rw [if_neg hn]
  -- the liveness
  by_cases hfr : k.live = .freed
  · rw [if_pos hfr]
    refine ubL _ _ rfl ⟨0, Nat.pos_of_ne_zero hn, ?_⟩
    rcases hown (Z.ofInt (addr.toInt + ((0 : Nat) : Int))) with h | h
    · exact absurd hfr (hoffs 0 h).2.1
    · exact h
  rw [if_neg hfr]
  have hdead : k.live ≠ .dead := hA.notDead k hk
  have hal : k.live = .alive := by cases h : k.live <;> simp_all
  have hhid := hA.notHidden k hk hal
  have hro := hA.writable k hk hal rfl
  have hfn := hA.notFunc k hk
  have hali := hA.aligned k hk hal
  simp only [hhid, hro, hal, Bool.false_eq_true, and_false, if_false]
  simp only [reduceCtorEq, and_false, if_false, false_and]
  by_cases hsz : k.size < (blockPtr b addr base).off.toNat + n
  · rw [if_pos hsz]
    rw [hofn] at hsz
    refine ubL _ _ rfl ⟨k.size - o, by omega, ?_⟩
    rcases hown (Z.ofInt (addr.toInt + ((k.size - o : Nat) : Int))) with h | h
    · have := (hoffs _ h).2.2 hal hfn; omega
    · exact h
  rw [if_neg hsz]
  have hali1 : k.alignsAt (blockPtr b addr base).off 1 := ⟨hali.1, Nat.mod_one _, Nat.mod_one _⟩
  have hali1' : k.alignsAt (BitVec.ofInt 64 (addr.toInt - base.toInt)) 1 := hali1
  rw [if_neg (fun h => h ⟨hali1'.1, .inl hali1'.2.1, .inl hali1'.2.2⟩)]
  have hofn' : (BitVec.ofInt 64 (addr.toInt - base.toInt)).toNat = o := hofn
  rw [hofn']
  rw [hofn] at hsz
  have hle : o + n ≤ μ.size aid := by have := hA.size k hk (by rw [hofn]; omega); rwa [hofn] at this
  have hown' := hmem.own_range hι hk hal o n hle
  have hwr := runMemE_write_bytes s addr aid (List.replicate n vb) (by
    intro i hi; simp only [List.length_replicate] at hi
    have := hown' i hi; rw [← hao] at this; exact this)
  rw [hwr]
  refine .val _ _ ?_
  have := hmem.writeRange hι hk hal o (List.replicate n vb) (List.replicate n lb) (by simp)
    (by simpa using hle) (by simp; omega) (fun i h => .inl (by simpa using hrel))
  have e : addr.toInt = base.toInt + o := by omega
  rw [e]; exact this

end Equiv.Ops
