import Equiv.Ops.Mem
import Equiv.Ops.MemWrite
import Equiv.Ops.MemRead
import Vellvm.Semantics.IntrinsicsDefinitions
import Equiv.Bridge.MemHeapLemmas
import Equiv.Bridge.Num

/-!
# The heap operations and the memory intrinsics under `MemRel μ`

The heap operations, in the shape of `Equiv/Ops/Mem.lean` (`load`, `store`, `alloca`,
`getelementptr`): Vellvm's handler run by `runMemE`, LLVM2Lean's operation on `Mem`, related by
`MemResultRel` (or `.Strict`) from states related by `MemRel μ` with `μ.PadOf gs`, `μ` changing
only by `MemMap.Le`.

## The two sides

* **Vellvm.** `malloc` and `free` are intrinsics (`lookup_intrinsic`,
  `IntrinsicsDefinitions.lean:361-370`), handled by `handle_intrinsicM`
  (`Implementations/Memory.lean:349-363`): `handle_malloc args' 8` (an 8-aligned block,
  `Memory.lean:329-336`, `:365`), `handle_free` (`:338-349`, by the address alone: `Free` looks the
  address up among the heap roots, `:656-666`), `handle_memcpy`/`handle_memset` (`:268-323`).
  `llvm.lifetime.*` is not an intrinsic of Vellvm (`lifetime_not_intrinsic`): the call is left to the
  driver (D-0028).
* **LLVM2Lean.** `Mem.malloc m .malloc n 16 ok c` (`Mem.lean:1287`; the C library's call,
  `Sem/Libc/Stdlib.lean:25-28`, asks for alignment 16), `Mem.free m .malloc p` (`:1312`; the call,
  `Libc/Base.lean:539`, first resolves a pointer without provenance and runs `freeGuard`),
  `Mem.memcpy` (`:1435`), `Mem.memset` (`:1463`), `Mem.lifetime` (`:1264`).

The statements are at the memory operation: the call-level steps around them
(argument conversion `dvalue_to_dvalue_base`, `natArg`, `freeGuard`'s attribute checks, `errno`) are
the instruction simulation's.

## Hypotheses, each a recorded difference or a scope restriction

* `malloc`: a positive size (**D-0004**, **D-0005**: a zero-size block has no bytes, so Vellvm
  registers no heap root and gives the next block the same address), below `2^63` (LLVM2Lean returns
  null from `2^63` on, Vellvm allocates: a failing `malloc` is allowed, C17 7.22.3p1, so this is H2,
  not a difference; contrast **D-0036**, where the `alloca` is UB), and the oracle's answer `succeed`
  (LLVM2Lean may fail an allocation, Vellvm never does: H2, as `alloca`'s out-of-memory). Addresses
  are not related (`MemRel` does not compare them), so the alignment `8` against `16` (**D-0039**)
  shows only in an access with an explicit alignment (`MemDiff.lean`).
* `free`: the pointer is an allocation's (`PtrRel.alloc`) whose block, if it is an alive heap
  block, has positive size (**D-0004**); every Vellvm heap root at the pointer's address belongs to
  the pointer's own allocation (`free` by address in Vellvm: an interior pointer at another block's
  start, or a dangling pointer at a reused address, frees the other block in Vellvm, UB in
  LLVM2Lean: **D-0042**, `free_by_address`); the block is not of a C++ family (Vellvm has no
  `operator new`). A heap block of the pointer is not dead (LLVM2Lean's `free` accepts a dead
  heap block). Vellvm's state satisfies `VHeapBytes`: each heap root has pointers, each at a byte
  of its allocation, and they cover the allocation's bytes. This invariant is not proved here: the
  instruction simulation must establish and maintain it. `free(null)` is `free_null`.
* `memcpy`, `memset`: the destination is an `AccessOk` write of `len` bytes at alignment 1, the
  source an `AccessOk` read with no initialiser padding (**D-0027**) among its bytes; `AccessOk`
  names **D-0001**, **D-0008**, **D-0021**, **D-0026**, **D-0028**.
  The offsets are bounded on both sides, in two hypotheses each: `hlo` (`memset`), `hdlo` and `hslo`
  (`memcpy`) are the lower halves, `base ≤ addr`, and `hoff`, `hdoff`, `hsoff` the upper halves,
  `addr - base < 2^64` (as `free_agree`'s two-sided `hoff`, in one conjunction there).
  The lower half leaves out a `memset`/`memcpy` below its allocation's base, which these lemmas do
  not cover: there the Vellvm byte at `addr` is not the allocation's, so the access is UB in Vellvm,
  and LLVM2Lean's 64-bit offset wraps and is out of bounds (UB) except within `size` of `-2^64`.
* `lifetime`: no agreement statement (**D-0028**, scope: Vellvm stops on the call).

All statements of this file are proved (no `sorry`). `memcpy` takes `m.Wf` (two alive blocks are
disjoint, so the overlap checks of the two sides agree) and its proof is in `Equiv/Ops/MemRead.lean`
(`memcpy_core`); `memset`'s core is in `Equiv/Ops/MemWrite.lean`.
-/

namespace Equiv.Ops

open Equiv.Bridge
open Vellvm.Semantics.Implementations.IPtrInfinite (IPZ IPZTheory)
open Vellvm.Semantics.Implementations.ParamsV (ParamsV)
open Vellvm.Semantics.Implementations.Memory (handle_malloc handle_free handle_memcpy handle_memset
  MemoryModelPrimitivesV state_memory_stack Memory_stack_heap)
open Vellvm.Semantics.IntrinsicsDefinitions (lookup_intrinsic intrinsic_family)
open Vellvm.Syntax.DynamicTypes (dtyp dtyp_base)
open Vellvm.Semantics.DynamicValues (dvalue dvalue_base)
open Vellvm.Semantics.EOU (EOU)
open LLVM2Lean.IR (Val Outcome Mem PPtr Ptr Ty PVal Fam)

attribute [local instance] IPZ IPZTheory MemoryModelPrimitivesV

/-! ## Vellvm's intrinsic table on the corpus's names (decided) -/

/-- The corpus's `malloc`, `free`, `memcpy` and `memset` reach Vellvm's memory handlers
(`handle_intrinsicM`'s arms, `Implementations/Memory.lean:355-363`). -/
theorem heap_names_intrinsic :
    lookup_intrinsic (string% "malloc") = some .Intr_malloc ∧
    lookup_intrinsic (string% "free") = some .Intr_free ∧
    lookup_intrinsic (string% "llvm.memcpy.p0.p0.i64") = some .Intr_memcpy ∧
    lookup_intrinsic (string% "llvm.memset.p0.i64") = some .Intr_memset := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rfl

/-- **`llvm.lifetime.*` is not an intrinsic of Vellvm** (D-0028): the call is not handled by
`handle_intrinsicM` but left to the driver as an external call, which stops. -/
theorem lifetime_not_intrinsic :
    lookup_intrinsic (string% "llvm.lifetime.start.p0") = none ∧
    lookup_intrinsic (string% "llvm.lifetime.end.p0") = none := by
  constructor <;> rfl

/-! ## Vellvm's `malloc` in closed form -/

section MallocV
open Equiv.Bridge.Num
open Vellvm.Semantics.Implementations.Memory

theorem pad_to_ge (al x : N) : x.toNat ≤ (Vellvm.Semantics.Handlers.Memory.pad_to al x).toNat := by
  unfold Vellvm.Semantics.Handlers.Memory.pad_to
  show x.toNat ≤ (N.add x _).toNat
  rw [N_add_toNat]; omega

theorem one_add_toNat (x : N) : (1 + x).toNat = 1 + x.toNat := by
  show (N.add _ x).toNat = _
  rw [N_add_toNat]; rfl

/-- `next_key_with_alignment` is positive and above every key of the memory. -/
theorem next_key_fresh {A : Type} (mem : Vellvm.Utils.IntMaps.IM.t A) (al : N) :
    0 < (Vellvm.Semantics.Handlers.Memory.next_key_with_alignment mem al).toInt ∧
    ∀ k v, Vellvm.Utils.IntMaps.IM.find k mem = some v →
      k.toInt < (Vellvm.Semantics.Handlers.Memory.next_key_with_alignment mem al).toInt := by
  let t : Std.TreeMap Z A Vellvm.Utils.IntMaps.IM.cmp := mem
  have hc : ∀ k v, Vellvm.Utils.IntMaps.IM.find k mem = some v → t.contains k = true := by
    intro k v hv
    rw [Std.TreeMap.contains_eq_isSome_getElem?, ← Std.TreeMap.get?_eq_getElem?]
    unfold Vellvm.Utils.IntMaps.IM.find at hv; rw [hv]; rfl
  unfold Vellvm.Semantics.Handlers.Memory.next_key_with_alignment Vellvm.Utils.IntMaps.IM_greatest_key
  cases hg : t.maxKey? with
  | none =>
    simp only [Z.toInt_of_N]
    have := pad_to_ge al 1
    refine ⟨by have : (1 : N).toNat = 1 := rfl; omega, fun k v hv => ?_⟩
    have := Std.TreeMap.isSome_maxKey?_of_contains (hc k v hv)
    rw [hg] at this; cases this
  | some g =>
    simp only [Z.toInt_of_N]
    have h1 := pad_to_ge al (1 + Z.to_N g)
    have h2 := one_add_toNat (Z.to_N g)
    have h3 := Z_to_N_toNat g
    refine ⟨by omega, fun k v hv => ?_⟩
    have := (Std.TreeMap.maxKey?_le (t := t) (k := g)).1 (fun k' hk' => by
      rw [hg] at hk'; cases hk'
      simp [Std.ReflCmp.compare_self]) k (Std.TreeMap.mem_iff_contains.2 (hc k v hv))
    rw [Vellvm.Utils.IntMaps.IM.cmp_eq_compareOn] at this
    have hkg : k.toInt ≤ g.toInt := by
      apply Int.not_lt.1; intro hgt
      simp only [compareOn, Int.compare_eq_gt.mpr hgt] at this; cases this
    omega

/-- Vellvm's `malloc_bytes bytes al` in closed form: a fresh id `next_provenance`, the address
`next_key_with_alignment`, and `VState.allocHeap`. -/
theorem runMemE_malloc_bytes (s : VState) (bytes : List Vellvm.Semantics.MemoryBytes.memory_byte) (al : N) :
    runMemE (malloc_bytes bytes al) s =
      let aid := Vellvm.Semantics.Interfaces.Provenance.next_provenance s.state_provenance
      let addr := Vellvm.Semantics.Handlers.Memory.next_key_with_alignment
        s.state_memory_stack.Memory_stack_memory al
      .raise_ret (Equiv.Bridge.VState.allocHeap { s with state_provenance := aid } aid addr bytes,
        (addr, some [aid])) := by
  simp only [malloc_bytes,
      Vellvm.Semantics.Interfaces.Memory.malloc_bytes_with_pr,
      Malloc_bytes_with_pr, get_free_block, add_block_to_heap, add_block, add_ptrs_to_heap,
      get_mem, upd_mem, app_mem, app_mem_stack,
      Equiv.Sim.memS_bind_eq, Equiv.Sim.memS_pure_eq, Equiv.Sim.memS_bind_assoc, Equiv.Sim.memS_bind_Mret, runMemE_bind, runMemE_lift]
  simp [runMemE, Vellvm.Semantics.Interfaces.Memory.fresh_prov, Vellvm.Semantics.Interfaces.Memory.next_key, Vellvm.Semantics.Interfaces.Memory.Mfresh_prov, Vellvm.Semantics.Interfaces.Memory.Mnext_key, Vellvm.Semantics.Interfaces.Memory.get, Vellvm.Semantics.Interfaces.Memory.put, Vellvm.Semantics.Interfaces.Pointer.int_to_ptr, bind, pure, Functor.map, Vellvm.Semantics.Interfaces.IPtr.from_Z,
    Vellvm.Semantics.Interfaces.Provenance.provenance_to_allocation_id, Vellvm.Semantics.Interfaces.Provenance.allocation_id_to_prov]
  rw [get_consecutive_ptrs_eq, N_length_toNat]
  rfl

theorem seq_map_acc_go_const {X : Type} (c : X) (acc : List X) (cur : N) (k : Nat) :
    Vellvm.Utils.ListUtil.seq_map_acc_go (fun _ => c) acc cur k = acc.reverse ++ List.replicate k c := by
  induction k generalizing acc cur with
  | zero => simp [Vellvm.Utils.ListUtil.seq_map_acc_go, List.reverseAux_eq]
  | succ k ih =>
    simp only [Vellvm.Utils.ListUtil.seq_map_acc_go, ih, List.reverse_cons, List.append_assoc]
    simp [List.replicate_succ]

theorem generate_num_poison_bytes_eq (n : N) :
    generate_num_poison_bytes n = List.replicate n.toNat Vellvm.Semantics.MemoryBytes.poison_memory_byte := by
  simp only [generate_num_poison_bytes, generate_num_poison_bytes_h, Vellvm.Utils.ListUtil.seq_map_acc,
    seq_map_acc_go_const, N_to_nat_safe_eq]
  rfl

theorem handle_malloc_I (sz : positive) (x : Vellvm.Numeric.Integers.bit_int sz) (al : N) :
    handle_malloc [.DVALUE_I sz x] al =
      malloc_bytes (generate_num_poison_bytes (Z.to_N (Vellvm.Numeric.Integers.unsigned sz x))) al := rfl

end MallocV

/-! ## `malloc` -/

/-- Vellvm's heap roots in state `s`. -/
abbrev heapV (s : VState) := Memory_stack_heap (state_memory_stack s)

/-- Reading Vellvm's heap roots (`get_heap`, `Memory.lean:506-508`) reads `heapV s`. -/
theorem runMemE_get_heap_bind {Y : Type}
    (k : _ → Vellvm.Semantics.Interfaces.Memory.memM Y) (s : VState) :
    runMemE (Vellvm.Semantics.Interfaces.Memory.memS_bind
      Vellvm.Semantics.Implementations.Memory.get_heap k) s = runMemE (k (heapV s)) s := rfl

/-- **`malloc(n)`**, `0 < n < 2^63`, when LLVM2Lean's oracle lets the allocation succeed and the
placement does not run out of memory (H2): both allocate a fresh heap block, and an extension `μ'`
of `μ` relates the memories and the two pointers. The size argument is an integer of any width
(`handle_malloc`'s `DVALUE_I` arm); LLVM2Lean's `natArg 64` reads the same unsigned value. -/
theorem malloc_agree_ext (μ : MemMap) (gs) (s : VState) (m : Mem) (hmem : MemRel μ s m)
    (hw : m.Wf) (hprov : ProvBound μ s) (_hpad : μ.PadOf gs) (sz : positive) (x : Vellvm.Numeric.Integers.bit_int sz) (n c : Nat)
    (hn : n = (Vellvm.Numeric.Integers.unsigned sz x).toInt.toNat)
    (hpos : 0 < n) (hmax : n < Mem.maxAlloc)
    (hoom : (Mem.malloc m .malloc n 16 true c).map Prod.fst ≠ .error .oom) :
    MemResultRel.Strict
      (fun (s', v) (q, m') => ∃ μ', μ.Le μ' ∧ MemRel μ' s' m' ∧ ProvBound μ' s' ∧
        ValRel μ'.ι ptrT (vptr v) (.ptr (.val q)) ∧
        ∃ aid addr, μ.ι.blockOf aid = none ∧ μ' = μ.extend aid q.blk addr n ∧ v = (addr, some [aid]))
      (runMemE (handle_malloc [.DVALUE_I sz x] 8) s)
      (Mem.malloc m .malloc n 16 true c) := by
  have hu : (Z.to_N (Vellvm.Numeric.Integers.unsigned sz x)).toNat = n := by
    rw [Equiv.Bridge.Num.Z_to_N_toNat, hn]
  rw [handle_malloc_I, runMemE_malloc_bytes, generate_num_poison_bytes_eq, hu]
  simp only
  -- LLVM2Lean's side
  have hm : Mem.malloc m .malloc n 16 true c = m.alloc n 16 (.heap .malloc) .alive c := by
    unfold Mem.malloc; rw [if_neg (by simp; omega)]
  cases hL : Mem.malloc m .malloc n 16 true c with
  | error e =>
    exfalso
    rw [hm] at hL
    unfold Mem.alloc at hL
    split at hL
    · cases hL
    · cases hL; rw [hm] at hoom; unfold Mem.alloc at hoom
      rename_i hpl; rw [show max 16 1 = 16 from rfl] at hpl; simp [hpl] at hoom; exact hoom rfl
  | ok r =>
    obtain ⟨q, m'⟩ := r
    have hqn : q ≠ LLVM2Lean.IR.Ptr.null := by
      rw [hm] at hL
      obtain ⟨_, -, hq, -⟩ := LLVM2Lean.IR.Mem.alloc_eq_ok hL
      intro h; rw [h] at hq
      have h1 := congrArg LLVM2Lean.IR.Ptr.blk hq
      have h2 := hw.nonnull
      have h3 : LLVM2Lean.IR.Ptr.null.blk = 0 := rfl
      rw [h3] at h1; change 0 = m.blocks.size at h1; omega
    obtain ⟨hq, -⟩ := LLVM2Lean.IR.Mem.malloc_fresh hL hqn
    refine .val _ _ ⟨_, MemMap.le_extend hprov.fresh hprov.fresh_vo q.blk
      (Vellvm.Semantics.Handlers.Memory.next_key_with_alignment s.state_memory_stack.Memory_stack_memory 8)
      (List.replicate n Vellvm.Semantics.MemoryBytes.poison_memory_byte).length, ?_, ?_, ?_, _, _,
      hprov.fresh, by rw [List.length_replicate], rfl⟩
    · have hmem' : MemRel μ { s with state_provenance := Vellvm.Semantics.Interfaces.Provenance.next_provenance s.state_provenance } m :=
        { hmem with }
      have := MemRel.malloc_fresh hmem' hw _ hprov.fresh hprov.fresh_vo
        (Vellvm.Semantics.Handlers.Memory.next_key_with_alignment s.state_memory_stack.Memory_stack_memory 8)
        (List.replicate n Vellvm.Semantics.MemoryBytes.poison_memory_byte)
        (fun mb hmb => (List.eq_of_mem_replicate hmb))
        (fun i _ => by
          cases hr : Vellvm.Semantics.Implementations.Memory.read_byte_raw_mem s.state_memory_stack.Memory_stack_memory _ with
          | none => rfl
          | some v =>
            exfalso
            have := (next_key_fresh s.state_memory_stack.Memory_stack_memory 8).2 _ v hr
            rw [Z.toInt_ofInt] at this; omega)
        hL hqn (by simp) hpos
      simpa using this
    · refine ⟨fun y e hy => ?_, fun y hy => ?_⟩
      rotate_left
      · show y.toNat ≤ (N.succ s.state_provenance).toNat
        rw [N_succ_toNat]; have := hprov.2 y hy; omega
      show y.toNat ≤ (N.succ s.state_provenance).toNat
      rw [N_succ_toNat]
      by_cases hya : y = Vellvm.Semantics.Interfaces.Provenance.next_provenance s.state_provenance
      · subst hya; show (N.succ s.state_provenance).toNat ≤ _; rw [N_succ_toNat]; exact Nat.le_refl _
      · simp only [MemMap.extend, hya, ite_false] at hy
        have := hprov.1 y e hy; omega
    · refine ValRel.ptr _ _ ?_
      have := MemRel.alloc_fresh_ptr μ (Vellvm.Semantics.Interfaces.Provenance.next_provenance s.state_provenance)
        q.blk (Vellvm.Semantics.Handlers.Memory.next_key_with_alignment s.state_memory_stack.Memory_stack_memory 8)
        (List.replicate n Vellvm.Semantics.MemoryBytes.poison_memory_byte).length
      rw [hq] at this ⊢
      exact this

/-- **`malloc(n)`** (`malloc_agree_ext` without naming the extension). -/
theorem malloc_agree (μ : MemMap) (gs) (s : VState) (m : Mem) (hmem : MemRel μ s m)
    (hw : m.Wf) (hprov : ProvBound μ s) (hpad : μ.PadOf gs) (sz : positive) (x : Vellvm.Numeric.Integers.bit_int sz) (n c : Nat)
    (hn : n = (Vellvm.Numeric.Integers.unsigned sz x).toInt.toNat)
    (hpos : 0 < n) (hmax : n < Mem.maxAlloc)
    (hoom : (Mem.malloc m .malloc n 16 true c).map Prod.fst ≠ .error .oom) :
    MemResultRel.Strict
      (fun (s', v) (q, m') => ∃ μ', μ.Le μ' ∧ MemRel μ' s' m' ∧ ProvBound μ' s' ∧
        ValRel μ'.ι ptrT (vptr v) (.ptr (.val q)))
      (runMemE (handle_malloc [.DVALUE_I sz x] 8) s)
      (Mem.malloc m .malloc n 16 true c) := by
  have h := malloc_agree_ext μ gs s m hmem hw hprov hpad sz x n c hn hpos hmax hoom
  generalize runMemE (handle_malloc [.DVALUE_I sz x] 8) s = r at h ⊢
  generalize Mem.malloc m .malloc n 16 true c = y at h ⊢
  cases h with
  | ub s why => exact .ub s why
  | oom s => exact .oom s
  | val a b h =>
    obtain ⟨μ', h1, h2, h3, h4, -⟩ := h
    exact .val a b ⟨μ', h1, h2, h3, h4⟩

/-- **`malloc` when LLVM2Lean's oracle fails it**: LLVM2Lean returns null and keeps the memory;
Vellvm never fails an allocation (H2). Stated so that the instruction simulation sees the case: it
is a behaviour of LLVM2Lean with no Vellvm counterpart, not a difference (C17 7.22.3p1 allows it,
and Vellvm's infinite memory is a model choice). -/
theorem malloc_fail (m : Mem) (n c : Nat) :
    Mem.malloc m .malloc n 16 false c = .ok (Ptr.null, m) := by
  simp [Mem.malloc]

/-! ## `free` -/

/-- **`free(null)`**: a no-op on both sides, for a Vellvm pointer at address 0 without an
allocation's provenance (`some []` or the wildcard `none`; `handle_free` compares the address only)
and its LLVM2Lean counterpart (`PtrRel`'s `nullBlock`, `noprovNil`, `noprovWild`, `nullBlockWild`
cases: the null block's pointer, or a pointer without provenance at 0). An allocation's pointer at
address 0 (`PtrRel.alloc`, from a `getelementptr` without `inbounds`) is excluded: Vellvm's
`handle_free` is a no-op on it, LLVM2Lean's `free` is UB at the block's offset `-base ≠ 0`
(**D-0043**, `MemDiff.D0043_llvm2lean_alloc_at_zero`). -/
theorem free_null (s : VState) (m : Mem) (ι : PtrMap) (pr : Option (List N)) (p : PPtr)
    (hpr : pr = some [] ∨ pr = none) (hp : PtrRel ι ((0 : Z), pr) p) :
    runMemE (handle_free [.DVALUE_Pointer ((0 : Z), pr)]) s = .raise_ret (s, ()) ∧
      Mem.free m .malloc p = .ok m := by
  constructor
  · rfl
  · rcases hpr with rfl | rfl <;> cases hp <;> first | rfl | (simp [Mem.free]; done)

section FreeV
open Vellvm.Semantics.Implementations.Memory

/-- Vellvm's state after `Free` of the heap root `addr` with pointers `blk`. -/
def VState.freeHeap (s : VState) (addr : Z) (blk : List VPtr) : VState :=
  { state_memory_stack :=
      { Memory_stack_memory := free_block_memory blk (Memory_stack_memory (state_memory_stack s))
        Memory_stack_frame_stack := Memory_stack_frame_stack (state_memory_stack s)
        Memory_stack_heap := Vellvm.Utils.IntMaps.delete addr (Memory_stack_heap (state_memory_stack s)) }
    state_provenance := s.state_provenance }

theorem handle_free_nz (s : VState) (addr : Z) (pr) (h0 : addr.toInt ≠ 0) :
    runMemE (handle_free [.DVALUE_Pointer (addr, pr)]) s = runMemE (Free (addr, pr)) s := by
  have : Z.eqb addr (0 : Z) = false := by
    rw [Equiv.Bridge.Num.Z_eqb_toInt]; simpa using h0
  simp only [handle_free]
  rw [if_neg (by simpa [Vellvm.Semantics.Interfaces.Pointer.ptr_to_int, Vellvm.Semantics.Interfaces.Pointer.null, Vellvm.Semantics.Interfaces.IPtr.to_Z, Vellvm.Semantics.Interfaces.IPtr.zero_iptr] using this)]
  rfl

theorem runMemE_free_some (s : VState) (addr : Z) (pr) (h0 : addr.toInt ≠ 0) (blk)
    (hl : Vellvm.Utils.IntMaps.lookup addr (heapV s) = some blk) :
    runMemE (handle_free [.DVALUE_Pointer (addr, pr)]) s = .raise_ret (VState.freeHeap s addr blk, ()) := by
  rw [handle_free_nz s addr pr h0]
  simp only [Free]
  simp [runMemE, get_heap, hl, app_mem, upd_heap, app_heap, Vellvm.Semantics.Interfaces.Memory.get, Vellvm.Semantics.Interfaces.Memory.put, bind, pure, Vellvm.Semantics.Interfaces.Pointer.ptr_to_int, Vellvm.Semantics.Interfaces.IPtr.to_Z, Vellvm.Semantics.Interfaces.Memory.state_get_memory]
  rfl

theorem runMemE_free_none (s : VState) (addr : Z) (pr) (h0 : addr.toInt ≠ 0)
    (hl : Vellvm.Utils.IntMaps.lookup addr (heapV s) = none) :
    ∃ e, runMemE (handle_free [.DVALUE_Pointer (addr, pr)]) s = .raise_ub e := by
  rw [handle_free_nz s addr pr h0]
  simp only [Free]
  simp [runMemE, get_heap, hl, Vellvm.Semantics.Interfaces.Memory.get, bind, pure, Vellvm.Semantics.Interfaces.Pointer.ptr_to_int, Vellvm.Semantics.Interfaces.IPtr.to_Z, Vellvm.Semantics.Interfaces.Memory.state_get_memory]
  exact ⟨_, rfl⟩

/-- **Vellvm's heap invariant**: every heap root has pointers, each pointer is at a byte of its
allocation, and the pointers of a root cover every byte of their allocations. -/
structure VHeapBytes (s : VState) : Prop where
  nonempty : ∀ r ps, Vellvm.Utils.IntMaps.lookup r (heapV s) = some ps → ps ≠ []
  bytes : ∀ r ps, Vellvm.Utils.IntMaps.lookup r (heapV s) = some ps → ∀ p ∈ ps,
    ∃ aid mb, VPtr.aid? p = some aid ∧
      read_byte_raw_mem (Memory_stack_memory (state_memory_stack s)) p.1 = some (mb, some aid)
  cover : ∀ r ps, Vellvm.Utils.IntMaps.lookup r (heapV s) = some ps → ∀ p ∈ ps, ∀ aid,
    VPtr.aid? p = some aid → ∀ a mb,
    read_byte_raw_mem (Memory_stack_memory (state_memory_stack s)) a = some (mb, some aid) →
    ∃ p' ∈ ps, p'.1 = a

/-- **The checker of `VHeapBytes`**, over the bindings of the heap and of the memory map
(`IM.elements`), for kernel-decided instances (`MemHeapExamples.malloc16_vheap`). -/
def vHeapBytes? (s : VState) : Bool :=
  let M := Vellvm.Semantics.Implementations.Memory.Memory_stack_memory (state_memory_stack s)
  (Vellvm.Utils.IntMaps.IM.elements (heapV s)).all fun (_, ps) =>
    !ps.isEmpty &&
    ps.all (fun p => match VPtr.aid? p with
      | some aid => (match Vellvm.Semantics.Implementations.Memory.read_byte_raw_mem M p.1 with
          | some (_, aid') => decide (@Eq (Option N) aid' (some aid))
          | _ => false)
      | none => false) &&
    ps.all (fun p => match VPtr.aid? p with
      | some aid => (Vellvm.Utils.IntMaps.IM.elements M).all fun (a, (_, al)) => !decide (@Eq (Option N) al (some aid)) || ps.any (fun p' => decide (@Eq Z p'.1 a))
      | none => true)

theorem vHeapBytes?_sound {s : VState} (h : vHeapBytes? s = true) : VHeapBytes s := by
  simp only [vHeapBytes?, List.all_eq_true] at h
  refine ⟨fun r ps hl => ?_, fun r ps hl p hp => ?_, fun r ps hl p hp aid ha a mb hb => ?_⟩
  · have := h _ (IM_mem_elements hl)
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at this
    exact this.1.1
  · have := (h _ (IM_mem_elements hl))
    simp only [Bool.and_eq_true, List.all_eq_true] at this
    have h2 := this.1.2 p hp
    revert h2
    cases hp' : VPtr.aid? p with
    | none => simp
    | some aid =>
      cases hr : read_byte_raw_mem (Memory_stack_memory (state_memory_stack s)) p.1 with
      | none => simp
      | some bt =>
        obtain ⟨mb, al⟩ := bt
        intro h3
        simp only [decide_eq_true_eq] at h3
        subst h3
        exact ⟨aid, mb, rfl, rfl⟩
  · have := (h _ (IM_mem_elements hl))
    simp only [Bool.and_eq_true, List.all_eq_true] at this
    have h2 := this.2 p hp
    rw [ha] at h2
    simp only [List.all_eq_true] at h2
    have h3 := h2 _ (IM_mem_elements hb)
    simp only [decide_true, Bool.not_true, Bool.false_or, List.any_eq_true, decide_eq_true_eq] at h3
    exact h3
theorem lookup_delete {α} (k r : Z) (h : Vellvm.Utils.IntMaps.IM.t α) :
    Vellvm.Utils.IntMaps.lookup r (Vellvm.Utils.IntMaps.delete k h) =
      if k = r then none else Vellvm.Utils.IntMaps.lookup r h := by
  have (M : Std.TreeMap Vellvm.Utils.IntMaps.IM.key α Vellvm.Utils.IntMaps.IM.cmp) :
      (M.erase k).get? r = if k = r then none else M.get? r := by
    rw [Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_erase, Std.TreeMap.get?_eq_getElem?]
    simp only [Std.LawfulEqCmp.compare_eq_iff_eq]
  exact this h

open LLVM2Lean.IR (BlockId Mem) in
/-- **`free` of an alive heap block, `MemRel`**: Vellvm deletes the root `base` and its bytes,
LLVM2Lean marks the block freed; the same `μ` relates the results. -/
theorem MemRel.free_heap {μ : MemMap} {s : VState} {m : Mem} (hmem : MemRel μ s m)
    (hvh : VHeapBytes s) {aid : N} {b : BlockId} {base : Z} (hι : μ.ι.blockOf aid = some (b, base))
    {ps : List VPtr} (hl : Vellvm.Utils.IntMaps.lookup base (heapV s) = some ps)
    (hroot : ∀ p ∈ ps, VPtr.aid? p = some aid) :
    MemRel μ (VState.freeHeap s base ps) (m.setLive b .freed) := by
  have hmeta : ∀ b', (m.setLive b .freed).meta? b' =
      if b = b' then (m.meta? b').map (fun k => { k with live := .freed }) else m.meta? b' :=
    fun b' => Mem.meta?_modifyMeta _ _ _ _
  have hout : ∀ b', b' ≠ b → (m.setLive b .freed).meta? b' = m.meta? b' := fun b' h => by
    rw [hmeta]; simp [Ne.symm h]
  have hby : ∀ b' o, (m.setLive b .freed).byteAt b' o = m.byteAt b' o := fun _ _ => rfl
  have halive : ∀ b' k', (m.setLive b .freed).meta? b' = some k' → k'.live ≠ .freed →
      b' ≠ b ∧ m.meta? b' = some k' := by
    intro b' k' hk' hl
    by_cases hb : b' = b
    · subst hb; rw [hmeta] at hk'; simp at hk'
      obtain ⟨k0, -, rfl⟩ := hk'; exact absurd rfl hl
    · exact ⟨hb, (hout b' hb).symm.trans hk'⟩
  have hsame : ∀ aid' r, μ.ι.blockOf aid' = some (b, r) → aid' = aid ∧ r = base := by
    intro aid' r h
    have := hmem.inj.2 _ _ _ _ _ h hι; subst this
    rw [hι] at h; cases h; exact ⟨rfl, rfl⟩
  have hM : ∀ a, read_byte_raw_mem (Memory_stack_memory (state_memory_stack (VState.freeHeap s base ps))) a =
      if ∃ p ∈ ps, p.1 = a then none else read_byte_raw_mem (Memory_stack_memory (state_memory_stack s)) a :=
    fun a => read_free_frame_memory ps _ a
  obtain ⟨h1, h2, h3, h4, h5, ⟨fs, g, h6a, h6b, h6c⟩, ⟨t1, t2⟩⟩ := hmem
  refine ⟨h1, fun aid' b' base' h => ?_, fun a mb aid' h => ?_, fun aid' b' base' k o h hk hlv ho => ?_,
    fun b' k hb0 hk hlv => ?_, ⟨fs, g, h6a, ?_, h6c⟩, ⟨fun r ps' hr p hp => ?_, fun b' k fam hk hkind hlv hsz => ?_⟩⟩
  · obtain ⟨k, hk⟩ := h2 aid' b' base' h
    rw [hmeta, hk]; split <;> exact ⟨_, rfl⟩
  · rw [hM] at h
    split at h
    · cases h
    rename_i hnot
    rcases h3 a mb aid' h with hv | ⟨aid₁, b₁, base₁, k, e1, e2, e3, e4, e5, e6, e7, e8⟩
    · exact .inl hv
    by_cases hb : b₁ = b
    · subst hb
      obtain ⟨rfl, rfl⟩ := hsame _ _ e2
      exfalso
      obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil ps (hvh.nonempty _ _ hl)
      subst e1
      exact hnot (hvh.cover _ _ hl p hp aid₁ (hroot p hp) a mb h)
    · refine .inr ⟨aid₁, b₁, base₁, k, e1, e2, (hout b₁ hb).trans e3, e4, e5, ?_, e7, e8⟩
      simpa only [hby] using e6
  · obtain ⟨hb, hk0⟩ := halive b' k hk (by rw [hlv]; decide)
    obtain ⟨mb, hmb⟩ := h4 aid' b' base' k o h hk0 hlv ho
    refine ⟨mb, ?_⟩
    rw [hM]
    split
    rotate_left; · exact hmb
    rename_i hex; obtain ⟨p, hp, hpa⟩ := hex
    exfalso
    obtain ⟨aid₀, mb₀, ha₀, hr₀⟩ := hvh.bytes _ _ hl p hp
    rw [hpa, hmb] at hr₀
    cases hr₀
    rw [hroot p hp] at ha₀; cases ha₀
    rw [hι] at h; cases h; exact hb rfl
  · obtain ⟨-, hk0⟩ := halive b' k hk (by rw [hlv]; decide)
    exact h5 b' k hb0 hk0 hlv
  · refine ListRel_frames_congr2 (fun b' ⟨k', hk', hsz⟩ => ?_) h6b rfl
    rw [hmeta] at hk'
    split at hk'
    · cases hm : m.meta? b' <;> rw [hm] at hk' <;> simp at hk'
      subst hk'; exact ⟨_, hm, hsz⟩
    · exact ⟨k', hk', hsz⟩
  · change Vellvm.Utils.IntMaps.lookup r (Vellvm.Utils.IntMaps.delete base (heapV s)) = some ps' at hr
    rw [lookup_delete] at hr
    split at hr
    · cases hr
    rename_i hrb
    obtain ⟨aid₁, b₁, k, fam, a1, a2, a3, a4, a5⟩ := t1 r ps' hr p hp
    have hb : b₁ ≠ b := fun he => by subst he; exact hrb (hsame _ _ a2).2.symm
    exact ⟨aid₁, b₁, k, fam, a1, a2, (hout b₁ hb).trans a3, a4, a5⟩
  · obtain ⟨hb, hk0⟩ := halive b' k hk (by rw [hlv]; decide)
    obtain ⟨aid₁, r, ps', e1, e2, p, hp, e3⟩ := t2 b' k fam hk0 hkind hlv hsz
    refine ⟨aid₁, r, ps', e1, ?_, p, hp, e3⟩
    change Vellvm.Utils.IntMaps.lookup r (Vellvm.Utils.IntMaps.delete base (heapV s)) = some ps'
    rw [lookup_delete, if_neg]; · exact e2
    intro hr; subst hr
    rw [hl] at e2; cases e2
    rw [hroot p hp] at e3; cases e3
    rw [hι] at e1; cases e1; exact hb rfl


end FreeV

open LLVM2Lean.IR (BlockId Mem) in
/-- **`free` of an allocation's pointer**: the same UB, or memories related by the same `μ`.
Hypotheses (module docstring): Vellvm's heap invariant `VHeapBytes`; an alive heap block of the
pointer has positive size (D-0004); a heap block of the pointer is not dead (LLVM2Lean's `free`
accepts a dead heap block, whose bytes `MemRel` no longer relates; `hdead` is
`HeapNotDead.hdead` of the invariant of `Equiv/Ops/HeapNotDead.lean`, which every memory operation
preserves); the Vellvm heap roots at the
address belong to the pointer's allocation (`free_by_address`); the block is not of a C++ family.
The offset `addr - base` is within `(-2^64, 2^64)`, so that LLVM2Lean's 64-bit offset is zero
exactly when `addr = base`. -/
theorem free_agree (μ : MemMap) (gs) (s : VState) (m : Mem) (hmem : MemRel μ s m)
    (_hpad : μ.PadOf gs) (hvh : VHeapBytes s) (addr : Z) (aid : N) (b : LLVM2Lean.IR.BlockId) (base : Z)
    (hι : μ.ι.blockOf aid = some (b, base))
    (hoff : -2 ^ 64 < addr.toInt - base.toInt ∧ addr.toInt - base.toInt < 2 ^ 64)
    (hnz : addr.toInt ≠ 0)
    (hD4 : ∀ k fam, m.meta? b = some k → k.kind = .heap fam → k.live = .alive → 0 < k.size)
    (hdead : ∀ k fam, m.meta? b = some k → k.kind = .heap fam → k.live ≠ .dead)
    (hroot : ∀ ps, Vellvm.Utils.IntMaps.lookup addr (heapV s) = some ps →
      ∀ p ∈ ps, VPtr.aid? p = some aid)
    (hfam : ∀ k fam, m.meta? b = some k → k.kind = .heap fam → fam = .malloc) :
    MemResultRel.Strict (fun (s', _) (_, m') => MemRel μ s' m')
      (runMemE (handle_free [.DVALUE_Pointer (addr, some [aid])]) s)
      ((Mem.free m .malloc (.val (blockPtr b addr base))).map ((), ·)) := by
  -- Vellvm's root at `addr`, if any, is the allocation's root, at `base`, of an alive heap block
  have hrootV : ∀ ps, Vellvm.Utils.IntMaps.lookup addr (heapV s) = some ps →
      addr = base ∧ ∃ k fam, m.meta? b = some k ∧ k.kind = .heap fam ∧ k.live = .alive := by
    intro ps hl
    obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil ps (hvh.nonempty _ _ hl)
    obtain ⟨aid₁, b₁, k, fam, a1, a2, a3, a4, a5⟩ := hmem.heap.toL addr ps hl p hp
    rw [hroot ps hl p hp] at a1; cases a1
    rw [hι] at a2; cases a2
    exact ⟨rfl, k, fam, a3, a4, a5⟩
  have hub : Vellvm.Utils.IntMaps.lookup addr (heapV s) = none →
      ∃ e, runMemE (handle_free [.DVALUE_Pointer (addr, some [aid])]) s = .raise_ub e :=
    runMemE_free_none s addr _ hnz
  have hb0 : b ≠ 0 := hmem.inj.1 _ _ _ hι
  obtain ⟨k, hk⟩ := hmem.mapped _ _ _ hι
  have hqn : blockPtr b addr base ≠ LLVM2Lean.IR.Ptr.null := by
    intro h; exact hb0 (congrArg LLVM2Lean.IR.Ptr.blk h)
  -- a UB on LLVM2Lean's side, and no root at `addr` in Vellvm
  have ubcase : ∀ why, Mem.free m .malloc (.val (blockPtr b addr base)) = .error (.ub why) →
      Vellvm.Utils.IntMaps.lookup addr (heapV s) = none →
      MemResultRel.Strict (fun (s', _) (_, m') => MemRel μ s' m')
        (runMemE (handle_free [.DVALUE_Pointer (addr, some [aid])]) s)
        ((Mem.free m .malloc (.val (blockPtr b addr base))).map ((), ·)) := by
    intro why hL hl
    obtain ⟨e, he⟩ := hub hl
    rw [he, hL]; exact .ub e why
  cases hl : Vellvm.Utils.IntMaps.lookup addr (heapV s) with
  | none =>
    -- LLVM2Lean is UB too
    have : ∃ why, Mem.free m .malloc (.val (blockPtr b addr base)) = .error (.ub why) := by
      unfold Mem.free
      simp only [hqn, ite_false, hk]
      by_cases hoff0 : BitVec.ofInt 64 (addr.toInt - base.toInt) ≠ 0
      · rw [if_pos hoff0]; exact ⟨_, rfl⟩
      rw [if_neg hoff0]
      by_cases hfr : k.live = .freed
      · rw [if_pos hfr]; exact ⟨_, rfl⟩
      rw [if_neg hfr]
      by_cases hkd : k.kind ≠ .heap .malloc
      · rw [if_pos hkd]; exact ⟨_, rfl⟩
      have hoff0 := Classical.not_not.mp hoff0
      have hkd := Classical.not_not.mp hkd
      exfalso
      have hkd' : k.kind = .heap .malloc := hkd
      have hal : k.live = .alive := by
        have := hdead k _ hk hkd'
        cases hkl : k.live <;> simp_all
      obtain ⟨aid₁, r, ps, e1, e2, p, hp, e3⟩ := hmem.heap.toV b k _ hk hkd' hal (hD4 k _ hk hkd' hal)
      have := hmem.inj.2 _ _ _ _ _ e1 hι; subst this
      rw [hι] at e1; cases e1
      have hab : addr = base := by
        have h0 := hoff0
        have := congrArg BitVec.toNat h0
        simp [BitVec.toNat_ofInt] at this
        apply Z.toInt_inj; omega
      subst hab; rw [hl] at e2; cases e2
    obtain ⟨why, hL⟩ := this
    exact ubcase why hL hl
  | some ps =>
    obtain ⟨hab, k', fam, hk', hkind, hlive⟩ := hrootV ps hl
    subst hab
    rw [hk] at hk'; cases hk'
    have hfm := hfam k fam hk hkind; subst hfm
    have hoffz : (blockPtr b addr addr).off = 0 := by simp
    have hL : Mem.free m .malloc (.val (blockPtr b addr addr)) = .ok (m.setLive b .freed) := by
      unfold Mem.free
      simp [hqn, hk, hlive, hkind]
    rw [runMemE_free_some s addr _ hnz ps hl, hL]
    exact .val _ _ (MemRel.free_heap hmem hvh hι hl (hroot ps hl))

/-- **`free` of a poison pointer**: UB on both sides. -/
theorem free_poison (s : VState) (m : Mem) :
    (∃ e, runMemE (handle_free [.DVALUE_Poison]) s = .raise_ub e) ∧
      ∃ w, Mem.free m .malloc .poison = .error (.ub w) :=
  ⟨⟨_, rfl⟩, _, rfl⟩

/-! ## `memset`, `memcpy` -/

section MemsetV
open Vellvm.Semantics.Implementations.Memory
open Vellvm.Semantics.MemoryBytes (memory_byte)

/-- Vellvm's `handle_memset` with a pointer, an `i8` fill value and an integer length is
`write_bytes` of `len` copies of the byte. -/
theorem runMemE_memset_i8 (s : VState) (dst : VPtr) (v : Vellvm.Numeric.Integers.bit_int 8)
    (lsz : positive) (len : Vellvm.Numeric.Integers.bit_int lsz) (vsz : positive)
    (vol : Vellvm.Numeric.Integers.bit_int vsz) :
    runMemE (handle_memset [.DVALUE_Pointer dst, .DVALUE_I 8 v, .DVALUE_I lsz len, .DVALUE_I vsz vol]) s =
      runMemE (write_bytes dst (List.replicate (Vellvm.Numeric.Integers.unsigned lsz len).toInt.toNat
        (.BYTE_I (Vellvm.Numeric.Integers.repr 8 (Vellvm.Numeric.Integers.unsigned 8 v))))) s := by
  simp only [handle_memset, memset]
  have h8 : Pos.eqb 8 8 = true := rfl
  simp only [h8, if_true]
  show runMemE (write_bytes dst (Vellvm.Utils.ListUtil.repeatN _ _)) s = _
  rw [repeatN_eq, Equiv.Bridge.Num.Z_to_N_toNat]
  rfl

theorem runMemE_memset_poison (s : VState) (dst : VPtr)
    (lsz : positive) (len : Vellvm.Numeric.Integers.bit_int lsz) (vsz : positive)
    (vol : Vellvm.Numeric.Integers.bit_int vsz) :
    runMemE (handle_memset [.DVALUE_Pointer dst, .DVALUE_Poison, .DVALUE_I lsz len, .DVALUE_I vsz vol]) s =
      runMemE (write_bytes dst (List.replicate (Vellvm.Numeric.Integers.unsigned lsz len).toInt.toNat
        Vellvm.Semantics.MemoryBytes.poison_memory_byte)) s := by
  simp only [handle_memset, memset]
  show runMemE (write_bytes dst (Vellvm.Utils.ListUtil.repeatN _ _)) s = _
  rw [repeatN_eq, Equiv.Bridge.Num.Z_to_N_toNat]
  rfl


end MemsetV


/-- **`llvm.memset(p, v, len, volatile)`** through an allocation's pointer with an `i8` fill
value: the same UB, or memories related by the same `μ`. The length is an integer of any width;
for `0 < len`, the destination is an `AccessOk` write of `len` bytes at alignment 1 (the
intrinsic's own `align` attributes are the caller's checks in LLVM2Lean, and Vellvm ignores them).
-/
theorem memset_agree (μ : MemMap) (gs) (s : VState) (m : Mem) (hmem : MemRel μ s m)
    (_hpad : μ.PadOf gs) (addr : Z) (aid : N) (b : LLVM2Lean.IR.BlockId) (base : Z)
    (hι : μ.ι.blockOf aid = some (b, base)) (hlo : base.toInt ≤ addr.toInt)
    (hoff : addr.toInt - base.toInt < 2 ^ 64)
    (v : Vellvm.Numeric.Integers.bit_int 8) (lsz : positive)
    (len : Vellvm.Numeric.Integers.bit_int lsz) (vsz : positive)
    (vol : Vellvm.Numeric.Integers.bit_int vsz) (n : Nat)
    (hn : n = (Vellvm.Numeric.Integers.unsigned lsz len).toInt.toNat)
    (hacc : 0 < n → AccessOk m (blockPtr b addr base) n 1 (μ.size aid) true) :
    MemResultRel.Strict (fun (s', _) (_, m') => MemRel μ s' m')
      (runMemE (handle_memset [.DVALUE_Pointer (addr, some [aid]), .DVALUE_I 8 v,
        .DVALUE_I lsz len, .DVALUE_I vsz vol]) s)
      ((Mem.memset m (.val (blockPtr b addr base)) (.val (Equiv.Bridge.Int.toBV 8 v)) n).map
        ((), ·)) := by
  subst hn
  rw [runMemE_memset_i8]
  have e : Mem.memset m (.val (blockPtr b addr base)) (.val (Equiv.Bridge.Int.toBV 8 v))
      (Vellvm.Numeric.Integers.unsigned lsz len).toInt.toNat =
      (if (Vellvm.Numeric.Integers.unsigned lsz len).toInt.toNat = 0 then (Except.ok m : Except LLVM2Lean.IR.Outcome Mem) else do
        let _ ← m.check (blockPtr b addr base) (Vellvm.Numeric.Integers.unsigned lsz len).toInt.toNat 1 .write
        return m.writeBytes b (blockPtr b addr base).off.toNat
          (List.replicate (Vellvm.Numeric.Integers.unsigned lsz len).toInt.toNat
            (LLVM2Lean.IR.Byte.ofBits (Equiv.Bridge.Int.toBV 8 v)))) := by
    unfold Mem.memset; split <;> rfl
  rw [e]
  refine memset_core μ s m hmem addr aid b base hι hlo hoff _ _ _ ?_ hacc
  have := ByteRel.int (ι := μ.ι) (Vellvm.Numeric.Integers.repr 8 (Vellvm.Numeric.Integers.unsigned 8 v))
  unfold byteBits at this
  rw [Equiv.Bridge.Int.toBV_repr_unsigned] at this
  simpa [LLVM2Lean.IR.Byte.ofBits] using this

/-- **`llvm.memset(p, poison, len, volatile)`**: a poison fill value stores poison bytes on both
sides (Vellvm `poison_memory_byte`, `Memory.lean:316`; LLVM2Lean `Byte.poison`, `Mem.lean:1467`),
with the hypotheses of `memset_agree`. -/
theorem memset_agree_poison (μ : MemMap) (gs) (s : VState) (m : Mem) (hmem : MemRel μ s m)
    (_hpad : μ.PadOf gs) (addr : Z) (aid : N) (b : LLVM2Lean.IR.BlockId) (base : Z)
    (hι : μ.ι.blockOf aid = some (b, base)) (hlo : base.toInt ≤ addr.toInt)
    (hoff : addr.toInt - base.toInt < 2 ^ 64)
    (lsz : positive) (len : Vellvm.Numeric.Integers.bit_int lsz) (vsz : positive)
    (vol : Vellvm.Numeric.Integers.bit_int vsz) (n : Nat)
    (hn : n = (Vellvm.Numeric.Integers.unsigned lsz len).toInt.toNat)
    (hacc : 0 < n → AccessOk m (blockPtr b addr base) n 1 (μ.size aid) true) :
    MemResultRel.Strict (fun (s', _) (_, m') => MemRel μ s' m')
      (runMemE (handle_memset [.DVALUE_Pointer (addr, some [aid]), .DVALUE_Poison,
        .DVALUE_I lsz len, .DVALUE_I vsz vol]) s)
      ((Mem.memset m (.val (blockPtr b addr base)) .poison n).map ((), ·)) := by
  subst hn
  rw [runMemE_memset_poison]
  have e : Mem.memset m (.val (blockPtr b addr base)) .poison
      (Vellvm.Numeric.Integers.unsigned lsz len).toInt.toNat =
      (if (Vellvm.Numeric.Integers.unsigned lsz len).toInt.toNat = 0 then (Except.ok m : Except LLVM2Lean.IR.Outcome Mem) else do
        let _ ← m.check (blockPtr b addr base) (Vellvm.Numeric.Integers.unsigned lsz len).toInt.toNat 1 .write
        return m.writeBytes b (blockPtr b addr base).off.toNat
          (List.replicate (Vellvm.Numeric.Integers.unsigned lsz len).toInt.toNat LLVM2Lean.IR.Byte.poison)) := by
    unfold Mem.memset; split <;> rfl
  rw [e]
  exact memset_core μ s m hmem addr aid b base hι hlo hoff _ _ _ (ByteRel.poison μ.ι 0) hacc

/-- **`llvm.memcpy(dst, src, len, volatile)`** between allocations' pointers: the same UB
(overlapping ranges included: Vellvm's `no_overlap`, LLVM2Lean's same-block and address checks), or
memories related by the same `μ`. For `0 < len`: the destination an `AccessOk` write, the source an
`AccessOk` read, of `len` bytes at alignment 1, and no initialiser padding among the source's bytes
(D-0027). Both pointers are at or past their allocation's base (`hdlo`, `hslo`, as `memset_agree`'s
`hlo`), and LLVM2Lean's memory is well formed (`hw : m.Wf`: two alive blocks are disjoint, so two
allocations' ranges overlap on neither side; `memcpy_core`). With `AccessOk`'s `notDead` on the
source, `copySrc` is the read check, so the statement holds without no-claims; `memcpy_agree` is
its weakening. -/
theorem memcpy_agree_strict (μ : MemMap) (gs) (s : VState) (m : Mem) (hmem : MemRel μ s m)
    (_hpad : μ.PadOf gs) (hw : m.Wf)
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
      (runMemE (handle_memcpy [.DVALUE_Pointer (da, some [daid]), .DVALUE_Pointer (sa, some [said]),
        .DVALUE_I lsz len, .DVALUE_I vsz vol]) s)
      ((Mem.memcpy m (.val (blockPtr db da dbase)) (.val (blockPtr sb sa sbase)) n).map
        ((), ·)) :=
  memcpy_core μ s m hmem hw da daid db dbase hdι hdlo hdoff sa said sb sbase hsι hslo hsoff
    lsz len vsz vol n hn hdacc hsacc hnopad

/-- **`memcpy`** with no-claims allowed: `memcpy_agree_strict` weakened. -/
theorem memcpy_agree (μ : MemMap) (gs) (s : VState) (m : Mem) (hmem : MemRel μ s m)
    (hpad : μ.PadOf gs) (hw : m.Wf)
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
    MemResultRel (fun (s', _) (_, m') => MemRel μ s' m')
      (runMemE (handle_memcpy [.DVALUE_Pointer (da, some [daid]), .DVALUE_Pointer (sa, some [said]),
        .DVALUE_I lsz len, .DVALUE_I vsz vol]) s)
      ((Mem.memcpy m (.val (blockPtr db da dbase)) (.val (blockPtr sb sa sbase)) n).map
        ((), ·)) :=
  (memcpy_agree_strict μ gs s m hmem hpad hw da daid db dbase hdι hdlo hdoff sa said sb sbase hsι
    hslo hsoff lsz len vsz vol n hn hdacc hsacc hnopad).toMemResultRel


/-! ## `ProvBound` along the heap operations

`malloc_agree` takes `ProvBound μ s` and gives it back for the extended map. `free`, `memset` and
`memcpy` neither extend `μ` nor draw a provenance (`Cfresh_prov`), so they keep Vellvm's
provenance counter, and `ProvBound μ` holds after them: the `_prov` forms below add it to the
postconditions of `free_agree`, `memset_agree`, `memset_agree_poison` and `memcpy_agree_strict`. -/

section ProvKeep
open Vellvm.Semantics.Implementations.Memory


/-- `ProvBound` depends on Vellvm's state only through its provenance counter. -/
theorem ProvBound.of_prov {μ : MemMap} {s s' : VState} (h : ProvBound μ s)
    (e : s'.state_provenance = s.state_provenance) : ProvBound μ s' := by
  exact ⟨fun aid x hx => by rw [e]; exact h.1 aid x hx, fun aid hx => by rw [e]; exact h.2 aid hx⟩

/-- Strengthen a `MemResultRel.Strict` by a property of Vellvm's returned state. -/
theorem MemResultRel.Strict.and_left {X Y : Type} {R : VState × X → Y × Mem → Prop}
    (Q : VState × X → Prop) {r : EOU (VState × X)} {x : Except Outcome (Y × Mem)}
    (h : MemResultRel.Strict R r x) (hq : ∀ a, r = .raise_ret a → Q a) :
    MemResultRel.Strict (fun a b => R a b ∧ Q a) r x := by
  cases h with
  | ub s why => exact .ub s why
  | oom s => exact .oom s
  | val a b hr => exact .val a b ⟨hr, hq a rfl⟩

/-- **Vellvm's `write_bytes`** through an allocation's pointer keeps the provenance counter. -/
theorem runMemE_write_bytes_prov {μ : MemMap} {m : Mem} (s : VState) (hmem : MemRel μ s m)
    (a : Z) (aid : N) (bs : List Vellvm.Semantics.MemoryBytes.memory_byte) (s' : VState) (u : Unit)
    (h : runMemE (write_bytes (a, some [aid]) bs) s = .raise_ret (s', u)) :
    s'.state_provenance = s.state_provenance := by
  by_cases hall : ∀ i < bs.length, ∃ mb, read_byte_raw_mem (memV s) (Z.ofInt (a.toInt + i)) = some (mb, some aid)
  · rw [runMemE_write_bytes s a aid bs hall] at h; cases h; rfl
  · have hex : ∃ i < bs.length, NotOwned (memV s) aid (Z.ofInt (a.toInt + i)) := by
      refine Classical.byContradiction fun hn => hall fun i hi => ?_
      rcases hmem.owned_or_not aid (Z.ofInt (a.toInt + i)) with ho | hno
      · exact ho
      · exact absurd ⟨i, hi, hno⟩ hn
    obtain ⟨e, he⟩ := runMemE_write_bytes_ub s a aid bs (fun i _ => hmem.owned_or_not _ _) hex
    rw [he] at h; cases h

/-- **Vellvm's `free`** of a non-null address keeps the provenance counter. -/
theorem runMemE_free_prov (s : VState) (addr : Z) (pr) (h0 : addr.toInt ≠ 0) (s' : VState) (u : Unit)
    (h : runMemE (handle_free [.DVALUE_Pointer (addr, pr)]) s = .raise_ret (s', u)) :
    s'.state_provenance = s.state_provenance := by
  cases hl : Vellvm.Utils.IntMaps.lookup addr (heapV s) with
  | none =>
    obtain ⟨e, he⟩ := runMemE_free_none s addr pr h0 hl
    rw [he] at h; cases h
  | some blk =>
    rw [runMemE_free_some s addr pr h0 blk hl] at h; cases h; rfl

/-- **Vellvm's `memcpy`** between allocations' pointers keeps the provenance counter. -/
theorem runMemE_memcpy_prov {μ : MemMap} {m : Mem} (s : VState) (hmem : MemRel μ s m)
    (da sa : Z) (daid said : N)
    (lsz : positive) (len : Vellvm.Numeric.Integers.bit_int lsz) (vsz : positive)
    (vol : Vellvm.Numeric.Integers.bit_int vsz) (s' : VState) (u : Unit)
    (h : runMemE (handle_memcpy [.DVALUE_Pointer (da, some [daid]), .DVALUE_Pointer (sa, some [said]),
        .DVALUE_I lsz len, .DVALUE_I vsz vol]) s = .raise_ret (s', u)) :
    s'.state_provenance = s.state_provenance := by
  have hM := runMemE_memcpy s da sa (some [daid]) (some [said]) lsz len vsz vol _ rfl
  by_cases hc : da.toInt = sa.toInt ∨ ¬ (da.toInt ≤ sa.toInt + (Vellvm.Numeric.Integers.unsigned lsz len).toInt.toNat - 1 ∧
      sa.toInt ≤ da.toInt + (Vellvm.Numeric.Integers.unsigned lsz len).toInt.toNat - 1)
  · rw [hM.1 hc, runMemE_bind] at h
    generalize N.ofNat (Vellvm.Numeric.Integers.unsigned lsz len).toInt.toNat = n at h
    by_cases hall : ∀ i < n.toNat, ∃ mb, read_byte_raw_mem (memV s) (Z.ofInt (sa.toInt + i)) = some (mb, some said)
    · obtain ⟨vbs, -, -, hr⟩ := runMemE_read_bytes s sa said n hall
      rw [hr] at h
      exact runMemE_write_bytes_prov s hmem da daid vbs s' u h
    · have hex : ∃ i < n.toNat, NotOwned (memV s) said (Z.ofInt (sa.toInt + i)) := by
        refine Classical.byContradiction fun hn => hall fun i hi => ?_
        rcases hmem.owned_or_not said (Z.ofInt (sa.toInt + i)) with ho | hno
        · exact ho
        · exact absurd ⟨i, hi, hno⟩ hn
      obtain ⟨e, he⟩ := runMemE_read_bytes_ub s sa said n (fun i _ => hmem.owned_or_not _ _) hex
      rw [he] at h; cases h
  · obtain ⟨e, he⟩ := hM.2 hc
    rw [he] at h; cases h

/-- `free_agree` with `ProvBound μ` kept. -/
theorem free_agree_prov (μ : MemMap) (gs) (s : VState) (m : Mem) (hmem : MemRel μ s m)
    (hprov : ProvBound μ s)
    (hpad : μ.PadOf gs) (hvh : VHeapBytes s) (addr : Z) (aid : N) (b : LLVM2Lean.IR.BlockId) (base : Z)
    (hι : μ.ι.blockOf aid = some (b, base))
    (hoff : -2 ^ 64 < addr.toInt - base.toInt ∧ addr.toInt - base.toInt < 2 ^ 64)
    (hnz : addr.toInt ≠ 0)
    (hD4 : ∀ k fam, m.meta? b = some k → k.kind = .heap fam → k.live = .alive → 0 < k.size)
    (hdead : ∀ k fam, m.meta? b = some k → k.kind = .heap fam → k.live ≠ .dead)
    (hroot : ∀ ps, Vellvm.Utils.IntMaps.lookup addr (heapV s) = some ps →
      ∀ p ∈ ps, VPtr.aid? p = some aid)
    (hfam : ∀ k fam, m.meta? b = some k → k.kind = .heap fam → fam = .malloc) :
    MemResultRel.Strict (fun (s', _) (_, m') => MemRel μ s' m' ∧ ProvBound μ s')
      (runMemE (handle_free [.DVALUE_Pointer (addr, some [aid])]) s)
      ((Mem.free m .malloc (.val (blockPtr b addr base))).map ((), ·)) :=
  (free_agree μ gs s m hmem hpad hvh addr aid b base hι hoff hnz hD4 hdead hroot hfam).and_left
    (fun a => ProvBound μ a.1) fun ⟨s', u⟩ h =>
      ProvBound.of_prov hprov (runMemE_free_prov s addr _ hnz s' u h)

/-- `memset_agree` with `ProvBound μ` kept. -/
theorem memset_agree_prov (μ : MemMap) (gs) (s : VState) (m : Mem) (hmem : MemRel μ s m)
    (hprov : ProvBound μ s)
    (hpad : μ.PadOf gs) (addr : Z) (aid : N) (b : LLVM2Lean.IR.BlockId) (base : Z)
    (hι : μ.ι.blockOf aid = some (b, base)) (hlo : base.toInt ≤ addr.toInt)
    (hoff : addr.toInt - base.toInt < 2 ^ 64)
    (v : Vellvm.Numeric.Integers.bit_int 8) (lsz : positive)
    (len : Vellvm.Numeric.Integers.bit_int lsz) (vsz : positive)
    (vol : Vellvm.Numeric.Integers.bit_int vsz) (n : Nat)
    (hn : n = (Vellvm.Numeric.Integers.unsigned lsz len).toInt.toNat)
    (hacc : 0 < n → AccessOk m (blockPtr b addr base) n 1 (μ.size aid) true) :
    MemResultRel.Strict (fun (s', _) (_, m') => MemRel μ s' m' ∧ ProvBound μ s')
      (runMemE (handle_memset [.DVALUE_Pointer (addr, some [aid]), .DVALUE_I 8 v,
        .DVALUE_I lsz len, .DVALUE_I vsz vol]) s)
      ((Mem.memset m (.val (blockPtr b addr base)) (.val (Equiv.Bridge.Int.toBV 8 v)) n).map
        ((), ·)) :=
  (memset_agree μ gs s m hmem hpad addr aid b base hι hlo hoff v lsz len vsz vol n hn hacc).and_left
    (fun a => ProvBound μ a.1) fun ⟨s', u⟩ h => by
      rw [runMemE_memset_i8] at h
      exact ProvBound.of_prov hprov (runMemE_write_bytes_prov s hmem addr aid (List.replicate
        (Vellvm.Numeric.Integers.unsigned lsz len).toInt.toNat
        (.BYTE_I (Vellvm.Numeric.Integers.repr 8 (Vellvm.Numeric.Integers.unsigned 8 v)))) s' u h)

/-- `memset_agree_poison` with `ProvBound μ` kept. -/
theorem memset_agree_poison_prov (μ : MemMap) (gs) (s : VState) (m : Mem) (hmem : MemRel μ s m)
    (hprov : ProvBound μ s)
    (hpad : μ.PadOf gs) (addr : Z) (aid : N) (b : LLVM2Lean.IR.BlockId) (base : Z)
    (hι : μ.ι.blockOf aid = some (b, base)) (hlo : base.toInt ≤ addr.toInt)
    (hoff : addr.toInt - base.toInt < 2 ^ 64)
    (lsz : positive) (len : Vellvm.Numeric.Integers.bit_int lsz) (vsz : positive)
    (vol : Vellvm.Numeric.Integers.bit_int vsz) (n : Nat)
    (hn : n = (Vellvm.Numeric.Integers.unsigned lsz len).toInt.toNat)
    (hacc : 0 < n → AccessOk m (blockPtr b addr base) n 1 (μ.size aid) true) :
    MemResultRel.Strict (fun (s', _) (_, m') => MemRel μ s' m' ∧ ProvBound μ s')
      (runMemE (handle_memset [.DVALUE_Pointer (addr, some [aid]), .DVALUE_Poison,
        .DVALUE_I lsz len, .DVALUE_I vsz vol]) s)
      ((Mem.memset m (.val (blockPtr b addr base)) .poison n).map ((), ·)) :=
  (memset_agree_poison μ gs s m hmem hpad addr aid b base hι hlo hoff lsz len vsz vol n hn hacc).and_left
    (fun a => ProvBound μ a.1) fun ⟨s', u⟩ h => by
      rw [runMemE_memset_poison] at h
      exact ProvBound.of_prov hprov (runMemE_write_bytes_prov s hmem addr aid (List.replicate
        (Vellvm.Numeric.Integers.unsigned lsz len).toInt.toNat
        Vellvm.Semantics.MemoryBytes.poison_memory_byte) s' u h)

/-- `memcpy_agree_strict` with `ProvBound μ` kept. -/
theorem memcpy_agree_strict_prov (μ : MemMap) (gs) (s : VState) (m : Mem) (hmem : MemRel μ s m)
    (hprov : ProvBound μ s)
    (hpad : μ.PadOf gs) (hw : m.Wf)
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
      (runMemE (handle_memcpy [.DVALUE_Pointer (da, some [daid]), .DVALUE_Pointer (sa, some [said]),
        .DVALUE_I lsz len, .DVALUE_I vsz vol]) s)
      ((Mem.memcpy m (.val (blockPtr db da dbase)) (.val (blockPtr sb sa sbase)) n).map
        ((), ·)) :=
  (memcpy_agree_strict μ gs s m hmem hpad hw da daid db dbase hdι hdlo hdoff sa said sb sbase hsι
    hslo hsoff lsz len vsz vol n hn hdacc hsacc hnopad).and_left
    (fun a => ProvBound μ a.1) fun ⟨s', u⟩ h =>
      ProvBound.of_prov hprov (runMemE_memcpy_prov s hmem da sa daid said lsz len vsz vol s' u h)

end ProvKeep

end Equiv.Ops
