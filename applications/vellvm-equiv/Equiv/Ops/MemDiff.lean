import Equiv.Ops.MemHeap
import Equiv.Sim.VMem
import Vellvm.Semantics.TopLevel

/-!
# Where the memory operations disagree: one characterisation per D-entry

The agreement statements of `Equiv/Ops/Mem.lean` and `Equiv/Ops/MemHeap.lean` carry
side conditions that exclude the recorded differences. This module states, for each memory entry
of `DIFFERENCES.md`, what each side does in the excluded case, at the operation: the
Vellvm side and the LLVM2Lean side as two conjuncts or two theorems, named `DNNNN_vellvm_*` and
`DNNNN_llvm2lean_*`. They are not agreement statements and are not to be proved as such; the
entries' files (`Equiv/Differences/DNNNN.lean`, `Equiv/Differences/Vellvm/DNNNN.lean`) prove
the observable programs.

| entry | Vellvm | LLVM2Lean | excluded in |
|---|---|---|---|
| D-0002 | a global's `align` dropped (`allocate_global`) | the block's `align` | `AccessOk.aligned` |
| D-0003 | no `align`: no check (`assert_alignment`) | ABI alignment checked (`check`) | `AccessOk.aligned` |
| D-0004 | `free(malloc(0))` UB: no heap root | a size-0 block, freed | `malloc_agree.hpos`, `free_agree.hD4` |
| D-0005 | two `malloc(0)`: one address | two blocks | `malloc_agree.hpos` |
| D-0006 | `{i8, i128}`: field 1 at 8 | at 16 | `LayoutAgree` (`fieldsOk`) |
| D-0007 | `inbounds` out of the object: a pointer | poison | `gep_flags_in_object.hoff` |
| D-0008 | store to a `constant`: done | UB | `AccessOk.writable` |
| D-0009 | alignment at its one address | over every layout | `AccessOk.aligned` |
| D-0020 | one address (`next_key_with_alignment`) | the oracle's (`place`) | `MemRel` relates no address |
| D-0026 | `alloca i24`: 3 bytes | 4 bytes | `AccessOk.size`, `μ.size` |
| D-0027 | initialiser padding poison | zero | `hnopad`, `CellRel`'s slack |
| D-0028 | `llvm.lifetime.*`: not an intrinsic | `Mem.lifetime` | no statement |
| D-0036 | `alloca` of `2^63` bytes or more: allocates | UB | `alloca_agree.hmax` |
| D-0038 | `inttoptr` (wildcard) reaches any object | its one object | `PtrRel.alloc` (no wildcard) |
| D-0039 | `malloc`: 8-aligned | 16-aligned | `AccessOk.aligned` |
| D-0042 | `free` by address | by block, offset 0 | `free_agree.hroot`, `.hnz` |
| D-0043 | `free` at address 0 is a no-op (null) | UB unless `Ptr.null` | `free_agree.hnz`; `free_null.hpr` |

All the statements of this file are proved (no `sorry`).
-/

namespace Equiv.Ops.Diff

open Equiv.Bridge Equiv.Ops
open Vellvm.Semantics.Implementations.IPtrInfinite (IPZ IPZTheory)
open Vellvm.Semantics.Implementations.ParamsV (ParamsV)
open Vellvm.Semantics.Implementations.Memory (handle_memoryM handle_malloc handle_free
  MemoryModelPrimitivesV state_memory_stack Memory_stack_memory Memory_stack_heap)
open Vellvm.Semantics.LLVMEvents (Alloca)
open Vellvm.Syntax.DynamicTypes (dtyp dtyp_base)
open Vellvm.Semantics.DynamicValues (dvalue dvalue_base)
open Vellvm.Semantics.EOU (EOU)
open Vellvm.Semantics.Attributes (assert_alignment assert_aligned_to)
open LLVM2Lean.IR (Val Outcome Mem PPtr Ptr Ty PVal BlockMeta)

attribute [local instance] IPZ IPZTheory MemoryModelPrimitivesV

/-! ## Alignment: D-0002, D-0003, D-0009, D-0039

Vellvm checks an access's alignment in `denote_instr`, before the memory event
(`Denotation.lean:600-623`, `assert_alignment`, `Attributes.lean:128-136`): only an explicit `align`,
and only at the pointer's one address. LLVM2Lean checks in `Mem.check` (`Mem.lean:769-784`) the
explicit alignment, or the ABI alignment without one (`Step.lean`), against the block's alignment and
the offset (`BlockMeta.alignsAt`), so for every address the block may have. -/

/-- **D-0003, Vellvm**: without an explicit `align`, no alignment check. -/
theorem D0003_vellvm_unchecked (a : dvalue)
    (anns : List (Vellvm.Syntax.LLVMAst.annotation dtyp)) (msg : string)
    (h : Vellvm.Utils.ListUtil.find_option Vellvm.Syntax.LLVMAst.ann_align anns = none) :
    assert_alignment a anns msg = .raise_ret () := by
  rw [assert_alignment, h]; unfold assert_aligned_to; split <;> first | rfl | simp_all

/-- **D-0009 (and D-0002, D-0039), Vellvm**: an explicit `align` is checked at the pointer's one
address: UB iff that address is not a multiple. -/
theorem D0009_vellvm_one_address (p : VPtr) (al : Vellvm.Syntax.LLVMAst.int_syntax) (msg : string) :
    assert_aligned_to (.DVALUE_Base (.DVALUE_Pointer p)) (some al) msg =
      if Vellvm.Semantics.Interfaces.Pointer.ptr_aligned_to p
          (Z.to_N (Vellvm.Semantics.Attributes.denote_int_syntax al))
      then .raise_ret () else .raise_ub msg := by
  rfl

/-- **D-0002, D-0003, D-0009, D-0039, LLVM2Lean**: a read of an alive, in-bounds block at alignment
`a` the block does not guarantee at that offset (`¬ alignsAt`: the block's alignment is not a
multiple of `a`, or the offset is not) is UB, whatever the block's address. With no explicit
`align`, `a` is the type's ABI alignment (D-0003); a block's alignment is a global's explicit one
(D-0002), the `alloca`'s (D-0009), 16 for `malloc` (D-0039). Since llvm2lean v0.2.0 the pointer
carries no `llvm.ptrmask` anchor that aligns it to `a` (`hm`, true of every pointer with no tags,
`Ptr.maskAligns_nil`); where one does, the access clause accepts it (`Fixed.alignsFor`, v0.3.1
`Memory/Mem.lean:682`). The size `n` may be 0: `Mem.checkZero` tests the alignment first. -/
theorem D0009_llvm2lean_every_layout (m : Mem) (q : Ptr) (n a : Nat) (k : BlockMeta)
    (hblk : q.blk ≠ 0) (hk : m.meta? q.blk = some k) (hlive : k.live = .alive)
    (hsize : q.off.toNat + n ≤ k.size) (hmis : ¬ k.alignsAt q.off a)
    (hm : q.maskAligns a = false) :
    m.check q n a .read = .error (.ub "misaligned access") := by
  have hf : ¬ k.alignsFor q a := fun h => hmis (by
    obtain ⟨h0, h1, h2⟩ := h
    simp only [hm, Bool.false_eq_true, or_false] at h1 h2
    exact ⟨h0, h1, h2⟩)
  have hf' : ¬ k.fixed.alignsFor q a := hf
  by_cases hn : n = 0
  · subst hn
    simp only [Mem.check, hblk, hk, Mem.checkZero, hf', ↓reduceIte, not_false_eq_true]
    rfl
  · simp only [Mem.check, hblk, hk, hn, hlive, Nat.not_lt.mpr hsize, hf, ↓reduceIte,
      not_false_eq_true, reduceCtorEq, false_and, and_false]

/-- `D0009_llvm2lean_every_layout`'s `hm` holds of every pointer without tags (`Ptr.maskAligns_nil`),
the pointers of the D-entries' programs. -/
example (b : LLVM2Lean.IR.BlockId) (off : BitVec 64) (a : Nat) :
    (⟨b, off, []⟩ : Ptr).maskAligns a = false := Ptr.maskAligns_nil b off a

/-- **D-0002, Vellvm**: a global is allocated as an `alloca` of its type with no alignment
(`allocate_global`, `TopLevel.lean:173-179`): its annotations, `align` among them, are not read. -/
theorem D0002_vellvm_global_align_dropped (g : Vellvm.Syntax.LLVMAst.global dtyp)
    (anns : List (Vellvm.Syntax.LLVMAst.annotation dtyp)) :
    Vellvm.Semantics.TopLevel.allocate_global { g with g_annotations := anns } =
      Vellvm.Semantics.TopLevel.allocate_global g := by
  rfl

/-- A successful `malloc` below `maxAlloc` appends one alive heap block (`Mem.alloc`, `newBlock`). -/
theorem malloc_ok_shape {m m' : Mem} {fam n al c q} (h : Mem.malloc m fam n al true c = .ok (q, m'))
    (hn : ¬ Mem.maxAlloc ≤ n) :
    ∃ k : BlockMeta, k.size = n ∧ k.align = al ∧ k.kind = .heap fam ∧ k.live = .alive ∧
      (q, m') = m.newBlock k := by
  unfold Mem.malloc Mem.alloc at h
  simp only [Bool.not_true, Bool.false_or, hn, decide_false, Bool.false_eq_true, ↓reduceIte] at h
  cases hp : m.place .alive n (max al 1) c with
  | none => rw [hp] at h; cases h
  | some x =>
    rw [hp] at h
    exact ⟨_, rfl, rfl, rfl, rfl, (Except.ok.inj h).symm⟩

/-- **D-0039, LLVM2Lean**: a `malloc` block is 16-aligned (the C library's call asks for 16,
`Stdlib.lean:28`), so an access with `align 16` at its start is never misaligned; Vellvm passes 8
(`handle_intrinsicM`, `Memory.lean:365`). -/
theorem D0039_llvm2lean_malloc16 (m m' : Mem) (n c : Nat) (q : Ptr)
    (h : Mem.malloc m .malloc n 16 true c = .ok (q, m')) (hq : q ≠ Ptr.null) :
    ∃ k, m'.meta? q.blk = some k ∧ k.align = 16 ∧ k.alignsAt q.off 16 := by
  by_cases hn : Mem.maxAlloc ≤ n
  · simp [Mem.malloc, hn] at h; exact absurd h.1.symm hq
  obtain ⟨k, -, hal, -, -, hk⟩ := malloc_ok_shape h hn
  simp only [Mem.newBlock, Prod.mk.injEq] at hk; obtain ⟨rfl, rfl⟩ := hk
  refine ⟨_, by simp [Mem.meta?], hal, by simp [hal], by simp [hal], by simp⟩

/-! ## The heap: D-0004, D-0005, and `free` by address -/

/-- **D-0004, D-0005, Vellvm**: `malloc(0)` adds no heap root and no byte (`Malloc_bytes_with_pr`,
`Memory.lean:633-655`; `add_ptrs_to_heap` of no pointer), so the memory map and the heap are
unchanged: the next allocation gets the same address (D-0005) and freeing the pointer finds no root
(D-0004). Only the provenance counter moves. -/
theorem D0004_vellvm_malloc0 (s s' : VState) (sz : positive) (x : Vellvm.Numeric.Integers.bit_int sz)
    (p : VPtr) (h0 : (Vellvm.Numeric.Integers.unsigned sz x).toInt = 0)
    (h : runMemE (handle_malloc [.DVALUE_I sz x] 8) s = .raise_ret (s', p)) :
    state_memory_stack s' = state_memory_stack s := by
  have hz : Z.to_N (Vellvm.Numeric.Integers.unsigned sz x) = 0 := by
    apply Equiv.Bridge.Num.N_toNat_inj; rw [Equiv.Bridge.Num.Z_to_N_toNat, h0]; rfl
  change runMemE (Vellvm.Semantics.Implementations.Memory.malloc_bytes
    (Vellvm.Semantics.Implementations.Memory.generate_num_poison_bytes (Z.to_N (Vellvm.Numeric.Integers.unsigned sz x))) 8) s = _ at h
  rw [hz] at h
  have key : ∃ s'' p', runMemE (Vellvm.Semantics.Implementations.Memory.malloc_bytes
      (Vellvm.Semantics.Implementations.Memory.generate_num_poison_bytes 0) 8) s =
      .raise_ret (s'', p') ∧ state_memory_stack s'' = state_memory_stack s :=
    ⟨_, _, rfl, rfl⟩
  obtain ⟨s'', p', hp, hs⟩ := key
  rw [hp] at h
  cases h
  exact hs

/-- **D-0004, Vellvm**: `free` of a nonzero address with no heap root there is UB
("Attempt to free non-heap allocated address"). -/
theorem D0004_vellvm_free_noroot (s : VState) (p : VPtr) (hnz : p.1.toInt ≠ 0)
    (hnone : Vellvm.Utils.IntMaps.lookup p.1 (heapV s) = none) :
    ∃ e, runMemE (handle_free [.DVALUE_Pointer p]) s = .raise_ub e := by
  obtain ⟨a, pr⟩ := p
  have h0 : Z.eqb a 0 = false := by
    rw [Equiv.Bridge.Num.Z_eqb_toInt]; simpa using hnz
  have : runMemE (handle_free [.DVALUE_Pointer (a, pr)]) s =
      runMemE (Vellvm.Semantics.Implementations.Memory.Free (a, pr)) s := by
    change runMemE (if Z.eqb a 0 = true then pure () else Vellvm.Semantics.Implementations.Memory.Free (a, pr)) s = _
    rw [h0]; rfl
  rw [this]
  unfold Vellvm.Semantics.Implementations.Memory.Free
  refine ⟨string% "Attempt to free non-heap allocated address.", ?_⟩
  refine (runMemE_get_heap_bind _ s).trans ?_
  rw [show Vellvm.Semantics.Interfaces.Pointer.ptr_to_int (a, pr) = a from rfl]
  simp only [hnone]
  rfl

/-- **D-0004, LLVM2Lean**: `malloc(0)` makes an alive heap block of size 0, which `free` frees. -/
theorem D0004_llvm2lean_malloc0_free (m m' : Mem) (c : Nat) (q : Ptr)
    (h : Mem.malloc m .malloc 0 16 true c = .ok (q, m')) (hq : q ≠ Ptr.null) :
    Mem.free m' .malloc (.val q) = .ok (m'.setLive q.blk .freed) := by
  obtain ⟨k, -, -, hkk, hkl, hk⟩ := malloc_ok_shape h (by decide)
  simp only [Mem.newBlock, Prod.mk.injEq] at hk; obtain ⟨rfl, rfl⟩ := hk
  simp [Mem.free, Mem.meta?, hkk, hkl]
  exact fun h => absurd h hq

/-- **D-0005, LLVM2Lean**: two successful `malloc(0)` give two blocks. -/
theorem D0005_llvm2lean_two_blocks (m m' m'' : Mem) (c c' : Nat) (q q' : Ptr)
    (h : Mem.malloc m .malloc 0 16 true c = .ok (q, m'))
    (h' : Mem.malloc m' .malloc 0 16 true c' = .ok (q', m'')) :
    q.blk ≠ q'.blk := by
  obtain ⟨k, -, -, -, -, hk⟩ := malloc_ok_shape h (by decide)
  simp only [Mem.newBlock, Prod.mk.injEq] at hk; obtain ⟨rfl, rfl⟩ := hk
  obtain ⟨k', -, -, -, -, hk'⟩ := malloc_ok_shape h' (by decide)
  simp only [Mem.newBlock, Prod.mk.injEq] at hk'; obtain ⟨rfl, rfl⟩ := hk'
  simp

/-- **D-0042 (`free` by address), Vellvm**: `handle_free` reads only the pointer's address
(`Memory.lean:338-349`, `Free` :660-670), so its provenance does not matter: an interior pointer of
one block at another block's start, or a dangling pointer at a reused address, frees the block at
that address. LLVM2Lean: UB at a nonzero offset (`free_llvm2lean_offset`), "double free" on the
freed block. -/
theorem free_vellvm_by_address (s : VState) (a : Z) (pr pr' : Option (List N)) :
    runMemE (handle_free [.DVALUE_Pointer (a, pr)]) s =
      runMemE (handle_free [.DVALUE_Pointer (a, pr')]) s := by
  rfl

/-- **D-0042 (`free` by address), LLVM2Lean**: `free` of a pointer at a nonzero offset of
its block is UB. -/
theorem free_llvm2lean_offset (m : Mem) (q : Ptr) (k : BlockMeta) (hq : q ≠ Ptr.null)
    (hk : m.meta? q.blk = some k) (hoff : q.off ≠ 0) :
    Mem.free m .malloc (.val q) = .error (.ub "free of a pointer that is not the start of its block") := by
  simp [Mem.free, hq, hk, Mem.ub]
  intro h0
  exact absurd h0 hoff

/-- **D-0043 (`free` at address 0), Vellvm**: `free` of any pointer at address 0, an allocation's pointer
included (`getelementptr` without `inbounds` can move one there), is a no-op: `handle_free`
compares the address with null's (`Memory.lean:341-344`). -/
theorem D0043_vellvm_zero (s : VState) (pr : Option (List N)) :
    runMemE (handle_free [.DVALUE_Pointer ((0 : Z), pr)]) s = .raise_ret (s, ()) := by
  rfl

/-- **D-0043 (`free` at address 0), LLVM2Lean**: the same pointer, an allocation's (`PtrRel.alloc`) at
address 0, is its block at offset `-base`, not `Ptr.null`; with the block alive and `base` in
`(0, 2^64)`, `free` is UB (a nonzero offset). Excluded from `free_null` by `hpr` and from
`free_agree` by `hnz`. -/
theorem D0043_llvm2lean_alloc_at_zero (m : Mem) (b : LLVM2Lean.IR.BlockId) (base : Z) (k : BlockMeta)
    (hb : b ≠ 0) (hk : m.meta? b = some k) (hbase : 0 < base.toInt ∧ base.toInt < 2 ^ 64) :
    Mem.free m .malloc (.val ⟨b, BitVec.ofInt 64 ((0 : Z).toInt - base.toInt), []⟩) =
      .error (.ub "free of a pointer that is not the start of its block") := by
  refine free_llvm2lean_offset m _ k ?_ hk ?_
  · intro h
    exact hb (by simpa [Ptr.null] using congrArg LLVM2Lean.IR.Ptr.blk h)
  · intro h
    have h0 : (0 : Z).toInt = 0 := rfl
    have h2 := congrArg BitVec.toNat h
    simp only [h0, BitVec.toNat_ofInt] at h2
    simp at h2
    omega

/-! ## Layout and sizes: D-0006, D-0026, D-0027 -/

/-- **D-0006**: the offset of the `i128` field of `{i8, i128}`: 8 in Vellvm (`gep_struct_field`
with Vellvm's alignment of `i128`, 8), 16 in LLVM2Lean (the target's `i128:128`). -/
theorem D0006_field_offset :
    (Vellvm.Semantics.Operations.Gep.gep_struct_field (Pa := ParamsV) false
        [.DTYPE_Base (.DTYPE_I 8), .DTYPE_Base (.DTYPE_I 128)] 1).map (·.1.toNat) = some 8 ∧
    Ty.fieldOffsets false [.int 8, .int 128] = [0, 16] := by
  constructor <;> decide +kernel

/-- Non-vacuity of `D0006_field_offset`: the two offsets are not equal. -/
example : ¬ (Vellvm.Semantics.Operations.Gep.gep_struct_field (Pa := ParamsV) false
    [.DTYPE_Base (.DTYPE_I 8), .DTYPE_Base (.DTYPE_I 128)] 1).map (·.1.toNat) = some 16 := by
  decide +kernel

/-- **D-0026**: `alloca i24` reserves its store size, 3 bytes, in Vellvm (`allocate_dtyp`,
`generate_poison_bytes`), its allocation size, 4 bytes, in LLVM2Lean (`allocaStep`). An `i32` access
at its start is in bounds only in LLVM2Lean. -/
theorem D0026_sizes :
    (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp (.DTYPE_Base (.DTYPE_I 24))).toNat = 3 ∧
    (Ty.int 24).allocSize = 4 := by
  constructor <;> decide +kernel

/-- **D-0027, LLVM2Lean**: a global's initialiser writes zero at the type's padding bytes
(`encodeInit`), where Vellvm's initialising `store` writes poison (`serialize_sbytes`, the padding
of a struct's fields). `MemRel` carries the slack (`CellRel`, `μ.PadOf`). -/
theorem D0027_llvm2lean_padding_zero (t : Ty) (v : Val) (size i : Nat) (hpad : t.isPad i = true)
    (hi : i < t.storeSize) (_hst : t.storeSize ≤ size)
    (hnp : (LLVM2Lean.IR.encode t v).all (· == LLVM2Lean.IR.Byte.poison) = false) :
    (LLVM2Lean.IR.encodeInit t v size)[i]? = some (LLVM2Lean.IR.Byte.ofBits 0) := by
  have hl : (LLVM2Lean.IR.encode t v).length = t.storeSize := LLVM2Lean.IR.length_encode ..
  unfold LLVM2Lean.IR.encodeInit
  rw [ite_eq_right_of_eq_false _ _ (by simp [hnp]), List.getElem?_append_left (by simpa [hl] using hi),
    List.getElem?_mapIdx]
  have : (LLVM2Lean.IR.encode t v)[i]? = some ((LLVM2Lean.IR.encode t v)[i]'(by omega)) :=
    List.getElem?_eq_getElem _
  simp [this, hpad]

/-! ## Flags, constants, lifetimes, sizes, provenance: D-0007, D-0008, D-0028, D-0036, D-0038 -/

/-- **D-0007, LLVM2Lean**: `getelementptr inbounds i8, p, i` out of `p`'s block (past its end) is
poison. Vellvm's `inbounds` reads no object (`gep_flags_violated`, `Gep.lean:212-216`: only the
`nusw` wrap and the null rule), so the same `gep` is a pointer there
(`gep_flags_in_object`'s `hoff` excludes the case). `hin`: `p` itself is within `[0, size]` of its
block, as a pointer into an object is (without it, `i = 0` would return `p` unchanged). -/
theorem D0007_llvm2lean_poison [LLVM2Lean.IR.Who] (o : FVM.Orc) (st : LLVM2Lean.IR.StG Mem)
    (q : Ptr) (k : BlockMeta) (hk : st.mem.meta? q.blk = some k) (hq : q.blk ≠ 0) (i : BitVec 64)
    (hout : k.size < q.off.toNat + i.toNat) (hpos : (q.off + i).toNat = q.off.toNat + i.toNat)
    (hin : q.off.toNat ≤ k.size) :
    runMG o (LLVM2Lean.IR.gep { inbounds := true } (.int 8) (.val q) [⟨64, .val i⟩]) st =
      .ok .poison := by
  have ha : (Ty.int 8).allocSize = 1 := by decide
  simp only [LLVM2Lean.IR.gep, LLVM2Lean.IR.blockSize?_mem, List.mapM_cons, List.mapM_nil,
    LLVM2Lean.IR.idx64, LLVM2Lean.IR.gepTerms, LLVM2Lean.IR.gepWalk, ha, hq, LLVM2Lean.IR.partialSums,
    LLVM2Lean.IR.gepNoOverflow, Bool.true_or, Bool.or_false, Bool.false_and, Bool.true_and, Bool.not_true,
    ite_false, Bool.false_eq_true, List.map_cons, List.map_nil, List.all_cons, List.all_nil,
    bind_pure_comp, Option.bind, Option.pure_def, Option.bind_eq_bind, reduceIte]
  have hI : (BitVec.signExtend 64 i).toInt = i.toInt := by simp
  rw [hI]
  by_cases h64 : LLVM2Lean.IR.inI64 i.toInt = true
  case neg =>
    simp only [Bool.not_eq_true] at h64
    simp only [h64, Bool.false_and, Bool.not_false, ite_true]; rfl
  have hlt := i.isLt
  have hq' := q.off.isLt
  have hnat : (q.off + i).toNat = (q.off.toNat + i.toNat) % 2 ^ 64 := BitVec.toNat_add _ _
  have hti := BitVec.toInt_eq_toNat_cond i
  simp only [LLVM2Lean.IR.inI64, Bool.and_eq_true, decide_eq_true_eq] at h64
  have hne : (i.toInt == 0) = false := by
    simp only [beq_eq_false_iff_ne, ne_eq]; split at hti <;> omega
  have hs : ∀ x : Int, (List.scanl (· + ·) 0 [x]).drop 1 = [0 + x] := fun x => rfl
  simp only [map_pure, pure_bind, Int.cast_ofNat_Int, Int.mul_one, hs, Int.zero_add,
    List.all_cons, List.all_nil, List.foldl, hne, Bool.false_or, Bool.and_true, Bool.true_and,
    Bool.false_eq_true, ite_false, LLVM2Lean.IR.inI64, h64, decide_true]
  have hpoi : (decide (0 ≤ (q.off.toNat : Int)) && decide ((q.off.toNat : Int) ≤ k.size) &&
      (decide (0 ≤ (q.off.toNat : Int) + i.toInt) && decide ((q.off.toNat : Int) + i.toInt ≤ k.size))) = false := by
    simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
    right; split at hti <;> omega
  simp only [Bool.not_true, Bool.not_false, Bool.true_or, Bool.not_true, Bool.false_eq_true,
    ite_false, Bool.and_true]
  have hget : ∀ {β : Type} (g : Mem → Option Nat) (kk : Option Nat → LLVM2Lean.IR.MG Mem β),
      runMG o ((g <$> LLVM2Lean.IR.getMem) >>= kk) st = runMG o (kk (g st.mem)) st := by
    intro β g kk
    have h1 : (g <$> LLVM2Lean.IR.getMem : LLVM2Lean.IR.MG Mem (Option Nat)).run o st =
        .ret [] (.ok (g st.mem), st) := rfl
    unfold runMG
    rw [FVM.SemM.run_bind_ok h1, FVM.T.prepend_nil]
  rw [hget, hk]
  simp only [Option.map_some, hpoi, Bool.false_eq_true, ite_false]
  rfl

/-- **D-0007, Vellvm**: the same `gep` (one `i64` index `i ≥ 0` over `i8`) from a positive address
whose sum stays below `2^63` is the pointer at the sum, with the same provenance. -/
theorem D0007_vellvm_pointer (addr : Z) (pr : Option (List N)) (i : Int) (hi : 0 ≤ i)
    (ha : 0 < addr.toInt) (hlt : addr.toInt + i < 2 ^ 63) :
    Vellvm.Semantics.Operations.Gep.eval_gep (Vellvm.Syntax.LLVMAst.mk_gep_flags true false false)
        (.DTYPE_Base (.DTYPE_I 8)) (vptr (addr, pr))
        [.DVALUE_Base (.DVALUE_I 64 (Vellvm.Numeric.Integers.repr 64 (Z.ofInt i)))] =
      .raise_ret (vptr (Z.ofInt (addr.toInt + i), pr)) := by
  open Vellvm.Semantics.Operations.Gep Equiv.Bridge.Num Equiv.Bridge.Int in
  have hb : (gep_index_bits : Z) = Zpos 64 := by
    unfold gep_index_bits
    with_unfolding_all rfl
  have hs : (Vellvm.Numeric.Integers.signed 64 (Vellvm.Numeric.Integers.repr 64 (Z.ofInt i))) = Z.ofInt i := by
    apply Z_toInt_inj
    rw [signed_toInt, toBV_repr, Z.toInt_ofInt]
    show (BitVec.ofInt 64 i).toInt = i
    rw [BitVec.toInt_ofInt]
    rw [Int.bmod_eq_of_le] <;> simp <;> omega
  have hidx : gep_index (.DVALUE_Base (.DVALUE_I 64 (Vellvm.Numeric.Integers.repr 64 (Z.ofInt i)))) =
      some (Z.ofInt i) := by
    unfold gep_index
    dsimp only
    rw [hb, ite_eq_left_of_eq_true _ _ (by with_unfolding_all decide)]
    exact congrArg some hs
  have hsteps : gep_steps (.DTYPE_Base (.DTYPE_I 8))
      [.DVALUE_Base (.DVALUE_I 64 (Vellvm.Numeric.Integers.repr 64 (Z.ofInt i)))] =
      (.raise_ret (some [(Z.ofInt i, 1)]) : Vellvm.Semantics.EOU.EOU _) := by
    unfold gep_steps
    dsimp only
    rw [hidx]
    with_unfolding_all rfl
  unfold eval_gep handle_gep_ptr
  dsimp only
  rw [hsteps]
  have hp : Vellvm.Semantics.Interfaces.Pointer.ptr_to_int (addr, pr) = addr := rfl
  have hpr : Vellvm.Semantics.Interfaces.Pointer.ptr_provenance (addr, pr) = pr := rfl
  have hf : gep_flags_violated { gep_inbounds := true, gep_nusw := false, gep_nuw := false }
      addr [(Z.ofInt i, 1)] = false := by
    unfold gep_flags_violated gep_nusw_ok gep_nuw_ok gep_inbounds_null_ok in_signed_index_range
      in_unsigned_index_range
    rw [hb]
    have hP : (Z.pow 2 (Zpos 64)).toInt = 2 ^ 64 := by
      rw [Z_pow_toInt _ _ (by simp)]; rfl
    have hP1 : (Z.pow 2 (Zpos 64 - 1)).toInt = 2 ^ 63 := by
      rw [Z_pow_toInt _ _ (by decide)]; rfl
    have hm : (addr % Z.pow 2 (Zpos 64)) = addr := by
      apply Z_toInt_inj
      show (Z.modulo addr (Z.pow 2 (Zpos 64))).toInt = addr.toInt
      rw [Z_modulo_toInt_of_nonneg _ _ (by rw [hP]; decide), hP]
      exact Int.emod_eq_of_lt (by omega) (by omega)
    rw [hm]
    have h0 : Z.toInt 0 = 0 := rfl
    have h1 : Z.toInt 1 = 1 := rfl
    simp only [Z_leb_toInt, Z_ltb_toInt, Z_eqb_toInt, Z.toInt_add', Z.toInt_mul', Z.toInt_neg,
      hP, hP1, Z.toInt_ofInt, h0, h1]
    have hz : (addr.toInt == 0) = false := by simp; omega
    simp only [gep_nusw_ok, Bool.false_and, Bool.or_false, Bool.true_and, hz,
      Bool.and_true]
    simp only [Bool.not_eq_false', Bool.and_eq_true, decide_eq_true_eq]
    omega
  have ht : gep_trunc_violated { gep_inbounds := true, gep_nusw := false, gep_nuw := false }
      [.DVALUE_Base (.DVALUE_I 64 (Vellvm.Numeric.Integers.repr 64 (Z.ofInt i)))] = false := by
    unfold gep_trunc_violated
    simp [gep_index_trunc_ok, hb]
    intro h; exact absurd h (by with_unfolding_all decide)
  rw [hp, hpr]
  simp only [ht, Bool.or_false]
  simp only [Bind.bind, Functor.map]
  rw [hf]
  simp only [Bool.false_eq_true]
  have hoff : addr + gep_offset [(Z.ofInt i, 1)] = Z.ofInt (addr.toInt + i) := by
    apply Z_toInt_inj
    simp only [gep_offset, List.foldl, Z.toInt_add', Z.toInt_mul', Z.toInt_ofInt]
    have h0 : Z.toInt 0 = 0 := rfl
    have h1 : Z.toInt 1 = 1 := rfl
    rw [h0, h1]; omega
  have hip : Vellvm.Semantics.Interfaces.Pointer.int_to_ptr (Z.ofInt (addr.toInt + i)) pr =
      .raise_ret (Z.ofInt (addr.toInt + i), pr) := rfl
  rw [hoff, hip]
  with_unfolding_all rfl

/-- **D-0008, Vellvm**: `constant` is not read when a global is allocated
(`allocate_global`), so its block is writable like a variable's. -/
theorem D0008_vellvm_constant_ignored (g : Vellvm.Syntax.LLVMAst.global dtyp) :
    Vellvm.Semantics.TopLevel.allocate_global { g with g_constant := true } =
      Vellvm.Semantics.TopLevel.allocate_global { g with g_constant := false } := by
  rfl

/-- **D-0008, LLVM2Lean**: a write of at least one byte (`hn`) to an alive `const` block is UB. At
llvm2lean v0.3.1 a write of no byte there is UB too when the block is `Fixed.constant` (space 0,
`Memory/Mem.lean:227`; `Mem.zeroUB`, `Mem.zeroRefusal` `:937-942`), and `unsupported`
(`Mem.zeroSizeAccess`, `:883`) for a read-only block that is not (`Mem.checkZero`, `:951-953`). -/
theorem D0008_llvm2lean_readonly (m : Mem) (q : Ptr) (n a : Nat) (k : BlockMeta)
    (hblk : q.blk ≠ 0) (hk : m.meta? q.blk = some k) (hlive : k.live = .alive)
    (hhid : k.hidden = false) (hconst : k.kind = .const) (hn : n ≠ 0) :
    m.check q n a .write = .error (.ub "store to read-only memory") := by
  simp [Mem.check, hblk, hk, hn, hlive, hhid, BlockMeta.readOnly, hconst, Mem.ub]

/-- **D-0028, LLVM2Lean**: `llvm.lifetime.end` on an alive `alloca` of the current frame makes it
dead (Vellvm: `lifetime_not_intrinsic`, the call stops). -/
theorem D0028_llvm2lean_lifetime_end (m : Mem) (q : Ptr) (k : BlockMeta)
    (fr : LLVM2Lean.IR.Frame) (frs : List LLVM2Lean.IR.Frame) (hfr : m.frames = fr :: frs)
    (hk : m.meta? q.blk = some k) (hin : q.blk ∈ fr.blks) (hnf : k.live ≠ .freed) :
    Mem.lifetime m false (.val q) = .ok (m.setLive q.blk .dead) := by
  simp [Mem.lifetime, hfr, hk, hin, hnf]

/-- **D-0036, LLVM2Lean**: an `alloca` of `2^63` bytes or more in a frame is UB. Vellvm has no bound:
it builds the poison bytes and allocates (and in practice does not finish), so `alloca_agree`
requires `hmax`. -/
theorem D0036_llvm2lean_alloca_ub (m : Mem) (size al c : Nat) (hfr : m.frames ≠ [])
    (hbig : Mem.maxAlloc ≤ size) :
    Mem.alloca m size al false c = .error (.ub "alloca of 2^63 bytes or more") := by
  unfold Mem.alloca
  cases h : m.frames with
  | nil => exact absurd h hfr
  | cons fr frs => simp [hbig, Mem.ub]

/-- **D-0038, Vellvm**: the wildcard provenance of an `inttoptr` result (`Memory.lean:173`) may access
every allocation (`Provenance.lean:60-62`), so an access through it that spans two objects is
defined. LLVM2Lean resolves the pointer to one block (`provRes`) and the bytes past it are out of
bounds (`D0038_llvm2lean_oob`). `load_agree`/`store_agree` take an allocation's pointer, never a
wildcard. -/
theorem D0038_vellvm_wildcard (aid : Option N) :
    Vellvm.Semantics.Interfaces.Provenance.access_allowed
      (self := Vellvm.Semantics.Implementations.Provenance.ProvenanceV) none aid = true := by
  rfl

/-- **D-0038, LLVM2Lean**: an access of at least one byte (`hn`) past the end of the block the
pointer resolves to is UB. At llvm2lean v0.3.1 an access of no byte at an offset past the end is UB
as well (`Mem.zeroRefusal`, `Memory/Mem.lean:941`, through `Mem.checkZero` `:951-953`); one past the
end is in bounds. -/
theorem D0038_llvm2lean_oob (m : Mem) (q : Ptr) (n a : Nat) (k : BlockMeta)
    (hblk : q.blk ≠ 0) (hk : m.meta? q.blk = some k) (hlive : k.live = .alive)
    (hout : k.size < q.off.toNat + n) (hn : n ≠ 0) :
    m.check q n a .read = .error (.ub "out-of-bounds access") := by
  simp [Mem.check, hblk, hk, hn, hlive, hout, Mem.ub]

/-! ## Addresses: D-0020 -/

/-- **D-0020, Vellvm**: an `alloca` with explicit alignment is at Vellvm's one next address
(`next_key_with_alignment`: past the greatest key, rounded up). -/
theorem D0020_vellvm_one_address (s s' : VState) (dt : dtyp) (n al : N) (v : dvalue)
    (h : runMemE (handle_memoryM (Alloca dt n (some al))) s = .raise_ret (s', v)) :
    ∃ pr, v = vptr (Vellvm.Semantics.Handlers.Memory.next_key_with_alignment
      (Memory_stack_memory (state_memory_stack s)) al, pr) := by
  simp only [handle_memoryM, Vellvm.Semantics.Implementations.Memory.allocate_dtyp] at h
  split at h
  · cases h
  · simp only [Vellvm.Semantics.Implementations.Memory.allocate_bytes,
      Vellvm.Semantics.Interfaces.Memory.allocate_bytes_with_pr,
      Vellvm.Semantics.Implementations.Memory.Allocate_bytes_with_pr,
      Vellvm.Semantics.Implementations.Memory.get_free_block,
      Vellvm.Semantics.Implementations.Memory.add_block_to_stack,
      Vellvm.Semantics.Implementations.Memory.add_block,
      Vellvm.Semantics.Implementations.Memory.add_ptrs_to_frame,
      Vellvm.Semantics.Implementations.Memory.get_mem, Vellvm.Semantics.Implementations.Memory.upd_mem,
      Vellvm.Semantics.Implementations.Memory.app_mem, Vellvm.Semantics.Implementations.Memory.app_mem_stack,
      Equiv.Sim.memS_bind_eq, Equiv.Sim.memS_pure_eq, Equiv.Sim.memS_bind_assoc, Equiv.Sim.memS_bind_Mret, runMemE_bind, runMemE_lift] at h
    simp [runMemE, Vellvm.Semantics.Interfaces.Memory.fresh_prov, Vellvm.Semantics.Interfaces.Memory.next_key, Vellvm.Semantics.Interfaces.Memory.Mfresh_prov, Vellvm.Semantics.Interfaces.Memory.Mnext_key, Vellvm.Semantics.Interfaces.Memory.get, Vellvm.Semantics.Interfaces.Memory.put, Vellvm.Semantics.Interfaces.Pointer.int_to_ptr, bind, pure, Functor.map, Vellvm.Semantics.Interfaces.IPtr.from_Z] at h
    split at h <;> try cases h
    exact ⟨_, rfl⟩

/-- **D-0020, LLVM2Lean**: an `alloca`'s address is the placement of the oracle's answer `c`
(`Mem.place`): different answers give different addresses. -/
theorem D0020_llvm2lean_oracle_address (m m' : Mem) (size al c : Nat) (q : Ptr)
    (h : Mem.alloca m size al false c = .ok (q, m')) :
    ∃ x, m.place .alive size (max al 1) c = some x ∧ m'.addrOf q = some (BitVec.ofNat 64 x) := by
  unfold Mem.alloca at h
  split at h
  · cases h
  · rename_i fr frs hfr
    by_cases hb : Mem.maxAlloc ≤ size
    · simp [hb, Mem.ub] at h
    · simp only [hb, ↓reduceIte] at h
      unfold Mem.alloc at h
      cases hp : m.place .alive size (max al 1) c with
      | none => simp [hp] at h; cases h
      | some x =>
        simp [hp, Mem.newBlock, bind, Except.bind, pure, Except.pure] at h
        obtain ⟨rfl, rfl⟩ := h
        refine ⟨x, rfl, ?_⟩
        simp [Mem.addrOf, Mem.meta?]

end Equiv.Ops.Diff
