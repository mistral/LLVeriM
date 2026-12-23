import Equiv.Sim.LoadWildPairF6WAgg
import Equiv.Sim.LoadWildPairF6WExamples

/-!
# `wildDec6`'s aggregate arm on concrete bytes (rule 6)

`WildDec r dt t` (`LoadWildPairF6WDec`) says: if Vellvm's bytes `vbs` and LLVM2Lean's bytes `lbs`
have the right lengths and satisfy `LeafRuns` at the leaves of `t`, and Vellvm decodes `vbs` to
`v'`, then `WildPairV v' (decode t (resolveMask r (Ty.intMask t) lbs))`. Each instance below is
proved **directly**, by computing both decodes, without going through `wildDec6`. The theorems
`wildDec6_S`/`wildDec6_A` at the end only check that `wildDec6` agrees with them.

* **Struct `{i32, ptr}`** (`dtS`/`tS`). Vellvm's bytes `vbsS` are `7` as four `BYTE_I`s, then four
  padding bytes, then the wildcard pointer `pA = (16, none)` as eight `BYTE_Pointer pA k`. Its
  decode is `{7, pA}` (`dec_S`). LLVM2Lean's bytes `lbsS` are `Bytes.ofRaw 4 7`, four poison
  padding bytes, then `Bytes.ofRaw 8 16`, i.e. the address bits with no provenance. `LeafRuns`
  holds (`lr_S`) and the pair is `WildPairV` (`wp_S`): the pointer leaf is `.noprov 16`.
* **Array `[2 x ptr]`** (`dtA`/`tA`). Vellvm's bytes `vbsA` are the wildcard `pA` and then the
  provenance pointer `pB = (32, some [1])`. Its decode is `[pA, pB]` (`dec_A`). LLVM2Lean's bytes
  `lbsA` are `Bytes.ofRaw 8 16` and then the fragments of `qB = ⟨1, 0, []⟩`, so the decode is
  `[.noprov 16, .val qB]` (`dec_tA`). `LeafRuns` holds (`lr_A`) and the pair is `WildPairV`
  (`wp_A`), with both a wildcard and a provenance leaf.
* **Mutation (a)**: at the array's wildcard leaf, LLVM2Lean holds `qB`'s fragments instead of
  `pA`'s address bits (`lbsMa`). `LeafRuns` fails (`not_lr_Ma`): `pA.2 = none` forces the raw
  bits. The conclusion fails as well (`not_wp_Ma`): LLVM2Lean decodes `.val qB` there, which has
  provenance, against Vellvm's wildcard `pA`.
* **Mutation (b)**: Vellvm's run at the array's first leaf is mixed, since byte 3 is
  `BYTE_Pointer pB 3` (`vbsMb`). `LeafRuns` fails (`not_lr_Mb`): it asks for one pointer's eight
  bytes in order.

Both mutations fail, as they should.

Scope (rule 6 disclosure). The byte lists are **constructed**, not read from a corpus run. The
pointer leaf's shape is the reached one of `g7_roundtrip.ll` (`LdstReachedF6.g7_store_reached`:
`BYTE_Pointer (A, none) i` against the address bits of `A`). No corpus aggregate stores an
`inttoptr` result: no aggregate load with a pointer leaf occurs on any wild-scope
population. The struct's padding (bytes 4 to 7) is `BYTE_I 0` on Vellvm's side and poison on
LLVM2Lean's. `LeafRuns` constrains only pointer leaves and the padding is outside every leaf, so the
pair is not meant to agree there.

The single-leaf pair (a wildcard run at `ptr`, and the allocation-id mutation on Vellvm's side) is
`LoadWildPairF6WExamples`. This file is the aggregate arm only. Its runs are that
file's `ptrRunV` and `addrBytesL` (`runV_eq`, `addr16`). Mutation (a) is the converse of that
file's mutation: there Vellvm's pointer gains provenance, here LLVM2Lean's bytes do, inside an array.
-/
open Vellvm.Semantics.MemoryBytes
open Vellvm.Semantics.DynamicValues
open Vellvm.Semantics.EOU
open Vellvm.Semantics.Implementations.IPtrInfinite (IPZ IPZTheory)
open Vellvm.Semantics.Implementations.ParamsV (ParamsV)
open Vellvm.Semantics.Implementations.Memory
attribute [local instance] IPZ IPZTheory MemoryModelPrimitivesV
open Vellvm.Syntax.DynamicTypes (dtyp dtyp_base)
open Equiv.Whole.WildPairsF6 (WildPair WildPairV)
set_option autoImplicit false
namespace Equiv.Sim.LoadWildPairF6WAggExamples
open LLVM2Lean.IR
open Equiv.Bridge Equiv.Ops
open Equiv.Sim.LoadWildPairF6W
open Equiv.Sim.InstrF6Mem (memTyD6 memTyD6L)
open Vellvm.Semantics.Interfaces.Sizeof (store_size_dtyp alloc_size_dtyp dtyp_alignment pad_amount)

/-! ## Struct `{i32, ptr}` with a wildcard pointer leaf -/

/-- The wildcard pointer: address 16, no provenance. -/
def pA : VPtr := (Z.ofInt 16, none)
def runV (p : VPtr) : List memory_byte :=
  [.BYTE_Pointer p (N.ofNat 0), .BYTE_Pointer p (N.ofNat 1), .BYTE_Pointer p (N.ofNat 2),
   .BYTE_Pointer p (N.ofNat 3), .BYTE_Pointer p (N.ofNat 4), .BYTE_Pointer p (N.ofNat 5),
   .BYTE_Pointer p (N.ofNat 6), .BYTE_Pointer p (N.ofNat 7)]
/-- `runV` is `LoadWildPairF6WExamples`' `ptrRunV`, written out. -/
theorem runV_eq (p : VPtr) : runV p = ptrRunV p := rfl
/-- LLVM2Lean's bytes of `pA` are `LoadWildPairF6WExamples`' `addrBytesL 16`. -/
theorem addr16 : Bytes.ofRaw 8 16 0 = addrBytesL (Z.ofInt 16) := by decide
def b0 : memory_byte := .BYTE_I (Vellvm.Numeric.Integers.repr 8 (Z.ofInt 0))
def b7 : memory_byte := .BYTE_I (Vellvm.Numeric.Integers.repr 8 (Z.ofInt 7))
def dtS : dtyp := .DTYPE_Struct false [.DTYPE_Base (.DTYPE_I 32), .DTYPE_Base .DTYPE_Pointer]
def vbsS : List memory_byte := [b7, b0, b0, b0, b0, b0, b0, b0] ++ runV pA

theorem ss_i32 : store_size_dtyp (.DTYPE_Base (.DTYPE_I 32)) = N.ofNat 4 := by
  rw [store_size_base, Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp.eq_def]; decide
theorem ss_ptr : store_size_dtyp (.DTYPE_Base .DTYPE_Pointer) = N.ofNat 8 := by
  rw [store_size_base, Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp.eq_def]; decide
theorem ps_vbsS : poison_split vbsS = (0, vbsS) := rfl

theorem al_i32 : (dtyp_alignment (.DTYPE_Base (.DTYPE_I 32))).preferred_alignment = N.ofNat 4 := by
  show (Vellvm.Semantics.Implementations.Sizeof.Dtyp_alignment _).preferred_alignment = _
  rw [Vellvm.Semantics.Implementations.Sizeof.Dtyp_alignment.eq_def]; decide
theorem al_ptr : (dtyp_alignment (.DTYPE_Base .DTYPE_Pointer)).preferred_alignment = N.ofNat 8 := by
  show (Vellvm.Semantics.Implementations.Sizeof.Dtyp_alignment _).preferred_alignment = _
  rw [Vellvm.Semantics.Implementations.Sizeof.Dtyp_alignment.eq_def]; decide
theorem as_i32 : alloc_size_dtyp (.DTYPE_Base (.DTYPE_I 32)) = N.ofNat 4 := by
  unfold alloc_size_dtyp; rw [ss_i32]
  show Vellvm.Semantics.Interfaces.Sizeof.pad_to_align (Vellvm.Semantics.Implementations.Sizeof.Dtyp_alignment _) _ = _
  rw [Vellvm.Semantics.Implementations.Sizeof.Dtyp_alignment.eq_def]; decide
theorem as_ptr : alloc_size_dtyp (.DTYPE_Base .DTYPE_Pointer) = N.ofNat 8 := by
  unfold alloc_size_dtyp; rw [ss_ptr]
  show Vellvm.Semantics.Interfaces.Sizeof.pad_to_align (Vellvm.Semantics.Implementations.Sizeof.Dtyp_alignment _) _ = _
  rw [Vellvm.Semantics.Implementations.Sizeof.Dtyp_alignment.eq_def]; decide

theorem leaf_i32 {l : List memory_byte} (h : l = [b7, b0, b0, b0]) :
    memory_bytes_to_dvalue l (.DTYPE_Base (.DTYPE_I 32)) =
      raise_ret (.DVALUE_Base (.DVALUE_I 32 (Vellvm.Numeric.Integers.repr 32 (Z.ofInt 7)))) := by
  subst h; rw [memory_bytes_to_dvalue.eq_def]; simp only [ss_i32]; rfl
theorem leaf_ptr {l : List memory_byte} {p : VPtr} (h : l = runV p) :
    memory_bytes_to_dvalue l (.DTYPE_Base .DTYPE_Pointer) = raise_ret (.DVALUE_Base (.DVALUE_Pointer p)) := by
  subst h
  exact ptr_run_decodeW _ rfl (fun k hk => by
    simp only [runV, List.length_cons, List.length_nil] at hk
    match k, hk with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl)

theorem dec_S : memory_bytes_to_dvalue vbsS dtS = raise_ret (.DVALUE_Struct false [.DVALUE_Base (.DVALUE_I 32 (Vellvm.Numeric.Integers.repr 32 (Z.ofInt 7))), .DVALUE_Base (.DVALUE_Pointer pA)]) := by
  rw [memory_bytes_to_dvalue.eq_def]
  simp only [dtS, ps_vbsS]
  rw [memory_bytes_to_dvalue.list_memory_bytes_to_dvalue.eq_def]
  simp only [al_i32, ss_i32, as_i32]
  rw [memory_bytes_to_dvalue.list_memory_bytes_to_dvalue.eq_def]
  simp only [al_ptr, ss_ptr]
  rw [memory_bytes_to_dvalue.list_memory_bytes_to_dvalue.eq_def]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [leaf_i32 (by rfl), leaf_ptr (p := pA) (by rfl)]
  have e1 : (0 + pad_amount (N.ofNat 4) 0 + N.ofNat 4).leb 0 = false := by decide
  have e2 : (0 + pad_amount (N.ofNat 4) 0 + N.ofNat 4 + pad_amount (N.ofNat 8) (0 + pad_amount (N.ofNat 4) 0 + N.ofNat 4) + N.ofNat 8).leb 0 = false := by decide
  simp only [e1, e2, Bool.false_eq_true, ↓reduceIte, vbsS, List.cons_append]
  show raise_ret (canonicalize_agg _ _) = _
  congr 1
  have hS : dtyp_is_empty dtS = false := ne6 dtS (by decide)
  have hI : dtyp_is_empty (.DTYPE_Base (.DTYPE_I 32)) = false := ne6 _ (by decide)
  have hP : dtyp_is_empty (.DTYPE_Base .DTYPE_Pointer) = false := ne6 _ (by decide)
  unfold canonicalize_agg agg_is_poison
  simp only [dtS] at hS
  simp only [hS, fields_all_poison, hI, hP]
  rfl

def tS : Ty := .struct false [.int 32, .ptr 0]
def lbsS : List Byte := Bytes.ofRaw 4 7 0 ++ Byte.poisons 4 ++ Bytes.ofRaw 8 16 0
theorem toTy_S : toTy? dtS = some tS := by decide
theorem memTy_S : memTyD6 dtS = true := by decide
theorem tS_size : tS.storeSize = 16 := by decide
theorem tS_leaves : Ty.leaves tS 0 = [(0, .int 32), (8, .ptr 0)] := by decide
theorem tS_mask : Ty.intMask tS = List.replicate 4 true ++ List.replicate 12 false := by decide
theorem rm_tS (r : Byte → Byte) : resolveMask r (Ty.intMask tS) lbsS =
    resolveMask r (List.replicate 4 true) (Bytes.ofRaw 4 7 0) ++ (Byte.poisons 4 ++ Bytes.ofRaw 8 16 0) := by
  rw [tS_mask, lbsS, List.append_assoc, resolveMask_append r (by simp), resolveMask_false]
theorem dec_tS (r : Byte → Byte) : decode tS (resolveMask r (Ty.intMask tS) lbsS) =
    .agg [decode (.int 32) (resolveMask r (List.replicate 4 true) (Bytes.ofRaw 4 7 0)),
      .ptr (PPtr.decode (Bytes.ofRaw 8 16 0) 0)] := by
  rw [rm_tS]
  generalize hR : resolveMask r (List.replicate 4 true) (Bytes.ofRaw 4 7 0) = R
  have h4 : R.length = 4 := by rw [← hR]; simp
  obtain ⟨a, b, c, d, rfl⟩ : ∃ a b c d, R = [a, b, c, d] := by
    match R, h4 with | [a, b, c, d], _ => exact ⟨a, b, c, d, rfl⟩
  rfl

theorem lr_S : LeafRuns vbsS lbsS (Ty.leaves tS 0) := by
  rw [tS_leaves]
  intro ol hol as has
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hol
  rcases hol with rfl | rfl
  · cases has
  · cases has
    refine ⟨rfl, pA, fun k hk => ?_, .inr ⟨rfl, by decide⟩⟩
    match k, hk with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl

theorem wp_S (r : Byte → Byte) : WildPairV
    (.DVALUE_Struct false [.DVALUE_Base (.DVALUE_I 32 (Vellvm.Numeric.Integers.repr 32 (Z.ofInt 7))),
      .DVALUE_Base (.DVALUE_Pointer pA)])
    (decode tS (resolveMask r (Ty.intMask tS) lbsS)) := by
  rw [dec_tS]
  refine ⟨wildPairV_int _ _ _, ?_, trivial⟩
  show WildPair pA (PPtr.decode (Bytes.ofRaw 8 16 0) 0)
  have : PPtr.decode (Bytes.ofRaw 8 16 0) 0 = .noprov (BitVec.ofNat 64 16) := by decide
  rw [this]
  exact ⟨fun _ => ⟨_, _, _, _, rfl⟩, fun _ => rfl⟩

/-! ## Array `[2 x ptr]`: a wildcard leaf, then a provenance leaf -/

/-- A pointer with provenance: address 32, provenance `[1]`. -/
def pB : VPtr := (Z.ofInt 32, some [N.ofNat 1])
def qB : Ptr := ⟨1, 0, []⟩
def dtA : dtyp := .DTYPE_Array false (N.ofNat 2) (.DTYPE_Base .DTYPE_Pointer)
def tA : Ty := .arr 2 (.ptr 0)
def vbsA : List memory_byte := runV pA ++ runV pB
def lbsA : List Byte := Bytes.ofRaw 8 16 0 ++ qB.frags 0
theorem toTy_A : toTy? dtA = some tA := by decide
theorem memTy_A : memTyD6 dtA = true := by decide
theorem tA_size : tA.storeSize = 16 := by decide
theorem tA_leaves : Ty.leaves tA 0 = [(0, .ptr 0), (8, .ptr 0)] := by decide
theorem tA_mask : Ty.intMask tA = List.replicate 16 false := by decide
theorem ps_vbsA : poison_split vbsA = (0, vbsA) := rfl

theorem dec_A : memory_bytes_to_dvalue vbsA dtA =
    raise_ret (.DVALUE_Array false [.DVALUE_Base (.DVALUE_Pointer pA), .DVALUE_Base (.DVALUE_Pointer pB)]) := by
  rw [memory_bytes_to_dvalue.eq_def]
  simp only [dtA, ps_vbsA]
  simp only [packed_vector_type, Bool.false_eq_true, ↓reduceIte, as_ptr]
  rw [show (N.ofNat 2).to_nat = 2 from rfl]
  unfold memory_bytes_to_dvalue.array_elts_to_dvalue
  rw [memory_bytes_to_dvalue.array_elts_to_dvalue_go.eq_def]
  simp only [ss_ptr]
  rw [memory_bytes_to_dvalue.array_elts_to_dvalue_go.eq_def]
  simp only
  rw [memory_bytes_to_dvalue.array_elts_to_dvalue_go.eq_def]
  have e1 : (0 + N.ofNat 8).leb 0 = false := by decide
  have e2 : (0 + N.ofNat 8 + N.ofNat 8).leb 0 = false := by decide
  simp only [e1, e2, Bool.false_eq_true, ↓reduceIte]
  rw [leaf_ptr (p := pA) (by rfl), leaf_ptr (p := pB) (by rfl)]
  show raise_ret (canonicalize_agg _ _) = _
  congr 1
  have hA : dtyp_is_empty dtA = false := ne6 dtA (by decide)
  unfold canonicalize_agg agg_is_poison
  simp only [dtA] at hA
  simp only [hA]
  rfl

theorem lr_A : LeafRuns vbsA lbsA (Ty.leaves tA 0) := by
  rw [tA_leaves]
  intro ol hol as has
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hol
  rcases hol with rfl | rfl <;> cases has
  · refine ⟨rfl, pA, fun k hk => ?_, .inr ⟨rfl, by decide⟩⟩
    match k, hk with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl
  · refine ⟨rfl, pB, fun k hk => ?_, .inl ⟨by decide, qB, by decide⟩⟩
    match k, hk with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl

theorem dec_tA (r : Byte → Byte) : decode tA (resolveMask r (Ty.intMask tA) lbsA) =
    .agg [.ptr (.noprov (BitVec.ofNat 64 16)), .ptr (.val qB)] := by
  rw [tA_mask, resolveMask_false]; decide

theorem wp_A (r : Byte → Byte) : WildPairV
    (.DVALUE_Array false [.DVALUE_Base (.DVALUE_Pointer pA), .DVALUE_Base (.DVALUE_Pointer pB)])
    (decode tA (resolveMask r (Ty.intMask tA) lbsA)) := by
  rw [dec_tA]
  refine ⟨?_, ?_, trivial⟩
  · exact ⟨fun _ => ⟨_, _, _, _, rfl⟩, fun _ => rfl⟩
  · show WildPair pB (.val qB)
    exact ⟨fun h => (by cases h), fun ⟨_, _, _, _, h⟩ => (by cases h)⟩

/-! ## Mutation (a): provenance fragments at the wildcard leaf -/

def lbsMa : List Byte := qB.frags 0 ++ qB.frags 0
theorem not_lr_Ma : ¬ LeafRuns vbsA lbsMa (Ty.leaves tA 0) := by
  intro h
  obtain ⟨-, pp, hrun, hw⟩ := h (0, .ptr 0) (by rw [tA_leaves]; simp) 0 rfl
  have h0 := hrun 0 (by omega)
  have : pp = pA := by
    simp only [vbsA, runV] at h0
    exact (dvalue_bv.BYTE_Pointer.inj (Option.some.inj h0)).1.symm
  subst this
  rcases hw with ⟨hn, -⟩ | ⟨-, hb⟩
  · exact hn rfl
  · revert hb; decide
theorem dec_tMa (r : Byte → Byte) : decode tA (resolveMask r (Ty.intMask tA) lbsMa) =
    .agg [.ptr (.val qB), .ptr (.val qB)] := by
  rw [tA_mask, resolveMask_false]; decide
theorem not_wp_Ma (r : Byte → Byte) : ¬ WildPairV
    (.DVALUE_Array false [.DVALUE_Base (.DVALUE_Pointer pA), .DVALUE_Base (.DVALUE_Pointer pB)])
    (decode tA (resolveMask r (Ty.intMask tA) lbsMa)) := by
  rw [dec_tMa]
  rintro ⟨h, -⟩
  obtain ⟨_, _, _, _, h⟩ := (show WildPair pA (.val qB) from h).1 rfl
  cases h

/-! ## Mutation (b): a mixed run under one pointer leaf -/

def vbsMb : List memory_byte :=
  [.BYTE_Pointer pA (N.ofNat 0), .BYTE_Pointer pA (N.ofNat 1), .BYTE_Pointer pA (N.ofNat 2),
   .BYTE_Pointer pB (N.ofNat 3), .BYTE_Pointer pA (N.ofNat 4), .BYTE_Pointer pA (N.ofNat 5),
   .BYTE_Pointer pA (N.ofNat 6), .BYTE_Pointer pA (N.ofNat 7)] ++ runV pB
theorem not_lr_Mb : ¬ LeafRuns vbsMb lbsA (Ty.leaves tA 0) := by
  intro h
  obtain ⟨-, pp, hrun, -⟩ := h (0, .ptr 0) (by rw [tA_leaves]; simp) 0 rfl
  have h0 := hrun 0 (by omega)
  have h3 := hrun 3 (by omega)
  simp only [vbsMb] at h0 h3
  have e0 := (dvalue_bv.BYTE_Pointer.inj (Option.some.inj h0)).1
  have e3 := (dvalue_bv.BYTE_Pointer.inj (Option.some.inj h3)).1
  have : pA = pB := e0.trans e3.symm
  revert this; decide
/-! ## Consistency with `wildDec6` -/

theorem wildDec6_S (r : Byte → Byte) : WildPairV
    (.DVALUE_Struct false [.DVALUE_Base (.DVALUE_I 32 (Vellvm.Numeric.Integers.repr 32 (Z.ofInt 7))),
      .DVALUE_Base (.DVALUE_Pointer pA)])
    (decode tS (resolveMask r (Ty.intMask tS) lbsS)) :=
  wildDec6 r dtS tS toTy_S memTy_S vbsS lbsS _ (by rw [tS_size]; rfl) (by rw [tS_size]; decide)
    lr_S dec_S

theorem wildDec6_A (r : Byte → Byte) : WildPairV
    (.DVALUE_Array false [.DVALUE_Base (.DVALUE_Pointer pA), .DVALUE_Base (.DVALUE_Pointer pB)])
    (decode tA (resolveMask r (Ty.intMask tA) lbsA)) :=
  wildDec6 r dtA tA toTy_A memTy_A vbsA lbsA _ (by rw [tA_size]; rfl) (by rw [tA_size]; decide)
    lr_A dec_A

end Equiv.Sim.LoadWildPairF6WAggExamples
