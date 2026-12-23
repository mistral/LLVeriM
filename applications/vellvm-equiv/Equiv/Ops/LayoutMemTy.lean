import Equiv.Ops.MemAgg
import Equiv.FragmentX

open Vellvm.Syntax.DynamicTypes (dtyp dtyp_base)
open Vellvm.Semantics.Interfaces.Sizeof (pad_to pad_to_align alloc_size_dtyp store_size_dtyp dtyp_alignment preferred_alignment)
open Vellvm.Semantics.Implementations.Sizeof (Store_size_dtyp Dtyp_alignment SizeofV)
open LLVM2Lean.IR (Ty alignTo)
open Equiv.Bridge

/-!
# Layout of F3/F4 memory types on both sides

For a memory type of F3/F4 (`byteTy`: `i8`/`i16`/`i32`/`i64`, non-empty integer vectors of them,
arrays and non-packed structs of memory types; the same clauses as `memTyOk 4` after
`typ_to_dtyp`), `good` gives LLVM2Lean's `Ty` with every premise `MemAgg.ser_ok`,
`store_agree` and `alloca_agree` take: `toTy?`, the agreement of store size and preferred
alignment (`LayEq`, in `Nat`), `layoutOk?` (node sizes, struct field offsets and
`gep_indexable` of vectors), `ByteVecs` and `storable`.

`byteTy` asks for a non-empty vector: `<0 x iN>` is invalid IR (LangRef c46feed:5022-5023) and
LLVM2Lean's front end rejects it (Frontend/Elab/Types.lean:144); `Ty.storable` needs `0 < n`.
This is the layout half of the global-initialiser premise `GInit` of
`interpreter_main_entry_F4`.
-/

namespace Equiv.Ops.LayoutMemTy

def LayEq (dt : dtyp) (t : Ty) : Prop :=
  (Store_size_dtyp dt).toNat = t.storeSize ∧ (preferred_alignment (Dtyp_alignment dt)).toNat = t.abiAlign

theorem int_lay (sz : positive) (h : Equiv.FragX.byteWidth sz = true) :
    LayEq (.DTYPE_Base (.DTYPE_I sz)) (.int sz.toNat) := by
  have hs : sz = positive.ofNat sz.toNat := (Equiv.Bridge.Num.pos_ofNat_toNat sz).symm
  have h' : sz.toNat = 8 ∨ sz.toNat = 16 ∨ sz.toNat = 32 ∨ sz.toNat = 64 := by
    simpa [Equiv.FragX.byteWidth] using h
  clear h
  revert hs
  generalize sz.toNat = k at *
  intro hs; subst hs
  rcases h' with rfl | rfl | rfl | rfl <;>
  · refine ⟨?_, ?_⟩
    · rw [Store_size_dtyp.eq_def]; decide
    · rw [Dtyp_alignment.eq_def]; decide

theorem size_toNat : ∀ p : positive, (Pos.size p).toNat = Nat.log2 p.toNat + 1
  | xH => by decide
  | xO p => by
      simp only [Pos.size, Pos.toNat_succ, size_toNat p, Pos.toNat_xO]
      rw [Nat.log2_two_mul (by have := Pos.toNat_pos p; omega)]
  | xI p => by
      simp only [Pos.size, Pos.toNat_succ, size_toNat p, Pos.toNat_xI]
      have hp := Pos.toNat_pos p
      have h1 : Nat.log2 (2 * p.toNat + 1) = Nat.log2 p.toNat + 1 := by
        rw [Nat.log2_eq_iff (by omega)]
        have a := Nat.log2_self_le (n := p.toNat) (by omega)
        have b := Nat.lt_log2_self (n := p.toNat)
        rw [Nat.pow_succ, Nat.pow_succ]; constructor <;> omega
      rw [h1]

theorem log2_toNat (x : N) : (N.log2 x).toNat = Nat.log2 x.toNat := by
  match x with
  | N0 => rfl
  | Npos xH => rfl
  | Npos (xO p) =>
      show (Pos.size p).toNat = Nat.log2 (2 * p.toNat)
      rw [size_toNat, Nat.log2_two_mul (by have := Pos.toNat_pos p; omega)]
  | Npos (xI p) =>
      show (Pos.size p).toNat = Nat.log2 (2 * p.toNat + 1)
      rw [size_toNat]
      have hp := Pos.toNat_pos p
      symm; rw [Nat.log2_eq_iff (by omega)]
      have a := Nat.log2_self_le (n := p.toNat) (by omega)
      have b := Nat.lt_log2_self (n := p.toNat)
      rw [Nat.pow_succ, Nat.pow_succ]; constructor <;> omega

theorem mul_two_eq : Pos.mul (xO xH) = xO := funext fun _ => rfl

theorem pow2_toNat (e : N) : (N.pow (Npos (xO xH)) e).toNat = 2 ^ e.toNat := by
  match e with
  | N0 => rfl
  | Npos p =>
      show (Pos.iter (Pos.mul (xO xH)) xH p).toNat = _
      rw [mul_two_eq, SpecFloat.Aux.iter_xO_toNat]; simp

theorem log2_up_toNat (x : N) :
    (N.log2_up x).toNat = if 1 < x.toNat then Nat.log2 (x.toNat - 1) + 1 else 0 := by
  unfold N.log2_up
  have hc := (Vellvm.Semantics.Interfaces.Sizeof.N_compare_spec (Npos xH) x)
  split
  · rename_i h
    have : 1 < x.toNat := hc.1.mp h
    rw [ite_eq_left_of_eq_true _ _ (eq_true this), Equiv.Bridge.Num.N_succ_toNat, log2_toNat]
    congr 2
    cases x with
    | N0 => simp at this
    | Npos p => simp [N.pred, Equiv.Bridge.Num.pos_pred_N_toNat]
  · rename_i h
    have : ¬ 1 < x.toNat := fun h' => h (hc.1.mpr h')
    rw [ite_eq_right_of_eq_false _ _ (eq_false this)]; rfl

theorem nextPow2_eq (n : Nat) :
    Nat.nextPowerOfTwo n = 2 ^ (if 1 < n then Nat.log2 (n - 1) + 1 else 0) := by
  rw [Nat.nextPowerOfTwo_eq_iff]
  split
  · rename_i h
    have a := Nat.log2_self_le (n := n - 1) (by omega)
    have b := Nat.lt_log2_self (n := n - 1)
    refine ⟨by omega, ⟨_, rfl⟩, ?_⟩
    rintro k hk ⟨j, rfl⟩
    apply Nat.pow_le_pow_right (by decide)
    rcases Nat.lt_or_ge j (Nat.log2 (n - 1) + 1) with hj | hj
    · have : 2 ^ j ≤ 2 ^ Nat.log2 (n - 1) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    · exact hj
  · refine ⟨by simp; omega, ⟨0, rfl⟩, ?_⟩
    rintro k _ ⟨j, rfl⟩
    exact Nat.pow_le_pow_right (by decide) (Nat.zero_le _)

theorem pow2_log2_up (x : N) :
    (N.pow (Npos (xO xH)) (N.log2_up x)).toNat = Nat.nextPowerOfTwo x.toNat := by
  rw [pow2_toNat, log2_up_toNat, nextPow2_eq]

theorem alloc_eq {dt : dtyp} {t : Ty} (h : LayEq dt t) : (alloc_size_dtyp dt).toNat = t.allocSize := by
  show (pad_to (preferred_alignment (Dtyp_alignment dt)) (Store_size_dtyp dt)).toNat = _
  rw [pad_to_toNat, h.1, h.2]; rfl

theorem nodeOk_of {dt : dtyp} {t : Ty} (ht : toTy? dt = some t) (h : LayEq dt t) : nodeOk dt = true := by
  unfold nodeOk; rw [ht]
  simp only [Bool.and_eq_true, beq_iff_eq]
  exact ⟨alloc_eq h, h.1⟩

/-- `LayEq` field by field. -/
inductive LayEqL : List dtyp → List Ty → Prop
  | nil : LayEqL [] []
  | cons {d t ds ts} : LayEq d t → LayEqL ds ts → LayEqL (d :: ds) (t :: ts)

/-- Vellvm's start of a non-packed field, in `Nat`. -/
theorem vAlign_toNat {d : dtyp} {t : Ty} (h : LayEq d t) (o : N) :
    (vAlign false d o).toNat = alignTo o.toNat t.abiAlign := by
  show (pad_to (preferred_alignment (Dtyp_alignment d)) o).toNat = _
  rw [pad_to_toNat, h.2]

/-- The non-packed struct fold: LLVM2Lean's end offset and alignment are Vellvm's. -/
theorem layoutFields_eq : ∀ (ds : List dtyp) (ts : List Ty), LayEqL ds ts → ∀ (o al : N),
    Ty.layoutFields false ts o.toNat al.toNat =
      ((vEnd false ds o).toNat,
       (ds.foldl (fun acc d => N.max acc (preferred_alignment (Dtyp_alignment d))) al).toNat)
  | [], [], .nil, o, al => rfl
  | d :: ds, t :: ts, .cons h hs, o, al => by
      have ih := layoutFields_eq ds ts hs (vAlign false d o + alloc_size_dtyp d)
        (N.max al (preferred_alignment (Dtyp_alignment d)))
      rw [Vellvm.Semantics.Interfaces.Sizeof.N_toNat_add', vAlign_toNat h, alloc_eq h,
        Vellvm.Semantics.Interfaces.Sizeof.N_toNat_max, h.2] at ih
      simp only [Ty.layoutFields, Bool.false_eq_true, ite_false, vEnd, List.foldl_cons]
      exact ih

/-- The non-packed field offsets agree. -/
theorem fieldOffsets_eq : ∀ (ds : List dtyp) (ts : List Ty), LayEqL ds ts → ∀ (o : N),
    Ty.fieldOffsetsFrom false ts o.toNat = (vOffs false ds o).map N.toNat
  | [], [], .nil, o => rfl
  | d :: ds, t :: ts, .cons h hs, o => by
      have ih := fieldOffsets_eq ds ts hs (vAlign false d o + alloc_size_dtyp d)
      rw [Vellvm.Semantics.Interfaces.Sizeof.N_toNat_add', vAlign_toNat h, alloc_eq h] at ih
      simp only [Ty.fieldOffsetsFrom, vOffs, List.map_cons, Ty.fieldAlign, Bool.false_eq_true,
        ite_false, vAlign_toNat h]
      rw [ih]


mutual
/-- The memory types of F3/F4 on `dtyp` (`FragmentX.memTyOk 4` after `typ_to_dtyp`, the same
clauses as `Equiv.Corr.memTyD`, Corr/FragmentF3.lean; `byteTy_of_memTyD` in
GInitF4Dec.lean links them): `i8`/`i16`/`i32`/`i64`, integer vectors of them, arrays and
non-packed structs of memory types. -/
def byteTy : dtyp → Bool
  | .DTYPE_Base (.DTYPE_I sz) => Equiv.FragX.byteWidth sz
  | .DTYPE_Array true n (.DTYPE_Base (.DTYPE_I sz)) => decide (0 < n.toNat) && Equiv.FragX.byteWidth sz
  | .DTYPE_Array false _ t => byteTy t
  | .DTYPE_Struct false ts => byteTyL ts
  | _ => false
def byteTyL : List dtyp → Bool
  | [] => true
  | t :: ts => byteTy t && byteTyL ts
end

theorem vec_lay (n : N) (sz : positive) (_h : Equiv.FragX.byteWidth sz = true) :
    LayEq (.DTYPE_Array true n (.DTYPE_Base (.DTYPE_I sz))) (.vec n.toNat (.int sz.toNat)) := by
  refine ⟨?_, ?_⟩
  · rw [Store_size_dtyp.eq_def]
    show ((n * Npos sz + 7) / 8).toNat = _
    simp [Ty.storeSize, Ty.layout, LLVM2Lean.IR.Layout.storeSize]
  · rw [Dtyp_alignment.eq_def]
    show (N.pow (Npos (xO xH)) (N.log2_up ((n * Npos sz + 7) / 8))).toNat = _
    rw [pow2_log2_up]
    simp [Ty.abiAlign, Ty.layout]


theorem layEqL_length : ∀ {ds ts}, LayEqL ds ts → ts.length = ds.length
  | _, _, .nil => rfl
  | _, _, .cons _ h => by simp [layEqL_length h]

theorem struct_lay (ds : List dtyp) (ts : List Ty) (h : LayEqL ds ts) :
    LayEq (.DTYPE_Struct false ds) (.struct false ts) := by
  have hf := layoutFields_eq ds ts h 0 1
  have hpa := Vellvm.Semantics.Implementations.Sizeof.preferred_Dtyp_alignment_Struct ds
  refine ⟨?_, ?_⟩
  · have := store_size_struct false ds
    simp only [Bool.false_eq_true, ite_false] at this
    show (store_size_dtyp (.DTYPE_Struct false ds)).toNat = _
    rw [this, LLVM2Lean.IR.Ty.storeSize_struct, pad_to_toNat]
    have h0 : (N.toNat 0) = 0 := rfl
    have h1 : (N.toNat 1) = 1 := rfl
    rw [h0, h1] at hf; rw [hf]; rfl
  · rw [hpa]
    have h0 : (N.toNat 0) = 0 := rfl
    have h1 : (N.toNat 1) = 1 := rfl
    rw [h0, h1] at hf
    show _ = (Ty.layoutFields false ts 0 1).2
    rw [hf]; rfl

theorem arr_lay (n : N) (e : dtyp) (t : Ty) (h : LayEq e t) :
    LayEq (.DTYPE_Array false n e) (.arr n.toNat t) := by
  refine ⟨?_, ?_⟩
  · rw [Store_size_dtyp.eq_def]
    show (n * pad_to_align (Dtyp_alignment e) (Store_size_dtyp e)).toNat = _
    rw [LLVM2Lean.IR.Ty.storeSize_arr, ← alloc_eq h]; simp; rfl
  · rw [Dtyp_alignment.eq_def]
    simp only
    exact h.2

theorem fieldsOk_of (ds : List dtyp) (ts : List Ty) (hts : toTyList? ds = some ts) (h : LayEqL ds ts) :
    fieldsOk false ds = true := by
  unfold fieldsOk; rw [hts]
  simp only [List.all_eq_true, List.mem_range]
  intro n hn
  obtain ⟨e, he⟩ : ∃ e, ds[n]? = some e := ⟨ds[n], List.getElem?_eq_getElem hn⟩
  rw [gep_struct_field_eq false ds n e he]
  simp only
  have := fieldOffsets_eq ds ts h 0
  have hv := vOffs_get false ds 0 n
  rw [he] at hv
  unfold Ty.fieldOffsets
  rw [show (0 : Nat) = N.toNat 0 from rfl, this, List.getElem?_map, hv]
  simp


theorem bw_cases {sz : positive} (h : Equiv.FragX.byteWidth sz = true) :
    sz.toNat = 8 ∨ sz.toNat = 16 ∨ sz.toNat = 32 ∨ sz.toNat = 64 := by
  simpa [Equiv.FragX.byteWidth] using h

attribute [local instance] Vellvm.Semantics.Implementations.IPtrInfinite.IPZ Vellvm.Semantics.Implementations.IPtrInfinite.IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV in
theorem vec_idx (sz : positive) (h : Equiv.FragX.byteWidth sz = true) {n : N} :
    Vellvm.Semantics.Operations.Gep.gep_indexable (.DTYPE_Array true n (.DTYPE_Base (.DTYPE_I sz))) = true := by
  have hs : sz = positive.ofNat sz.toNat := (Equiv.Bridge.Num.pos_ofNat_toNat sz).symm
  have h' := bw_cases h
  clear h
  revert hs
  generalize sz.toNat = k at *
  intro hs; subst hs
  rcases h' with rfl | rfl | rfl | rfl <;> (unfold Vellvm.Semantics.Operations.gep_indexable; dsimp only; decide +kernel)

/-- What a memory type gives on both sides: the premises of `MemAgg.ser_ok` and `LayEq`. -/
def Good (dt : dtyp) (t : Ty) : Prop :=
  toTy? dt = some t ∧ LayEq dt t ∧ layoutOk? dt = true ∧ ByteVecs t ∧ t.storable = true

mutual
theorem good : ∀ dt : dtyp, byteTy dt = true → ∃ t, Good dt t
  | .DTYPE_Base (.DTYPE_I sz), h => by
      have hb : Equiv.FragX.byteWidth sz = true := by simpa [byteTy] using h
      have hl := int_lay sz hb
      have hc := bw_cases hb
      refine ⟨.int sz.toNat, rfl, hl, ?_, trivial, ?_⟩
      · simp only [layoutOk?]; exact nodeOk_of rfl hl
      · simp [Ty.storable]; omega
  | .DTYPE_Array true n (.DTYPE_Base (.DTYPE_I sz)), h => by
      simp only [byteTy, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨hn, hb⟩ := h
      have hl := vec_lay n sz hb
      have hc := bw_cases hb
      refine ⟨.vec n.toNat (.int sz.toNat), rfl, hl, ?_, ⟨?_, trivial⟩, ?_⟩
      · simp only [layoutOk?, Bool.and_eq_true]
        refine ⟨⟨nodeOk_of rfl hl, ?_⟩, ?_⟩
        · exact vec_idx sz hb
        · exact nodeOk_of rfl (int_lay sz hb)
      · show (Ty.int sz.toNat).bits % 8 = 0
        simp; omega
      · simp only [Ty.storable, Ty.isVecElt, Ty.bits, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
        have h8 : (Ty.int sz.toNat).bits % 8 = 0 := by simp; omega
        refine ⟨⟨hn, by omega⟩, ?_⟩
        rw [Nat.mul_mod]; simp only [Ty.bits] at h8; rw [h8]; simp
  | .DTYPE_Array false n e, h => by
      have he : byteTy e = true := by simpa [byteTy] using h
      obtain ⟨t, ht, hl, hlo, hbv, hst⟩ := good e he
      have hl' := arr_lay n e t hl
      refine ⟨.arr n.toNat t, by simp [toTy?, ht], hl', ?_, hbv, hst⟩
      simp only [layoutOk?, Bool.and_eq_true]
      exact ⟨⟨nodeOk_of (by simp [toTy?, ht]) hl', rfl⟩, hlo⟩
  | .DTYPE_Struct false ds, h => by
      have hd : byteTyL ds = true := by simpa [byteTy] using h
      obtain ⟨ts, hts, hl, hlo, hbv, hst⟩ := goodL ds hd
      have hl' := struct_lay ds ts hl
      have ht : toTy? (.DTYPE_Struct false ds) = some (.struct false ts) := by simp [toTy?, hts]
      refine ⟨.struct false ts, ht, hl', ?_, hbv, hst⟩
      simp only [layoutOk?, Bool.and_eq_true]
      exact ⟨⟨nodeOk_of ht hl', fieldsOk_of ds ts hts hl⟩, hlo⟩
  | .DTYPE_Base (.DTYPE_B _), h | .DTYPE_Base .DTYPE_Pointer, h | .DTYPE_Base .DTYPE_Void, h
  | .DTYPE_Base (.DTYPE_FP _), h | .DTYPE_Base .DTYPE_Iptr, h | .DTYPE_Base .DTYPE_Label, h
  | .DTYPE_Base .DTYPE_Token, h | .DTYPE_Base .DTYPE_Metadata, h | .DTYPE_Base .DTYPE_X86_mmx, h
  | .DTYPE_Base .DTYPE_Opaque, h | .DTYPE_Struct true _, h => by simp [byteTy] at h
  | .DTYPE_Array true _ (.DTYPE_Base (.DTYPE_B _)), h | .DTYPE_Array true _ (.DTYPE_Base .DTYPE_Pointer), h
  | .DTYPE_Array true _ (.DTYPE_Base .DTYPE_Void), h | .DTYPE_Array true _ (.DTYPE_Base (.DTYPE_FP _)), h
  | .DTYPE_Array true _ (.DTYPE_Base .DTYPE_Iptr), h | .DTYPE_Array true _ (.DTYPE_Base .DTYPE_Label), h
  | .DTYPE_Array true _ (.DTYPE_Base .DTYPE_Token), h | .DTYPE_Array true _ (.DTYPE_Base .DTYPE_Metadata), h
  | .DTYPE_Array true _ (.DTYPE_Base .DTYPE_X86_mmx), h | .DTYPE_Array true _ (.DTYPE_Base .DTYPE_Opaque), h
  | .DTYPE_Array true _ (.DTYPE_Struct _ _), h | .DTYPE_Array true _ (.DTYPE_Array _ _ _), h => by
      simp [byteTy] at h
theorem goodL : ∀ ds : List dtyp, byteTyL ds = true →
    ∃ ts, toTyList? ds = some ts ∧ LayEqL ds ts ∧ layoutOkList? ds = true ∧ ByteVecsList ts ∧
      Ty.storableFields ts = true
  | [], _ => ⟨[], rfl, .nil, rfl, trivial, rfl⟩
  | d :: ds, h => by
      simp only [byteTyL, Bool.and_eq_true] at h
      obtain ⟨t, ht, hl, hlo, hbv, hst⟩ := good d h.1
      obtain ⟨ts, hts, hls, hlos, hbvs, hsts⟩ := goodL ds h.2
      refine ⟨t :: ts, by simp [toTyList?, ht, hts], .cons hl hls, by simp [layoutOkList?, hlo, hlos],
        ⟨hbv, hbvs⟩, by simp [Ty.storableFields, hst, hsts]⟩
end

end Equiv.Ops.LayoutMemTy
