/- SPDX-License-Identifier: MIT
This file is a Lean 4 translation of part of Vellvm (commit 7f0610c), copyright the Vellvm
developers, distributed under the MIT licence (LICENSES/Vellvm-MIT.md). The translation, by Mistral
AI (2026), is distributed under the same licence. THIRD-PARTY.md lists the sources and the changes. -/
import Vellvm.Syntax.DynamicTypes

/-!
# Sizes and alignments of dynamic types (Rocq: `Vellvm.Semantics.Interfaces.Sizeof`)

Padding (`pad_amount`, `pad_to`, …), the record `alignment`, the class `Sizeof` of the sizes and
alignments of `dtyp`s, the generic definitions over it (`alloc_size_dtyp`,
`max_preferred_dtyp_alignment`, `ptr_size`, `struct_fields_extent`) and its laws `SizeofTheory`.
Ported literally, in the source order; Rocq's `%N` arithmetic is `N`'s (`+`, `-`, `*`, `/`, `%`
are `N.add`, `N.sub`, `N.mul`, `N.div`, `N.modulo`).

Notes on the port:
* `SizeofTheory` is a `Prop`-valued class, as in Rocq. Rocq's `(x <= y)%N` and `(x < y)%N` are
  `N.le x y` and `N.lt x y`, defined in Rocq's `BinNat` as `(x ?= y) <> Gt` and `(x ?= y) = Lt`;
  they are not ported (`Stdlib/NArith/BinNat.lean`), so the two laws that use them are stated
  with these definitions unfolded: `N.compare x y ≠ .Gt`, `N.compare x y = .Lt`.
* Rocq's lemmas are not ported, except those that the proof of `SizeofTheoryV`
  (`Implementations/Sizeof.lean`) needs, `pad_to_0`, `pad_to_mod`, `pad_amount_aligned`,
  `pad_to_idem`, proved here with bridge lemmas from `N` to `Nat` (not part of the port).
-/

namespace Vellvm.Semantics.Interfaces.Sizeof

open Vellvm.Syntax.DynamicTypes

def pad_amount (alignment : N) (offset : N) : N :=
  (alignment - (offset % alignment)) % alignment

def pad_to (alignment : N) (sz : N) : N :=
  sz + pad_amount alignment sz

structure alignment : Type where
  Build_alignment ::
  /-- Required alignment in bytes -/
  abi_alignment : N
  /-- Preferred alignment in bytes -/
  preferred_alignment : N
  deriving DecidableEq, Repr

export alignment (Build_alignment abi_alignment preferred_alignment)

/-! LLVM lays values out using the *ABI* alignment (`getABITypeAlign`); `preferred_alignment` is
only an upper bound it may use for allocations it controls. Vellvm currently uses the preferred
alignment at every layout site, which is what these two helpers encode. -/

def pad_to_align (align : alignment) (sz : N) : N :=
  pad_to (preferred_alignment align) sz

def pad_to_align_bitwise (align : alignment) (sz : N) : N :=
  pad_to ((preferred_alignment align) * 8) sz

/-! ## Bridge lemmas from `N` to `Nat` (proof helpers, not part of the port) -/

section NBridge

/-- The meaning of `Pos.sub_mask x y`: `x - y` as a mask. -/
def N_maskSpec (x y : Nat) : Pos.mask → Prop
  | .IsNul => x = y
  | .IsPos z => x = y + z.toNat
  | .IsNeg => x < y

/-- `Pos.sub_mask x y` is `x - y`, and `Pos.sub_mask_carry x y` is `x - y - 1`, as masks. -/
theorem N_sub_mask_spec (x : positive) : ∀ y : positive,
    N_maskSpec x.toNat y.toNat (Pos.sub_mask x y) ∧
    N_maskSpec x.toNat (y.toNat + 1) (Pos.sub_mask_carry x y) := by
  induction x with
  | xH =>
    intro y
    cases y <;> simp [Pos.sub_mask, Pos.sub_mask_carry, N_maskSpec] <;>
      (have := Pos.toNat_pos ‹positive›; omega)
  | xO p ih =>
    intro y
    cases y with
    | xH =>
      have := Pos.toNat_pos p
      simp [Pos.sub_mask, Pos.sub_mask_carry, N_maskSpec, Pos.toNat_pred_double]
      cases p <;> simp [Pos.double_pred_mask, Pos.toNat_pred_double] <;>
        (try have := Pos.toNat_pos ‹positive›) <;> omega
    | xO q =>
      obtain ⟨h1, h2⟩ := ih q
      simp only [Pos.sub_mask, Pos.sub_mask_carry]
      revert h1 h2
      cases Pos.sub_mask p q <;> cases Pos.sub_mask_carry p q <;>
        simp [N_maskSpec, Pos.double_mask, Pos.succ_double_mask] <;> omega
    | xI q =>
      obtain ⟨h1, h2⟩ := ih q
      simp only [Pos.sub_mask, Pos.sub_mask_carry]
      revert h1 h2
      cases Pos.sub_mask p q <;> cases Pos.sub_mask_carry p q <;>
        simp [N_maskSpec, Pos.double_mask, Pos.succ_double_mask] <;> omega
  | xI p ih =>
    intro y
    cases y with
    | xH =>
      have := Pos.toNat_pos p
      simp [Pos.sub_mask, Pos.sub_mask_carry, N_maskSpec, Pos.toNat_pred_double]
      omega
    | xO q =>
      obtain ⟨h1, h2⟩ := ih q
      simp only [Pos.sub_mask, Pos.sub_mask_carry]
      revert h1 h2
      cases Pos.sub_mask p q <;> cases Pos.sub_mask_carry p q <;>
        simp [N_maskSpec, Pos.double_mask, Pos.succ_double_mask] <;> omega
    | xI q =>
      obtain ⟨h1, h2⟩ := ih q
      simp only [Pos.sub_mask, Pos.sub_mask_carry]
      revert h1 h2
      cases Pos.sub_mask p q <;> cases Pos.sub_mask_carry p q <;>
        simp [N_maskSpec, Pos.double_mask, Pos.succ_double_mask] <;> omega

theorem N_toNat_inj {a b : N} (h : a.toNat = b.toNat) : a = b := by
  cases a <;> cases b <;> simp only [N.toNat] at h
  · rfl
  · have := Pos.toNat_pos ‹positive›; omega
  · have := Pos.toNat_pos ‹positive›; omega
  · rw [Pos.toNat_inj h]

@[simp] theorem N_toNat_N0 : N0.toNat = 0 := rfl
@[simp] theorem N_toNat_Npos (p : positive) : (Npos p).toNat = p.toNat := rfl

@[simp] theorem N_toNat_ofNat (n : Nat) :
    (no_index (OfNat.ofNat n : N)).toNat = (OfNat.ofNat n : Nat) := by
  show (N.ofNat n).toNat = n
  unfold N.ofNat
  split
  · simp [*]
  · simp only [N.toNat]; exact positive.toNat_ofNat n (by omega)

theorem N_toNat_add (a b : N) : (N.add a b).toNat = a.toNat + b.toNat := by
  cases a <;> cases b <;> simp [N.add, Pos.toNat_add]

@[simp] theorem N_toNat_add' (a b : N) : (a + b).toNat = a.toNat + b.toNat := N_toNat_add a b

theorem N_toNat_sub (a b : N) : (N.sub a b).toNat = a.toNat - b.toNat := by
  cases a with
  | N0 => simp [N.sub]
  | Npos p =>
    cases b with
    | N0 => simp [N.sub]
    | Npos q =>
      simp only [N.sub, N_toNat_Npos]
      have h := (N_sub_mask_spec p q).1
      revert h
      cases Pos.sub_mask p q <;> simp [N_maskSpec] <;> omega

@[simp] theorem N_toNat_sub' (a b : N) : (a - b).toNat = a.toNat - b.toNat := N_toNat_sub a b

theorem N_toNat_mul (a b : N) : (N.mul a b).toNat = a.toNat * b.toNat := by
  cases a <;> cases b <;> simp [N.mul, Pos.toNat_mul]

@[simp] theorem N_toNat_mul' (a b : N) : (a * b).toNat = a.toNat * b.toNat := N_toNat_mul a b

theorem N_compare_spec (a b : N) :
    (N.compare a b = .Lt ↔ a.toNat < b.toNat) ∧ (N.compare a b = .Gt ↔ b.toNat < a.toNat) ∧
    (N.compare a b = .Eq ↔ a.toNat = b.toNat) := by
  cases a <;> cases b <;> simp [N.compare, Pos.compare_lt_iff_toNat, Pos.compare_gt_iff_toNat,
    Pos.compare_eq_iff_toNat] <;> (try have := Pos.toNat_pos ‹positive›) <;> omega

theorem N_leb_iff (a b : N) : N.leb a b = true ↔ a.toNat ≤ b.toNat := by
  have := N_compare_spec a b
  unfold N.leb
  split <;> simp_all <;> omega

theorem N_eqb_iff (a b : N) : N.eqb a b = true ↔ a = b := by
  cases a <;> cases b <;> simp [N.eqb, Pos.eqb_eq]

theorem N_eqb_iff_toNat (a b : N) : N.eqb a b = true ↔ a.toNat = b.toNat := by
  rw [N_eqb_iff]; exact ⟨fun h => h ▸ rfl, N_toNat_inj⟩

theorem N_toNat_double (a : N) : (N.double a).toNat = 2 * a.toNat := by
  cases a <;> simp [N.double]

theorem N_toNat_succ_double (a : N) : (N.succ_double a).toNat = 2 * a.toNat + 1 := by
  cases a <;> simp [N.succ_double]

theorem N_toNat_succ (a : N) : (N.succ a).toNat = a.toNat + 1 := by
  cases a <;> simp [N.succ, Pos.toNat_succ]

theorem N_pos_div_eucl_spec (a : positive) (b : N) (hb : 0 < b.toNat) :
    a.toNat = (N.pos_div_eucl a b).1.toNat * b.toNat + (N.pos_div_eucl a b).2.toNat ∧
    (N.pos_div_eucl a b).2.toNat < b.toNat := by
  induction a with
  | xH =>
    cases b with
    | N0 => simp at hb
    | Npos p =>
      cases p with
      | xH => simp [N.pos_div_eucl]
      | xO p => simp [N.pos_div_eucl]; have := Pos.toNat_pos p; omega
      | xI p => simp [N.pos_div_eucl]; have := Pos.toNat_pos p; omega
  | xO a ih =>
    simp only [N.pos_div_eucl]
    generalize N.pos_div_eucl a b = qr at ih
    obtain ⟨q, r⟩ := qr
    simp only at ih ⊢
    split
    · rename_i h; rw [N_leb_iff, N_toNat_double] at h
      simp only [N_toNat_succ_double, N_toNat_sub, N_toNat_double, Pos.toNat_xO]
      constructor
      · rw [Nat.add_mul, Nat.mul_assoc]; omega
      · omega
    · rename_i h; rw [N_leb_iff, N_toNat_double] at h
      simp only [N_toNat_double, Pos.toNat_xO]
      constructor
      · rw [Nat.mul_assoc]; omega
      · omega
  | xI a ih =>
    simp only [N.pos_div_eucl]
    generalize N.pos_div_eucl a b = qr at ih
    obtain ⟨q, r⟩ := qr
    simp only at ih ⊢
    split
    · rename_i h; rw [N_leb_iff, N_toNat_succ_double] at h
      simp only [N_toNat_succ_double, N_toNat_sub, Pos.toNat_xI]
      constructor
      · rw [Nat.add_mul, Nat.mul_assoc]; omega
      · omega
    · rename_i h; rw [N_leb_iff, N_toNat_succ_double] at h
      simp only [N_toNat_double, N_toNat_succ_double, Pos.toNat_xI]
      constructor
      · rw [Nat.mul_assoc]; omega
      · omega

theorem N_toNat_div (a b : N) : (N.div a b).toNat = a.toNat / b.toNat := by
  unfold N.div N.div_eucl
  cases a with
  | N0 => simp
  | Npos p =>
    cases b with
    | N0 => simp
    | Npos q =>
      simp only
      have hb : 0 < (Npos q).toNat := by simp; exact Pos.toNat_pos q
      obtain ⟨h1, h2⟩ := N_pos_div_eucl_spec p (Npos q) hb
      generalize N.pos_div_eucl p (Npos q) = qr at h1 h2
      obtain ⟨d, r⟩ := qr
      simp only [N_toNat_Npos] at h1 h2 hb ⊢
      rw [h1, Nat.add_comm, Nat.add_mul_div_right _ _ hb, Nat.div_eq_of_lt h2]; omega

@[simp] theorem N_toNat_div' (a b : N) : (a / b).toNat = a.toNat / b.toNat := N_toNat_div a b

theorem N_toNat_mod (a b : N) : (N.modulo a b).toNat = a.toNat % b.toNat := by
  unfold N.modulo N.div_eucl
  cases a with
  | N0 => simp
  | Npos p =>
    cases b with
    | N0 => simp
    | Npos q =>
      simp only
      have hb : 0 < (Npos q).toNat := by simp; exact Pos.toNat_pos q
      obtain ⟨h1, h2⟩ := N_pos_div_eucl_spec p (Npos q) hb
      generalize N.pos_div_eucl p (Npos q) = qr at h1 h2
      obtain ⟨d, r⟩ := qr
      simp only [N_toNat_Npos] at h1 h2 hb ⊢
      rw [h1, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h2]

@[simp] theorem N_toNat_mod' (a b : N) : (a % b).toNat = a.toNat % b.toNat := N_toNat_mod a b

theorem N_toNat_max (a b : N) : (N.max a b).toNat = Nat.max a.toNat b.toNat := by
  have := N_compare_spec a b
  unfold N.max
  split <;> simp_all <;> omega

end NBridge

/-! ## Lemmas on padding (Rocq: `Section PadLemmas`; proof helpers) -/

section PadLemmas

theorem pad_to_toNat (a x : N) :
    (pad_to a x).toNat = x.toNat + (a.toNat - x.toNat % a.toNat) % a.toNat := by
  simp [pad_to, pad_amount]

theorem pad_to_0 : ∀ (x : N), pad_to 0 x = x := by
  intro x; apply N_toNat_inj; rw [pad_to_toNat]; simp

theorem pad_to_mod : ∀ (a x : N), a ≠ 0 → (pad_to a x) % a = 0 := by
  intro a x Ha
  have ha : 0 < a.toNat := by
    rcases Nat.eq_zero_or_pos a.toNat with h | h
    · exact absurd (N_toNat_inj (h.trans (N_toNat_ofNat 0).symm)) Ha
    · exact h
  apply N_toNat_inj
  rw [N_toNat_mod', pad_to_toNat, N_toNat_ofNat]
  have hm := Nat.mod_lt x.toNat ha
  rcases Nat.eq_zero_or_pos (x.toNat % a.toNat) with h0 | hpos
  · rw [h0, Nat.sub_zero, Nat.mod_self, Nat.add_zero]; exact Nat.mod_eq_zero_of_dvd
      (Nat.dvd_of_mod_eq_zero h0)
  · rw [Nat.mod_eq_of_lt (by omega : a.toNat - x.toNat % a.toNat < a.toNat)]
    have hx := Nat.div_add_mod x.toNat a.toNat
    have : x.toNat + (a.toNat - x.toNat % a.toNat) = a.toNat * (x.toNat / a.toNat + 1) := by
      rw [Nat.mul_add, Nat.mul_one]; omega
    rw [this, Nat.mul_mod_right]

theorem pad_amount_aligned : ∀ (a y : N), y % a = 0 → pad_amount a y = 0 := by
  intro a y H
  apply N_toNat_inj
  have H' := congrArg N.toNat H
  rw [N_toNat_mod', N_toNat_ofNat] at H'
  simp only [pad_amount, N_toNat_mod', N_toNat_sub', N_toNat_ofNat, H', Nat.sub_zero,
    Nat.mod_self]

theorem pad_to_idem : ∀ (a x : N), pad_to a (pad_to a x) = pad_to a x := by
  intro a x
  by_cases Ha : a = 0
  · subst Ha; rw [pad_to_0, pad_to_0]
  · have H0 : pad_amount a (pad_to a x) = 0 := pad_amount_aligned _ _ (pad_to_mod a x Ha)
    show pad_to a x + pad_amount a (pad_to a x) = pad_to a x
    rw [H0]; apply N_toNat_inj; simp

end PadLemmas

/-! ## Sizes of dynamic types

Following LLVM, a `dtyp` has two distinct byte sizes: its **store size**, the number of bytes a
value of that type occupies when written to memory (`getTypeStoreSize`), and its **alloc
size**, the store size rounded up to the type's alignment (`getTypeAllocSize`), the distance from
one element of the type to the next when they are laid out consecutively. -/

/-- Sizes and alignments of the dynamic types (Rocq: `Sizeof`). -/
class Sizeof : Type where
  /-- Size of a dynamic type in bits -/
  bit_sizeof_dtyp : dtyp → N

  /-- Store size of a dynamic type: the number of bytes a value of this type occupies in
  memory. -/
  store_size_dtyp : dtyp → N

  /-- Alignment of a dtyp -/
  dtyp_alignment : dtyp → alignment

export Sizeof (bit_sizeof_dtyp store_size_dtyp dtyp_alignment)

/-- Alloc size: the store size rounded up to the type's alignment. This is the
element-to-element stride. -/
def alloc_size_dtyp [Sizeof] (t : dtyp) : N :=
  pad_to_align (dtyp_alignment t) (store_size_dtyp t)

/-- The alignment of a non-packed struct: the maximum over its fields, defaulting to 1. -/
def max_preferred_dtyp_alignment [S : Sizeof] (dts : List dtyp) : N :=
  List.foldl (fun acc dt => N.max acc (preferred_alignment (dtyp_alignment dt))) 1 dts

def ptr_size [Sizeof] : N := store_size_dtyp (DTYPE_Base DTYPE_Pointer)

/-- The running offset after laying out the fields of a struct: each field is placed at its
alignment (unless the struct is packed) and then advances the offset by its *alloc* size.
Mirrors LLVM's `StructLayout`. -/
def struct_fields_extent [Sizeof] (packed : Bool) (dts : List dtyp) : N :=
  List.foldl
    (fun acc dt =>
       N.add (if packed then acc else pad_to_align (dtyp_alignment dt) acc)
             (alloc_size_dtyp dt))
    0 dts

/-- The laws of a `Sizeof` (Rocq: `SizeofTheory`). -/
class SizeofTheory [S : Sizeof] : Prop where
  store_size_dtyp_void : store_size_dtyp (DTYPE_Base DTYPE_Void) = 0
  /-- Rocq: `forall dt, (0 <= store_size_dtyp dt)%N`, with `N.le` unfolded. -/
  store_size_dtyp_pos :
    ∀ dt, N.compare 0 (store_size_dtyp dt) ≠ .Gt

  /-- A non-packed struct places each field at its alignment, advances by the field's alloc
  size, and pads its own tail to the struct's alignment. -/
  store_size_dtyp_Struct :
    ∀ dts,
      store_size_dtyp (DTYPE_Struct false dts) =
        pad_to (max_preferred_dtyp_alignment dts) (struct_fields_extent false dts)

  /-- A packed struct places fields back to back with no offset alignment and no tail
  padding -- but still advances by each field's alloc size, as LLVM's `StructLayout` does. -/
  store_size_dtyp_Packed_struct :
    ∀ dts,
      store_size_dtyp (DTYPE_Struct true dts) = struct_fields_extent true dts

  /-- Array elements are laid out at their alloc size. -/
  store_size_dtyp_array :
    ∀ sz t,
      store_size_dtyp (DTYPE_Array false sz t) = sz * alloc_size_dtyp t

  /-- Vectors are bit-packed (LangRef, vector type, "Memory Layout"): a vector of `sz` elements
  of `M` bits occupies `ceil (sz * M / 8)` bytes. -/
  store_size_dtyp_vector_int :
    ∀ sz m,
      store_size_dtyp (DTYPE_Array true sz (DTYPE_Base (DTYPE_I m)))
      = (sz * Npos m + 7) / 8

  store_size_dtyp_vector_bytes :
    ∀ sz m,
      store_size_dtyp (DTYPE_Array true sz (DTYPE_Base (DTYPE_B m)))
      = (sz * Npos m + 7) / 8

  store_size_dtyp_vector :
    ∀ sz t,
      (∀ m, t ≠ DTYPE_Base (DTYPE_I m)) →
      (∀ m, t ≠ DTYPE_Base (DTYPE_B m)) →
      store_size_dtyp (DTYPE_Array true sz t) = sz * store_size_dtyp t

  store_size_dtyp_i8 :
    store_size_dtyp (DTYPE_Base (DTYPE_I 8)) = 1

  /-- A base type occupies whole bytes, as many as its bit width needs. -/
  store_size_dtyp_int :
    ∀ sz, store_size_dtyp (DTYPE_Base (DTYPE_I sz)) = (Npos sz + 7) / 8

  store_size_dtyp_bytes :
    ∀ sz, store_size_dtyp (DTYPE_Base (DTYPE_B sz)) = (Npos sz + 7) / 8

  store_size_dtyp_float :
    store_size_dtyp (DTYPE_Base (DTYPE_FP .FP_float)) = 4

  store_size_dtyp_double :
    store_size_dtyp (DTYPE_Base (DTYPE_FP .FP_double)) = 8

  /-- Pointers occupy at least one byte. Rocq: `(0 < store_size_dtyp (DTYPE_Base
  DTYPE_Pointer))%N`, with `N.lt` unfolded. -/
  store_size_dtyp_ptr_pos :
    N.compare 0 (store_size_dtyp (DTYPE_Base DTYPE_Pointer)) = .Lt

  /-- Rocq: `(0 < store_size_dtyp (DTYPE_Base DTYPE_Iptr))%N`, with `N.lt` unfolded. -/
  store_size_dtyp_iptr_pos :
    N.compare 0 (store_size_dtyp (DTYPE_Base DTYPE_Iptr)) = .Lt

  /-- A non-packed struct is self-aligned: its store size already includes the tail padding,
  so it coincides with its alloc size. -/
  store_size_dtyp_Struct_alloc :
    ∀ dts,
      alloc_size_dtyp (DTYPE_Struct false dts) = store_size_dtyp (DTYPE_Struct false dts)

export SizeofTheory (store_size_dtyp_void store_size_dtyp_pos store_size_dtyp_Struct
  store_size_dtyp_Packed_struct store_size_dtyp_array store_size_dtyp_vector_int
  store_size_dtyp_vector_bytes store_size_dtyp_vector store_size_dtyp_i8 store_size_dtyp_int
  store_size_dtyp_bytes store_size_dtyp_float store_size_dtyp_double store_size_dtyp_ptr_pos
  store_size_dtyp_iptr_pos store_size_dtyp_Struct_alloc)

end Vellvm.Semantics.Interfaces.Sizeof
