/- SPDX-License-Identifier: MIT
This file is a Lean 4 translation of part of Vellvm (commit 7f0610c), copyright the Vellvm
developers, distributed under the MIT licence (LICENSES/Vellvm-MIT.md). The translation, by Mistral
AI (2026), is distributed under the same licence. THIRD-PARTY.md lists the sources and the changes. -/
import Vellvm.Semantics.Interfaces.Sizeof

/-!
# Sizes and alignments of the interpreter (Rocq: `Vellvm.Semantics.Implementations.Sizeof`)

The `Sizeof` of the interpreter, `SizeofV`: bit sizes, store sizes and alignments of `dtyp`s for
a 64-bit target, and its laws `SizeofTheoryV`, proved in Lean. Ported literally, in the source
order.

Notes on the port:
* Rocq's file imports `DynamicValues` but uses none of its definitions; this one does not.
* `Dtyp_alignment`, `Bit_sizeof_dtyp` and `Store_size_dtyp` are Rocq `Fixpoint`s whose recursive
  calls on the fields of a structure are under `fold_left`; Lean sees them as well-founded
  recursions on `sizeOf`. `Store_size_dtyp` binds a local function
  `let Alloc_size_dtyp t := pad_to_align (Dtyp_alignment t) (Store_size_dtyp t)` before its
  `match`: Lean's termination check cannot see through a recursive call in a `let`-bound
  function, so the `let` is inlined at its three uses (the same computation: Rocq's `let` is a
  local definition, `Alloc_size_dtyp x` unfolds to its body).
* This file's `ptr_size` and `max_preferred_dtyp_alignment` shadow those of the interface, as in
  Rocq; the interface's are written qualified (`Interfaces.Sizeof.max_preferred_dtyp_alignment`).
* Rocq's `2 ^ k` in `N` is `N.pow 2 k`.
* The lemmas of the Rocq file that the proof of `SizeofTheoryV` uses are proved here
  (`Store_size_alloc_size`, `struct_fields_extent_V`, `preferred_Dtyp_alignment_Struct`,
  `round_up_to_eight_div`); they are proof helpers, not part of the port.
-/

namespace Vellvm.Semantics.Implementations.Sizeof

open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Semantics.Interfaces.Sizeof

/-- TODO: make parameter? -/
def ptr_size : Nat := 8

def byte_sizeof_floating_point_variant (fp : floating_point_variant) : N :=
  match fp with
  | .FP_half => 2
  | .FP_bfloat => 2
  | .FP_float => 4
  | .FP_double => 8
  | .FP_x86_fp80 => 10
  | .FP_fp128 => 16
  | .FP_ppc_fp128 => 16

def bit_sizeof_floating_point_variant (fp : floating_point_variant) : N :=
  8 * (byte_sizeof_floating_point_variant fp)

def Bit_sizeof_dtyp_base (ty : dtyp_base) : N :=
  match ty with
  | DTYPE_I sz => Npos sz
  | DTYPE_Iptr => 64 -- TODO: probably kind of a lie...
  | DTYPE_Pointer => 64
  | DTYPE_Void => 0
  | DTYPE_FP fp => bit_sizeof_floating_point_variant fp
  | DTYPE_Label => 64
  | DTYPE_Token => 64 -- ???
  | DTYPE_Metadata => 0
  | DTYPE_X86_mmx => 64
  | DTYPE_Opaque => 0
  | DTYPE_B sz => Npos sz

def Dtyp_base_alignment (dt : dtyp_base) : alignment :=
  match dt with
    | DTYPE_I sz =>
        if Pos.leb sz 8
        then Build_alignment 1 1
        else if Pos.leb sz 16
             then Build_alignment 2 2
             else if Pos.leb sz 32
                  then Build_alignment 4 4
                  else Build_alignment 4 8
    | DTYPE_Iptr => Build_alignment 8 8
    | DTYPE_Pointer => Build_alignment 8 8
    | DTYPE_Void => Build_alignment 1 1
    | DTYPE_FP .FP_half => Build_alignment 2 2
    | DTYPE_FP .FP_bfloat => Build_alignment 2 2  -- same as for half?
    | DTYPE_FP .FP_float => Build_alignment 4 4
    | DTYPE_FP .FP_double => Build_alignment 8 8
    | DTYPE_FP .FP_x86_fp80 => Build_alignment 16 16  -- Not sure if this is right
    | DTYPE_FP .FP_fp128 => Build_alignment 16 16
    | DTYPE_FP .FP_ppc_fp128 => Build_alignment 16 16
    | DTYPE_Label => Build_alignment 8 8 -- treat labels as pointers?
    | DTYPE_Token => Build_alignment 8 8 -- not sure what alignment for token values
    | DTYPE_Metadata => Build_alignment 1 1
    | DTYPE_X86_mmx => Build_alignment 8 8 -- I assume these are 64-bit, but I'm not sure
    | DTYPE_Opaque => Build_alignment 1 1
    | DTYPE_B sz =>
        if Pos.leb sz 8
        then Build_alignment 1 1
        else if Pos.leb sz 16
             then Build_alignment 2 2
             else if Pos.leb sz 32
                  then Build_alignment 4 4
                  else Build_alignment 4 8

/-- The component-wise maximum of two alignments (used for structs). -/
def max_alignment (a b : alignment) : alignment :=
  Build_alignment
    (N.max (abi_alignment a) (abi_alignment b))
    (N.max (preferred_alignment a) (preferred_alignment b))

/-- LLVM's default alignment for a vector type (no vector entries in the datalayout): its size
in bytes, `ceil (n * element bits / 8)`, rounded up to a power of two. `N.log2_up 0 = 0`, so a
zero-sized vector gets alignment 1. -/
def vector_alignment (n : N) (elt : dtyp_base) : alignment :=
  let bytes := (n * Bit_sizeof_dtyp_base elt + 7) / 8
  let a := N.pow 2 (N.log2_up bytes)
  Build_alignment a a

def Dtyp_alignment (dt : dtyp) : alignment :=
  match dt with
  | DTYPE_Base t => Dtyp_base_alignment t
  -- "Structures may optionally be “packed” structures, which indicate that the alignment of the
  -- struct is one byte, and that there is no padding between the elements."
  | DTYPE_Struct true _fields => Build_alignment 1 1
  -- "Structures and unions assume the alignment of their most strictly aligned component."
  | DTYPE_Struct false fields =>
      List.foldl (fun acc f => max_alignment acc (Dtyp_alignment f))
        (Build_alignment 1 1) fields
  -- Vectors: see `vector_alignment`.
  | DTYPE_Array true sz (DTYPE_Base t) => vector_alignment sz t
  -- "An array uses the same alignment as its elements, except that a local or global array
  -- variable of length at least 16 bytes or a C99 variable-length array variable always has
  -- alignment of at least 16 bytes." Exception not implemented.
  | DTYPE_Array _v _sz t => Dtyp_alignment t
termination_by sizeOf dt

/-- Same shape as `Dtyp_alignment`'s struct fold, and as the `Sizeof`-generic
`Interfaces.Sizeof.max_preferred_dtyp_alignment`. -/
def max_preferred_dtyp_alignment (dts : List dtyp) : N :=
  List.foldl (fun acc dt => N.max acc (preferred_alignment (Dtyp_alignment dt))) 1 dts

def round_up_to_eight (n : N) : N :=
  if N.eqb 0 n
  then 0
  else (((n - 1) / 8) + 1) * 8

def Bit_sizeof_dtyp (ty : dtyp) : N :=
  match ty with
  | DTYPE_Base t => Bit_sizeof_dtyp_base t
  | DTYPE_Struct false fields =>
      let sz := List.foldl (fun acc x => pad_to_align_bitwise (Dtyp_alignment x) acc + (Bit_sizeof_dtyp x)) 0 fields
      let max_align := 8 * (max_preferred_dtyp_alignment fields)
      pad_to max_align sz
  | DTYPE_Struct true fields =>
      List.foldl (fun acc x => (acc + round_up_to_eight (Bit_sizeof_dtyp x))) 0 fields
  | DTYPE_Array false sz t => sz * (round_up_to_eight (Bit_sizeof_dtyp t))
  | DTYPE_Array true sz t => sz * Bit_sizeof_dtyp t
termination_by sizeOf ty

def Sizeof_dtyp_base (ty : dtyp_base) : N :=
  match ty with
  | DTYPE_Void         => 0
  | DTYPE_I sz         => N.div (round_up_to_eight (Npos sz)) 8
  | DTYPE_Iptr         => N.of_nat ptr_size
  | DTYPE_Pointer      => N.of_nat ptr_size
  | DTYPE_FP fp        => byte_sizeof_floating_point_variant fp
  | DTYPE_Label        => 8
  | DTYPE_Token        => 8
  | DTYPE_Metadata     => 0
  | DTYPE_X86_mmx      => 8 -- TODO: Unsupported
  | DTYPE_Opaque       => 0 -- TODO: Unsupported
  | DTYPE_B sz         => N.div (round_up_to_eight (Npos sz)) 8

/-- The store size. At each recursive position the *alloc* size is what a layout advances by:
Rocq's local `Alloc_size_dtyp t := pad_to_align (Dtyp_alignment t) (Store_size_dtyp t)`, inlined
(see the module comment); it is `alloc_size_dtyp t` at `SizeofV` (`Store_size_alloc_size`). -/
def Store_size_dtyp (ty : dtyp) : N :=
  match ty with
  | DTYPE_Base t => Sizeof_dtyp_base t
  | DTYPE_Struct true l =>
      -- packed: no offset alignment and no tail padding, but fields still advance by their
      -- alloc size (cf. LLVM's StructLayout)
      List.foldl (fun acc x => (acc + pad_to_align (Dtyp_alignment x) (Store_size_dtyp x))) 0 l
  | DTYPE_Struct false l =>
      let sz := List.foldl (fun acc x => pad_to_align (Dtyp_alignment x) acc + (pad_to_align (Dtyp_alignment x) (Store_size_dtyp x))) 0 l
      let max_align := max_preferred_dtyp_alignment l
      pad_to max_align sz
  | DTYPE_Array false sz ty' =>
      sz * (pad_to_align (Dtyp_alignment ty') (Store_size_dtyp ty'))
  | DTYPE_Array true sz (DTYPE_Base t) =>
      -- LangRef (vector type, "Memory Layout"): a vector is laid out as the bitcast to an
      -- integer of `sz * M` bits, so it occupies `ceil (sz * M / 8)` bytes.
      (sz * Bit_sizeof_dtyp_base t + 7) / 8
  | DTYPE_Array true sz ty' =>
      -- a vector of a non-scalar is ill-formed IR; keep the elements contiguous
      sz * (Store_size_dtyp ty')
termination_by sizeOf ty

instance SizeofV : Sizeof where
  bit_sizeof_dtyp := Bit_sizeof_dtyp
  store_size_dtyp := Store_size_dtyp
  dtyp_alignment := Dtyp_alignment

/-! ## Lemmas (proof helpers, not part of the port) -/

/-- `alloc_size_dtyp` at `SizeofV` is the `Alloc_size_dtyp` inlined above. -/
theorem Store_size_alloc_size : ∀ t,
    @alloc_size_dtyp SizeofV t = pad_to_align (Dtyp_alignment t) (Store_size_dtyp t) := by
  intro t; rfl

theorem struct_fields_extent_V : ∀ packed l,
    @struct_fields_extent SizeofV packed l =
      List.foldl (fun acc x =>
                   N.add (if packed then acc else pad_to_align (Dtyp_alignment x) acc)
                         (pad_to_align (Dtyp_alignment x) (Store_size_dtyp x))) 0 l := by
  intro packed l; rfl

/-- The preferred alignment of a non-packed struct is the running max over its fields, which is
how `max_preferred_dtyp_alignment` is defined. -/
theorem preferred_Dtyp_alignment_Struct : ∀ dts,
    preferred_alignment (Dtyp_alignment (DTYPE_Struct false dts))
    = max_preferred_dtyp_alignment dts := by
  intro dts
  rw [Dtyp_alignment]; unfold max_preferred_dtyp_alignment
  have H : ∀ ds acc n, preferred_alignment acc = n →
      preferred_alignment
        (List.foldl (fun a f => max_alignment a (Dtyp_alignment f)) acc ds)
      = List.foldl (fun a dt => N.max a (preferred_alignment (Dtyp_alignment dt))) n ds := by
    intro ds
    induction ds with
    | nil => intro acc n Heq; exact Heq
    | cons d ds' IH =>
      intro acc n Heq
      apply IH
      show N.max (preferred_alignment acc) (preferred_alignment (Dtyp_alignment d)) = _
      rw [Heq]
  exact H dts _ _ rfl

/-- `round_up_to_eight n / 8` is ceiling division by 8. -/
theorem round_up_to_eight_div : ∀ n,
    N.compare 0 n = .Lt → round_up_to_eight n / 8 = (n + 7) / 8 := by
  intro n H
  have H' := ((N_compare_spec 0 n).1.mp H)
  rw [N_toNat_ofNat] at H'
  unfold round_up_to_eight
  have hne : N.eqb 0 n = false := by
    cases h : N.eqb 0 n with
    | false => rfl
    | true => rw [N_eqb_iff_toNat, N_toNat_ofNat] at h; omega
  rw [hne]
  apply N_toNat_inj
  simp only [Bool.false_eq_true, ↓reduceIte, N_toNat_div', N_toNat_mul', N_toNat_add',
    N_toNat_sub', N_toNat_ofNat]
  omega

theorem Store_size_dtyp_vector_base (sz : N) (t : dtyp_base) :
    Store_size_dtyp (DTYPE_Array true sz (DTYPE_Base t)) = (sz * Bit_sizeof_dtyp_base t + 7) / 8 := by
  rw [Store_size_dtyp]

/-- Rocq: `SizeofTheoryV`. -/
instance SizeofTheoryV : @SizeofTheory SizeofV where
  store_size_dtyp_void := by
    show Store_size_dtyp _ = _; rw [Store_size_dtyp]; rfl
  store_size_dtyp_pos := by
    intro dt H
    have := (N_compare_spec 0 (Store_size_dtyp dt)).2.1.mp H
    rw [N_toNat_ofNat] at this
    omega
  store_size_dtyp_Struct := by
    intro dts
    show Store_size_dtyp _ = _
    rw [Store_size_dtyp]; rfl
  store_size_dtyp_Packed_struct := by
    intro dts
    show Store_size_dtyp _ = _
    rw [Store_size_dtyp]
    -- `struct_fields_extent true` adds the alloc sizes, as the packed case does
    unfold struct_fields_extent alloc_size_dtyp
    rfl
  store_size_dtyp_array := by
    intro sz t
    show Store_size_dtyp _ = _
    rw [Store_size_dtyp]; rfl
  store_size_dtyp_vector_int := by
    intro sz m
    show Store_size_dtyp _ = _
    rw [Store_size_dtyp_vector_base]; rfl
  store_size_dtyp_vector_bytes := by
    intro sz m
    show Store_size_dtyp _ = _
    rw [Store_size_dtyp_vector_base]; rfl
  store_size_dtyp_vector := by
    -- a vector of anything but `iM` / `bM`: every such base type is a whole number of bytes,
    -- so the packed size is `sz` times the element's
    intro sz t HI HB
    show Store_size_dtyp _ = sz * Store_size_dtyp t
    have E : ∀ k b', b' = 8 * k → (sz * b' + 7) / 8 = sz * k := by
      intro k b' Hb
      subst Hb
      apply N_toNat_inj
      simp only [N_toNat_div', N_toNat_add', N_toNat_mul', N_toNat_ofNat]
      rw [Nat.mul_left_comm, Nat.mul_comm 8 (sz.toNat * k.toNat)]
      omega
    cases t with
    | DTYPE_Base b =>
      rw [Store_size_dtyp_vector_base]
      conv => rhs; rw [Store_size_dtyp]
      cases b with
      | DTYPE_I m => exact absurd rfl (HI m)
      | DTYPE_B m => exact absurd rfl (HB m)
      | DTYPE_FP fp => exact E _ _ rfl
      | _ => exact E _ _ rfl
    | DTYPE_Struct p fields => rw [Store_size_dtyp]; intro _ h; cases h
    | DTYPE_Array v n t' => rw [Store_size_dtyp]; intro _ h; cases h
  store_size_dtyp_i8 := by
    show Store_size_dtyp _ = _; rw [Store_size_dtyp]; rfl
  store_size_dtyp_int := by
    -- `DTYPE_I sz` occupies ceil(sz/8) bytes
    intro sz
    show Store_size_dtyp _ = _
    rw [Store_size_dtyp]
    apply round_up_to_eight_div
    rfl
  store_size_dtyp_bytes := by
    -- likewise `DTYPE_B sz`
    intro sz
    show Store_size_dtyp _ = _
    rw [Store_size_dtyp]
    apply round_up_to_eight_div
    rfl
  store_size_dtyp_float := by
    show Store_size_dtyp _ = _; rw [Store_size_dtyp]; rfl
  store_size_dtyp_double := by
    show Store_size_dtyp _ = _; rw [Store_size_dtyp]; rfl
  store_size_dtyp_ptr_pos := by
    show N.compare 0 (Store_size_dtyp _) = _; rw [Store_size_dtyp]; rfl
  store_size_dtyp_iptr_pos := by
    show N.compare 0 (Store_size_dtyp _) = _; rw [Store_size_dtyp]; rfl
  store_size_dtyp_Struct_alloc := by
    -- a non-packed struct is self-aligned: its store size already ends in
    -- `pad_to (max_preferred_dtyp_alignment dts) _`
    intro dts
    show pad_to_align (Dtyp_alignment _) (Store_size_dtyp _) = Store_size_dtyp _
    unfold pad_to_align
    rw [preferred_Dtyp_alignment_Struct]
    conv => lhs; arg 2; rw [Store_size_dtyp]
    conv => rhs; rw [Store_size_dtyp]
    exact pad_to_idem _ _

end Vellvm.Semantics.Implementations.Sizeof
