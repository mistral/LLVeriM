/- SPDX-License-Identifier: MIT
This file is a Lean 4 translation of part of Vellvm (commit 7f0610c), copyright the Vellvm
developers, distributed under the MIT licence (LICENSES/Vellvm-MIT.md). The translation, by Mistral
AI (2026), is distributed under the same licence. THIRD-PARTY.md lists the sources and the changes. -/
import Vellvm.Semantics.EOU
import Vellvm.Semantics.Interfaces.Provenance
import Vellvm.Semantics.Interfaces.Sizeof

/-!
# Pointers (Rocq: `Vellvm.Semantics.Interfaces.Pointer`)

The signature for addresses: the class `Pointer`, the overlap test `Overlaps`, the conversions
to and from integers `PI` with their laws `PITheory`, the instance `overlaps_ptoi` of `Overlaps`
through `PI`, and the definitions over them (`overlaps_dtyp`, `no_overlap`, `no_overlap_dtyp`,
`ptr_aligned_to`). Ported literally, in the source order.

Notes on the port:
* Rocq's implicit class arguments `{P : Provenance} {A : @Pointer P}` are instance-implicit
  (`[P : Provenance] [A : @Pointer P]`). Rocq's sections `Overlap` and `Alignment` abstract each
  definition over the section variables it uses (as the extraction shows: `no_overlap` takes no
  `Sizeof`); here each definition lists those binders.
* `ptr : Set` is a `Type` field, so `Pointer` lives in `Type 1`; class fields are exported.
* `PITheory` is a `Prop`-valued class, as in Rocq; ExtLib's `ret` is `pure`.
-/

namespace Vellvm.Semantics.Interfaces.Pointer

open Vellvm.Semantics.EOU Vellvm.Semantics.Interfaces.Provenance
open Vellvm.Semantics.Interfaces.Sizeof Vellvm.Syntax.DynamicTypes

/-- Signature for addresses (Rocq: `Pointer`). The semantics is functorized by the notion of
pointers manipulated by the memory model. -/
class Pointer [P : Provenance] : Type 1 where
  ptr : Type
  null : ptr

  /-- Rocq's logical equality on the pointer data type -/
  eq_dec_ptr : ∀ (a b : ptr), Decidable (a = b)

  /-- Access the provenance for an address -/
  ptr_provenance : ptr → prov

  /-- Debug -/
  show_ptr : ptr → string

export Pointer (ptr null eq_dec_ptr ptr_provenance show_ptr)

/-- Rocq: `Overlaps`, a separate class to allow for a generic implementation parametrized by any
`Pointer` supporting `PI`. -/
class Overlaps [P : Provenance] [A : @Pointer P] : Type where
  /-- Do two memory regions overlap each other? `a1` and `a2` are addresses to the start of each
  region; `sz1` and `sz2` are the sizes of the two regions. -/
  overlaps : ptr → N → ptr → N → Bool

export Overlaps (overlaps)

/-- Conversions between pointers and integers (Rocq: `PI`). -/
class PI [P : Provenance] [A : @Pointer P] : Type where
  ptr_to_int : ptr → Z

  int_to_ptr : Z → prov → EOU ptr

export PI (ptr_to_int int_to_ptr)

/-- The laws of a `PI` (Rocq: `PITheory`). -/
class PITheory [P : Provenance] [A : @Pointer P] [P2I : @PI P A] : Prop where
  int_to_ptr_provenance :
    ∀ (x : Z) (p : prov) (a : ptr),
      int_to_ptr x p = pure a →
      ptr_provenance a = p

  int_to_ptr_ptr_to_int :
    ∀ (a : ptr) (p : prov),
      ptr_provenance a = p →
      int_to_ptr (ptr_to_int a) p = pure a

  int_to_ptr_ptr_to_int_exists :
    ∀ (a : ptr) (p : prov),
    ∃ a',
      int_to_ptr (ptr_to_int a) p = pure a' ∧
        ptr_to_int a' = ptr_to_int a ∧
        ptr_provenance a' = p

  ptr_to_int_int_to_ptr :
    ∀ (x : Z) (p : prov) (a : ptr),
      int_to_ptr x p = pure a →
      ptr_to_int a = x

export PITheory (int_to_ptr_provenance int_to_ptr_ptr_to_int int_to_ptr_ptr_to_int_exists
  ptr_to_int_int_to_ptr)

instance overlaps_ptoi [P : Provenance] [A : @Pointer P] [PI : @PI P A] : @Overlaps P A where
  overlaps (a1 : ptr) (sz1 : N) (a2 : ptr) (sz2 : N) :=
    let a1_start := ptr_to_int a1
    let a1_end   := ptr_to_int a1 + (Z.of_N sz1)
    let a2_start := ptr_to_int a2
    let a2_end   := ptr_to_int a2 + (Z.of_N sz2)
    (Z.leb a1_start (a2_end - 1)) && (Z.leb a2_start (a1_end - 1))

/-! ## Rocq: `Section Overlap` -/

/-- Checks if two regions of memory overlap each other. The types `τ1` and `τ2` are used to
determine the size of the two memory regions. -/
def overlaps_dtyp [P : Provenance] [A : @Pointer P] [Si : Sizeof] [O : @Overlaps P A]
    (a1 : ptr) (τ1 : dtyp) (a2 : ptr) (τ2 : dtyp) : Bool :=
  overlaps a1 (store_size_dtyp τ1) a2 (store_size_dtyp τ2)

/-- Make sure that two regions of memory do not overlap -/
def no_overlap [P : Provenance] [A : @Pointer P] [O : @Overlaps P A]
    (a1 : ptr) (sz1 : N) (a2 : ptr) (sz2 : N) : Bool :=
  !(overlaps a1 sz1 a2 sz2)

/-- Same as `no_overlap`, but using `dtyp`s `τ1` and `τ2` to determine the size of the
regions. -/
def no_overlap_dtyp [P : Provenance] [A : @Pointer P] [Si : Sizeof] [O : @Overlaps P A]
    (a1 : ptr) (τ1 : dtyp) (a2 : ptr) (τ2 : dtyp) : Bool :=
  !(overlaps_dtyp a1 τ1 a2 τ2)

/-! ## Rocq: `Section Alignment` -/

/-- Is `p`'s address a multiple of `align` bytes? Alignment 0 is treated as "no constraint". -/
def ptr_aligned_to [P : Provenance] [A : @Pointer P] [PI : @PI P A] (p : ptr) (align : N) :
    Bool :=
  (N.eqb align 0) || (Z.eqb (Z.modulo (ptr_to_int p) (Z.of_N align)) 0)

end Vellvm.Semantics.Interfaces.Pointer
