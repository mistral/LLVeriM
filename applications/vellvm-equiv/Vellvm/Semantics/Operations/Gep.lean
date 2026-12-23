/- SPDX-License-Identifier: MIT
This file is a Lean 4 translation of part of Vellvm (commit 7f0610c), copyright the Vellvm
developers, distributed under the MIT licence (LICENSES/Vellvm-MIT.md). The translation, by Mistral
AI (2026), is distributed under the same licence. THIRD-PARTY.md lists the sources and the changes. -/
import Vellvm.Semantics.DynamicValues

/-!
# Get Element Pointer (Rocq: `Vellvm.Semantics.Operations.Gep`)

`getelementptr t, ptr a, i_1, ..., i_n` computes an address from `a` by a sequence of steps, one
per index. `gep_steps` lists them: for each index, its value and what it is scaled by. The first
index steps over whole objects of type `t`; each later one selects an element of the current
aggregate type: an array or vector element (the index times the element stride, see
`sequential_stride`), or a struct field (its byte offset, scaled by 1). The address is `a` plus
the sum of the steps (`gep_offset`), and the no-wrap flags are rules about the steps (see
`gep_flags_violated`). A poison index makes the whole result poison. Ported literally, in the
source order; the lemmas are not ported.

Notes on the port:
* `Section GEP` (`Context {Pa : Params}`) is a `section` with `variable [Pa : Params]`.
* Rocq's `Open Scope Z`: `+`, `-`, `*`, `mod`, unary `-` are `Z`'s (`Z.add`, `Z.sub`, `Z.mul`,
  `Z.modulo`, `Z.opp`), `2 ^ x` is `Z.pow 2 x`, `<=?`, `<?`, `=?` are `Z.leb`, `Z.ltb`, `Z.eqb`.
  In the `%N` expressions they are `N`'s.
* `signed i` and `unsigned i` on `bit_int sz` are VellvmIntegers' (`VInt_Bounded sz`, as the
  extraction shows), `to_Z` is the `IPtr`'s. Rocq's numeral `32` in the pattern
  `DVALUE_I 32 i` is the constructor term `xO (xO (xO (xO (xO xH))))`.
* `EOUP` computations use `EOUP_Monad` (`<$>` in `gep_steps_h`, `gep_steps`, the `bind` of
  `handle_gep_ptr`); Rocq's `ret Pois` and `ret (NoPois [])` at type `EOUP _` are `EOU`'s `ret`
  (the extraction: `ret coq_EOU_monad None`), written `(pure Pois : EOU (Option _))`. In
  `handle_gep_ptr`, the `<$>` after the `bind` is `EOU`'s (the extraction:
  `coq_Functor_Monad coq_EOU_monad`), written with the type `EOU (Option _)`.
* `nth_error l n` is `l[n]?`, `firstn` is `List.take`, `fold_left f l a` is `List.foldl f a l`,
  `forallb f l` is `List.all l f`; Rocq's `fun '(k, size) => …` is
  `fun (k, size) => …`.
-/

set_option linter.unusedVariables false

namespace Vellvm.Semantics.Operations.Gep

open Vellvm.Numeric
open Vellvm.Numeric.Integers (bit_int)
open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes
open Vellvm.Semantics.EOU Vellvm.Semantics.VellvmIntegers Vellvm.Semantics.DynamicValues
open Vellvm.Semantics.Interfaces.Params Vellvm.Semantics.Interfaces.IPtr
open Vellvm.Semantics.Interfaces.Provenance Vellvm.Semantics.Interfaces.Pointer
open Vellvm.Semantics.Interfaces.Sizeof

section GEP

variable [Pa : Params]

/-- Indexing into `t` is allowed unless `t` is a vector whose elements are not byte-addressable,
i.e. whose bit size is not their store size in bits (`<N x i1>`, `<N x i12>`, ...). Such an
element has no address of its own -- the vector is bit-packed -- and LLVM's verifier rejects the
GEP. No well-formed program performs one, so the semantics may treat it as undefined
behavior. -/
def gep_indexable (t : dtyp) : Bool :=
  match t with
  | DTYPE_Array true _ ta => N.eqb (bit_sizeof_dtyp ta) (8 * store_size_dtyp ta)
  | _ => true

/-- The distance between consecutive elements when indexing into an array (`vector = false`) or
a vector (`vector = true`). Array elements sit at their alloc size, but a vector is bit-packed,
so its elements are contiguous at their *store* size (LLVM's
`generic_gep_type_iterator::getSequentialElementStride`). -/
def sequential_stride (vector : Bool) (ta : dtyp) : N :=
  if vector then store_size_dtyp ta else alloc_size_dtyp ta

/-! ## Indices

LangRef (getelementptr): "When indexing into a (optionally packed) structure, only i32 integer
constants are allowed ... When indexing into an array, pointer or vector, integers of any width
are allowed, and they are not required to be constant. These integers are treated as signed
values where relevant." And: "If the offsets have a different width from the pointer's index
type, they are sign-extended or truncated to the width of the pointer's index type." -/

/-- The width of the pointer index type, in bits. Vellvm's index type is the pointer size, also
under the infinite-pointer parameters. -/
def gep_index_bits : Z := 8 * Z.of_N pointer_size

/-- The signed value of the low `gep_index_bits` bits of `k`. -/
def trunc_to_index (k : Z) : Z :=
  let half := Z.pow 2 (gep_index_bits - 1)
  (k + half) % (2 * half) - half

/-- The value of an index of an array, vector, or pointer step, as it enters the address
computation. An `iN` index of any width N is read as signed, which sign-extends a narrow one, and
one wider than the index type is truncated to it. An `iptr` is the index type itself (unbounded
under the infinite-pointer parameters). -/
def gep_index (v : dvalue) : Option Z :=
  match v with
  | DVALUE_Base (DVALUE_I sz i) =>
      some (if Z.leb (Zpos sz) gep_index_bits then signed i else trunc_to_index (signed i))
  | DVALUE_Base (DVALUE_Iptr i) => some (to_Z i)
  | _ => none

/-- The byte offset of field `n` of a struct with fields `ts`, and the field's type. -/
def gep_struct_field (packed : Bool) (ts : List dtyp) (n : Nat) : Option (N × dtyp) :=
  match ts[n]? with
  | none => none
  | some t' =>
      let before := List.take n ts
      some (if packed
            then List.foldl (fun acc t => acc + alloc_size_dtyp t) 0 before
            else pad_to_align (dtyp_alignment t')
                   (List.foldl (fun acc t => pad_to_align (dtyp_alignment t) acc + alloc_size_dtyp t)
                     0 before),
            t')

def gep_steps_h (t : dtyp) (vs : List dvalue) : EOUP (List (Z × Z)) :=
  match vs with
  | v :: vs' =>
      if !(gep_indexable t)
      then raise_ub (string% "getelementptr into a vector with non-byte-addressable element type")
      else
      match v, t with
      | DVALUE_Base DVALUE_Poison, _ => (pure Pois : EOU (Option _))
      | _, DTYPE_Array vec _ ta =>
          match gep_index v with
          | some k => List.cons (k, Z.of_N (sequential_stride vec ta)) <$> gep_steps_h ta vs'
          | none => raise_error (string% "gep_steps_h: index is not an integer")
      | DVALUE_Base (DVALUE_I (xO (xO (xO (xO (xO xH))))) i), DTYPE_Struct packed ts =>
          match gep_struct_field packed ts (Z.to_nat (unsigned i)) with
          | some (offset, t') => List.cons (Z.of_N offset, 1) <$> gep_steps_h t' vs'
          | none => raise_error (string% "gep_steps_h: no such struct field")
      | _, DTYPE_Struct _ _ => raise_error (string% "gep_steps_h: a struct index must be an i32")
      | _, _ => raise_error (string% "gep_steps_h: indexing into a non-aggregate type")
  | [] => (pure (NoPois []) : EOU (Option _))

def gep_steps (t : dtyp) (vs : List dvalue) : EOUP (List (Z × Z)) :=
  match vs with
  | [] => raise_error (string% "gep_steps: no indices")
  | DVALUE_Base DVALUE_Poison :: _ => (pure Pois : EOU (Option _))
  | v :: vs' =>
      match gep_index v with
      | some k => List.cons (k, Z.of_N (alloc_size_dtyp t)) <$> gep_steps_h t vs'
      | none => raise_error (string% "gep_steps: index is not an integer")

def gep_offset (steps : List (Z × Z)) : Z :=
  List.foldl (fun off (k, size) => off + k * size) 0 steps

/-! ## The no-wrap flags

LangRef (getelementptr): with `nusw`, `nuw`, or `inbounds`, "If any of the rules are violated,
the result value is a poison value". -/

def in_signed_index_range (x : Z) : Bool :=
  Z.leb (- Z.pow 2 (gep_index_bits - 1)) x && Z.ltb x (Z.pow 2 (gep_index_bits - 1))

def in_unsigned_index_range (x : Z) : Bool :=
  Z.leb 0 x && Z.ltb x (Z.pow 2 gep_index_bits)

/-- LangRef `nusw`: the index fits the index type (trunc nsw); each index * size does not wrap
(mul nsw); nor does each partial sum of the offsets (add nsw); nor does adding that sum to the
address, truncated to the index type and read as unsigned. `addr` is that truncated address and
`off` the offset so far. -/
def gep_nusw_ok (addr off : Z) (steps : List (Z × Z)) : Bool :=
  match steps with
  | [] => true
  | (k, size) :: steps' =>
      let o := k * size
      let off' := off + o
      in_signed_index_range k && in_signed_index_range o
      && in_signed_index_range off' && in_unsigned_index_range (addr + off')
      && gep_nusw_ok addr off' steps'

/-- LangRef `nuw`: the same rules with every index and offset read as unsigned. -/
def gep_nuw_ok (addr off : Z) (steps : List (Z × Z)) : Bool :=
  match steps with
  | [] => true
  | (k, size) :: steps' =>
      let o := (k % Z.pow 2 gep_index_bits) * size
      let off' := off + o
      in_unsigned_index_range o && in_unsigned_index_range off'
      && in_unsigned_index_range (addr + off')
      && gep_nuw_ok addr off' steps'

/-- The part of LangRef `inbounds` that does not need the bounds of an allocated object: nothing
is allocated at address 0, and "the only pointer in bounds of the null pointer ... is the null
pointer itself", so from a null base every step must stay at offset 0. Being in bounds of a real
allocated object is not checked. -/
def gep_inbounds_null_ok (off : Z) (steps : List (Z × Z)) : Bool :=
  match steps with
  | [] => true
  | (k, size) :: steps' =>
      let off' := off + k * size
      Z.eqb off' 0 && gep_inbounds_null_ok off' steps'

/-- The rules about truncating an index wider than the index type, which `gep_steps` has already
done. LangRef `nusw`: "the truncation to the pointer index type preserves the signed value
(trunc nsw)"; `nuw`: "the truncation to the pointer index type preserves the unsigned value
(trunc nuw)". An index no wider than the index type is not truncated. -/
def gep_index_trunc_ok (unsigned_rule : Bool) (v : dvalue) : Bool :=
  match v with
  | DVALUE_Base (DVALUE_I sz i) =>
      Z.leb (Zpos sz) gep_index_bits
      || (if unsigned_rule
          then in_unsigned_index_range (unsigned i)
          else in_signed_index_range (signed i))
  | _ => true

def gep_trunc_violated (flags : gep_flags) (vs : List dvalue) : Bool :=
  ((gep_inbounds flags || gep_nusw flags) && !(List.all vs (gep_index_trunc_ok false)))
  || (gep_nuw flags && !(List.all vs (gep_index_trunc_ok true)))

/-- Whether the flags make the result poison. `inbounds` implies `nusw`. -/
def gep_flags_violated (flags : gep_flags) (addr : Z) (steps : List (Z × Z)) : Bool :=
  let a := addr % Z.pow 2 gep_index_bits
  ((gep_inbounds flags || gep_nusw flags) && !(gep_nusw_ok a 0 steps))
  || (gep_nuw flags && !(gep_nuw_ok a 0 steps))
  || (gep_inbounds flags && Z.eqb addr 0 && !(gep_inbounds_null_ok 0 steps))

/-- At the toplevel, GEP takes a `dvalue` as an argument that must contain a pointer, but no
other pointer can be recursively followed. The pointer sets the block into which we look, and
the initial offset. TODO: This should take into account padding too... May break
get_consecutive_ptrs and friends. -/
def handle_gep_ptr (flags : gep_flags) (t : dtyp) (a : ptr) (vs : List dvalue) : EOUP ptr :=
  let ptr := ptr_to_int a
  bind (m := EOUP) (gep_steps t vs) fun steps =>
    if gep_flags_violated flags ptr steps || gep_trunc_violated flags vs
    then (raise_ret Pois : EOU (Option _))
    else (NoPois <$> (int_to_ptr (ptr + gep_offset steps) (ptr_provenance a)) : EOU (Option _))

def eval_gep (flags : gep_flags) (t : dtyp) (dv : dvalue) (vs : List dvalue) : EOU dvalue :=
  match dv with
  | DVALUE_Base (DVALUE_Pointer a) =>
      catch_pois (DVALUE_Base DVALUE_Poison)
        ((fun x => DVALUE_Base (DVALUE_Pointer x)) <$> handle_gep_ptr flags t a vs)
        pure
  | DVALUE_Base DVALUE_Poison => pure (DVALUE_Base DVALUE_Poison)
  | _ => raise_error (string% "non-ptr")

end GEP

end Vellvm.Semantics.Operations.Gep
