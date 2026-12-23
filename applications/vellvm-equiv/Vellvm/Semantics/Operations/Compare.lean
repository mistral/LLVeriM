/- SPDX-License-Identifier: MIT
This file is a Lean 4 translation of part of Vellvm (commit 7f0610c), copyright the Vellvm
developers, distributed under the MIT licence (LICENSES/Vellvm-MIT.md). The translation, by Mistral
AI (2026), is distributed under the same licence. THIRD-PARTY.md lists the sources and the changes. -/
import Vellvm.Semantics.DynamicValues

/-!
# Integer and pointer comparisons (Rocq: `Vellvm.Semantics.Operations.Compare`)

The `icmp` instruction on scalars (integers, `iptr`, pointers, poison) and vectors. Ported
literally, in the source order.

Notes on the port:
* `Section Compare` (`Context {Pa : Params}`) is a `section` with `variable [Pa : Params]`.
* `eval_icmp_int_base` is a `Defined` term in Rocq with a hole for its first case, filled by
  `destruct (Pos.eq_dec sz1 sz2); subst`: `i1` is cast to the width `sz2` (the extraction calls
  `eval_int_icmp` at `sz2`), as in `DynamicValues.eval_iop_integer_base`. `eval_int_icmp` is
  called at the instances Rocq resolves (the extraction shows them): `VIntVMemInt (VInt_Bounded
  sz2)` on `bit_int sz2`, `VMemInt_iptr` on `iptr`. Rocq's `show v` on a `dvalue_base` is
  `showDvalueBase`, written explicitly.
* Rocq's `++` on strings is right associative: its parentheses are written out. `N.length` is
  ListUtil's, `List.combine` is `List.zip`.
* Rocq's `Arguments … : simpl nomatch` declarations only steer `simpl`; they have no
  counterpart.
-/

namespace Vellvm.Semantics.Operations.Compare

open Vellvm.Numeric
open Vellvm.Numeric.Integers (bit_int)
open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes
open Vellvm.Semantics.EOU Vellvm.Semantics.VellvmIntegers Vellvm.Semantics.DynamicValues
open Vellvm.Semantics.Interfaces.Params Vellvm.Semantics.Interfaces.IPtr
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Semantics.Interfaces.Sizeof
open Vellvm.Utils Vellvm.Utils.StringUtil
open Vellvm.Utils.ListUtil (map_monad vec_loop)

section Compare

variable [Pa : Params]

/-- The scalar operands `icmp` accepts (LangRef: "integer or pointer typed"): comparing poison
with any of them yields poison. -/
def is_icmp_operand (d : dvalue_base) : Bool :=
  match d with
  | DVALUE_I _ _ | DVALUE_Iptr _ | DVALUE_Pointer _ => true
  | _ => false

/-- `icmp` on integers (and poison). -/
def eval_icmp_int_base (samesign : Bool) (icmp : icmp) (v1 v2 : dvalue_base) : EOU dvalue_base :=
  match v1, v2 with
  | DVALUE_I sz1 i1, DVALUE_I sz2 i2 =>
      match Pos.eq_dec sz1 sz2 with
      | isTrue e => eval_int_icmp samesign icmp (e ▸ i1 : bit_int sz2) i2
      | isFalse _ =>
          raise_error (string% "eval_icmp_base: ill_typed-icmp: " ++
            (Show.show (self := showDvalueBase) v1 ++
              (string% ", " ++ Show.show (self := showDvalueBase) v2)))
  | DVALUE_Iptr i1, DVALUE_Iptr i2 => eval_int_icmp samesign icmp i1 i2
  | DVALUE_Poison, DVALUE_Poison => pure DVALUE_Poison
  | DVALUE_Poison, _ =>
      if is_icmp_operand v2 then pure DVALUE_Poison else raise_error (string% "ill_typed-iop")
  | _, DVALUE_Poison =>
      if is_icmp_operand v1 then pure DVALUE_Poison else raise_error (string% "ill_typed-iop")
  | _, _ =>
      raise_error (string% "eval_icmp_base: ill_typed-icmp: " ++
        (Show.show (self := showDvalueBase) v1 ++
          (string% ", " ++ Show.show (self := showDvalueBase) v2)))

/-- The address of a pointer, as `ptrtoaddr` gives it: an integer of the pointer's address width
(LangRef: "the address type"), which here is the pointer's whole width, `bit_sizeof_dtyp` of the
pointer type. That is a fixed-width `iN`, not `iptr`: the address is reduced modulo 2^N whatever
the pointer representation, so the signed predicates and `samesign` have a sign bit to look
at. -/
def ptr_to_addr (a : ptr) : EOU dvalue_base :=
  match bit_sizeof_dtyp (DTYPE_Base DTYPE_Pointer) with
  | Npos sz => coerce_integer_to_int (some sz) (ptr_to_int a)
  | N0 => raise_error (string% "ptr_to_addr: pointers have no address bits")

/-- LangRef ('icmp'): "If the operands are pointer typed, the pointer values are compared as if
they were integers", i.e. as their `ptrtoaddr`s. So a pointer comparison is literally that:
convert both operands, then compare the integers. (Poison against a pointer needs no
conversion: `eval_icmp_int_base` already gives poison.) -/
def eval_icmp_base (samesign : Bool) (icmp : icmp) (v1 v2 : dvalue_base) : EOU dvalue_base :=
  match v1, v2 with
  | DVALUE_Pointer a1, DVALUE_Pointer a2 => do
      let i1 ← ptr_to_addr a1
      let i2 ← ptr_to_addr a2
      eval_icmp_int_base samesign icmp i1 i2
  | _, _ => eval_icmp_int_base samesign icmp v1 v2

/-- `dt` is the operands' type; at a vector type `vector_elts` expands the scalar
`DVALUE_Poison` to all-poison lanes. -/
def eval_icmp (samesign : Bool) (icmp : icmp) (dt : dtyp) (v1 v2 : dvalue) : EOU dvalue :=
  match dt with
  | DTYPE_Array true sz _ =>
      match vector_elts sz v1, vector_elts sz v2 with
      | some elts1, some elts2 =>
          let n := ListUtil.N.length elts1
          let m := ListUtil.N.length elts2
          if N.eqb n m then do
            let elts1' ← map_monad dvalue_to_dvalue_base elts1
            let elts2' ← map_monad dvalue_to_dvalue_base elts2
            let val ← vec_loop (eval_icmp_base samesign icmp) (List.zip elts1' elts2')
            -- the result is a vector of `i1`
            pure (canonicalize_agg (DTYPE_Array true sz (DTYPE_Base (DTYPE_I 1)))
              (List.map DVALUE_Base val))
          else
            raise_ub (string% "icmp of different-length vectors")
      | _, _ => raise_error (string% "eval_icmp_base: ill-typed icmp")
  | _ =>
      match v1, v2 with
      | DVALUE_Base v1, DVALUE_Base v2 => DVALUE_Base <$> (eval_icmp_base samesign icmp v1 v2)
      | _, _ => raise_error (string% "eval_icmp_base: ill-typed icmp")

end Compare

end Vellvm.Semantics.Operations.Compare
