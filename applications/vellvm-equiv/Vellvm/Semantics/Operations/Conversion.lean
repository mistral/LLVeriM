/- SPDX-License-Identifier: MIT
This file is a Lean 4 translation of part of Vellvm (commit 7f0610c), copyright the Vellvm
developers, distributed under the MIT licence (LICENSES/Vellvm-MIT.md). The translation, by Mistral
AI (2026), is distributed under the same licence. THIRD-PARTY.md lists the sources and the changes. -/
import Vellvm.Numeric.IEEE754_extra
import Vellvm.Semantics.MemoryBytes
import Vellvm.Semantics.LLVMEvents

/-!
# Conversions (Rocq: `Vellvm.Semantics.Operations.Conversion`)

Typed conversion: a dynamic conversion of a `dvalue` of type `t1` to one of type `t2`, for
instance an integer over 8 bits to one over 1 bit by truncation. The conversion function is not
pure, i.e. in particular cannot live in `DynamicValues` as would be natural, due to the `Int2Ptr`
and `Ptr2Int` cases. At those types, the conversion needs to cast between integers and pointers,
which depends on the memory model. Ported literally, in the source order.

Notes on the port:
* `Section Convert` (`Context {Pa : Params}`) is a `section` with `variable [Pa : Params]`. The
  commented-out section `CONVERSIONS` of the Rocq file is not ported.
* `repr`, `unsigned`, `signed`, `max_unsigned`, `min_signed`, `max_signed` are `Integers`' here
  (the extraction: `repr sz_to (unsigned sz_from i1)`, `max_unsigned sz_t`, from `open
  Integers`), written qualified with their width (`Integers.repr sz_to`); Rocq's `repr` at the
  argument of `Float32.of_intu` and `Float.of_longu` is at the widths 32 and 64 of those.
  `ZofB_range _ _ f` is IEEE754_extra's, with the precision and range of `f`'s type.
* Rocq's `Pos.eqb a b && (c <? d)%positive` is `Pos.eqb a b && Pos.ltb c d`; `(signed i1 <? 0)%Z`
  is `Z.ltb (Integers.signed sz_from i1) 0`; `bit_sizeof_dtyp t_from =? bit_sizeof_dtyp t_to` is
  `N.eqb` (the extraction: `BinNat.N.eqb`).
* `convert` is in `MCFGtop`: `ret` is the `itree` monad's (`Ret`), `EOU_to_itree`, `raise` and
  `conv` take their `ReSum` instances into `MCFGEtop`, found by instance search through the
  `abbrev` `MCFGEtop` (each event family occurs once in it, so the embedding is Rocq's).
-/

set_option linter.unusedVariables false

namespace Vellvm.Semantics.Operations.Conversion

open ITree
open Vellvm.Numeric
open Vellvm.Numeric.Integers (bit_int)
open Vellvm.Numeric.IEEE754_extra (ZofB_range)
open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes
open Vellvm.Semantics.EOU Vellvm.Semantics.DynamicValues Vellvm.Semantics.MemoryBytes
open Vellvm.Semantics.Interfaces.Params Vellvm.Semantics.Interfaces.Sizeof
open Vellvm.Semantics.LLVMEvents
open Vellvm.Utils.ListUtil (map_monad)

section Convert

variable [Pa : Params]

/-- Floating point extension. LANGREF: The ‘fpext’ instruction extends the value from a smaller
floating-point type to a larger floating-point type. NaN values follow the usual NaN behaviors,
except that _if_ a NaN payload is propagated from the input, then it is copied to the high order
bits of the resulting payload, and the remaining low order bits are zero. `Float.of_single` is
`Bconv` instantiated with `Float.of_single_nan`, which implements exactly this rule. -/
def float_to_double : ll_float → ll_double := Floats.Float.of_single

/-- Floating point truncation. LANGREF: The ‘fptrunc’ instruction casts a value from a larger
floating-point type to a smaller floating-point type. NaN values follow the usual NaN behaviors,
except that if a NaN payload is propagated from the input, then the low order bits of the NaN
payload which cannot fit in the resulting type are discarded. `Float.to_single` is `Bconv`
instantiated with `Float.to_single_nan`, which implements exactly this rule. Truncation rounds
in the default environment (`mode_NE`). -/
def double_to_float : ll_double → ll_float := Floats.Float.to_single

/-- Typed conversion: performs a dynamic conversion of a `dvalue` of type `t1` to one of type
`t2`. -/
def convert_pure_base (conv : pure_conversion) (t1 : dtyp_base) (x : dvalue_base)
    (t2 : dtyp_base) : EOU dvalue_base :=
  match conv with
  | Trunc nuw nsw =>
      -- LANGREF: If the nuw keyword is present, and any of the truncated bits are non-zero, the
      -- result is a poison value. If the nsw keyword is present, and any of the truncated bits
      -- are not the same as the top bit of the truncation result, the result is a poison value.
      -- Equivalently: nuw requires that zero-extending the result gives back the operand, and
      -- nsw that sign-extending it does.
      match t1, x, t2 with
      | DTYPE_I sz_t, DVALUE_I sz_from i1, DTYPE_I sz_to =>
          if Pos.eqb sz_t sz_from && Pos.ltb sz_to sz_from
          then
            let res : bit_int sz_to := Integers.repr sz_to (Integers.unsigned sz_from i1)
            if (nuw && !(Z.eqb (Integers.unsigned sz_to res) (Integers.unsigned sz_from i1)))
               || (nsw && !(Z.eqb (Integers.signed sz_to res) (Integers.signed sz_from i1)))
            then pure (dvp t2)
            else pure (DVALUE_I sz_to res)
          else raise_error (string% "i-to-i ill-typed Trunc")
      | DTYPE_I sz_t, DVALUE_Poison, DTYPE_I sz_to =>
          pure (dvp t2)
      | _, _, _ => raise_error (string% "ill-typed Trunc")

  | Zext nneg =>
      -- LANGREF: If the nneg flag is set, and the zext argument is negative, the result is a
      -- poison value.
      match t1, x, t2 with
      | DTYPE_I sz_t, DVALUE_I sz_from i1, DTYPE_I sz_to =>
          if Pos.eqb sz_t sz_from && Pos.ltb sz_from sz_to
          then
            if nneg && Z.ltb (Integers.signed sz_from i1) 0
            then pure (dvp t2)
            else pure (DVALUE_I sz_to (Integers.repr sz_to (Integers.unsigned sz_from i1)))
          else raise_error (string% "i-to-i ill-typed Zext")
      | DTYPE_I sz_t, DVALUE_Poison, DTYPE_I sz_to =>
          pure (dvp t2)
      | _, _, _ => raise_error (string% "ill-typed Zext")

  | Sext =>
      match t1, x, t2 with
      | DTYPE_I sz_t, DVALUE_I sz_from i1, DTYPE_I sz_to =>
          if Pos.eqb sz_t sz_from && Pos.ltb sz_from sz_to
          then pure (DVALUE_I sz_to (Integers.repr sz_to (Integers.signed sz_from i1)))
          else raise_error (string% "i-to-i ill-typed Sext")
      | DTYPE_I sz_t, DVALUE_Poison, DTYPE_I sz_to =>
          pure (dvp t2)
      | _, _, _ => raise_error (string% "ill-typed Sext")

  | Uitofp nneg =>
      -- LANGREF: If the nneg flag is set, and the uitofp argument is negative, the result is a
      -- poison value.
      match t1, x, t2 with
      | DTYPE_I sz_t, DVALUE_I sz_from i1, DTYPE_FP .FP_float =>
          if Pos.eqb sz_t sz_from
          then
            if nneg && Z.ltb (Integers.signed sz_from i1) 0
            then pure (dvp t2)
            else pure (DVALUE_Float
              (Floats.Float32.of_intu (Integers.repr 32 (Integers.unsigned sz_from i1))))
          else raise_error (string% "i-to-float ill-typed Uitofp")
      | DTYPE_I sz_t, DVALUE_I sz_from i1, DTYPE_FP .FP_double =>
          if Pos.eqb sz_t sz_from
          then
            if nneg && Z.ltb (Integers.signed sz_from i1) 0
            then pure (dvp t2)
            else pure (DVALUE_Double
              (Floats.Float.of_longu (Integers.repr 64 (Integers.unsigned sz_from i1))))
          else raise_error (string% "i-to-double ill-typed Uitofp")
      | DTYPE_I sz_t, DVALUE_Poison, DTYPE_FP _ =>
          pure (dvp t2)
      | _, _, _ => raise_error (string% "ill-typed Uitofp")

  | Sitofp =>
      match t1, x, t2 with
      | DTYPE_I sz_t, DVALUE_I sz_from i1, DTYPE_FP .FP_float =>
          if Pos.eqb sz_t sz_from
          then pure (DVALUE_Float
            (Floats.Float32.of_int (Integers.repr 32 (Integers.signed sz_from i1))))
          else raise_error (string% "i-to-float ill-typed Sitofp")
      | DTYPE_I sz_t, DVALUE_I sz_from i1, DTYPE_FP .FP_double =>
          if Pos.eqb sz_t sz_from
          then pure (DVALUE_Double
            (Floats.Float.of_long (Integers.repr 64 (Integers.signed sz_from i1))))
          else raise_error (string% "i-to-double ill-typed Sitofp")
      | DTYPE_I sz_t, DVALUE_Poison, DTYPE_FP _ =>
          pure (dvp t2)
      | _, _, _ => raise_error (string% "ill-typed Sitofp")

  | Fptoui =>
      match t1, x, t2 with
      -- LANGREF: The ‘fptoui’ instruction converts its floating-point operand into the nearest
      -- (rounding towards zero) unsigned integer value. If the value cannot fit in ty2, the
      -- result is a poison value.
      | DTYPE_FP .FP_float, DVALUE_Float f, DTYPE_I sz_t =>
          match ZofB_range _ _ f 0 (Integers.max_unsigned sz_t) with
          | none => pure (dvp t2)
          | some z => pure (DVALUE_I sz_t (Integers.repr sz_t z))
      | DTYPE_FP .FP_double, DVALUE_Double f, DTYPE_I sz_t =>
          match ZofB_range _ _ f 0 (Integers.max_unsigned sz_t) with
          | none => pure (dvp t2)
          | some z => pure (DVALUE_I sz_t (Integers.repr sz_t z))
      | DTYPE_FP _, DVALUE_Poison, DTYPE_I _ =>
          pure (dvp t2)
      | _, _, _ => raise_error (string% "ill-typed Fptoui")

  | Fptosi =>
      match t1, x, t2 with
      -- LANGREF: The ‘fptosi’ instruction converts its floating-point operand into the nearest
      -- (rounding towards zero) unsigned integer value. If the value cannot fit in ty2, the
      -- result is a poison value.
      | DTYPE_FP .FP_float, DVALUE_Float f, DTYPE_I sz_t =>
          match ZofB_range _ _ f (Integers.min_signed sz_t) (Integers.max_signed sz_t) with
          | none => pure (dvp t2)
          | some z => pure (DVALUE_I sz_t (Integers.repr sz_t z))
      | DTYPE_FP .FP_double, DVALUE_Double f, DTYPE_I sz_t =>
          match ZofB_range _ _ f (Integers.min_signed sz_t) (Integers.max_signed sz_t) with
          | none => pure (dvp t2)
          | some z => pure (DVALUE_I sz_t (Integers.repr sz_t z))
      | DTYPE_FP _, DVALUE_Poison, DTYPE_I _ =>
          pure (dvp t2)
      | _, _, _ => raise_error (string% "ill-typed Fptosi")

  | Fpext _ =>
      -- NOTE: Does not support "fast-math" flags
      match t1, x, t2 with
      | DTYPE_FP .FP_float, DVALUE_Float f, DTYPE_FP .FP_double =>
          pure (DVALUE_Double (float_to_double f))
      | DTYPE_FP .FP_float, DVALUE_Poison, DTYPE_FP .FP_double =>
          pure (dvp t2)
      | _, _, _ => raise_error (string% "ill-typed Fpext")

  | Fptrunc _ =>
      -- NOTE: Does not support "fast-math" flags
      match t1, x, t2 with
      -- `double` and `float` are the only floating-point types carried by `dvalue_base`, so
      -- double-to-float is the only narrowing there is.
      | DTYPE_FP .FP_double, DVALUE_Double f, DTYPE_FP .FP_float =>
          pure (DVALUE_Float (double_to_float f))
      | DTYPE_FP .FP_double, DVALUE_Poison, DTYPE_FP .FP_float =>
          pure (dvp t2)
      | _, _, _ => raise_error (string% "ill-typed Fptrunc")

def get_base_conversion_type (t_from t_to : dtyp) : Option (dtyp_base × dtyp_base) :=
  match t_from, t_to with
  | DTYPE_Base t_from', DTYPE_Base t_to' =>
      some (t_from', t_to')
  | _, _ => none

def get_vector_conversion_type (t_from t_to : dtyp) : Option (dtyp_base × dtyp_base) :=
  match t_from, t_to with
  | DTYPE_Array true n (DTYPE_Base t_from'), DTYPE_Array true m (DTYPE_Base t_to') =>
      if N.eqb n m
      then some (t_from', t_to')
      else none
  | _, _ => none

/-- At a vector type `t_from`, `vector_elts` expands the scalar `DVALUE_Poison` to all-poison
lanes. -/
def convert_pure (conv : pure_conversion) (t_from : dtyp) (dv : dvalue) (t_to : dtyp) :
    EOU dvalue :=
  match t_from with
  | DTYPE_Array true sz _ =>
      match get_vector_conversion_type t_from t_to, vector_elts sz dv with
      | some (t_from', t_to'), some elts1 => do
          let elts1' ← map_monad dvalue_to_dvalue_base elts1
          let val ← map_monad (fun v => convert_pure_base conv t_from' v t_to') elts1'
          pure (canonicalize_agg t_to (List.map DVALUE_Base val))
      | none, _ =>
          raise_error (string% "convert_pure: type or vector size mismatch")
      | _, none => raise_error (string% "convert_pure: invalid input dvalue")
  | _ =>
      match dv with
      | DVALUE_Base dv =>
          match get_base_conversion_type t_from t_to with
          | some (t_from', t_to') =>
              DVALUE_Base <$> (convert_pure_base conv t_from' dv t_to')
          | none =>
              raise_error (string% "convert_pure: type mismatch")
      | _ => raise_error (string% "convert_pure: invalid input dvalue")

/-- SAZ: TODO - clean up this logic? Is there a cleaner way, and do we really need the conversion
cases stuff? -/
def convert (ct : conversion_type) (t_from : dtyp) (dv : dvalue) (t_to : dtyp) : MCFGtop dvalue :=
  match ct with
  | CONV_Bitcast =>
      if dtyp_eqb t_from t_to
      then pure dv
      else if N.eqb (bit_sizeof_dtyp t_from) (bit_sizeof_dtyp t_to)
           then
             EOU_to_itree (do
                 let bytes ← dvalue_to_memory_bytes t_from dv none
                 memory_bytes_to_dvalue bytes t_to)
           else raise (string% "unequal bitsize in cast")
  | CONV_Pure ct =>
      EOU_to_itree (convert_pure ct t_from dv t_to)
  | CONV_Impure ct => conv ct t_from dv t_to

end Convert

end Vellvm.Semantics.Operations.Conversion
