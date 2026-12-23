/- SPDX-License-Identifier: MIT
This file is a Lean 4 translation of part of Vellvm (commit 7f0610c), copyright the Vellvm
developers, distributed under the MIT licence (LICENSES/Vellvm-MIT.md). The translation, by Mistral
AI (2026), is distributed under the same licence. THIRD-PARTY.md lists the sources and the changes. -/
import Vellvm.Semantics.LLVMEvents

/-!
# Freeze (Rocq: `Vellvm.Semantics.Operations.Freeze`)

Semantics of the `freeze` instruction: poison is replaced by an arbitrary-but-fixed value
obtained from a `draw` event, and byte values are frozen bit by bit. Ported literally, in the
source order.

Notes on the port:
* `Section Freeze` (`Context {Pa : Params}`) is a `section` with `variable [Pa : Params]`; Rocq's
  `Open Scope N_scope`: `1 + i` is `N`'s addition.
* `repr` and `unsigned` are VellvmIntegers' (`VInt_Bounded sz`, as the extraction shows).
  `existsb f l` is `List.any l f`, `forallb f l` is `List.all l f`, `rev_append l l'` is
  `List.reverseAux l l'`. `<$>` on `itree` is ITree's `ITree.map`
  (Rocq: `Functor_itree`; `ITree.Laws.fmap_eq`).
* `freeze` is Rocq's `let f := fix freeze_h dv : dtyp -> itree E dvalue := … in f dv dt`, whose
  two local loops are `let freeze_fields := fix loop … in` and `let freeze_elts := fix loop …`:
  `freeze_h`, `freeze_fields` and `freeze_elts` are `where` functions here, with the names of
  Rocq's `let`s, recursing over the nested inductive `dvalue` as Rocq's nested `fix` does;
  `freeze_elts` takes the element type `t`, which Rocq's loop captures, as an argument.
-/

set_option linter.unusedVariables false

namespace Vellvm.Semantics.Operations.Freeze

open ITree
open Vellvm.Numeric
open Vellvm.Numeric.Integers (bit_int)
open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes
open Vellvm.Semantics.EOU Vellvm.Semantics.VellvmIntegers Vellvm.Semantics.DynamicValues
open Vellvm.Semantics.Interfaces.Params
open Vellvm.Semantics.LLVMEvents

section Freeze

variable [Pa : Params]

/-! ## Freezing a byte value

LangRef ('freeze'): "Values of the byte type are frozen on a per-bit basis." Poison bit `i`
becomes bit `i` of the arbitrary-but-fixed integer `z`; integer and pointer bits are left alone,
provenance included. -/

def freeze_bits (z : Z) (i : N) (bits : List memory_bit) : List memory_bit :=
  match bits with
  | [] => []
  | Bit_psn :: rest =>
      Bit_bit (repr (if Z.testbit z (Z.of_N i) then 1 else 0)) :: freeze_bits z (1 + i) rest
  | b :: rest => b :: freeze_bits z (1 + i) rest

/-- The frozen bits, re-canonicalised: once the poison is gone the byte is a `BYTE_I` if every bit
is an integer bit, and otherwise stays a `BYTE_Mixed`. It cannot have become a `BYTE_Pointer`
chunk: it still has pointer bits, but at least one former poison bit is now an integer bit. -/
def freeze_mixed_bits (sz : positive) (z : Z) (bits : List memory_bit) : dvalue_bv sz :=
  let bits' := freeze_bits z 0 bits
  if List.all bits' is_int_bit then BYTE_I (repr (int_bits_to_Z bits'))
  else BYTE_Mixed (bit_sz := sz) bits'

/-! ## Freezing a `dvalue` -/

def freeze_base {E : Type → Type} [DrawE -< E] [FailureE -< E] [OOME -< E] [UBE -< E]
    (dt : dtyp) (dv : dvalue_base) : itree E dvalue :=
  match dv with
  | DVALUE_Poison => draw dt
  -- bytes freeze per bit: draw the replacement bits as an integer of the byte's width (a
  -- non-integer answer leaves them all 0)
  | DVALUE_B sz (BYTE_Mixed bits) =>
      if List.any bits is_poison_bit then do
        let x ← draw (DTYPE_Base (DTYPE_I sz))
        let z := match x with
                 | DVALUE_Base (DVALUE_I _ i) => unsigned i
                 | _ => 0
        pure (DVALUE_Base (DVALUE_B sz (freeze_mixed_bits sz z bits)))
      else DVALUE_Base <$> pure dv
  | _ => DVALUE_Base <$> pure dv

def freeze {E : Type → Type} [DrawE -< E] [FailureE -< E] [OOME -< E] [UBE -< E]
    (dt : dtyp) (dv : dvalue) : itree E dvalue :=
  freeze_h dv dt
where
  freeze_h (dv : dvalue) (dt : dtyp) : itree E dvalue :=
    match dv with
    | DVALUE_Base v => freeze_base dt v
    | DVALUE_Struct _ fields =>
        match dt with
        | DTYPE_Struct p dts => do
            let val ← freeze_fields fields dts []
            pure (DVALUE_Struct p val)
        | _ => raise (string% "freeze: type mismatch non-struct type")
    | DVALUE_Array _ elts =>
        match dt with
        | DTYPE_Array v sz t => do
            let val ← freeze_elts t elts []
            pure (DVALUE_Array v val)
        | _ => raise (string% "freeze: type mismatch non-array type")
  freeze_fields (dvs : List dvalue) (dts : List dtyp) (acc : List dvalue) :
      itree E (List dvalue) :=
    match dts, dvs with
    | [], [] => pure (List.reverseAux acc [])
    | t :: ts, v :: vs => do
        let v ← freeze_h v t
        freeze_fields vs ts (v :: acc)
    | _, _ => raise (string% "freeze_fields: mismatched field types and values")
  freeze_elts (t : dtyp) (dvs : List dvalue) (acc : List dvalue) : itree E (List dvalue) :=
    match dvs with
    | [] => pure (List.reverseAux acc [])
    | v :: vs => do
        let v ← freeze_h v t
        freeze_elts t vs (v :: acc)

end Freeze

end Vellvm.Semantics.Operations.Freeze
