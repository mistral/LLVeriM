/- SPDX-License-Identifier: MIT
This file is a Lean 4 translation of part of Vellvm (commit 7f0610c), copyright the Vellvm
developers, distributed under the MIT licence (LICENSES/Vellvm-MIT.md). The translation, by Mistral
AI (2026), is distributed under the same licence. THIRD-PARTY.md lists the sources and the changes. -/
import Vellvm.Syntax.LLVMAst
import Vellvm.Utils.StringUtil
import ExtLib.Core.RelDec
import ExtLib.Data.Z
import ExtLib.Programming.Eqv
import Stdlib.Structures.OrderedTypeEx

/-!
# Utilities on the AST (Rocq: `Vellvm.Syntax.AstLib`)

The definitions of `AstLib.v` that the extraction keeps (the file is named in `Extract.v`'s
`Separate Extraction`), ported in the source order: the deciders of equality of identifiers, the
order of `raw_id`s, `typ_rect'`, the tests on instructions and operators, and the source
locations of error messages. Proved with `Qed` and not ported: the induction principles in `Prop`
(`typ_ind`, `exp_ind_full`, `metadata_ind`, `exp_metadata_mut_ind`, `exp_ind`), `Name_inj`, and
`RawIDOrd`'s lemmas (`lt_trans`, `cmp_eq`, …).

Notes on the port:
* `RawIDOrd.lt` and `RawIDOrd.compare` are not ported: `lt` is defined with `String_as_OT.lt`, and
  `compare`'s proofs need `String_as_OT`'s lemmas (`cmp_lt`, `cmp_eq`, `cmp_antisym`), which
  `Stdlib/Structures/OrderedTypeEx.lean` does not have. Only `FMapAVL.Make(RawIDOrd)` uses
  `compare`; `RawIdMaps.RM` orders its `Std.TreeMap` by `RawIDOrd.cmp`, which `compare` follows.
* The functor applications `InstrID := Make_UDT(InstrIDDec)` and `Ident := Make_UDT(IdentDec)`
  are instantiated by hand (`Stdlib.Structures.Equalities`: `Make_UDT(M)` is `M` with `eq := @eq
  t`; its other members are proofs).
* `RawIDOrd.eq_dec` (`decide equality`) and the `Defined` lemmas `InstrIDDec.eq_dec`,
  `IdentDec.eq_dec` are ported with the deciders Rocq's tactics apply (`string_dec`, `rel_dec_p`,
  `~=?`), in the order of their case analysis. The instances of `~=?` (`eqv_dec_p`) are passed
  explicitly, those the extraction shows (`eqv_dec_p eq_dec_raw_id …`): Rocq's `Eqv` is a
  definitional class, whose `eqv` is the relation itself, while Lean's resolution does not see
  through the projection `Eqv.eqv` of an instance. The instances of this file are
  `@[reducible]`, so that resolution sees `eq_dec_int` as `RelDec_zeq` and `eq_dec_raw_id` as a
  `RelDec_from_dec`, whose correctness instances it then finds. `typ_rect'`, a lemma proved with `Qed` whose
  computational content the extraction keeps, is ported as a definition.
* Rocq's `++` on strings is right associative: the parentheses are written out.
-/

universe u

namespace Vellvm.Syntax.AstLib

open Vellvm.Syntax.LLVMAst Vellvm.Utils.StringUtil

/-! ## Equalities -/

/-- Rocq: `eq_dec_int := Data.Z.RelDec_zeq`. -/
@[reducible] instance eq_dec_int : RelDec int_ast (@Eq int_ast) := RelDec_zeq

/-- Rocq: `eqv_int`. -/
@[reducible] instance eqv_int : Eqv int_ast := ⟨@Eq int_ast⟩

-- The order of `raw_id`s: `Anon < Name < Raw` (Rocq: `Module RawIDOrd <: UsualOrderedType`).
namespace RawIDOrd

/-- Rocq: `RawIDOrd.t`. -/
abbrev t : Type := raw_id

/-- Rocq: `RawIDOrd.eq`. -/
def eq : t → t → Prop := @Eq t

/-- Rocq: `RawIDOrd.cmp`. -/
def cmp (x y : t) : comparison :=
  match x, y with
  | Anon n1, Anon n2 =>
    Z.compare n1 n2
  | Anon _, Name _ => .Lt
  | Anon _, Raw _ => .Lt
  | Name _, Anon _ => .Gt
  | Name s1, Name s2 =>
    String_as_OT.cmp s1 s2
  | Name _, Raw _ => .Lt
  | Raw _, Anon _ => .Gt
  | Raw _, Name _ => .Gt
  | Raw n1, Raw n2 =>
    Z.compare n1 n2

/-- Rocq: `RawIDOrd.eq_dec` (`decide equality`, with `string_dec` and `rel_dec_p`). -/
def eq_dec (x y : t) : Decidable (x = y) :=
  match x, y with
  | Name s, Name s0 =>
    match string.string_dec s s0 with
    | isTrue h => isTrue (h ▸ rfl)
    | isFalse h => isFalse (fun e => h (raw_id.Name.inj e))
  | Anon n, Anon n0 =>
    match @rel_dec_p int_ast (@Eq int_ast) eq_dec_int _ n n0 with
    | isTrue h => isTrue (h ▸ rfl)
    | isFalse h => isFalse (fun e => h (raw_id.Anon.inj e))
  | Raw n, Raw n0 =>
    match @rel_dec_p int_ast (@Eq int_ast) eq_dec_int _ n n0 with
    | isTrue h => isTrue (h ▸ rfl)
    | isFalse h => isFalse (fun e => h (raw_id.Raw.inj e))
  | Name _, Anon _ | Name _, Raw _ | Anon _, Name _ | Anon _, Raw _ | Raw _, Name _
  | Raw _, Anon _ => isFalse nofun

end RawIDOrd

/-- Rocq: `eq_dec_raw_id`. -/
@[reducible] instance eq_dec_raw_id : RelDec raw_id (@Eq raw_id) :=
  RelDec_from_dec (@Eq raw_id) RawIDOrd.eq_dec

/-- Rocq: `eqv_raw_id`. -/
@[reducible] instance eqv_raw_id : Eqv raw_id := ⟨@Eq raw_id⟩

-- Rocq: `Module InstrIDDec <: MiniDecidableType`.
namespace InstrIDDec

/-- Rocq: `InstrIDDec.t`. -/
abbrev t : Type := instr_id

/-- Rocq: `InstrIDDec.eq_dec` (`Defined`, by cases and `~=?`). -/
def eq_dec (x y : instr_id) : Decidable (x = y) :=
  match x, y with
  | IId xn, IId yn =>
    match @eqv_dec_p raw_id eqv_raw_id eq_dec_raw_id RelDec_Correct_eq_typ xn yn with
    | isTrue e => isTrue ((e : xn = yn) ▸ rfl)
    | isFalse n => isFalse (fun H => n (instr_id.IId.inj H))
  | IId _, IVoid _ => isFalse nofun
  | IVoid _, IId _ => isFalse nofun
  | IVoid xn, IVoid yn =>
    match @eqv_dec_p int_ast eqv_int eq_dec_int RelDec_Correct_zeq xn yn with
    | isTrue e => isTrue ((e : xn = yn) ▸ rfl)
    | isFalse n => isFalse (fun H => n (instr_id.IVoid.inj H))

end InstrIDDec

-- Rocq: `Module InstrID := Make_UDT(InstrIDDec)`, instantiated by hand.
namespace InstrID

/-- Rocq: `InstrID.t`. -/
abbrev t : Type := InstrIDDec.t

/-- Rocq: `InstrID.eq` (from `HasUsualEq`). -/
def eq : t → t → Prop := @Eq t

/-- Rocq: `InstrID.eq_dec`. -/
def eq_dec : (x y : t) → Decidable (x = y) := InstrIDDec.eq_dec

end InstrID

/-- Rocq: `eq_dec_instr_id`. -/
@[reducible] instance eq_dec_instr_id : RelDec instr_id (@Eq instr_id) :=
  RelDec_from_dec (@Eq instr_id) InstrID.eq_dec

/-- Rocq: `eqv_instr_id`. -/
@[reducible] instance eqv_instr_id : Eqv instr_id := ⟨@Eq instr_id⟩

-- Rocq: `Module IdentDec <: MiniDecidableType`.
namespace IdentDec

/-- Rocq: `IdentDec.t`. -/
abbrev t : Type := ident

/-- Rocq: `IdentDec.eq_dec` (`Defined`, by cases and `~=?`). -/
def eq_dec (x y : ident) : Decidable (x = y) :=
  match x, y with
  | ID_Global xn, ID_Global yn =>
    match @eqv_dec_p raw_id eqv_raw_id eq_dec_raw_id RelDec_Correct_eq_typ xn yn with
    | isTrue e => isTrue ((e : xn = yn) ▸ rfl)
    | isFalse n => isFalse (fun H => n (ident.ID_Global.inj H))
  | ID_Global _, ID_Local _ => isFalse nofun
  | ID_Local _, ID_Global _ => isFalse nofun
  | ID_Local xn, ID_Local yn =>
    match @eqv_dec_p raw_id eqv_raw_id eq_dec_raw_id RelDec_Correct_eq_typ xn yn with
    | isTrue e => isTrue ((e : xn = yn) ▸ rfl)
    | isFalse n => isFalse (fun H => n (ident.ID_Local.inj H))

end IdentDec

-- Rocq: `Module Ident := Make_UDT(IdentDec)`, instantiated by hand.
namespace Ident

/-- Rocq: `Ident.t`. -/
abbrev t : Type := IdentDec.t

/-- Rocq: `Ident.eq` (from `HasUsualEq`). -/
def eq : t → t → Prop := @Eq t

/-- Rocq: `Ident.eq_dec`. -/
def eq_dec : (x y : t) → Decidable (x = y) := IdentDec.eq_dec

end Ident

/-- Rocq: `eq_dec_ident`. -/
@[reducible] instance eq_dec_ident : RelDec ident (@Eq ident) :=
  RelDec_from_dec (@Eq ident) Ident.eq_dec

/-- Rocq: `eqv_ident`. -/
@[reducible] instance eqv_ident : Eqv ident := ⟨@Eq ident⟩

/-! ## Induction principles -/

section TypRect

variable (P : typ → Sort u)
  (IH_I : ∀ sz, P (TYPE_I sz))
  (IH_B : ∀ sz, P (TYPE_B sz))
  (IH_Iptr : P TYPE_Iptr)
  (IH_Pointer : ∀ t, P t → P (TYPE_Pointer (some t)))
  (IH_Opaque_Pointer : P (TYPE_Pointer none))
  (IH_Void : P TYPE_Void)
  (IH_FP : ∀ fp, P (TYPE_FP fp))
  (IH_Label : P TYPE_Label)
  (IH_Token : P TYPE_Token)
  (IH_Metadata : P TYPE_Metadata)
  (IH_X86_mmx : P TYPE_X86_mmx)
  (IH_Array : ∀ sz t, P t → P (TYPE_Array sz t))
  (IH_Function : ∀ ret args varargs, P ret →
    (∀ u : typ, (P u → typ → P u) → List typ → P u → P u) → P (TYPE_Function ret args varargs))
  (IH_Struct : ∀ fields,
    (∀ u : typ, (P u → typ → P u) → List typ → P u → P u) → P (TYPE_Struct fields))
  (IH_Packed_struct : ∀ fields,
    (∀ u : typ, (P u → typ → P u) → List typ → P u → P u) → P (TYPE_Packed_struct fields))
  (IH_Opaque : P TYPE_Opaque)
  (IH_Vector : ∀ sz t, P t → P (TYPE_Vector sz t))
  (IH_Identified : ∀ id, P (TYPE_Identified id))

/-- Rocq: `typ_rect'` (a lemma proved with `Qed`, by `fix IH 1; destruct t`; its computational
content, which the extraction keeps). The argument of `IH_Function`, `IH_Struct` and
`IH_Packed_struct` applies its `f` to the first element of the list, if any. -/
def typ_rect' (t : typ) : P t :=
  match t with
  | TYPE_I sz => IH_I sz
  | TYPE_B sz => IH_B sz
  | TYPE_Iptr => IH_Iptr
  | TYPE_Pointer (some t) => IH_Pointer t (typ_rect' t)
  | TYPE_Pointer none => IH_Opaque_Pointer
  | TYPE_Void => IH_Void
  | TYPE_FP fp => IH_FP fp
  | TYPE_Label => IH_Label
  | TYPE_Token => IH_Token
  | TYPE_Metadata => IH_Metadata
  | TYPE_X86_mmx => IH_X86_mmx
  | TYPE_Array sz t => IH_Array sz t (typ_rect' t)
  | TYPE_Function ret args varargs =>
    IH_Function ret args varargs (typ_rect' ret)
      (fun _ f _ «def» => match args with | [] => «def» | x :: _ => f «def» x)
  | TYPE_Struct fields =>
    IH_Struct fields (fun _ f _ «def» => match fields with | [] => «def» | x :: _ => f «def» x)
  | TYPE_Packed_struct fields =>
    IH_Packed_struct fields (fun _ f _ «def» => match fields with | [] => «def» | x :: _ => f «def» x)
  | TYPE_Opaque => IH_Opaque
  | TYPE_Vector sz t => IH_Vector sz t (typ_rect' t)
  | TYPE_Identified id => IH_Identified id

end TypRect

/-! ## Tests on instructions and operators -/

/-- Whether a type is `void` or a function type returning `void`; the parser gives a call to such
a function a void id (Rocq: `is_void_typ`). -/
def is_void_typ (t : typ) : Bool :=
  match t with
  | TYPE_Void => true
  | TYPE_Function TYPE_Void _ _ => true
  | _ => false

/-- Rocq: `is_void_instr`. -/
def is_void_instr (i : instr typ) : Bool :=
  match i with
  | INSTR_Comment _ => true
  | INSTR_Call (t, _) _ _ _ => is_void_typ t
  | INSTR_Fence _ _ => true
  | INSTR_Store _ _ _ => true
  | _ => false

/-- Whether the operation can trigger UB by a division by 0 (Rocq: `iop_is_div`). -/
def iop_is_div (iop : ibinop) : Bool :=
  match iop with
  | UDiv _ => true
  | SDiv _ => true
  | URem => true
  | SRem => true
  | _ => false

/-- Rocq: `iop_is_signed`. -/
def iop_is_signed (iop : ibinop) : Bool :=
  match iop with
  | SDiv _ => true
  | SRem => true
  | _ => false

/-- Rocq: `iop_is_shift`. -/
def iop_is_shift (iop : ibinop) : Bool :=
  match iop with
  | Shl _ _ => true
  | LShr _ => true
  | AShr _ => true
  | _ => false

/-- Whether the operation can trigger UB by a division by 0 (Rocq: `fop_is_div`). -/
def fop_is_div (fop : fbinop) : Bool :=
  match fop with
  | FDiv => true
  | FRem => true
  | _ => false

/-! ## Source locations of error messages

The parser attaches a `METADATA_File_info` to every instruction. -/

/-- Rocq: `is_METADATA_File_info`. -/
def is_METADATA_File_info {T : Type} (m : metadata T) : Option file_info :=
  match m with
  | METADATA_File_info f => some f
  | _ => none

/-- The first source location of a list of metadata (Rocq: `get_file_info`). -/
def get_file_info {T : Type} (l : List (metadata T)) : Option file_info :=
  match l with
  | [] => none
  | m :: rest =>
    match is_METADATA_File_info m with
    | some f => some f
    | none => get_file_info rest

/-- Rocq: `no_loc_string`. -/
def no_loc_string : string := string% "[??:??.??-??.??]"

/-- `[file:line.col-line.col]` (Rocq: `location_string`). -/
def location_string (fo : Option file_info) : string :=
  match fo with
  | none => no_loc_string
  | some f =>
    string% "[" ++ (f.filename ++ (string% ":" ++ (Show.show f.start_line ++ (string% "." ++
      (Show.show f.start_col ++ (string% "-" ++ (Show.show f.end_line ++ (string% "." ++
      (Show.show f.end_col ++ string% "]")))))))))

/-- Rocq: `location_error_string`. -/
def location_error_string {T : Type} (l : List (metadata T)) : string :=
  location_string (get_file_info l)

end Vellvm.Syntax.AstLib
