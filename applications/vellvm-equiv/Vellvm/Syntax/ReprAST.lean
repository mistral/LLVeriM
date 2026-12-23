/- SPDX-License-Identifier: MIT
This file is a Lean 4 translation of part of Vellvm (commit 7f0610c), copyright the Vellvm
developers, distributed under the MIT licence (LICENSES/Vellvm-MIT.md). The translation, by Mistral
AI (2026), is distributed under the same licence. THIRD-PARTY.md lists the sources and the changes. -/
import Vellvm.Syntax.LLVMAst
import Vellvm.Syntax.ShowAST
import Vellvm.Syntax.DynamicTypes
import Vellvm.Utils

/-!
# Printing the AST as Rocq terms (Rocq: `Vellvm.Syntax.ReprAST`)

`Repr` instances that print Vellvm's AST as a Rocq term, to be read back into Rocq: `repr_typ`,
`repr_exp`, `repr_tle`, `repr_dtyp`, …. `vellvm -print-ast` prints a program with `repr_tle`
(`ml/libvellvm/ast_printer.ml`), and the interpreter prints dynamic types in its messages with
`repr_dtyp`.

Ported literally, in the source order: every definition of `ReprAST.v` is in the closure,
including its slips, which are Vellvm's: `CC_Cc n` is printed `CC_Cc cc`, without `n` (line 635);
`OP_InsertElement` and `OP_InsertValue` are printed with the names of `OP_ExtractElement` and
`OP_ExtractValue`; `FNATTR_Vscale_range` as `FNATTR_Denormal_fp_math32`; `reprTailcall` is
`ShowAST.show_tailcall`; several printers omit a space or the parentheses.

Notes on the port:
* `Repr` and its method `repr` keep Rocq's names: inside this namespace they shadow Lean's `Repr`
  and `repr`; outside, write `ReprAST.repr` (with the namespace open, `repr` is ambiguous).
* Strings are byte-identical to Rocq's: Rocq's `""` in a string literal is `\"` here, and the
  string of `TYPE_Function` breaks the line (`")\n        ["`). Rocq's `++` on strings is right
  associative: its parentheses are written out.
* `repr_exp` and `repr_metadata` recurse through lists of the AST, which is well-founded on
  `sizeOf` here; their local function `texp` is a `where` function in the same recursion.
* Instances. Rocq resolves `repr` by the costs of the instances (lowest first, then the most
  recent); Lean by priority, then the most specific pattern. All the `Repr` instances are here,
  with Lean's default priority, and the more specific pattern is also the lower cost: Lean
  resolves every `repr` as Rocq does (`ml/extracted/ReprAST.ml`). `reprInt` and `reprN` show
  with `showZ` and `showN`, as Rocq does: they name them, since after `ShowAST`, Lean would try
  `DShowShow` first (see `ShowAST`'s notes; the string is the same).
-/

set_option linter.unusedVariables false

universe u

namespace Vellvm.Syntax.ReprAST

open Vellvm.Syntax.LLVMAst Vellvm.Syntax.ShowAST Vellvm.Syntax.DynamicTypes Vellvm.Utils.StringUtil

/-- The Rocq representation of a structure (Rocq: `Repr`). -/
class Repr (A : Type u) where
  repr : A → string

export Repr (repr)

/-! ## Rocq: `Section ReprInstances` -/

/-- Rocq: `reprList`. -/
instance reprList {A : Type u} [Repr A] : Repr (List A) where
  repr l := (string% "[" ++ (contents repr l ++ string% "]"))

/-- Rocq: `reprInt` (`show` is `showZ`). -/
instance reprInt : Repr LLVMAst.int_ast where
  repr i := (string% "(" ++ (Show.show (self := showZ) i ++ string% ")%Z"))

/-- Rocq: `reprBool`. -/
instance reprBool : Repr Bool where
  repr := Show.show

/-- Rocq: `reprUnit`. -/
instance reprUnit : Repr Unit where
  repr u := string% "tt"

/-- Rocq: `reprString`. -/
instance reprString : Repr string where
  repr s := (string% "" ++ (Show.show s ++ string% ""))

/-- Rocq: `repr_raw_id`. -/
def repr_raw_id (rid : raw_id) : string :=
  match rid with
  | Name s => string% "(Name " ++ (repr s ++ string% ")")
  | Anon i => string% "(Anon " ++ (repr i ++ string% ")")
  | Raw i  => string% "(Raw " ++ (repr i ++ string% ")")

/-- Rocq: `reprRawId`. -/
instance reprRawId : Repr raw_id where
  repr := repr_raw_id

/-- Rocq: `repr_ident`. -/
def repr_ident (i : ident) : string :=
  match i with
  | ID_Global r => string% "(ID_Global " ++ (repr r ++ string% ")")
  | ID_Local r  => string% "(ID_Local " ++ (repr r ++ string% ")")

/-- Rocq: `reprIdent`. -/
instance reprIdent : Repr ident where
  repr := repr_ident

/-- Rocq: `reprN` (`show` is `showN`). -/
instance reprN : Repr N where
  repr := Show.show (self := showN)

/-- Rocq: `reprPos`. -/
instance reprPos : Repr positive where
  repr := Show.show

/-- Rocq: `repr_file_info`. -/
def repr_file_info (f : file_info) : string :=
  string% "(mk_file_info " ++ (string% "\"" ++ (f.filename ++ (string% "\" "
                   ++ ((repr f.start_line) ++ (string% " "
                   ++ ((repr f.start_col)  ++ (string% " "
                   ++ ((repr f.end_line) ++ (string% " "
                   ++ ((repr f.end_col) ++ string% ")"))))))))))

/-- Rocq: `reprFile_info`. -/
instance reprFile_info : Repr file_info where
  repr := repr_file_info

/-- Rocq: `repr_fp_variant`. -/
def repr_fp_variant (fp : floating_point_variant) : string :=
  match fp with
  | FP_half => string% "FP_half"
  | FP_bfloat => string% "FP_bfloat"
  | FP_float  => string% "FP_float"
  | FP_double => string% "FP_double"
  | FP_fp128 => string% "FP_fp128"
  | FP_x86_fp80 => string% "FP_x86_fp80"
  | FP_ppc_fp128 => string% "FP_ppc_fp128"

/-- Rocq: `repr_floating_point_variant`. -/
instance repr_floating_point_variant : Repr floating_point_variant where
  repr := repr_fp_variant

/-- Rocq: `repr_dtyp_base`. -/
def repr_dtyp_base (t : dtyp_base) : string :=
  match t with
  | DTYPE_I sz => string% "(DTYPE_I " ++ (repr sz ++ string% ")")
  | DTYPE_Iptr => string% "DTYPE_Iptr"
  | DTYPE_Pointer => string% "DTYPE_Pointer"
  | DTYPE_Void => string% "DTYPE_Void"
  | DTYPE_FP fp => string% "(DTYPE_FP " ++ (repr fp ++ string% ")")
  | DTYPE_Label => string% "DTYPE_Label"
  | DTYPE_Token => string% "DTYPE_Token"
  | DTYPE_Metadata => string% "DTYPE_Metadata"
  | DTYPE_X86_mmx => string% "DTYPE_X86_mmx"
  | DTYPE_Opaque => string% "DTYPE_Opaque"
  | DTYPE_B sz => string% "(DTYPE_B " ++ (repr sz ++ string% ")")

/-- Rocq: `repr_dtyp_base_Repr`. -/
instance repr_dtyp_base_Repr : Repr dtyp_base where
  repr := repr_dtyp_base

/-- Rocq: `repr_dtyp`. -/
def repr_dtyp (t : dtyp) : string :=
  match t with
  | DTYPE_Base t => string% "(DTYPE_Base (" ++ (repr t ++ string% "))")
  | DTYPE_Struct p fields =>
      string% "(DTYPE_Struct " ++ (repr p ++ (string% " [" ++
        ((contents id (List.map repr_dtyp fields)) ++ string% "])")))
  | DTYPE_Array v sz t =>
      string% "(DTYPE_Array " ++ (repr v ++ (string% " (" ++ (repr sz ++ (string% ") (" ++
        (repr_dtyp t ++ string% "))")))))
termination_by sizeOf t
decreasing_by
  all_goals
    simp_wf <;> first
      | omega
      | (have := List.sizeOf_lt_of_mem ‹_ ∈ _›; omega)

/-- Rocq: `repr_typ`. -/
def repr_typ (t : typ) : string :=
  match t with
  | TYPE_I sz                 => string% "(TYPE_I " ++ (repr sz ++ string% ")")
  | TYPE_B sz                 => string% "(TYPE_B " ++ (repr sz ++ string% ")")
  | TYPE_Iptr                 => string% "TYPE_Iptr"
  | TYPE_Pointer (some t)     => string% "(TYPE_Pointer (Some " ++ (repr_typ t ++ string% "))")
  | TYPE_Pointer none         => string% "(TYPE_Pointer None)"
  | TYPE_Void                 => string% "TYPE_Void"
  | TYPE_FP fp                => string% "(TYPE_FP " ++ (repr fp ++ string% ")")
  | TYPE_Label                => string% "TYPE_Label"
  | TYPE_Token                => string% "TYPE_Token"
  | TYPE_Metadata             => string% "TYPE_Metadata"
  | TYPE_X86_mmx              => string% "TYPE_X86_mmx"
  | TYPE_Array sz t           =>
      string% "(TYPE_Array (" ++ (repr sz ++ (string% ") (" ++ (repr_typ t ++ string% "))")))
  | TYPE_Function ret args varargs
    => string% "(TYPE_Function (" ++ (repr_typ ret ++ (string% ")\n        [" ++
         ((contents id (List.map repr_typ args)) ++ (string% "]"
         ++ (string% " " ++ ((if varargs then string% "true" else string% "false") ++
           string% ")"))))))
  | TYPE_Struct fields        =>
      string% "(TYPE_Struct [" ++ ((contents id (List.map repr_typ fields)) ++ string% "])")
  | TYPE_Packed_struct fields =>
      string% "(TYPE_Packed_struct [" ++ ((contents id (List.map repr_typ fields)) ++ string% "])")
  | TYPE_Opaque               => string% "TYPE_Opaque"
  | TYPE_Vector sz t          =>
      string% "(TYPE_Vector (" ++ (repr sz ++ (string% ") (" ++ (repr_typ t ++ string% "))")))
  | TYPE_Identified id        => string% "(TYPE_Identified " ++ (repr id ++ string% ")")
termination_by sizeOf t
decreasing_by
  all_goals
    simp_wf <;> first
      | omega
      | (have := List.sizeOf_lt_of_mem ‹_ ∈ _›; omega)

/-- Rocq: `reprTyp`. -/
instance reprTyp : Repr typ where
  repr := repr_typ

/-- Rocq: `repr_ibinop`. -/
def repr_ibinop (iop : ibinop) : string :=
  match iop with
  -- TODO print flags
  | ibinop.Add a b => string% "(LLVMAst.Add " ++ (repr a ++ (string% " " ++ (repr b ++ string% ")")))
  | ibinop.Sub a b => string% "(Sub " ++ (repr a ++ (string% " " ++ (repr b ++ string% ")")))
  | ibinop.Mul a b => string% "(Mul " ++ (repr a ++ (string% " " ++ (repr b ++ string% ")")))
  | Shl a b => string% "(Shl " ++ (repr a ++ (string% " " ++ (repr b ++ string% ")")))
  | UDiv f  => string% "(UDiv " ++ (repr f ++ string% ")")
  | SDiv f  => string% "(SDiv " ++ (repr f ++ string% ")")
  | LShr f  => string% "(LShr " ++ (repr f ++ string% ")")
  | AShr f  => string% "(AShr " ++ (repr f ++ string% ")")
  | URem    => string% "URem"
  | SRem    => string% "SRem"
  | ibinop.And     => string% "And"
  | ibinop.Or dj   => string% "(Or " ++ (repr dj ++ string% ")")
  | Xor     => string% "Xor"

/-- Rocq: `reprIBinop`. -/
instance reprIBinop : Repr ibinop where
  repr := repr_ibinop

/-- Rocq: `repr_gep_flags`. -/
def repr_gep_flags (f : gep_flags) : string :=
  string% "(mk_gep_flags " ++ (repr (gep_inbounds f) ++ (string% " " ++ (repr (gep_nusw f) ++
    (string% " " ++ (repr (gep_nuw f) ++ string% ")")))))

/-- Rocq: `repr_icmp`. -/
def repr_icmp (cmp : icmp) : string :=
  match cmp with
  | icmp.Eq  => string% "Eq"
  | icmp.Ne  => string% "Ne"
  | Ugt => string% "Ugt"
  | Uge => string% "Uge"
  | Ult => string% "Ult"
  | Ule => string% "Ule"
  | Sgt => string% "Sgt"
  | Sge => string% "Sge"
  | Slt => string% "Slt"
  | Sle => string% "Sle"

/-- Rocq: `reprICmp`. -/
instance reprICmp : Repr icmp where
  repr := repr_icmp

/-- Rocq: `reprPair`. -/
instance reprPair {A B : Type u} [Repr A] [Repr B] : Repr (A × B) where
  repr p :=
    match p with
    | (a, b) => string% "(" ++ (repr a ++ (string% ", " ++ (repr b ++ string% ")")))

/-- Rocq: `repr_fast_math`. -/
def repr_fast_math (fm : fast_math) : string :=
  match fm with
  | Nnan => string% "Nnan"
  | Ninf => string% "Ninf"
  | Nsz => string% "Nsz"
  | Arcp => string% "Arcp"
  | Contract => string% "Contract"
  | Afn => string% "Afn"
  | Reassoc => string% "Reassoc"
  | Fast => string% "Fast"

/-- Rocq: `reprFastMath`. -/
instance reprFastMath : Repr fast_math where
  repr := repr_fast_math

/-- Rocq: `pair_repr`. -/
def pair_repr {A B : Type u} (fa : A → string) (fb : B → string) (ab : A × B) : string :=
  match ab with
  | (a, b) =>
    string% "(" ++ (fa a ++ (string% ", " ++ (fb b ++ string% ")")))

/-- Rocq: `repr_pure_conversion`. -/
def repr_pure_conversion (ct : pure_conversion) : string :=
  match ct with
  | Trunc a b => string% "(Trunc " ++ (repr a ++ (string% " " ++ (repr b ++ string% ")")))
  | Zext a => string% "(Zext " ++ (repr a ++ string% ")")
  | Sext => string% "Sext"
  | Fptrunc flags => string% "(Fptrunc " ++ (repr flags ++ string% ")")
  | Fpext flags => string% "(Fpext " ++ (repr flags ++ string% ")")
  | Uitofp a => string% "(Uitofp " ++ (repr a ++ string% ")")
  | Sitofp => string% "Sitofp"
  | Fptoui => string% "Fptoui"
  | Fptosi => string% "Fptosi"

/-- Rocq: `ReprPureConversion`. -/
instance ReprPureConversion : Repr pure_conversion where
  repr := repr_pure_conversion

/-- Rocq: `repr_impure_conversion`. -/
def repr_impure_conversion (ct : impure_conversion) : string :=
  match ct with
  | Inttoptr  => string% "Inttoptr "
  | Ptrtoint => string% "Ptrtoint"
  | Ptrtoaddr => string% "Ptrtoaddr"
  | Addrspacecast => string% "Addrspacecast"

/-- Rocq: `ReprImpureConversion`. -/
instance ReprImpureConversion : Repr impure_conversion where
  repr := repr_impure_conversion

/-- Rocq: `repr_conversion_type`. -/
def repr_conversion_type (ct : conversion_type) : string :=
  match ct with
  | CONV_Bitcast => string% "CONV_Bitcast"
  | CONV_Pure ct => string% "(CONV_Pure " ++ (repr ct ++ string% ")")
  | CONV_Impure ct => string% "(CONV_Impure " ++ (repr ct ++ string% ")")

/-- Rocq: `reprConversionType`. -/
instance reprConversionType : Repr conversion_type where
  repr := repr_conversion_type

/-- Rocq: `repr_fbinop`. -/
def repr_fbinop (f : fbinop) : string :=
  match f with
  | FAdd => string% "FAdd"
  | FSub => string% "FSub"
  | FMul => string% "FMul"
  | FDiv => string% "FDiv"
  | FRem => string% "FRem"

/-- Rocq: `reprFBinop`. -/
instance reprFBinop : Repr fbinop where
  repr := repr_fbinop

/-- Rocq: `repr_fcmp`. -/
def repr_fcmp (f : fcmp) : string :=
  match f with
  | FFalse => string% "FFalse"
  | FOeq => string% "FOeq"
  | FOgt => string% "FOgt"
  | FOge => string% "FOge"
  | FOlt => string% "FOlt"
  | FOle => string% "FOle"
  | FOne => string% "FOne"
  | FOrd => string% "FOrd"
  | FUno => string% "FUno"
  | FUeq => string% "FUeq"
  | FUgt => string% "FUgt"
  | FUge => string% "FUge"
  | FUlt => string% "FUlt"
  | FUle => string% "FUle"
  | FUne => string% "FUne"
  | FTrue => string% "FTrue"

/-- Rocq: `reprFCmp`. -/
instance reprFCmp : Repr fcmp where
  repr := repr_fcmp

/-- Rocq: `repr_Decimal_uint`. -/
def repr_Decimal_uint (u : Decimal.uint) : string :=
  match u with
  | Decimal.Nil => string% "Decimal.Nil"
  | Decimal.D0 u => string% "(Decimal.D0 " ++ (repr_Decimal_uint u ++ string% ")")
  | Decimal.D1 u => string% "(Decimal.D1 " ++ (repr_Decimal_uint u ++ string% ")")
  | Decimal.D2 u => string% "(Decimal.D2 " ++ (repr_Decimal_uint u ++ string% ")")
  | Decimal.D3 u => string% "(Decimal.D3 " ++ (repr_Decimal_uint u ++ string% ")")
  | Decimal.D4 u => string% "(Decimal.D4 " ++ (repr_Decimal_uint u ++ string% ")")
  | Decimal.D5 u => string% "(Decimal.D5 " ++ (repr_Decimal_uint u ++ string% ")")
  | Decimal.D6 u => string% "(Decimal.D6 " ++ (repr_Decimal_uint u ++ string% ")")
  | Decimal.D7 u => string% "(Decimal.D7 " ++ (repr_Decimal_uint u ++ string% ")")
  | Decimal.D8 u => string% "(Decimal.D8 " ++ (repr_Decimal_uint u ++ string% ")")
  | Decimal.D9 u => string% "(Decimal.D9 " ++ (repr_Decimal_uint u ++ string% ")")

/-- Rocq: `reprDecimalUINT`. -/
instance reprDecimalUINT : Repr Decimal.uint where
  repr := repr_Decimal_uint

/-- Rocq: `repr_Decimal_signed_int`. -/
def repr_Decimal_signed_int (d : Decimal.signed_int) : string :=
  match d with
  | Decimal.Pos u => string% "(Decimal.Pos " ++ (repr u ++ string% ")")
  | Decimal.Neg u => string% "(Decimal.Neg " ++ (repr u ++ string% ")")

/-- Rocq: `reprDecimalSignedInt`. -/
instance reprDecimalSignedInt : Repr Decimal.signed_int where
  repr := repr_Decimal_signed_int

/-- Rocq: `repr_Decimal_decimal`. -/
def repr_Decimal_decimal (d : Decimal.decimal) : string :=
  match d with
  | Decimal.decimal.Decimal i f =>
      string% "(Decimal.Decimal " ++ (repr i ++ (string% " " ++ (repr f ++ string% ")")))
  | Decimal.decimal.DecimalExp i f e =>
      string% "(Decimal.DecimalExp " ++ (repr i ++ (string% " " ++ (repr f ++ (string% " " ++
        (repr e ++ string% ")")))))

/-- Rocq: `reprDecimalDecimal`. -/
instance reprDecimalDecimal : Repr Decimal.decimal where
  repr := repr_Decimal_decimal

/-- Rocq: `repr_Hexadecimal_uint`. -/
def repr_Hexadecimal_uint (u : Hexadecimal.uint) : string :=
  match u with
  | Hexadecimal.Nil => string% "Hexadecimal.Nil"
  | Hexadecimal.D0 u => string% "(Hexadecimal.D0 " ++ (repr_Hexadecimal_uint u ++ string% ")")
  | Hexadecimal.D1 u => string% "(Hexadecimal.D1 " ++ (repr_Hexadecimal_uint u ++ string% ")")
  | Hexadecimal.D2 u => string% "(Hexadecimal.D2 " ++ (repr_Hexadecimal_uint u ++ string% ")")
  | Hexadecimal.D3 u => string% "(Hexadecimal.D3 " ++ (repr_Hexadecimal_uint u ++ string% ")")
  | Hexadecimal.D4 u => string% "(Hexadecimal.D4 " ++ (repr_Hexadecimal_uint u ++ string% ")")
  | Hexadecimal.D5 u => string% "(Hexadecimal.D5 " ++ (repr_Hexadecimal_uint u ++ string% ")")
  | Hexadecimal.D6 u => string% "(Hexadecimal.D6 " ++ (repr_Hexadecimal_uint u ++ string% ")")
  | Hexadecimal.D7 u => string% "(Hexadecimal.D7 " ++ (repr_Hexadecimal_uint u ++ string% ")")
  | Hexadecimal.D8 u => string% "(Hexadecimal.D8 " ++ (repr_Hexadecimal_uint u ++ string% ")")
  | Hexadecimal.D9 u => string% "(Hexadecimal.D9 " ++ (repr_Hexadecimal_uint u ++ string% ")")
  | Hexadecimal.Da u => string% "(Hexadecimal.Da " ++ (repr_Hexadecimal_uint u ++ string% ")")
  | Hexadecimal.Db u => string% "(Hexadecimal.Db " ++ (repr_Hexadecimal_uint u ++ string% ")")
  | Hexadecimal.Dc u => string% "(Hexadecimal.Dc " ++ (repr_Hexadecimal_uint u ++ string% ")")
  | Hexadecimal.Dd u => string% "(Hexadecimal.Dd " ++ (repr_Hexadecimal_uint u ++ string% ")")
  | Hexadecimal.De u => string% "(Hexadecimal.De " ++ (repr_Hexadecimal_uint u ++ string% ")")
  | Hexadecimal.Df u => string% "(Hexadecimal.Df " ++ (repr_Hexadecimal_uint u ++ string% ")")

/-- Rocq: `reprHexadecimalUINT`. -/
instance reprHexadecimalUINT : Repr Hexadecimal.uint where
  repr := repr_Hexadecimal_uint

/-- Rocq: `repr_Hexadecimal_signed_int`. -/
def repr_Hexadecimal_signed_int (d : Hexadecimal.signed_int) : string :=
  match d with
  | Hexadecimal.Pos u => string% "(Hexadecimal.Pos " ++ (repr u ++ string% ")")
  | Hexadecimal.Neg u => string% "(Hexadecimal.Neg " ++ (repr u ++ string% ")")

/-- Rocq: `reprHexadecimalSignedInt`. -/
instance reprHexadecimalSignedInt : Repr Hexadecimal.signed_int where
  repr := repr_Hexadecimal_signed_int

/-- Rocq: `repr_Number_signed_int`. -/
def repr_Number_signed_int (n : Number.signed_int) : string :=
  match n with
  | Number.IntDecimal i => string% "(Number.IntDecimal " ++ (repr i ++ string% ")")
  | Number.IntHexadecimal i => string% "(Number.IntHexadecimal " ++ (repr i ++ string% ")")

/-- Rocq: `reprNumberSignedInt`. -/
instance reprNumberSignedInt : Repr Number.signed_int where
  repr := repr_Number_signed_int

/-- Rocq: `repr_int_syntax`. -/
def repr_int_syntax (n : int_syntax) : string := repr_Number_signed_int n

/-- Rocq: `reprIntSyntax`. -/
instance reprIntSyntax : Repr int_syntax where
  repr := repr_int_syntax

/-- Rocq: `repr_float_hex_type`. -/
def repr_float_hex_type (fp : float_hex_type) : string :=
  match fp with
  | FH_X => string% "FH_X"
  | FH_K => string% "FH_K"
  | FH_L => string% "FH_L"
  | FH_M => string% "FH_M"
  | FH_H => string% "FH_H"
  | FH_R => string% "FH_R"

/-- Rocq: `reprFloatHexType`. -/
instance reprFloatHexType : Repr float_hex_type where
  repr := repr_float_hex_type

/-- Rocq: `repr_float_syntax`. -/
def repr_float_syntax (f : float_syntax) : string :=
  match f with
  | FS_decimal d => string% "(FS_decimal " ++ (repr d ++ string% ")")
  | FS_hex t u => string% "(FS_hex " ++ (repr t ++ (string% " " ++ (repr u ++ string% ")")))

/-- Rocq: `reprFloatSyntax`. -/
instance reprFloatSyntax : Repr float_syntax where
  repr := repr_float_syntax

mutual

/-- Rocq: `repr_exp`. -/
def repr_exp (v : exp typ) : string :=
  match v with
  | EXP_Ident id => string% "(EXP_Ident " ++ (repr id ++ string% ")")
  | EXP_Integer x => string% "(EXP_Integer " ++ (repr x ++ string% ")")
  | EXP_Float f  => string% "(EXP_Float " ++ (repr f ++ string% ")")
  | EXP_Bool b => string% "(EXP_Bool " ++ (repr b ++ string% ")")
  | EXP_Null => string% "EXP_Null"
  | EXP_Zero_initializer => string% "EXP_Zero_initializer"
  | EXP_Cstring s => string% "(EXP_Cstring [" ++ ((contents id (List.map texp s)) ++ string% "])")
  | EXP_Undef => string% "EXP_Undef"
  | EXP_Poison => string% "EXP_Poison"
  | EXP_Struct fields =>
      string% "(EXP_Struct [" ++ ((contents id (List.map texp fields)) ++ string% "])")
  | EXP_Packed_struct fields =>
      string% "(EXP_Packed_struct [" ++ ((contents id (List.map texp fields)) ++ string% "])")
  | EXP_Array fields => string% "(EXP_Array [" ++ ((contents id (List.map texp fields)) ++ string% "])")
  | EXP_Vector fields => string% "(EXP_vector [" ++ ((contents id (List.map texp fields)) ++ string% "])")
  | OP_IBinop iop t v1 v2 =>
    string% "(OP_IBinop " ++ (repr iop ++ (string% " " ++ (repr t ++ (string% " " ++ (repr_exp v1 ++
      (string% " " ++ (repr_exp v2 ++ string% ")")))))))
  | OP_ICmp s cmp t v1 v2 =>
      string% "(OP_ICmp " ++ (repr s ++ (string% " " ++ (repr cmp ++ (string% " " ++ (repr t ++
        (string% " " ++ (repr_exp v1 ++ (string% " " ++ (repr_exp v2 ++ string% ")")))))))))
  | OP_FBinop fop fm t v1 v2 =>
      string% "(OP_FBinop " ++ (repr fop ++ (string% " [" ++ ((contents id (List.map repr_fast_math fm)) ++
                    (string% "] " ++ (repr t ++ (string% " " ++ (repr_exp v1 ++ (string% " " ++
                      (repr_exp v2 ++ string% ")")))))))))
  | OP_Fneg fm v =>
      string% "(OP_Fneg [" ++ ((contents id (List.map repr_fast_math fm)) ++ (string% "] " ++
        (texp v ++ string% ")")))
  | OP_FCmp cmp fm t v1 v2 =>
      string% "(OP_FCmp " ++ (repr cmp ++ (string% " [" ++ ((contents id (List.map repr_fast_math fm)) ++
                  (string% "] " ++ (repr t ++ (string% " " ++ (repr_exp v1 ++ (string% " " ++
                    (repr_exp v2 ++ string% ")")))))))))
  | OP_Conversion c «from» v «to» =>
      string% "(OP_Conversion " ++ (repr c ++ (string% " " ++ (repr «from» ++ (string% " " ++
        (repr_exp v ++ (string% " " ++ (repr «to» ++ string% ")")))))))
  | OP_GetElementPtr flags t ptrval idxs =>
      string% "(OP_GetElementPtr " ++ (repr_gep_flags flags ++ (string% " " ++ (repr t ++
                           (string% "(" ++ (texp ptrval ++  (string% ") ["
                           ++ ((contents id (List.map texp idxs)) ++ string% "])")))))))
  | OP_ExtractElement v i =>
      string% "(OP_ExtractElement " ++ (texp v ++ (string% " " ++ (texp i ++ string% ")")))
  | OP_InsertElement v e i =>
      string% "(OP_ExtractElement " ++ (texp v ++ (string% " " ++ (texp e ++ (string% " " ++
        (texp i ++ string% ")")))))
  | OP_ShuffleVector v1 v2 mask =>
      string% "(OP_ShuffleVector " ++ (texp v1 ++ (string% " " ++ (texp v2 ++ (string% " " ++
        (texp mask ++ string% ")")))))
  | OP_ExtractValue v idxs =>
      string% "(OP_ExtractValue " ++ (texp v ++ (string% " [" ++
        ((contents id (List.map Show.show idxs)) ++ string% "])")))
  | OP_InsertValue v e idxs =>
      string% "(OP_ExtractValue " ++ (texp v ++ (string% " " ++ (texp e ++ (string% " [" ++
        ((contents id (List.map Show.show idxs)) ++ string% "])")))))
  | OP_Select fm cnd v1 v2 =>
      string% "(OP_Select [" ++ ((contents id (List.map repr_fast_math fm)) ++
                   (string% "] " ++ (texp cnd ++ (string% " " ++ (texp v1 ++ (string% " " ++
                     (texp v2 ++ string% ")")))))))
  | OP_Freeze v =>
      string% "(OP_Freeze " ++ (texp v ++ string% ")")
  | EXP_Asm sideffect alignstack inteldialect unwind template operand_constraints =>
      string% "(EXP_Asm " ++
        ((repr sideffect) ++ (string% " " ++
        ((repr alignstack) ++ (string% " " ++
        ((repr inteldialect) ++ (string% " " ++
        ((repr unwind) ++ (string% " " ++
        (string% "\"" ++ (template ++ (string% "\" " ++
        (string% "\"" ++ (operand_constraints ++ string% "\")")))))))))))))
  | EXP_Metadata md =>
      string% "(EXP_Metadata " ++ (repr_metadata md ++ string% ")")
  | EXP_Splat elt =>
      string% "(EXP_splt " ++ (texp elt ++ string% ")")
  | EXP_BlockAddress fn blk =>
      string% "(EXP_BlockAddress " ++ (repr fn ++ (string% " " ++ (repr blk ++ string% ")")))
termination_by sizeOf v
decreasing_by
  all_goals
    simp_wf <;> first
      | omega
      | (have := List.sizeOf_lt_of_mem ‹_ ∈ _›; omega)
where
  /-- Rocq's local function `texp` of `repr_exp`. -/
  texp (te : (typ × exp typ)) : string :=
    let (t, e) := te; string% "(" ++ (repr_typ t ++ (string% ", " ++ (repr_exp e ++ string% ")")))
  termination_by sizeOf te
  decreasing_by all_goals (simp_wf; omega)

/-- Rocq: `repr_metadata`. -/
def repr_metadata (m : metadata typ) : string :=
  match m with
  | METADATA_Null => string% "METADATA_Null"
  | METADATA_Const tv => string% "(METADATA_Const " ++ (texp tv ++ string% ")")
  | METADATA_Id id => string% "(METADATA_Id " ++ (repr id ++ string% ")")
  | METADATA_Node mds =>
      string% "(METADATA_Node [" ++ ((contents id (List.map repr_metadata mds)) ++ string% "])")
  | METADATA_Pair md1 md2 =>
      string% "(METADATA_Pair " ++ ((repr_metadata md1) ++ (string% " " ++ ((repr_metadata md2) ++
        string% ")")))
  | METADATA_Debug s1 s2 =>
      string% "(METADATA_Debug " ++ (repr s1 ++ (string% ", " ++ (repr s2 ++ string% ")")))
  | METADATA_File_info f => string% "(METADATA_File_info " ++ ((repr f) ++ string% ")")
termination_by sizeOf m
decreasing_by
  all_goals
    simp_wf <;> first
      | omega
      | (have := List.sizeOf_lt_of_mem ‹_ ∈ _›; omega)
where
  /-- Rocq's local function `texp` of `repr_metadata`. -/
  texp (te : (typ × exp typ)) : string :=
    let (t, e) := te; string% "(" ++ (repr_typ t ++ (string% ", " ++ (repr_exp e ++ string% ")")))
  termination_by sizeOf te
  decreasing_by all_goals (simp_wf; omega)

end

/-- Rocq: `reprExp`. -/
instance reprExp : Repr (exp typ) where
  repr := repr_exp

/-- Rocq: `reprTExp`. -/
instance reprTExp : Repr (texp typ) where
  repr te :=
    match te with
    | (t, e) => string% "(" ++ (repr t ++ (string% ", " ++ (repr e ++ string% ")")))

/-- Rocq: `reprMetadata`. -/
instance reprMetadata : Repr (metadata typ) where
  repr := repr_metadata

/-- Rocq: `repr_opt`. -/
def repr_opt {A : Type u} [Repr A] (ma : Option A) : string :=
  match ma with
  | none   => string% "None"
  | some a => string% "(Some " ++ (repr a ++ string% ")")

/-- Rocq: `reprOption`. -/
instance reprOption {A : Type u} [Repr A] : Repr (Option A) where
  repr := repr_opt

/-- Rocq: `repr_param_attr`. -/
def repr_param_attr (pa : param_attr) : string :=
  match pa with
  | PARAMATTR_Zeroext => string% "PARAMATTR_Zeroext"
  | PARAMATTR_Signext => string% "PARAMATTR_Signext"
  | PARAMATTR_Inreg => string% "PARAMATTR_Inreg"
  | PARAMATTR_Byval t => string% "PARAMATTR_Byval " ++ repr t
  | PARAMATTR_Byref (t) => string% "PARAMATTR_Byref " ++ repr t
  | PARAMATTR_Preallocated (t) => string% "PARAMATTR_Preallocated " ++ repr t
  | PARAMATTR_Inalloca t => string% "PARAMATTR_Inalloca " ++ repr t
  | PARAMATTR_Sret t => string% "PARAMATTR_Sret " ++ repr t
  | PARAMATTR_Elementtype (t) => string% "PARAMATTR_Elementtype " ++ repr t
  | PARAMATTR_Align a => string% "(PARAMATTR_Align " ++ (repr a ++ string% ")")
  | PARAMATTR_Noalias => string% "PARAMATTR_Noalias"
  | PARAMATTR_Nocapture => string% "PARAMATTR_Nocapture"
  | PARAMATTR_Nofree => string% "PARAMATTR_Nofree"
  | PARAMATTR_Nest => string% "PARAMATTR_Nest"
  | PARAMATTR_Returned => string% "PARAMATTR_Returned"
  | PARAMATTR_Nonnull => string% "PARAMATTR_Nonnull"
  | PARAMATTR_Dereferenceable a => string% "(PARAMATTR_Dereferenceable " ++ (repr a ++ string% ")")
  | PARAMATTR_Dereferenceable_or_null (a) =>
      string% "(PARAMATTR_Dereferenceable_or_null " ++ (repr a ++ string% ")")
  | PARAMATTR_Swiftself =>  string% "PARAMATTR_Swiftself"
  | PARAMATTR_Swiftasync => string% "PARAMATTR_Swiftasync"
  | PARAMATTR_Swifterror => string% "PARAMATTR_Swifterror"
  | PARAMATTR_Immarg => string% "PARAMATTR_Immarg"
  | PARAMATTR_Noundef => string% "PARAMATTR_Noundef"
  | PARAMATTR_Nofpclass mask => string% "(PARAMATTR_Nofpclass " ++ (repr mask ++ string% ")")
  | PARAMATTR_Nofreeobj => string% "PARAMATTR_Nofreeobj"
  | PARAMATTR_Alignstack (a) => string% "PARAMATTR_Alignstack " ++ repr a
  | PARAMATTR_Allocalign =>  string% "PARAMATTR_Allocalign"
  | PARAMATTR_Allocptr => string% "PARAMATTR_Allocptr"
  | PARAMATTR_Readnone => string% "PARAMATTR_Readnone"
  | PARAMATTR_Readonly => string% "PARAMATTR_Readonly"
  | PARAMATTR_Writeonly => string% "PARAMATTR_Writeonly"
  | PARAMATTR_Writable => string% "PARAMATTR_Writable"
  | PARAMATTR_Dead_on_unwind => string% "PARAMATTR_Dead_on_unwind"
  | PARAMATTR_Dead_on_return size => string% "(PARAMATTR_Dead_on_return " ++ (repr size ++ string% ")")
  | PARAMATTR_Range t a b =>
      string% "(PARAMATTR_Range " ++ (repr t ++ (string% " " ++ (repr a ++ (string% " " ++
        (repr b ++ string% ")")))))
  | PARAMATTR_Initializes l => string% "(PARAMATTR_Initializes " ++ (repr l ++ string% ")")
  | PARAMATTR_Captures p => string% "(PARAMATTR_Captures " ++ (repr p ++ string% ")")

/-- Rocq: `reprParamAttr`. -/
instance reprParamAttr : Repr (param_attr) where
  repr := repr_param_attr

/-- Rocq: `repr_linkage`. -/
def repr_linkage (l : linkage) : string :=
  match l with
  | LINKAGE_Private => string% "LINKAGE_Private"
  | LINKAGE_Internal => string% "LINKAGE_Internal"
  | LINKAGE_Available_externally => string% "LINKAGE_Available_externally"
  | LINKAGE_Linkonce => string% "LINKAGE_Linkonce"
  | LINKAGE_Weak => string% "LINKAGE_Weak"
  | LINKAGE_Common => string% "LINKAGE_Common"
  | LINKAGE_Appending => string% "LINKAGE_Appending"
  | LINKAGE_Extern_weak => string% "LINKAGE_Extern_weak"
  | LINKAGE_Linkonce_odr => string% "LINKAGE_Linkonce_odr"
  | LINKAGE_Weak_odr => string% "LINKAGE_Weak_odr"
  | LINKAGE_External => string% "LINKAGE_External"

/-- Rocq: `reprLinkage`. -/
instance reprLinkage : Repr linkage where
  repr := repr_linkage

/-- Rocq: `repr_visibility`. -/
def repr_visibility (v : visibility) : string :=
  match v with
  | VISIBILITY_Default => string% "VISIBILITY_Default"
  | VISIBILITY_Hidden => string% "VISIBILITY_Hidden"
  | VISIBILITY_Protected => string% "VISIBILITY_Protected"

/-- Rocq: `reprVisibility`. -/
instance reprVisibility : Repr visibility where
  repr := repr_visibility

/-- Rocq: `repr_dll_storage`. -/
def repr_dll_storage (d : dll_storage) : string :=
  match d with
  | DLLSTORAGE_Dllimport => string% "DLLSTORAGE_Dllimport"
  | DLLSTORAGE_Dllexport => string% "DLLSTORAGE_Dllexport"

/-- Rocq: `reprDll_Storage`. -/
instance reprDll_Storage : Repr dll_storage where
  repr := repr_dll_storage

/-- Rocq: `repr_cconv`. `CC_Cc cc` prints the text `CC_Cc cc`, not the number `cc`: Vellvm's slip,
kept. -/
def repr_cconv (c : cconv) : string :=
  match c with
  | CC_Ccc => string% "CC_Ccc"
  | CC_Fastcc => string% "CC_Fastcc"
  | CC_Coldcc => string% "CC_Coldcc"
  | CC_Cc cc => string% "CC_Cc cc"
  | CC_Webkit_jscc => string% "CC_Webkit_jscc"
  | CC_Anyregcc  => string% "CC_Anyregcc"
  | CC_Preserve_allcc => string% "CC_Preserve_allcc"
  | CC_Cxx_fast_tlscc =>  string% "CC_Cxx_fast_tlscc"
  | CC_Tailcc =>  string% "CC_Tailcc"
  | CC_Swiftcc => string% "CC_Swiftcc"
  | CC_Swifttailcc => string% "CC_Swifttailcc"
  | CC_cfguard_checkcc => string% "CC_cfguard_checkcc"
  | CC_Preserve_mostcc => string% "CC_Preserve_mostcc"

/-- Rocq: `reprCconv`. -/
instance reprCconv : Repr cconv where
  repr := repr_cconv

/-- Rocq: `repr_mem_loc`. -/
def repr_mem_loc (loc : mem_loc) : string :=
  match loc with
  | LOC_Default => string% "LOC_Default"
  | LOC_Argmem => string% "LOC_Argmem"
  | LOC_Inaccessiblemem  => string% "LOC_Inaccessiblemem"
  | LOC_Errnomem => string% "LOC_Errnomem"

/-- Rocq: `reprMemLoc`. -/
instance reprMemLoc : Repr mem_loc where
  repr := repr_mem_loc

/-- Rocq: `repr_mem_access_kind`. -/
def repr_mem_access_kind (k : mem_access_kind) : string :=
  match k with
  | ACC_None => string% "ACC_None"
  | ACC_Read => string% "ACC_Read"
  | ACC_Write => string% "ACC_Write"
  | ACC_Readwrite => string% "ACC_Readwrite"

/-- Rocq: `reprMemAccessKind`. -/
instance reprMemAccessKind : Repr mem_access_kind where
  repr := repr_mem_access_kind

/-- Rocq: `repr_fn_attr`. -/
def repr_fn_attr (fa : fn_attr) : string :=
  match fa with
  | FNATTR_Alignstack a => string% "(FNATTR_Alignstack " ++ (repr a ++ string% ")")
  | FNATTR_Allockind (kind) => string% "(FNATTR_Allockind " ++ (repr kind ++ string% ")")
  | FNATTR_Allocsize l l2 =>
      let printable_l2 := match l2 with
                          | none => string% ""
                          | some s => repr s
      string% "(FNATTR_Allocsize " ++ (repr l ++ (printable_l2 ++ string% ")"))
  | FNATTR_Alwaysinline => string% "FNATTR_Alwaysinline"
  | FNATTR_Builtin => string% "FNATTR_Builtin"
  | FNATTR_Cold => string% "FNATTR_Cold"
  | FNATTR_Convergent => string% "FNATTR_Convergent"
  | FNATTR_Disable_sanitizer_instrumentation => string% "FNATTR__Disable_sanitizer_instrumentation"
  | FNATTR_Fn_ret_thunk_extern => string% "FNATTR_Fn_ret_thunk_extern"
  | FNATTR_Hot => string% "FNATTR_Hot"
  | FNATTR_Inaccessiblememonly => string% "FNATTR_Inaccessiblememonly"
  | FNATTR_Inaccessiblemem_or_argmemonly => string% "FNATTR_Inaccessiblemem_or_argmemonly"
  | FNATTR_Inlinehint => string% "FNATTR_Inlinehint"
  | FNATTR_Jumptable => string% "FNATTR_Jumptable"
  | FNATTR_Minsize => string% "FNATTR_Minsize"
  | FNATTR_Naked => string% "FNATTR_Naked"
  | FNATTR_No_jump_tables => string% "FNATTR_No_jump_tables"
  | FNATTR_Nobuiltin => string% "FNATTR_Nobuiltin"
  | FNATTR_Noduplicate => string% "FNATTR_Noduplicate"
  | FNATTR_Nofree => string% "FNATTR_Nofree"
  | FNATTR_Noimplicitfloat => string% "FNATTR_Noimplicitfloat"
  | FNATTR_Noinline => string% "FNATTR_Noinline"
  | FNATTR_Nomerge => string% "FNATTR_Nomerge"
  | FNATTR_Nonlazybind => string% "FNATTR_Nonlazybind"
  | FNATTR_Noprofile => string% "FNATTR_Noprofile"
  | FNATTR_Noredzone => string% "FNATTR_Noredzone"
  | FNATTR_Indirect_tls_seg_refs => string% "FNATTR_Indirect_tls_seg_refs"
  | FNATTR_Noreturn => string% "FNATTR_Noreturn"
  | FNATTR_Norecurse => string% "FNATTR_Norecurse"
  | FNATTR_Willreturn => string% "FNATTR_Willreturn"
  | FNATTR_Nosync => string% "FNATTR_Nosync"
  | FNATTR_Nounwind => string% "FNATTR_Nounwind"
  | FNATTR_Nocreateundeforpoison => string% "FNATTR_Nocreateundeforpoison"
  | FNATTR_Nosanitize_bounds => string% "FNATTR_Nosanitize_bounds"
  | FNATTR_Nosanitize_coverage => string% "FNATTR_Nosanitize_coverage"
  | FNATTR_Null_pointer_is_valid => string% "FNATTR_Null_pointer_is_valid"
  | FNATTR_Optforfuzzing => string% "FNATTR_Optforfuzzing"
  | FNATTR_Optnone => string% "FNATTR_Optnone"
  | FNATTR_Optsize => string% "FNATTR_Optsize"
  | FNATTR_Readnone => string% "FNATTR_Readnone"
  | FNATTR_Readonly => string% "FNATTR_Readonly"
  | FNATTR_Writeonly => string% "FNATTR_Writeonly"
  | FNATTR_Argmemonly => string% "FNATTR_Argmemonly"
  | FNATTR_Returns_twice => string% "FNATTR_Returns_twice"
  | FNATTR_Safestack => string% "FNATTR_Safestack"
  | FNATTR_Sanitize_address => string% "FNATTR_Sanitize_address"
  | FNATTR_Sanitize_memory => string% "FNATTR_Sanitize_memory"
  | FNATTR_Sanitize_thread => string% "FNATTR_Sanitize_thread"
  | FNATTR_Sanitize_hwaddress => string% "FNATTR_Sanitize_hwaddress"
  | FNATTR_Sanitize_memtag => string% "FNATTR_Sanitize_memtag"
  | FNATTR_Speculative_load_hardening => string% "FNATTR_Speculative_load_hardening"
  | FNATTR_Speculatable => string% "FNATTR_Speculatable"
  | FNATTR_Ssp => string% "FNATTR_Ssp"
  | FNATTR_Sspreq => string% "FNATTR_Sspreq"
  | FNATTR_Sspstrong => string% "FNATTR_Sspstrong"
  | FNATTR_Strictfp => string% "FNATTR_Strictfp"
  | FNATTR_Tls_load_hoist => string% "FNATTR_Tls_load_hoist"
  | FNATTR_Uwtable sync => string% "FNATTR_Uwtable " ++ repr sync
  | FNATTR_Nocf_check => string% "FNATTR_Nocf_check"
  | FNATTR_Shadowcallstack => string% "FNATTR_Shadowcallstack"
  | FNATTR_Mustprogress => string% "FNATTR_Mustprogress"
  | FNATTR_Vscale_range (min) (max) =>
       let printable_max := match max with
                            | none => string% ""
                            | some s => repr s
       string% "(FNATTR_Denormal_fp_math32 " ++ (repr min ++ (printable_max ++ string% ")"))
  | FNATTR_String s => string% "(FNATTR_String " ++ (repr s ++ string% ")")
  | FNATTR_Key_value kv => string% "(FNATTR_Key_value " ++ (repr kv ++ string% ")")
  | FNATTR_Attr_grp g => string% "(FNATTR_Attr_grp " ++ (repr g ++ string% ")")
  | FNATTR_Memory l => string% "(FNATTR_Memory " ++ (repr l ++ string% ")")
  | FNATTR_UNKNOWN s => string% "(FNATTR_UNKNOWN " ++ (repr s ++ string% ")")

/-- Rocq: `reprFn_Attr`. -/
instance reprFn_Attr : Repr fn_attr where
  repr := repr_fn_attr

/-- Rocq: `repr_thread_local_storage`. -/
def repr_thread_local_storage (tls : thread_local_storage) : string :=
  match tls with
  | TLS_NONE => string% "TLS_NONE"
  | TLS_Localdynamic => string% "TLS_Localdynamic"
  | TLS_Initialexec => string% "TLS_Initialexec"
  | TLS_Localexec => string% "TLS_Localexec"

/-- Rocq: `reprThread_Local_Storage`. -/
instance reprThread_Local_Storage : Repr thread_local_storage where
  repr := repr_thread_local_storage

/-- Rocq: `repr_preemption_specifier`. -/
def repr_preemption_specifier (p : preemption_specifier) : string :=
  match p with
  | PREEMPTION_Dso_preemptable => string% "PREEMPTION_Dso_preemptable"
  | PREEMPTION_Dso_local => string% "PREEMPTION_Dso_local"

/-- Rocq: `reprPremptionSpecifier`. -/
instance reprPremptionSpecifier : Repr (preemption_specifier) where
  repr := repr_preemption_specifier

/-- Rocq: `repr_unnamed_addr`. -/
def repr_unnamed_addr (u : unnamed_addr) : string :=
  match u with
  | Unnamed_addr => string% "Unnamed_addr"
  | Local_Unnamed_addr => string% "Local_Unnamed_addr"

/-- Rocq: `reprUnnamedAddr`. -/
instance reprUnnamedAddr : Repr (unnamed_addr) where
  repr := repr_unnamed_addr

/-- Rocq: `repr_tailcall` (unused: `reprTailcall` is `show_tailcall`). -/
def repr_tailcall (t : tailcall) : string :=
  match t with
  | Tail => string% "Tail"
  | Musttail => string% "Musttail"
  | Notail => string% "Notail"

/-- Rocq: `reprTailcall`, which is `ShowAST.show_tailcall`, not `repr_tailcall`. -/
instance reprTailcall : Repr tailcall where
  repr := show_tailcall

/-- Rocq: `repr_ordering`. -/
def repr_ordering (o : ordering) : string :=
  match o with
  | Unordered => string% "Unordered"
  | Monotonic => string% "Monotonic"
  | Acquire => string% "Acquire"
  | Release => string% "Release"
  | Acq_rel => string% "Acq_rel"
  | Seq_cst => string% "Seq_cst"

/-- Rocq: `reprOrdering`. -/
instance reprOrdering : Repr ordering where
  repr := repr_ordering

/-- Rocq: `repr_annotation`. -/
def repr_annotation (a : annotation typ) : string :=
  match a with
  | ANN_linkage l => string% "ANN_linkage " ++ (repr l)
  | ANN_preemption_specifier p => string% "ANN_preemption_specifier " ++ (repr p)
  | ANN_visibility v => string% "ANN_visibility " ++ (repr v)
  | ANN_dll_storage d => string% "ANN_dll_storage " ++ (repr d)
  | ANN_thread_local_storage t => string% "ANN_thread_local_storage " ++ (repr t)
  | ANN_unnamed_addr u => string% "ANN_unnamed_addr " ++ (repr u)
  | ANN_addrspace n => string% "ANN_addrspace " ++ (repr n)
  | ANN_section s => string% "ANN_section " ++ (repr s)
  | ANN_partition s => string% "ANN_partition " ++ (repr s)
  | ANN_comdat l => string% "ANN_comdat " ++ (repr l)
  | ANN_align n => string% "ANN_align " ++ (repr n)
  | ANN_no_sanitize => string% "ANN_no_sanitize"
  | ANN_no_sanitize_address => string% "ANN_no_sanitize_address"
  | ANN_no_sanitize_hwaddress => string% "ANN_no_sanitize_hwaddress"
  | ANN_sanitize_address_dyninit => string% "ANN_sanitize_address_dyninit"
  | ANN_metadata m => string% "ANN_metadata " ++ (repr m)
  | ANN_cconv c => string% "ANN_cconv " ++ (repr c)
  | ANN_gc s => string% "ANN_gc " ++ (repr s)
  | ANN_prefix t => string% "ANN_prefix " ++ (repr t)
  | ANN_prologue t => string% "ANN_prologue " ++ (repr t)
  | ANN_personality t => string% "ANN_personality " ++ (repr t)
  | ANN_inalloca => string% "ANN_inalloca"
  | ANN_num_elements t => string% "ANN_num_elements " ++ (repr t)
  | ANN_volatile => string% "ANN_volatile"
  | ANN_tail t => string% "ANN_tail " ++ (repr t)
  | ANN_fast_math_flag f => string% "ANN_fast_math_flag " ++ (repr f)
  | ANN_ret_attribute r => string% "ANN_ret_attribute " ++ (repr r)
  | ANN_fun_attribute f => string% "ANN_fun_attribute " ++ (repr f)
  | ANN_atomic => string% "ANN_atomic"
  | ANN_syncscope s => string% "ANN_syncscope " ++ (repr s)
  | ANN_ordering o => string% "ANN_ordering " ++ (repr o)

/-- Rocq: `reprAnnotation`. -/
instance reprAnnotation : Repr (annotation typ) where
  repr := repr_annotation

/-- Rocq: `repr_atomic_rmw_operation`. -/
def repr_atomic_rmw_operation (op : atomic_rmw_operation) : string :=
  match op with
  | Axchg => string% "Axchg"
  | Aadd => string% "Aadd"
  | Asub => string% "Asub"
  | Aand => string% "Aand"
  | Anand => string% "Anand"
  | Aor => string% "Aor"
  | Axor => string% "Axor"
  | Amax => string% "Amax"
  | Amin => string% "Amin"
  | Aumax => string% "Aumax"
  | Aumin => string% "Aumin"
  | Afadd => string% "Afadd"
  | Afsub => string% "Afsub"
  | Afmax => string% "Afmax"
  | Afmin => string% "Afmin"
  | Afmaximum => string% "Afmaximum"
  | Afminimum => string% "Afminimum"
  | Auinc_wrap => string% "Auinc_wrap"
  | Audec_wrap => string% "Audec_wrap"
  | Ausub_cond => string% "Ausub_cond"
  | Ausub_sat => string% "Ausub_sat"

/-- Rocq: `reprAtomicRMWOperation`. -/
instance reprAtomicRMWOperation : Repr atomic_rmw_operation where
  repr := repr_atomic_rmw_operation

/-- Rocq: `repr_atomicrmw`. -/
def repr_atomicrmw (rmw : atomicrmw typ) : string :=
  match rmw with
  | mk_atomicrmw a_volatile a_operation a_ptr a_val a_syncscope a_ordering a_align =>
      string% "(mk_atomicrmw " ++ (repr a_volatile ++ (string% " " ++ (repr a_operation ++
        (string% " " ++ (repr a_ptr ++ (string% " " ++ (repr a_val ++ (string% " " ++
        (repr a_syncscope ++ (string% " " ++ (repr a_ordering ++ (string% " " ++
        (repr a_align ++ string% ")")))))))))))))

/-- Rocq: `reprAtomicRMW`. -/
instance reprAtomicRMW : Repr (atomicrmw typ) where
  repr := repr_atomicrmw

/-- Rocq: `repr_cmpxchg`. -/
def repr_cmpxchg (cmp : cmpxchg typ) : string :=
  match cmp with
  | mk_cmpxchg c_weak c_volatile c_ptr c_cmp c_new c_syncscope c_success_ordering
      c_failure_ordering c_align =>
      string% "(mk_cmpxchg " ++ (repr c_weak ++ (string% " " ++ (repr c_volatile ++ (string% " " ++
        (repr c_ptr ++ (string% " " ++ (repr c_cmp ++ (string% " " ++ (repr c_new ++ (string% " " ++
        (repr c_syncscope ++ (string% " " ++ (repr c_success_ordering
        ++ (string% " " ++ (repr c_failure_ordering ++ (string% " " ++
        (repr c_align ++ string% ")")))))))))))))))))

/-- Rocq: `reprCmpxchg`. -/
instance reprCmpxchg : Repr (cmpxchg typ) where
  repr := repr_cmpxchg

/-- Rocq: `reprClause`. -/
instance reprClause : Repr (landingpad_clause typ) where
  repr := fun c =>
    match c with
    | CATCH t => string% "(CATCH " ++ (repr t ++ string% ")")
    | FILTER t => string% "(FILTER " ++ (repr t ++ string% ")")

/-- Rocq: `reprOperand`. -/
instance reprOperand : Repr (operand typ) where
  repr := fun op =>
    match op with
    | SSA_value t => string% "(SSA_value " ++ ((repr t) ++ string% ")")
    | Metadata_string m => string% "(Metadata_string " ++ ((repr m) ++ string% ")")

/-- Rocq: `ReprOperand_bundle`. -/
instance ReprOperand_bundle : Repr (operand_bundle typ) where
  repr := fun ob =>
    string% "(mk_operand_bundle " ++
      ((repr (ob_tag ob)) ++
      ((repr (ob_ops ob)) ++
      string% ")"))

/-- Rocq: `repr_instr`. -/
def repr_instr (i : instr typ) : string :=
  match i with
  | INSTR_Comment s => string% "(INSTR_Comment " ++ (s ++ string% ")")
  | INSTR_Op e => string% "(INSTR_Op " ++ (repr e ++ string% ")")
  | INSTR_Call e params annotations obs =>
      string% "(INSTR_Call " ++ (repr e ++ (string% " " ++ (repr params ++ (string% " " ++
        (repr annotations ++ (repr obs ++ string% ")"))))))
  | INSTR_Alloca t anns =>
    string% "(INSTR_Alloca " ++ (repr t ++ (string% " " ++ (repr anns ++ string% ")")))
  | INSTR_Load t ptr anns =>
    string% "(INSTR_Load " ++ (repr t ++ (string% " " ++ (repr ptr ++ (string% " " ++
      (repr anns ++ string% ")")))))
  | INSTR_Store tval ptr anns =>
    string% "(INSTR_Store " ++ (repr tval ++ (string% " " ++ (repr ptr ++ (string% " " ++
      (repr anns ++ string% ")")))))
  | INSTR_Fence str ord =>
      string% "(INSTR_Fence " ++ (Show.show str ++ (string% " " ++ (repr ord ++ string% ")")))
  | INSTR_AtomicCmpXchg cmpx =>
      string% "(INSTR_AtomicCmpXchg " ++ (repr cmpx ++ string% ")")
  | INSTR_AtomicRMW rmw =>
      string% "(INSTR_AtomicRMW " ++ (repr rmw ++ string% ")")
  | INSTR_VAArg e t =>
      string% "(INSTR_VAArg " ++ (repr e ++ (string% " " ++ (repr t ++ string% ")")))
  | INSTR_LandingPad t b cs =>
      string% "(INSTR_LandingPad " ++ ((repr t) ++ (string% " " ++ (repr b ++ (string% " " ++
        (repr cs ++ string% ")")))))

/-- Rocq: `reprInstr`. -/
instance reprInstr : Repr (instr typ) where
  repr := repr_instr

/-- Rocq: `reprInstrId`. -/
instance reprInstrId : Repr instr_id where
  repr i :=
    match i with
    | IId raw => (string% "(IId " ++ (repr raw ++ string% ")"))
    | IVoid n => (string% "(IVoid " ++ (repr n ++ string% ")"))

/-- Rocq: `reprTintLiteral`. -/
instance reprTintLiteral : Repr tint_literal where
  repr tl :=
    match tl with
    | TInt_Literal sz x =>
        (string% "(TInt_Literal " ++ (repr sz ++ (string% " " ++ (repr x ++ string% ")"))))

/-- Rocq: `repr_terminator`. -/
def repr_terminator (t : terminator typ) : string :=
  match t with
  | TERM_Ret v => string% "(TERM_Ret " ++ (repr v ++ string% ")")
  | TERM_Ret_void => string% "TERM_Ret_void"
  | TERM_Br te b1 b2 =>
    string% "(TERM_Br " ++ (repr te ++ (string% " " ++ (repr b1 ++ (string% " " ++
      (repr b2 ++ string% ")")))))
  | TERM_Br_1 b => string% "(TERM_Br_1 " ++ (repr b ++ string% ")")
  | TERM_Switch v dest brs =>
     string% "(TERM_Switch " ++ (repr v ++ (string% " " ++ (repr dest ++ (repr brs ++ string% ")"))))
  | TERM_IndirectBr v brs fn =>
     string% "(TERM_IndirectBr " ++ (repr v ++ (string% " " ++ (repr brs ++ (string% " " ++
       (repr fn ++ string% ")")))))
  | TERM_Resume v  => string% "(TERM_Resume " ++ (repr v ++ string% ")")
  | TERM_Invoke fnptrval args to_label unwind_label anns obs  =>
     string% "(TERM_Invoke " ++ (repr fnptrval ++ (string% " " ++ (repr args
     ++ (string% " " ++ (repr to_label ++ (string% " " ++ (repr unwind_label ++ (repr anns ++
       (repr obs ++ string% ")")))))))))
  | TERM_Unreachable => string% "TERM_Unreachable"

/-- Rocq: `reprTerminator`. -/
instance reprTerminator : Repr (terminator typ) where
  repr := repr_terminator

/-- Rocq: `repr_phi`. -/
def repr_phi (p : phi typ) : string :=
  match p with
  | Phi fm t args =>
    string% "(Phi [" ++ ((contents id (List.map repr_fast_math fm)) ++ (string% "] " ++ (repr t ++
      (repr args ++ string% ")"))))

/-- Rocq: `reprPhi`. -/
instance reprPhi : Repr (phi typ) where
  repr := repr_phi

/-- Rocq: `repr_block`. -/
def repr_block (b : block typ) : string :=
  match b with
  | mk_block blk_id blk_phis blk_code blk_term blk_comments =>
    string% "(mk_block " ++ (repr blk_id ++ (string% " " ++ (repr blk_phis ++ (string% " " ++
      (repr blk_code ++ (string% " " ++ (repr blk_term ++ (string% " " ++ (repr blk_comments ++
      string% ")")))))))))

/-- Rocq: `reprBlock`. -/
instance reprBlock : Repr (block typ) where
  repr := repr_block

/-- Rocq: `repr_declaration`. -/
def repr_declaration (dec : declaration typ) : string :=
  match dec with
  | mk_declaration dc_name dc_type dc_param_attrs dc_attrs dc_annotations =>
    string% "(mk_declaration " ++ (repr dc_name ++ (string% " "
                       ++ (repr dc_type ++ (string% " "
                       ++ (repr dc_param_attrs ++ (string% " "
                       ++ (repr dc_attrs ++ (string% " "
                       ++ (repr dc_annotations ++ string% ")")))))))))

/-- Rocq: `reprDeclaration`. -/
instance reprDeclaration : Repr (declaration typ) where
  repr := repr_declaration

/-- Rocq: `repr_definition`. -/
def repr_definition (defn : definition typ (block typ × List (block typ))) : string :=
  match defn with
  | mk_definition df_prototype df_args df_instrs =>
    string% "(mk_definition " ++ (repr df_prototype ++ (string% " "
                        ++ (repr df_args ++ (string% " "
                        ++ (repr df_instrs ++ string% ")")))))

/-- Rocq: `reprDefinition`. -/
instance reprDefinition : Repr (definition typ (block typ × List (block typ))) where
  repr := repr_definition

/-- Rocq: `repr_global`. -/
def repr_global (g : global typ) : string :=
  match g with
  | mk_global g_ident g_typ g_constant g_exp g_externally_initialized g_alias g_annotations =>
    string% "(mk_global " ++ (repr g_ident ++ (string% " "
                ++ (repr g_typ ++ (string% " "
                ++ (repr g_constant ++ (string% " "
                ++ (repr g_exp ++ (string% " "
                ++ (repr g_externally_initialized ++ (string% " "
                ++ (repr g_alias ++ (string% " "
                ++ (repr g_annotations
                ++ string% ")")))))))))))))

/-- Rocq: `reprGlobal`. -/
instance reprGlobal : Repr (global typ) where
  repr := repr_global

/-- Rocq: `repr_tle`. -/
def repr_tle (tle : toplevel_entity typ (block typ × List (block typ))) : string :=
  match tle with
  | TLE_Comment msg => string% "(TLE_Comment " ++ (repr msg ++ string% ")")
  | TLE_Target tgt => string% "(TLE_Target " ++ (repr tgt ++ string% ")")
  | TLE_Datalayout layout => string% "(TLE_Datalayout " ++ (repr layout ++ string% ")")
  | TLE_Declaration decl => string% "(TLE_Declaration " ++ (repr decl ++ string% ")")
  | TLE_Definition defn => string% "(TLE_Definition " ++ (repr defn ++ string% ")")
  | TLE_Type_decl id t => string% "(TLE_Type_decl " ++ (repr id ++ (string% " " ++ (repr t ++ string% ")")))
  | TLE_Source_filename s => string% "(TLE_Source_filename " ++ (repr s ++ string% ")")
  | TLE_Global g => string% "(TLE_Global " ++ (repr g ++ string% ")")
  | TLE_Metadata id b md =>
      string% "(TLE_Metadata " ++ (repr id ++ (string% " " ++ (repr b ++ (string% " " ++
        (repr md ++ string% ")")))))
  | TLE_Attribute_group i attrs =>
      string% "(TLE_Attribute_group " ++ (repr i ++ (string% " " ++ (repr attrs ++ string% ")")))

/-- Rocq: `reprTLE`. -/
instance reprTLE : Repr (toplevel_entity typ (block typ × List (block typ))) where
  repr := repr_tle

end Vellvm.Syntax.ReprAST
