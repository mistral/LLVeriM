import VellvmDriver.DeriveRocqRepr
import Vellvm.Syntax.LLVMAst
import Vellvm.Syntax.DynamicTypes

/-!
# Reading Vellvm's AST dumps

`vellvm -print-ast file.ll` writes the parsed program as `ReprAST.repr_tle` prints each of its
top-level entities, in a list `[tle;tle;…]` (`ml/libvellvm/ast_printer.ml`). This module states
the format of every AST type as `Syntax/ReprAST.v` prints it, derives the printers and decoders
from it (`deriving RocqRepr`), and reads and prints whole programs: `readAST`, `printAST`.

Most constructors are printed `(C a₁ … aₙ)`; the templates below are the exceptions, copied from
`ReprAST.v` (line numbers of Vellvm 7f0610c). Some are lossy or ambiguous, and the decoder says so:
* `CC_Cc n` is printed `CC_Cc cc` (line 635): `n` is lost, and the decoder fails.
* `INSTR_Comment s` prints `s` bare (line 968): it cannot be read back (the parser never
  produces it).
* `EXP_Asm` and `mk_file_info` print their strings between quotes without escaping them
  (lines 87, 494): they read back verbatim (Vellvm's lexer keeps LLVM's escapes, `\0A`, and an
  LLVM string has no `"`), unless one ends with a backslash.
* `OP_InsertElement` and `OP_InsertValue` are printed with the names of `OP_ExtractElement` and
  `OP_ExtractValue` (lines 476, 482); the decoder tells them apart by their number of arguments.
-/

namespace VellvmDriver.ReprAST

open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes

/-! ### Numbers (`repr_Decimal_*`, `repr_Hexadecimal_*`, `repr_Number_signed_int`) -/

rocq_repr_prefix Decimal.uint "Decimal."
rocq_repr_prefix Decimal.signed_int "Decimal."
rocq_repr_prefix Decimal.decimal "Decimal."
rocq_repr_prefix Hexadecimal.uint "Hexadecimal."
rocq_repr_prefix Hexadecimal.signed_int "Hexadecimal."
rocq_repr_prefix Hexadecimal.hexadecimal "Hexadecimal."
rocq_repr_prefix Number.uint "Number."
rocq_repr_prefix Number.signed_int "Number."
rocq_repr_prefix Number.number "Number."

deriving instance RocqRepr for Decimal.uint, Decimal.signed_int, Decimal.decimal,
  Hexadecimal.uint, Hexadecimal.signed_int, Hexadecimal.hexadecimal,
  Number.uint, Number.signed_int, Number.number

/-! ### `LLVMAst` -/

-- line 87: the file name is not escaped
rocq_repr file_info.mk_file_info => "(mk_file_info " filename:raw " " start_line " " start_col " "
  end_line " " end_col ")"

deriving instance RocqRepr for file_info, raw_id, ident, floating_point_variant

-- lines 151-159
rocq_repr typ.TYPE_Array => "(TYPE_Array (" sz ") (" t "))"
rocq_repr typ.TYPE_Function => "(TYPE_Function (" ret ")\n        " args " " vararg ")"
rocq_repr typ.TYPE_Vector => "(TYPE_Vector (" sz ") (" t "))"

deriving instance RocqRepr for typ, linkage, preemption_specifier, dll_storage, visibility

-- line 635: the number is not printed
rocq_repr cconv.CC_Cc => "CC_Cc cc"

deriving instance RocqRepr for cconv

-- lines 550-572: no parentheses
rocq_repr param_attr.PARAMATTR_Byval => "PARAMATTR_Byval " t
rocq_repr param_attr.PARAMATTR_Byref => "PARAMATTR_Byref " t
rocq_repr param_attr.PARAMATTR_Preallocated => "PARAMATTR_Preallocated " t
rocq_repr param_attr.PARAMATTR_Inalloca => "PARAMATTR_Inalloca " t
rocq_repr param_attr.PARAMATTR_Sret => "PARAMATTR_Sret " t
rocq_repr param_attr.PARAMATTR_Elementtype => "PARAMATTR_Elementtype " t
rocq_repr param_attr.PARAMATTR_Alignstack => "PARAMATTR_Alignstack " a

deriving instance RocqRepr for param_attr, frame_pointer_val, mem_loc, mem_access_kind

-- line 686: the optional argument is printed bare, without a space
rocq_repr fn_attr.FNATTR_Allocsize => "(FNATTR_Allocsize " a1 a2:optional ")"
-- line 691
rocq_repr fn_attr.FNATTR_Disable_sanitizer_instrumentation =>
  "FNATTR__Disable_sanitizer_instrumentation"
-- line 762
rocq_repr fn_attr.FNATTR_Uwtable => "FNATTR_Uwtable " sync
-- line 772: printed under another name
rocq_repr fn_attr.FNATTR_Vscale_range => "(FNATTR_Denormal_fp_math32 " min max:optional ")"

deriving instance RocqRepr for fn_attr, thread_local_storage, icmp, fcmp

-- line 172
rocq_repr ibinop.Add => "(LLVMAst.Add " nuw " " nsw ")"

deriving instance RocqRepr for ibinop, fbinop, fast_math, pure_conversion

-- line 263
rocq_repr impure_conversion.Inttoptr => "Inttoptr "

deriving instance RocqRepr for impure_conversion, conversion_type, gep_flags, float_hex_type,
  float_syntax

-- line 454
rocq_repr exp.EXP_Vector => "(EXP_vector " elts ")"
-- line 470
rocq_repr exp.OP_GetElementPtr => "(OP_GetElementPtr " flags " " t "(" ptrval ") " idxs ")"
-- line 476: printed as `OP_ExtractElement`
rocq_repr exp.OP_InsertElement => "(OP_ExtractElement " vec " " elt " " idx ")"
-- lines 480, 482: the indices are printed with `show`; `OP_InsertValue` as `OP_ExtractValue`
rocq_repr exp.OP_ExtractValue => "(OP_ExtractValue " vec " " idxs:show ")"
rocq_repr exp.OP_InsertValue => "(OP_ExtractValue " vec " " elt " " idxs:show ")"
-- line 488: the strings are not escaped
rocq_repr exp.EXP_Asm => "(EXP_Asm " sideffect " " alignstack " " inteldialect " " unwind " "
  template:raw " " operand_constraints:raw ")"
-- line 499
rocq_repr exp.EXP_Splat => "(EXP_splt " elt ")"
-- line 513
rocq_repr metadata.METADATA_Debug => "(METADATA_Debug " DIstr ", " contents ")"

deriving instance RocqRepr for exp, tint_literal, instr_id

-- line 1037
rocq_repr phi.Phi => "(Phi " fm " " t args ")"

deriving instance RocqRepr for phi, ordering, cmpxchg, atomic_rmw_operation, atomicrmw,
  unnamed_addr

-- line 831: `reprTailcall` is `show_tailcall`
rocq_repr tailcall.Tail => "tail"
rocq_repr tailcall.Musttail => "musttail"
rocq_repr tailcall.Notail => "notail"

deriving instance RocqRepr for tailcall

-- lines 849-879: no parentheses
rocq_repr annotation.ANN_linkage => "ANN_linkage " l
rocq_repr annotation.ANN_preemption_specifier => "ANN_preemption_specifier " p
rocq_repr annotation.ANN_visibility => "ANN_visibility " v
rocq_repr annotation.ANN_dll_storage => "ANN_dll_storage " d
rocq_repr annotation.ANN_thread_local_storage => "ANN_thread_local_storage " t
rocq_repr annotation.ANN_unnamed_addr => "ANN_unnamed_addr " u
rocq_repr annotation.ANN_addrspace => "ANN_addrspace " n
rocq_repr annotation.ANN_section => "ANN_section " s
rocq_repr annotation.ANN_partition => "ANN_partition " s
rocq_repr annotation.ANN_comdat => "ANN_comdat " l
rocq_repr annotation.ANN_align => "ANN_align " n
rocq_repr annotation.ANN_metadata => "ANN_metadata " l
rocq_repr annotation.ANN_cconv => "ANN_cconv " c
rocq_repr annotation.ANN_gc => "ANN_gc " s
rocq_repr annotation.ANN_prefix => "ANN_prefix " t
rocq_repr annotation.ANN_prologue => "ANN_prologue " t
rocq_repr annotation.ANN_personality => "ANN_personality " t
rocq_repr annotation.ANN_num_elements => "ANN_num_elements " t
rocq_repr annotation.ANN_tail => "ANN_tail " t
rocq_repr annotation.ANN_fast_math_flag => "ANN_fast_math_flag " f
rocq_repr annotation.ANN_ret_attribute => "ANN_ret_attribute " p
rocq_repr annotation.ANN_fun_attribute => "ANN_fun_attribute " f
rocq_repr annotation.ANN_syncscope => "ANN_syncscope " s
rocq_repr annotation.ANN_ordering => "ANN_ordering " o

deriving instance RocqRepr for annotation, operand

-- line 959: no space
rocq_repr operand_bundle.mk_operand_bundle => "(mk_operand_bundle " ob_tag ob_ops ")"

deriving instance RocqRepr for operand_bundle, landingpad_clause

-- line 968: the string is printed as is
rocq_repr instr.INSTR_Comment => "(INSTR_Comment " msg:text ")"
-- line 971: no space before the operand bundles
rocq_repr instr.INSTR_Call => "(INSTR_Call " fn " " args " " anns obs ")"
-- line 979: the scope is printed with `show`
rocq_repr instr.INSTR_Fence => "(INSTR_Fence " syncscope:show " " o ")"

deriving instance RocqRepr for instr

-- lines 1020, 1026: no space before the branches, the annotations and the bundles
rocq_repr terminator.TERM_Switch => "(TERM_Switch " v " " default_dest brs ")"
rocq_repr terminator.TERM_Invoke => "(TERM_Invoke " fnptrval " " args " " to_label " "
  unwind_label anns obs ")"

deriving instance RocqRepr for terminator, global, declaration, block, definition,
  toplevel_entity

/-! ### `DynamicTypes` (`repr_dtyp_base`, `repr_dtyp`) -/

-- lines 133, 135
rocq_repr dtyp.DTYPE_Base => "(DTYPE_Base (" dt "))"
rocq_repr dtyp.DTYPE_Array => "(DTYPE_Array " vector " (" sz ") (" t "))"

deriving instance RocqRepr for dtyp_base, dtyp

end VellvmDriver.ReprAST

namespace VellvmDriver

open Vellvm.Syntax.LLVMAst

/-- The programs that Vellvm's parser produces and its interpreter runs
(`ml/interpreter.ml`, `interpret`). -/
abbrev Program := toplevel_entities typ (block typ × List (block typ))

/-- Read a program from the bytes of a `.v.ast` file. -/
def readASTBytes (b : ByteArray) : Except String Program :=
  RocqRepr.ofBytes b

/-- Read a program from the text of a `.v.ast` file, as `vellvm -print-ast` writes it. -/
def readAST (s : String) : Except String Program :=
  readASTBytes s.toUTF8

/-- Print a program as `vellvm -print-ast` does: `[tle;tle;…]`, with `ReprAST.repr_tle`. -/
def printASTBytes (p : Program) : ByteArray :=
  (go p (Out.empty.str "[") true |>.str "]").bytes
where
  go : List (toplevel_entity typ (block typ × List (block typ))) → Out → Bool → Out
    | [], o, _ => o
    | tle :: p, o, first => go p (RocqRepr.emit tle (if first then o else o.str ";")) false

/-- Print a program as `vellvm -print-ast` does. (Strings with bytes that are not UTF-8 are
printed with the replacement character; `printASTBytes` keeps them.) -/
def printAST (p : Program) : String :=
  let b := printASTBytes p
  String.fromUTF8? b |>.getD (String.ofList (b.toList.map fun c => Char.ofNat c.toNat))

end VellvmDriver
