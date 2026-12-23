/- SPDX-License-Identifier: MIT
This file is a Lean 4 translation of part of Vellvm (commit 7f0610c), copyright the Vellvm
developers, distributed under the MIT licence (LICENSES/Vellvm-MIT.md). The translation, by Mistral
AI (2026), is distributed under the same licence. THIRD-PARTY.md lists the sources and the changes. -/
import Vellvm.Syntax.LLVMAst
import Vellvm.Syntax.AstLib
import Vellvm.Syntax.CFG
import Vellvm.Syntax.DynamicTypes
import Vellvm.Utils
import Vellvm.Utils.DList
import Stdlib.Numbers.DecimalString
import Stdlib.Numbers.HexadecimalString

/-!
# Printing the AST in LLVM's syntax (Rocq: `Vellvm.Syntax.ShowAST`)

`Show` and `DShow` instances that print Vellvm's AST as an `.ll` file: `show_typ`, `show_exp`,
`show_tle`, `show_dtyp`, …, through difference strings (`DShow`, `@@`). The interpreter prints
types, identifiers and operators in its messages with them.

Ported literally, in the source order: every definition of `ShowAST.v` is in the closure.

Notes on the port:
* Strings are byte-identical to Rocq's. Rocq's string literals know no escape but `""`: its
  `"\n"` (`INSTR_Comment`) is the two characters `\` and `n`, written `string% "\\n"`; its
  `"\"` is one backslash. `sd` is Rocq's notation for `string_to_DString`; `@@` is
  `DList_append`, right associative at level 60 in both. Rocq's `++` on strings is right
  associative: its parentheses are written out.
* The section `ShowInstances` has the variables `{T : Set}` and `` `{DShow T} ``; Rocq adds them
  to the definitions that use them, which are those with `{T : Type} [DShow T]` here.
* Instances. Rocq gives an instance without a priority the priority (cost) of its number of
  premises, tries the lowest first and, among equals, the most recent first. Lean tries the
  highest priority first and, among equals, the one with the most specific pattern first. For the
  `Show` instances here, Lean's priority is `1002 - cost` (the cost-0 ones 1002, `DShowShow` 1001,
  `showSum` 1000): Rocq tries `DShowShow` (`Show A` for every `A` with a `DShow A`, cost 1) before
  StringUtil's `showList`, `showOpt` (cost 1, older) and `showPair` (cost 2), which have Lean's
  default priority 1000, and after the cost-0 instances. With these priorities, Lean resolves
  every `show` and `dshow` of `ShowAST.v` as Rocq does (`ml/extracted/ShowAST.ml` shows each:
  `dshow_definition`'s `show` of the personality is `DShowShow (dshowTExp dshowTyp)`, not
  `showPair`; `showProg` is `DShowShow dshowProg`). The `DShow` instances keep the default
  priority: among them, the more specific pattern is also the lower cost. Downstream,
  `show (l : list N)` is `DShowShow (DShowList DShow_N)` in both (Rocq's `Pointer.v`). One choice
  differs: StringUtil's cost-0 `showZ` and `showN` have priority 1000, below `DShowShow`, so after
  `DShow_Z` and `DShow_N` Lean shows `Z` and `N` through them, Rocq directly; the strings are the
  same.
* `dshowMetadata` takes an explicit `md : metadata T` that instance resolution cannot find:
  Rocq accepts it as an instance and never uses it; Lean rejects such an instance, so it is a
  `def`.
* Recursion through the lists of the AST (`dshow_typ`, `show_dtyp`, `dshow_exp`) is well-founded
  on `sizeOf`. `dshow_exp`'s local function `comma_sep` is a `where` function in the same
  recursion; the functions it and the `getelementptr` case map over the list elements take the
  pair `te` and use `te.1`, `te.2` instead of Rocq's pattern `'(ty, ex)` (the same value), for
  Lean to see that `te.2` is in the list.
* Rocq's names are kept, used or not (`tail` in `TERM_Invoke`, `tl` in `dshow_declaration`).
-/

set_option linter.unusedVariables false

universe u

open Vellvm.Syntax.LLVMAst Vellvm.Syntax.AstLib Vellvm.Syntax.CFG Vellvm.Syntax.DynamicTypes
  Vellvm.Utils.ListUtil Vellvm.Utils.StringUtil Vellvm.Utils.DList

/-- Rocq: `Infix "@@" := (DList_append) (right associativity, at level 60)` (`#[global]`). -/
infixr:60 " @@ " => Vellvm.Utils.DList.DList_append

namespace Vellvm.Syntax.ShowAST

/-! ## Concatenation of strings -/

/-- Rocq: `concatStr` (from QuickChick's `Test.v`). -/
def concatStr (l : List string) : string :=
  match l with
  | [] => string% ""
  | h :: t => h ++ concatStr t

/-- Rocq: `concat_str_sep`. -/
def concat_str_sep (sep : string) (l : List string) : string :=
  match l with
  | [] => string% ""
  | [h] => h
  | h :: t => h ++ (sep ++ (concat_str_sep sep t))

/-- Rocq: `Notation sd := string_to_DString`. -/
local notation "sd" => string_to_DString

/-- Rocq: `Show_Pos` (`split. exact (fun p => show (Zpos p)). Defined.`). -/
instance (priority := 1002) Show_Pos : Show positive where
  «show» := fun p => Show.show (Zpos p)

/-- Printers to difference strings (Rocq: `DShow`). -/
class DShow (A : Type u) where
  dshow : A → DString

export DShow (dshow)

/-- Rocq: `DShowList`. -/
instance DShowList {A : Type u} [DShow A] : DShow (List A) where
  dshow := fun x => DList_join (List.map dshow x)

/-- Rocq: `DShowPair`. -/
instance DShowPair {A B : Type u} [DShow A] [DShow B] : DShow (A × B) where
  dshow p :=
    match p with
    | (a, b) =>
      string_to_DString (string% "(") @@ dshow a @@ sd (string% ",") @@ dshow b @@ sd (string% ")")

/-- Rocq: `DShowShow` (priority 1001: see the module's notes). -/
instance (priority := 1001) DShowShow {A : Type u} [DShow A] : Show A where
  «show» a := DString_to_string (dshow a)

/-- Rocq: `dintersperse`. -/
def dintersperse (sep : DString) (l : List DString) : DString :=
  List.foldl (fun acc s =>
      if string.eqb (string% "") (DString_to_string acc) then s else acc @@ sep @@ s)
    (sd (string% "")) l

/-- Rocq: `dconcat`. -/
def dconcat (sep : DString) (ls : List DString) : DString :=
  match ls with
  | [] => sd EmptyString
  | [x] => x
  | x :: xs => x @@ sep @@ dconcat sep xs

/-! ### Rocq: `Section StringOps` -/

/-- Rocq: `intersperse`. -/
def intersperse (sep : string) (l : List string) : string :=
  List.foldl (fun acc s => if string.eqb (string% "") acc then s else acc ++ (sep ++ s))
    (string% "") l

/-- Integer literals as parsed: `1234`, `-1234`, `u0x8000`, `s0x8000` (Rocq:
`show_int_syntax`). -/
def show_int_syntax (d : int_syntax) : string :=
  match d with
  | Number.IntDecimal d => (DecimalString.NilEmpty.string_of_int d)
  | Number.IntHexadecimal (Hexadecimal.Pos h) =>
      string% "u0x" ++ (HexadecimalString.NilEmpty.string_of_uint h)
  | Number.IntHexadecimal (Hexadecimal.Neg h) =>
      string% "s0x" ++ (HexadecimalString.NilEmpty.string_of_uint h)

/-- Rocq: `showIntSyntax`. -/
instance (priority := 1002) showIntSyntax : Show int_syntax where
  «show» := show_int_syntax

/-! ## Rocq: `Section ShowInstances` -/

/-- Rocq: `dshow_raw_id`. -/
def dshow_raw_id (rid : raw_id) : DString :=
  match rid with
  | Name s => sd s
  | Anon i => sd (Show.show i)
  | Raw i  => sd (Show.show i)

/-- Rocq: `dshowRawId`. -/
instance dshowRawId : DShow raw_id where
  dshow := dshow_raw_id

/-- Rocq: `dshow_ident`. -/
def dshow_ident (i : ident) : DString :=
  match i with
  | ID_Global r => sd (string% "@") @@ dshow_raw_id r
  | ID_Local r  => sd (string% "%") @@ dshow_raw_id r

/-- Rocq: `dshowIdent`. -/
instance dshowIdent : DShow ident where
  dshow := dshow_ident

/-- Rocq: `show_floating_point_variant`. -/
def show_floating_point_variant (fp : floating_point_variant) : string :=
  match fp with
  | FP_half => string% "half"
  | FP_bfloat => string% "bfloat"
  | FP_float  => string% "float"
  | FP_double => string% "double"
  | FP_fp128 => string% "fp128"
  | FP_x86_fp80 => string% "x86_fp80"
  | FP_ppc_fp128 => string% "ppc_fp128"

/-- Rocq: `showFloatingPointVariant`. -/
instance (priority := 1002) showFloatingPointVariant : Show floating_point_variant where
  «show» := show_floating_point_variant

/-- Rocq: `dshow_floating_point_variant`. -/
def dshow_floating_point_variant (fp : floating_point_variant) : DString :=
  sd (show_floating_point_variant fp)

/-- Rocq: `dshowFLoatingPointVariant`. -/
instance dshowFLoatingPointVariant : DShow floating_point_variant where
  dshow := dshow_floating_point_variant

/-- Rocq: `dshow_typ`. -/
def dshow_typ (t : typ) : DString :=
  match t with
  | TYPE_I sz                 => sd (string% "i") @@ sd (Show.show sz)
  | TYPE_B sz                 => sd (string% "b") @@ sd (Show.show sz)
  | TYPE_Iptr                 => sd (string% "iptr")
  | TYPE_Pointer (some t)     => dshow_typ t @@ sd (string% "*")
  | TYPE_Pointer none         => sd (string% "ptr")
  | TYPE_Void                 => sd (string% "void")
  | TYPE_FP fp                => dshow fp
  | TYPE_Label                => sd (string% "label")
  | TYPE_Token                => sd (string% "token")
  | TYPE_Metadata             => sd (string% "metadata")
  | TYPE_X86_mmx              => sd (string% "x86_mmx")
  | TYPE_Array sz t           =>
      list_to_DString [string% "[", Show.show sz, string% " x "] @@ dshow_typ t @@ sd (string% "]")
  | TYPE_Function ret args varargs =>
      let varargs_str :=
        if Nat.beq (List.length args) 0 then
          (if varargs then sd (string% "...") else sd (string% ""))
        else
          (if varargs then sd (string% ", ...") else sd (string% ""))
      dshow_typ ret @@ sd (string% " (") @@
        concat_DString (sd (string% ", ")) (List.map dshow_typ args) @@ varargs_str @@
        sd (string% ")")

  | TYPE_Struct fields        =>
      sd (string% "{") @@
        concat_DString (sd (string% ", ")) (List.map dshow_typ fields) @@
        sd (string% "}")

  | TYPE_Packed_struct fields =>
      sd (string% "<{") @@
        concat_DString (sd (string% ", ")) (List.map dshow_typ fields) @@
        sd (string% "}>")

  | TYPE_Opaque               => sd (string% "opaque")

  | TYPE_Vector sz t          =>
      sd (string% "<") @@
        sd (Show.show sz) @@
        sd (string% " x ") @@ dshow_typ t @@
        sd (string% ">")

  | TYPE_Identified id        => dshow id
termination_by sizeOf t
decreasing_by
  all_goals
    simp_wf <;> first
      | omega
      | (have := List.sizeOf_lt_of_mem ‹_ ∈ _›; omega)

/-- Rocq: `dshowTyp`. -/
instance dshowTyp : DShow typ where
  dshow := dshow_typ

/-- Rocq: `show_dtyp_base`. -/
def show_dtyp_base (t : dtyp_base) : string :=
  match t with
  | DTYPE_I sz                 => string% "i" ++ (Show.show sz)
  | DTYPE_Iptr                 => string% "iptr"
  | DTYPE_Pointer              => string% "ptr"
  | DTYPE_Void                 => string% "void"
  | DTYPE_FP fp                => (Show.show fp)
  | DTYPE_Label                => string% "label"
  | DTYPE_Token                => string% "token"
  | DTYPE_Metadata             => string% "metadata"
  | DTYPE_X86_mmx              => string% "X86_mmx"
  | DTYPE_Opaque               => string% "Opaque"
  | DTYPE_B sz                 => string% "b" ++ (Show.show sz)

/-- Rocq: `show_dtyp`. -/
def show_dtyp (t : dtyp) : string :=
  match t with
  | DTYPE_Base t => show_dtyp_base t
  | DTYPE_Struct p fields  =>
      if p then
        string% "<{" ++ ((string.concat (string% ", ") (List.map show_dtyp fields)) ++ string% "}>")
      else
        string% "{" ++ ((string.concat (string% ", ") (List.map show_dtyp fields)) ++ string% "}")
  | DTYPE_Array false sz t => string% "[" ++ ((Show.show sz) ++ (string% " x " ++ (show_dtyp t ++ string% "]")))
  | DTYPE_Array true sz t  => string% "<" ++ ((Show.show sz) ++ (string% " x " ++ (show_dtyp t ++ string% ">")))
termination_by sizeOf t
decreasing_by
  all_goals
    simp_wf <;> first
      | omega
      | (have := List.sizeOf_lt_of_mem ‹_ ∈ _›; omega)

/-- Rocq: `dshowDTyp` (a `Show`, despite its name). -/
instance (priority := 1002) dshowDTyp : Show dtyp where
  «show» := show_dtyp

/-- Rocq: `show_linkage`. -/
def show_linkage (l : linkage) : string :=
  match l with
  | LINKAGE_Private => string% "private "
  | LINKAGE_Internal => string% "internal "
  | LINKAGE_Available_externally => string% "available_externally "
  | LINKAGE_Linkonce => string% "linkonce "
  | LINKAGE_Weak => string% "weak "
  | LINKAGE_Common => string% "common "
  | LINKAGE_Appending => string% "appending "
  | LINKAGE_Linkonce_odr => string% "linkonce_odr "
  | LINKAGE_Weak_odr => string% "weak_odr "
  | LINKAGE_External => string% "external "
  | LINKAGE_Extern_weak => string% "extern_weak "

/-- Rocq: `showLinkage`. -/
instance (priority := 1002) showLinkage : Show linkage where
  «show» := show_linkage

/-- Rocq: `show_dll_storage`. -/
def show_dll_storage (d : dll_storage) : string :=
  match d with
  | DLLSTORAGE_Dllimport => string% "dllimport"
  | DLLSTORAGE_Dllexport => string% "dllexport"

/-- Rocq: `showDllStorage`. -/
instance (priority := 1002) showDllStorage : Show dll_storage where
  «show» := show_dll_storage

/-- Rocq: `show_visibility`. -/
def show_visibility (v : visibility) : string :=
  match v with
  | VISIBILITY_Default => string% "default"
  | VISIBILITY_Hidden => string% "hidden"
  | VISIBILITY_Protected => string% "protected"

/-- Rocq: `showVisibility`. -/
instance (priority := 1002) showVisibility : Show visibility where
  «show» := show_visibility

/-- Rocq: `show_cconv`. -/
def show_cconv (c : cconv) : string :=
  match c with
  | CC_Ccc => string% "ccc"
  | CC_Fastcc => string% "fastcc"
  | CC_Coldcc => string% "coldcc"
  | CC_Cc cc => string% "cc" ++ Show.show cc
  | CC_Webkit_jscc => string% "webkit_jscc"
  | CC_Anyregcc => string% "anyregcc"
  | CC_Preserve_mostcc => string% "preserve_mostcc"
  | CC_Preserve_allcc => string% "preserve_allcc"
  | CC_Cxx_fast_tlscc => string% "cxx_fast_tlscc"
  | CC_Tailcc => string% "tailcc"
  | CC_Swiftcc => string% "swiftcc"
  | CC_Swifttailcc => string% "swifttailcc"
  | CC_cfguard_checkcc => string% "cfguard_checkcc"

/-- Rocq: `showCConv`. -/
instance (priority := 1002) showCConv : Show cconv where
  «show» := show_cconv

/-- Rocq: `show_sum`. -/
def show_sum {A B : Type u} [Show A] [Show B] (s : A ⊕ B) : string :=
  match s with
  | .inl a => Show.show a
  | .inr b => Show.show b

/-- Rocq: `showSum`. -/
instance showSum {A B : Type u} [Show A] [Show B] : Show (A ⊕ B) where
  «show» := show_sum

/-- Rocq: `dshow_pair_list`. -/
def dshow_pair_list {A : Type u} [Show A] (l : List (A × A)) : DString :=
  dconcat (sd (string% ", ")) (List.map (fun x => sd (Show.show x)) l)

/-- Rocq: `dshow_capture`. -/
def dshow_capture (p : (List string) × (List string)) : DString :=
  match p with
  | ([], []) => sd (string% "none")
  | (l, []) => (dconcat (sd (string% ", ")) (List.map sd l))
  | ([], r) => sd (string% "ret: ") @@ (dconcat (sd (string% ", ")) (List.map sd r))
  | (l, r) => (dconcat (sd (string% ", ")) (List.map sd l)) @@ (sd (string% ", ret: ")) @@
               (dconcat (sd (string% ", ")) (List.map sd r))

/-- Rocq: `show_param_attr`. -/
def show_param_attr (p : param_attr) : DString :=
  match p with
  | PARAMATTR_Zeroext => sd (string% "zeroext")
  | PARAMATTR_Signext => sd (string% "signext")
  | PARAMATTR_Inreg => sd (string% "inreg")
  | PARAMATTR_Byval t => sd (string% "byval(") @@ dshow t @@ sd (string% ")")
  | PARAMATTR_Byref t => sd (string% "byref(") @@ dshow t @@ sd (string% ")")
  | PARAMATTR_Preallocated t => sd (string% "preallocated(") @@ dshow t @@ sd (string% ")")
  | PARAMATTR_Inalloca t => sd (string% "inalloca(") @@ dshow t @@ sd (string% ")")
  | PARAMATTR_Sret t => sd (string% "sret(") @@ dshow t @@ sd (string% ")")
  | PARAMATTR_Elementtype t => sd (string% "elementtype(") @@ dshow t @@ sd (string% ")")
  | PARAMATTR_Align a => sd (string% "align ") @@ sd (Show.show a)
  | PARAMATTR_Noalias => sd (string% "noalias")
  | PARAMATTR_Nocapture => sd (string% "nocapture")
  | PARAMATTR_Nofree => sd (string% "nofree")
  | PARAMATTR_Nest => sd (string% "nest")
  | PARAMATTR_Returned => sd (string% "returned")
  | PARAMATTR_Nonnull => sd (string% "nonnull")
  | PARAMATTR_Dereferenceable a =>
      sd (string% "dereferenceable(") @@ sd (Show.show a) @@ sd (string% ")")
  | PARAMATTR_Dereferenceable_or_null a =>
      sd (string% "dereferenceable_or_null(") @@ sd (Show.show a) @@ sd (string% ")")
  | PARAMATTR_Swiftself => sd (string% "swiftself")
  | PARAMATTR_Swiftasync => sd (string% "swiftasync")
  | PARAMATTR_Swifterror => sd (string% "swifterror")
  | PARAMATTR_Immarg => sd (string% "immarg")
  | PARAMATTR_Noundef => sd (string% "noundef")
  | PARAMATTR_Nofpclass mask =>
      sd (string% "nofpclass(") @@ dconcat (sd (string% " ")) (List.map sd (nofpclass_words mask)) @@
        sd (string% ")")
  | PARAMATTR_Nofreeobj => sd (string% "nofreeobj")
  | PARAMATTR_Alignstack a => sd (string% "alignstack(") @@ sd (Show.show a)  @@ sd (string% ")")
  | PARAMATTR_Allocalign => sd (string% "allocalign")
  | PARAMATTR_Allocptr => sd (string% "allocptr")
  | PARAMATTR_Readnone => sd (string% "readnone")
  | PARAMATTR_Readonly => sd (string% "readonly")
  | PARAMATTR_Writeonly => sd (string% "writeonly")
  | PARAMATTR_Writable => sd (string% "writable")
  | PARAMATTR_Dead_on_unwind => sd (string% "dead_on_unwind")
  | PARAMATTR_Dead_on_return none => sd (string% "dead_on_return")
  | PARAMATTR_Dead_on_return (some n) =>
      sd (string% "dead_on_return(") @@ sd (Show.show n) @@ sd (string% ")")
  | PARAMATTR_Range t a b => sd (string% "range(") @@ sd (Show.show t)
                                          @@ sd (string% " ")
                                          @@ sd (Show.show a) @@ sd (string% ", ")
                                          @@ sd (Show.show b) @@ sd (string% ")")
  | PARAMATTR_Initializes l => sd (string% "initializes(") @@ (dshow_pair_list l) @@ sd (string% ")")
  | PARAMATTR_Captures l => sd (string% "captures(") @@ (dshow_capture l) @@ sd (string% ")")

/-- Rocq: `dshowParamAttr`. -/
instance dshowParamAttr : DShow param_attr where
  dshow := show_param_attr

/-- Rocq: `show_eff`. -/
def show_eff : mem_loc × mem_access_kind → string
  | (loc, k) =>
    (match loc with
     | LOC_Default => string% ""
     | LOC_Argmem => string% "argmem: "
     | LOC_Inaccessiblemem  => string% "inaccessiblemem: "
     | LOC_Errnomem => string% "errnomem: ") ++
    (match k with
     | ACC_None => string% "none"
     | ACC_Read => string% "read"
     | ACC_Write => string% "write"
     | ACC_Readwrite => string% "readwrite")

/-- Rocq: `show_fn_attr`. -/
def show_fn_attr (f : fn_attr) : string :=
  match f with
  | FNATTR_Alignstack a => string% "alignstack(" ++ (Show.show a ++ string% ")")
  | FNATTR_Allockind kind => string% "allockind(" ++ (Show.show kind ++ string% ")")
  | FNATTR_Allocsize a1 a2 =>
      match a2 with
      | none => string% "allocsize(" ++ (Show.show a1 ++ string% ")")
      | some a => string% "allocsize(" ++ (Show.show a1 ++ (string% "," ++ (Show.show a ++ string% ")")))
  | FNATTR_Alwaysinline => string% "alwaysinline"
  | FNATTR_Builtin => string% "builtin"
  | FNATTR_Cold => string% "cold"
  | FNATTR_Convergent => string% "convergent"
  | FNATTR_Disable_sanitizer_instrumentation => string% "disable_sanitizer_instrumentation"
  | FNATTR_Fn_ret_thunk_extern => string% "fun_ret_thunk_extern"
  | FNATTR_Hot => string% "hot"
  | FNATTR_Inaccessiblememonly => string% "inaccessiblememonly"
  | FNATTR_Inaccessiblemem_or_argmemonly => string% "inaccessiblemem_or_argmemonly"
  | FNATTR_Inlinehint => string% "inlinehint"
  | FNATTR_Jumptable => string% "jumptable"
  | FNATTR_Minsize => string% "minsize"
  | FNATTR_Naked => string% "naked"
  | FNATTR_No_jump_tables => string% "no-jump-tables"
  | FNATTR_Nobuiltin => string% "nobuiltin"
  | FNATTR_Noduplicate => string% "noduplicate"
  | FNATTR_Nofree => string% "nofree"
  | FNATTR_Noimplicitfloat => string% "noimplicitfloat"
  | FNATTR_Noinline => string% "noinline"
  | FNATTR_Nomerge => string% "nomerge"
  | FNATTR_Nonlazybind => string% "nonlazybind"
  | FNATTR_Noprofile => string% "noprofile"
  | FNATTR_Noredzone => string% "noredzone"
  | FNATTR_Indirect_tls_seg_refs => string% "indirect-tls-seg-refs"
  | FNATTR_Noreturn => string% "noreturn"
  | FNATTR_Norecurse => string% "norecurse"
  | FNATTR_Willreturn => string% "willreturn"
  | FNATTR_Nosync => string% "nosync"
  | FNATTR_Nounwind => string% "nounwind"
  | FNATTR_Nocreateundeforpoison => string% "nocreateundeforpoison"
  | FNATTR_Nosanitize_bounds => string% "nosanitize_bounds"
  | FNATTR_Nosanitize_coverage => string% "nosanitize_coverage"
  | FNATTR_Null_pointer_is_valid => string% "null_pointer_is_valid"
  | FNATTR_Optforfuzzing => string% "optforfuzzing"
  | FNATTR_Optnone => string% "optnone"
  | FNATTR_Optsize => string% "optsize"
  | FNATTR_Readnone => string% "readnone"
  | FNATTR_Readonly => string% "readonly"
  | FNATTR_Writeonly => string% "writeonly"
  | FNATTR_Argmemonly => string% "argmemonly"
  | FNATTR_Returns_twice => string% "returns_twice"
  | FNATTR_Safestack => string% "safestack"
  | FNATTR_Sanitize_address => string% "sanitize_address"
  | FNATTR_Sanitize_memory => string% "sanitize_memory"
  | FNATTR_Sanitize_thread => string% "sanitize_thread"
  | FNATTR_Sanitize_hwaddress => string% "sanitize_hwaddress"
  | FNATTR_Sanitize_memtag => string% "sanitize_memtag"
  | FNATTR_Speculative_load_hardening => string% "speculative_load_hardening"
  | FNATTR_Speculatable => string% "speculatable"
  | FNATTR_Ssp => string% "ssp"
  | FNATTR_Sspstrong => string% "sspstrong"
  | FNATTR_Sspreq => string% "sspreq"
  | FNATTR_Strictfp => string% "strictfp"
  | FNATTR_Tls_load_hoist => string% "\"tls-load-hoist\""
  | FNATTR_Uwtable so  =>
      match so with
      | none => string% "uwtable"
      | some sync => if sync then string% "uwtable(sync)" else string% "uwtable(async)"
  | FNATTR_Nocf_check => string% "nocf_check"
  | FNATTR_Shadowcallstack => string% "shadowcallstack"
  | FNATTR_Mustprogress => string% "mustprogress"
  | FNATTR_Vscale_range min max  =>
      match max with
      | none => string% "vscale_range(" ++ (Show.show min ++ string% ")")
      | some m => string% "vscale_range(" ++ (Show.show min ++ (string% "," ++ (Show.show m ++ string% ")")))
  | FNATTR_String s => string% "\"" ++ (s ++ string% "\"")  -- "no-see"
  | FNATTR_Key_value kv =>  -- "unsafe-fp-math"="false"
      string% "\"" ++ (kv.1 ++ (string% "\"=" ++ (string% "\"" ++ (kv.2 ++ string% "\""))))
  | FNATTR_Attr_grp g => string% "#" ++ Show.show g
  | FNATTR_Memory l => string% "memory(" ++ (concat_str_sep (string% ", ") (List.map show_eff l) ++ string% ")")
  | FNATTR_UNKNOWN s => s

/-- Rocq: `showFnAttr`. -/
instance (priority := 1002) showFnAttr : Show fn_attr where
  «show» := show_fn_attr

/-- Rocq: `show_thread_local_storage`. -/
def show_thread_local_storage (tls : thread_local_storage) : string :=
  match tls with
  | TLS_NONE => string% "thread_local"  -- should never be printed
  | TLS_Localdynamic => string% "thread_local(localdynamic)"
  | TLS_Initialexec => string% "thread_local(initialexec)"
  | TLS_Localexec => string% "thread_local(localexec)"

/-- Rocq: `showTLS`. -/
instance (priority := 1002) showTLS : Show thread_local_storage where
  «show» := show_thread_local_storage

/-- Rocq: `show_icmp`. -/
def show_icmp (cmp : icmp) : string :=
  match cmp with
  | icmp.Eq  => string% "eq"
  | icmp.Ne  => string% "ne"
  | Ugt => string% "ugt"
  | Uge => string% "uge"
  | Ult => string% "ult"
  | Ule => string% "ule"
  | Sgt => string% "sgt"
  | Sge => string% "sge"
  | Slt => string% "slt"
  | Sle => string% "sle"

/-- Rocq: `showICmp`. -/
instance (priority := 1002) showICmp : Show icmp where
  «show» := show_icmp

/-- Rocq: `show_fcmp` ("Removed f's"). -/
def show_fcmp (cmp : fcmp) : string :=
  match cmp with
  | FFalse => string% "false"
  | FOeq => string% "oeq"
  | FOgt => string% "ogt"
  | FOge => string% "oge"
  | FOlt => string% "olt"
  | FOle => string% "ole"
  | FOne => string% "one"
  | FOrd => string% "ord"
  | FUno => string% "uno"
  | FUeq => string% "ueq"
  | FUgt => string% "ugt"
  | FUge => string% "uge"
  | FUlt => string% "ult"
  | FUle => string% "ule"
  | FUne => string% "une"
  | FTrue => string% "true"

/-- Rocq: `showFCmp`. -/
instance (priority := 1002) showFCmp : Show fcmp where
  «show» := show_fcmp

/-- Rocq: `show_op_nuw_nsw`. -/
def show_op_nuw_nsw (op : string) (nuw : Bool) (nsw : Bool) : string :=
  concatStr
    [ op,
      if nuw then string% " nuw" else string% "",
      if nsw then string% " nsw" else string% ""
    ]

/-- Rocq: `show_ibinop`. -/
def show_ibinop (iop : ibinop) : string :=
  match iop with
  | ibinop.Add nuw nsw  =>
      show_op_nuw_nsw (string% "add") nuw nsw

  | ibinop.Sub nuw nsw =>
      show_op_nuw_nsw (string% "sub") nuw nsw

  | ibinop.Mul nuw nsw =>
      show_op_nuw_nsw (string% "mul") nuw nsw

  | Shl nuw nsw =>
      show_op_nuw_nsw (string% "shl") nuw nsw

  | UDiv exact  => string% "udiv" ++ if exact then string% " exact" else string% ""
  | SDiv exact  => string% "sdiv" ++ if exact then string% " exact" else string% ""
  | LShr exact  => string% "lshr" ++ if exact then string% " exact" else string% ""
  | AShr exact  => string% "ashr" ++ if exact then string% " exact" else string% ""
  | URem    => string% "urem"
  | SRem    => string% "srem"
  | ibinop.And     => string% "and"
  | ibinop.Or b    => if b then string% "or disjoint" else string% "or"
  | Xor     => string% "xor"

/-- Rocq: `showIBinop`. -/
instance (priority := 1002) showIBinop : Show ibinop where
  «show» := show_ibinop

/-- Rocq: `show_fbinop`. -/
def show_fbinop (fop : fbinop) : string :=
  match fop with
  | FAdd => string% "fadd"
  | FSub => string% "fsub"
  | FMul => string% "fmul"
  | FDiv => string% "fdiv"
  | FRem => string% "frem"

/-- Rocq: `showFBinop`. -/
instance (priority := 1002) showFBinop : Show fbinop where
  «show» := show_fbinop

/-- LLVM's canonical order; `inbounds` implies `nusw`, so `nusw` is not printed next to it. Each
flag is followed by a space (Rocq: `show_gep_flags`). -/
def show_gep_flags (f : gep_flags) : string :=
  (if gep_inbounds f then string% "inbounds "
   else if gep_nusw f then string% "nusw " else string% "")
  ++ (if gep_nuw f then string% "nuw " else string% "")

/-- Rocq: `show_fast_math`. -/
def show_fast_math (fm : fast_math) : string :=
  match fm with
  | Nnan => string% "nnan"
  | Ninf => string% "ninf"
  | Nsz => string% "nsz"
  | Arcp => string% "arcp"
  | Contract => string% "contract"
  | Afn => string% "afn"
  | Reassoc => string% "reassoc"
  | Fast => string% "fast"

/-- Rocq: `showFastMath`. -/
instance (priority := 1002) showFastMath : Show fast_math where
  «show» := show_fast_math

/-- Rocq: `show_pure_conversion`. -/
def show_pure_conversion (ct : pure_conversion) : string :=
  match ct with
  | Trunc nuw nsw => show_op_nuw_nsw (string% "trunc") nuw nsw
  | Zext nneg => string% "zext" ++ (if nneg then string% " nneg" else string% "")
  | Sext => string% "sext"
  | Fptrunc flags =>
      string% "fptrunc" ++ concatStr (List.map (fun f => string% " " ++ (show_fast_math f)) flags)
  | Fpext flags =>
      string% "fpext" ++ concatStr (List.map (fun f => string% " " ++ (show_fast_math f)) flags)
  | Uitofp nneg => string% "uitofp" ++ (if nneg then string% " nneg" else string% "")
  | Sitofp => string% "sitofp"
  | Fptoui => string% "fptoui"
  | Fptosi => string% "fptosi"

/-- Rocq: `ShowPureConversion`. -/
instance (priority := 1002) ShowPureConversion : Show pure_conversion where
  «show» := show_pure_conversion

/-- Rocq: `show_impure_conversion`. -/
def show_impure_conversion (ct : impure_conversion) : string :=
  match ct with
  | Inttoptr => string% "inttoptr"
  | Ptrtoint => string% "ptrtoint"
  | Ptrtoaddr => string% "ptrtoaddr"
  | Addrspacecast => string% "addrspacecast"

/-- Rocq: `ShowImpureConversion`. -/
instance (priority := 1002) ShowImpureConversion : Show impure_conversion where
  «show» := show_impure_conversion

/-- Rocq: `show_conversion_type`. -/
def show_conversion_type (ct : conversion_type) : string :=
  match ct with
  | CONV_Bitcast => string% "bitcast"
  | CONV_Pure ct => Show.show ct
  | CONV_Impure ct => Show.show ct

/-- Rocq: `ShowConversionType`. -/
instance (priority := 1002) ShowConversionType : Show conversion_type where
  «show» := show_conversion_type

/-- The byte of a `c"…"` string element (Rocq: `ex_to_nat`; "this is arbitrary, it's never going to
hit this case anyway"). -/
def ex_to_nat {T : Type} (ex : exp T) : Nat :=
  match ex with
  | EXP_Integer x => (Z.to_nat (Z.of_num_int x))
  | _ => 0

/-- Rocq: `ex_to_int`. -/
def ex_to_int {T : Type} (ex : exp T) : Z :=
  match ex with
  | EXP_Integer x => Z.of_num_int x
  | _ => 0

/-- A byte of a `c"…"` string: itself if printable, else `\` and its two hexadecimal digits
(Rocq: `show_c_string`). -/
def show_c_string {T : Type} (ex : exp T) : string :=
  let n : Nat := ex_to_nat ex
  let x : Z := ex_to_int ex
  if (Nat.blt n 32 || Nat.blt 126 n) then (
      let conversion := HexadecimalString.NilEmpty.string_of_uint (N.to_hex_uint (Z.to_N x))
      if Nat.beq (string.length (conversion)) (Z.to_nat 1) then string% "\\0" ++ conversion
      else string% "\\" ++ conversion
    )
  -- Special case for decimal 34/hex 22
  else if Nat.beq n 34 then string% "\\22"
  -- Special case for decimal 92/hex 5C
  else if Nat.beq n 92 then string% "\\\\"
       else (string.string_of_list_ascii ((ascii.ascii_of_nat n) :: []))

/-- Rocq: `dshow_c_string`. -/
def dshow_c_string {T : Type} (ex : exp T) : DString :=
  sd (show_c_string ex)

/-- Rocq: `add_parens`. -/
def add_parens (b : Bool) (ds : DString) : DString :=
  if b then sd (string% "(") @@ ds @@ sd (string% ")") else ds

/-- Rocq: `dshow_bool`. -/
def dshow_bool (b : Bool) (s : string) : DString :=
  if b then (sd s) else DList_empty

/-- Rocq: `show_float_hex_type`. -/
def show_float_hex_type (ht : float_hex_type) : string :=
  match ht with
  | FH_X => string% "0x"
  | FH_K => string% "0xK"
  | FH_L => string% "0xL"
  | FH_M => string% "0xM"
  | FH_H => string% "0xH"
  | FH_R => string% "0xR"

/-- Float literals as parsed (Rocq: `show_float_syntax`). -/
def show_float_syntax (f : float_syntax) : string :=
  match f with
  | FS_decimal (Decimal.decimal.Decimal i f) =>
      (DecimalString.NilEmpty.string_of_int i) ++
        (string% "." ++ (DecimalString.NilEmpty.string_of_uint f))
  | FS_decimal (Decimal.decimal.DecimalExp i f e) =>
      (DecimalString.NilEmpty.string_of_int i) ++
        (string% "." ++ ((DecimalString.NilEmpty.string_of_uint f) ++ (string% "e" ++
          (DecimalString.NilEmpty.string_of_int e))))
  | FS_hex ht u => (show_float_hex_type ht) ++ (HexadecimalString.NilEmpty.string_of_uint u)

/-- Rocq: `showFloatSyntax`. -/
instance (priority := 1002) showFloatSyntax : Show float_syntax where
  «show» := show_float_syntax

/-- Rocq: `fast_math_list_to_dstring`. -/
def fast_math_list_to_dstring (fmath : List fast_math) : DString :=
  sd
    (match fmath with
     | [] => string% " "
     | _ => string% " " ++ (string.concat (string% " ") (List.map (fun x => Show.show x) fmath) ++
              string% " "))

/-- The size of the second component of an element of a list is below the list's (not part of the
port). -/
private theorem sizeOf_snd_lt_of_mem {α β : Type} [SizeOf α] [SizeOf β] {x : α × β}
    {l : List (α × β)} (h : x ∈ l) : sizeOf x.2 < sizeOf l := by
  have h1 := List.sizeOf_lt_of_mem h
  have h2 : sizeOf x.2 < sizeOf x := by cases x; simp_wf; omega
  omega

mutual

/-- Values and constant expressions; `b`: whether a constant expression is an operand, printed
with its type and in parentheses (Rocq: `dshow_exp`). -/
def dshow_exp {T : Type} [DShow T] (b : Bool) (v : exp T) : DString :=
  match v with
  | EXP_Ident id => dshow id
  | EXP_Integer x => sd (Show.show x)
  | EXP_Float f => sd (Show.show f)
  | EXP_Bool b => sd (Show.show b)
  | EXP_Null => sd (string% "null")
  | EXP_Zero_initializer => sd (string% "zeroinitializer")
  -- see notes on cstring on LLVMAst.v
  | EXP_Cstring elts => sd (string% "c") @@ sd (string% "\"") @@
                         DList_join (List.map (fun (ty, ex) => (dshow_c_string ex)) elts) @@
                         sd (string% "\"")

  | EXP_Undef => sd (string% "undef")

  | EXP_Poison => sd (string% "poison")

  | EXP_Struct fields =>
      sd (string% "{") @@ comma_sep fields @@ sd (string% "}")

  | EXP_Packed_struct fields =>
      sd (string% "<{") @@ comma_sep fields @@ sd (string% "}>")

  | EXP_Array elts =>
      sd (string% "[") @@ comma_sep elts @@ sd (string% "]")

  | EXP_Vector elts =>
      sd (string% "<") @@ comma_sep elts @@ sd (string% ">")

  | OP_IBinop iop t v1 v2 =>
      let second_expression :=
        if b
        then dshow t @@ sd (string% " ") @@ dshow_exp true v2
        else dshow_exp true v2
      sd (Show.show iop) @@ sd (string% " ") @@
        add_parens b (dshow t @@ sd (string% " ") @@ dshow_exp true v1 @@ sd (string% ", ") @@
          second_expression)

  | OP_ICmp s cmp t v1 v2 =>
      let second_expression :=
        if b
        then dshow t @@ sd (string% " ") @@ dshow_exp true v2
        else dshow_exp true v2
      let ss :=
        if s then string% "samesign " else string% ""
      list_to_DString [string% "icmp ", ss, Show.show cmp, string% " "] @@
        add_parens b (dshow t @@ sd (string% " ") @@ dshow_exp true v1 @@ sd (string% ", ") @@
          second_expression)

  | OP_FBinop fop fmath t v1 v2 =>
      let fmath_string := fast_math_list_to_dstring fmath
      list_to_DString [Show.show fop, string% " "] @@
        add_parens b (fmath_string @@ dshow t @@ sd (string% " ") @@ dshow_exp true v1 @@
          sd (string% ", ") @@ dshow_exp true v2)

  | OP_Fneg fmath v =>
      let fmath_string := fast_math_list_to_dstring fmath
      let (t, exp) := v
      list_to_DString [string% "fneg", string% " "] @@
        add_parens b (fmath_string @@ dshow t @@ sd (string% " ") @@ dshow_exp true exp)

  | OP_FCmp cmp fmath t v1 v2 =>
      let fmath_string := fast_math_list_to_dstring fmath
      sd (string% "fcmp") @@ fmath_string @@
        add_parens b (list_to_DString [Show.show cmp, string% " "] @@ dshow t @@ sd (string% " ") @@
          dshow_exp true v1 @@ sd (string% ", ") @@ dshow_exp true v2)

  | OP_Conversion conv t_from v t_to =>
      list_to_DString [Show.show conv, string% " "] @@
        add_parens b (dshow t_from @@ sd (string% " ") @@ dshow_exp true v @@
          sd (string% " to ") @@ dshow t_to)

  | OP_GetElementPtr flags t ptrval idxs =>
      let (tptr, exp) := ptrval
      sd (string% "getelementptr ") @@ sd (show_gep_flags flags) @@
        add_parens b (dshow t @@ sd (string% ", ") @@ dshow tptr @@ sd (string% " ") @@
          dshow_exp true exp @@
          List.foldl (fun str te =>
              str @@ sd (string% ", ") @@ dshow te.1 @@ sd (string% " ") @@ dshow_exp true te.2)
            DList_empty idxs)

  | OP_ExtractElement vec idx =>
      let (tptr, exp) := vec
      let (tidx, iexp) := idx
      sd (string% "extractelement ") @@
        add_parens b (dshow tptr @@ sd (string% " ") @@ dshow_exp true exp @@ sd (string% ", ") @@
          dshow tidx @@ sd (string% " ") @@  dshow_exp true iexp)

  | OP_InsertElement vec elt idx =>
      let (tptr, exp) := vec
      let (telt, eexp) := elt
      let (tidx, iexp) := idx
      sd (string% "insertelement ") @@
        add_parens b (dshow tptr @@ sd (string% " ") @@ dshow_exp true exp @@ sd (string% ", ") @@
          dshow telt @@ sd (string% " ") @@
          dshow_exp true eexp @@ sd (string% ", ") @@ dshow tidx @@ sd (string% " ") @@
          dshow_exp true iexp)

  | OP_ShuffleVector vec1 vec2 idxmask =>
      let (type1, expression1) := vec1
      let (type2, expression2) := vec2
      let (type3, expression3) := idxmask
      sd (string% "shufflevector ") @@
        add_parens b (dshow type1 @@ dshow_exp true expression1 @@ sd (string% ", ") @@
          dshow type2 @@ dshow_exp true expression2 @@
          sd (string% ", ") @@ dshow type3 @@ dshow_exp true expression3)
  -- This one, extractValue
  | OP_ExtractValue vec idxs =>
      let (tptr, exp) := vec
      sd (string% "extractvalue ") @@
        add_parens b (dshow tptr @@ sd (string% " ") @@ dshow_exp true exp @@ sd (string% ", ") @@
          concat_DString (sd (string% ", ")) (List.map (fun x => sd (Show.show x)) idxs))

  | OP_InsertValue vec elt idxs =>
      let (tptr, exp) := vec
      let (telt, eexp) := elt
      sd (string% "insertvalue ") @@
        add_parens b (dshow tptr @@ sd (string% " ") @@ dshow_exp false exp @@ sd (string% ", ") @@
          dshow telt @@ sd (string% " ") @@
          dshow_exp false eexp @@ sd (string% ", ") @@
          concat_DString (sd (string% ", ")) (List.map (fun x => sd (Show.show x)) idxs))

  | OP_Select fmath (tc, cnd) (t1, v1) (t2, v2) =>
      let fmath_string := fast_math_list_to_dstring fmath
      sd (string% "select") @@ fmath_string @@
        add_parens b (dshow tc @@ sd (string% " ") @@ dshow_exp true cnd @@ sd (string% ", ") @@
          dshow t1 @@ sd (string% " ") @@
          dshow_exp true v1  @@ sd (string% ", ") @@ dshow t2 @@ sd (string% " ") @@
          dshow_exp true v2)

  | OP_Freeze (ty, ex) =>
      sd (string% "freeze ") @@ add_parens b (dshow ty @@ sd (string% " ") @@ dshow_exp true ex)

  | EXP_Asm sideffect alignstack inteldialect unwind template operand_constraints =>
      sd (string% "asm ")
        @@ (dshow_bool sideffect (string% "sideeffect "))
        @@ (dshow_bool alignstack (string% "alignstack "))
        @@ (dshow_bool inteldialect (string% "inteldialect "))
        @@ (dshow_bool unwind (string% "unwind "))
        @@ sd (string% "\"") @@ sd template @@ sd (string% "\", ")
        @@ sd (string% "\"") @@ sd operand_constraints @@ sd (string% "\"")
  | EXP_Metadata m => (dshow_metadata m)
  | EXP_Splat elt =>
      let (tp, exp) := elt
      sd (string% "splat (") @@ dshow tp @@ sd (string% " ") @@ dshow_exp false exp @@
        sd (string% ")")
  | EXP_BlockAddress fn blk =>
      sd (string% "blockaddress(@") @@ dshow_raw_id fn @@ sd (string% ", %") @@ dshow_raw_id blk @@
        sd (string% ")")
termination_by sizeOf v
decreasing_by
  all_goals
    simp_wf <;> first
      | omega
      | (have := sizeOf_snd_lt_of_mem ‹_ ∈ _›; omega)
where
  /-- Rocq's local function `comma_sep` of `dshow_exp`. -/
  comma_sep (vals : List (T × exp T)) : DString :=
    concat_DString (sd (string% ", "))
      (List.map (fun te =>
              DList_join [dshow te.1, sd (string% " ")] @@
                dshow_exp false te.2) vals)
  termination_by sizeOf vals
  decreasing_by
    all_goals
      simp_wf <;> first
        | omega
        | (have := sizeOf_snd_lt_of_mem ‹_ ∈ _›; omega)

/-- Rocq: `dshow_metadata`. -/
def dshow_metadata {T : Type} [DShow T] (md : metadata T) : DString :=
  match md with
  | METADATA_Null => sd (string% "null")
  | METADATA_Const tv => let (t, e) := tv; (dshow t) @@ sd (string% " ") @@ dshow_exp false e
  | METADATA_Id i => sd (string% "!") @@ dshow i
  | METADATA_Node mds => sd (string% "!{")
                          @@ concat_DString (sd (string% " , ")) (List.map dshow_metadata mds)
                          @@ sd (string% "}")
  | METADATA_Pair md1 md2 => dshow_metadata md1 @@ sd (string% " ") @@ dshow_metadata md2
  | METADATA_Debug ds s =>
      sd (string% "!DI" ++ (ds ++ (string% "(" ++ (s ++ string% ")"))))
  -- File info never gets printed
  | METADATA_File_info _ => DList_empty
termination_by sizeOf md
decreasing_by
  all_goals
    simp_wf <;> first
      | omega
      | (have := List.sizeOf_lt_of_mem ‹_ ∈ _›; omega)

end

/-- Rocq: `dshowExp`. -/
instance dshowExp {T : Type} [DShow T] : DShow (exp T) where
  dshow := dshow_exp false

/-- Rocq: `dshowMetadata`, declared as an instance with an argument `md` that instance resolution
cannot find (so never used as one); a `def` here, Lean rejecting such an instance. -/
@[instance_reducible]
def dshowMetadata {T : Type} [DShow T] (md : metadata T) : DShow (metadata T) where
  dshow := dshow_metadata

/-- Rocq: `dshowTExp`. -/
instance dshowTExp {T : Type} [DShow T] : DShow (texp T) where
  dshow te := let (t, e) := te; dshow t @@ sd (string% " ") @@ dshow e

/-- Rocq: `show_phi_block`. -/
def show_phi_block {T : Type} [DShow T] (p : block_id × exp T) : DString :=
  let (bid, e) := p
  sd (string% "[ ") @@ dshow_exp true e @@ list_to_DString [string% ", ", string% "%"] @@ dshow bid @@
    sd (string% " ]")

/-- Rocq: `dshowPhi`. -/
instance dshowPhi {T : Type} [DShow T] : DShow (phi T) where
  dshow p :=
    let (Phi fm t phis) := p
    DList_join [sd (string% "phi"), fast_math_list_to_dstring fm, dshow t, sd (string% " ")] @@
      concat_DString (sd (string% ", ")) (List.map show_phi_block phis)

/-- Rocq: `show_opt_prefix`. -/
def show_opt_prefix {A : Type u} [Show A] («prefix» : string) (ma : Option A) : string :=
  match ma with
  | none   => string% ""
  | some a => «prefix» ++ Show.show a

/-- Rocq: `dshow_opt_prefix`. -/
def dshow_opt_prefix {A : Type u} [DShow A] («prefix» : DString) (ma : Option A) : DString :=
  match ma with
  | none   => sd (string% "")
  | some a => «prefix» @@ dshow a

/-- Rocq: `show_opt_list`. -/
def show_opt_list {A : Type u} [Show A] (ma : Option A) : List string :=
  match ma with
  | none   => []
  | some a => [Show.show a]

/-- Rocq: `dshow_opt_list`. -/
def dshow_opt_list {A : Type u} [DShow A] (ma : Option A) : List DString :=
  match ma with
  | none   => []
  | some a => [dshow a]

/-- Rocq: `show_ordering`. -/
def show_ordering (o : ordering) : string :=
  match o with
  | Unordered => string% "unordered"
  | Monotonic => string% "monotonic"
  | Acquire => string% "acquire"
  | Release => string% "release"
  | Acq_rel => string% "acq_rel"
  | Seq_cst => string% "seq_cst"

/-- Rocq: `dshowOrdering`. -/
instance dshowOrdering : DShow ordering where
  dshow := fun o => sd (show_ordering o)

/-- Rocq: `show_cmpxchg`. -/
def show_cmpxchg {T : Type} [DShow T] (c : cmpxchg T) : DString :=
  let p_weak :=
    sd
      (match c.c_weak with
       | none => string% ""
       | some _ => string% "weak ")
  let p_volatile :=
    sd
      (match c.c_volatile with
       | none => string% ""
       | some x => string% "volatile ")
  let p_syncscope :=
    sd
      (match c.c_syncscope with
       | none => string% ""
       | some x => string% "syncscope(" ++ (Show.show x ++ string% ") "))
  let p_align :=
    sd
      (match c.c_align with
       | none => string% ""
       | some x => string% ", align " ++ Show.show x)

  DList_join
    [sd (string% "cmpxchg "),
     p_weak,
     p_volatile,
     dshow c.c_ptr,
     sd (string% ", "),
     dshow c.c_cmp,
     sd (string% ", "),
     dshow c.c_new,
     sd (string% " "),
     p_syncscope,
     dshow c.c_success_ordering,
     sd (string% " "),
     dshow c.c_failure_ordering,
     p_align
    ]

/-- Rocq: `dshowCmpxchg`. -/
instance dshowCmpxchg {T : Type} [DShow T] : DShow (cmpxchg T) where
  dshow := show_cmpxchg

/-- Rocq: `show_a_rmw_operation`. -/
def show_a_rmw_operation (a : atomic_rmw_operation) : string :=
  match a with
  | Axchg => string% "xchg"
  | Aadd  => string% "add"
  | Asub => string% "sub"
  | Aand => string% "and"
  | Anand => string% "nand"
  | Aor  => string% "or"
  | Axor => string% "xor"
  | Amax => string% "max"
  | Amin => string% "min"
  | Aumax => string% "umax"
  | Aumin => string% "umin"
  | Afadd => string% "fadd"
  | Afsub => string% "fsub"
  | Afmax => string% "fmax"
  | Afmin => string% "fmin"
  | Afmaximum => string% "fmaximum"
  | Afminimum => string% "fminimum"
  | Auinc_wrap => string% "uinc_wrap"
  | Audec_wrap => string% "udec_wrap"
  | Ausub_cond => string% "usub_cond"
  | Ausub_sat => string% "usub_sat"

/-- Rocq: `showARmwOperation`. -/
instance (priority := 1002) showARmwOperation : Show atomic_rmw_operation where
  «show» := show_a_rmw_operation

/-- Rocq: `show_atomic_rmw`. -/
def show_atomic_rmw {T : Type} [DShow T] (a : atomicrmw T) : DString :=
  let p_volatile := match a.a_volatile with
                    | none => string% ""
                    | some _ => string% "volatile "
  let p_syncscope := match a.a_syncscope with
                     | none => string% ""
                     | some x => string% "syncscope(" ++ (Show.show x ++ string% ") ")

  let p_align := match a.a_align with
                 | none => string% ""
                 | some x => string% ", align " ++ Show.show x

  DList_join
    [sd (string% "atomicrmw "),
     sd p_volatile,
     sd (Show.show a.a_operation),
     sd (string% " "),
     dshow a.a_ptr,
     sd (string% ", "),
     dshow a.a_val,
     sd (string% " "),
     sd p_syncscope,
     dshow a.a_ordering,
     sd p_align]

/-- Rocq: `showAtomicrmw` (a `DShow`, despite its name). -/
instance showAtomicrmw {T : Type} [DShow T] : DShow (atomicrmw T) where
  dshow := show_atomic_rmw

/-- Rocq: `show_unnamed_addr`. -/
def show_unnamed_addr (u : unnamed_addr) : string :=
  match u with
  | Unnamed_addr => string% "unnamed_addr"
  | Local_Unnamed_addr => string% "local_unnamed_addr"

/-- Rocq: `showUnnamedAddr`. -/
instance (priority := 1002) showUnnamedAddr : Show unnamed_addr where
  «show» := show_unnamed_addr

/-- Rocq: `show_tailcall`. -/
def show_tailcall (t : tailcall) : string :=
  match t with
  | Tail => string% "tail"
  | Musttail => string% "musttail"
  | Notail => string% "notail"

/-- Rocq: `showTailcall`. -/
instance (priority := 1002) showTailcall : Show tailcall where
  «show» := show_tailcall

/-- Rocq: `dshow_texp` (the expression as an operand, unlike `dshowTExp`). -/
def dshow_texp {T : Type} [DShow T] (x : texp T) : DString :=
  let (t, exp) := x
  dshow t @@ sd (string% " ") @@ dshow_exp true exp

/-- Rocq: `show_opt_space`. -/
def show_opt_space {A : Type u} (x : Option A) : string :=
  match x with
  | some _ => string% " "
  | none => string% ""

/-- Rocq: `show_call_arg`. -/
def show_call_arg {T : Type} [DShow T] (x : texp T × List param_attr) : DString :=
  let (te, atts) := x
  let (t, e) := te
  let attrs := concat_DString (sd (string% " ")) (List.map dshow atts) @@ sd (string% " ")
  dshow t @@ sd (string% " ") @@
  attrs @@ dshow_exp true e

/-- Rocq: `dshowCallArg`. -/
instance dshowCallArg {T : Type} [DShow T] : DShow (texp T × List param_attr) where
  dshow := show_call_arg

/-- Rocq: `dshow_metadata_list`. -/
def dshow_metadata_list {T : Type} [DShow T] (ml : List (metadata T)) : DString :=
  concat_DString (sd (string% " ")) (List.map dshow_metadata ml)

/-- Rocq: `dnewline`. -/
def dnewline : DString := sd newline

/-- Rocq: `dshow_clause`. -/
def dshow_clause {T : Type} [DShow T] (c : landingpad_clause T) : DString :=
  match c with
  | CATCH t => (sd (string% "catch ")) @@ dshow_texp t @@ dnewline
  | FILTER t => (sd (string% "filter ")) @@ dshow_texp t @@ dnewline

/-- Rocq: `show_syncscope`. -/
def show_syncscope (str : string) : string :=
  string% "syncscope(\"" ++ (str ++ string% "\")")

/-- Rocq: `ann_str`. -/
def ann_str {A : Type u} {B : Type} (l : List A) (k : A → Option B) (to_str : B → string) : string :=
  match find_option k l with
  | none => string% ""
  | some b => to_str b

/-- Rocq: `show_operand`. -/
def show_operand {T : Type} [DShow T] (o : operand T) : DString :=
  match o with
  | SSA_value t => dshow_texp t
  | Metadata_string m => dshow_metadata m

/-- Rocq: `show_operand_bundle`. -/
def show_operand_bundle {T : Type} [DShow T] (ob : operand_bundle T) : DString :=
  (sd (string% "\"" ++ (ob_tag ob ++ string% "\"(")))
    @@
    concat_DString (sd (string% ", ")) (List.map show_operand (ob_ops ob))
    @@
    sd (string% ")")

/-- Rocq: `dshow_operand_bundles`. -/
def dshow_operand_bundles {T : Type} [DShow T] (obs : List (operand_bundle T)) : DString :=
  match obs with
  | [] =>  DList_empty
  | _ :: _ => sd (string% "[") @@ concat_DString (sd (string% ", ")) (List.map show_operand_bundle obs) @@
                sd (string% "]")

/-- What a call or invoke prints between its keyword and its argument list: fast-math flags,
calling convention, return attributes, address space, and the callee, separated by spaces (Rocq:
`dshow_callee`). -/
def dshow_callee {T : Type} [DShow T] {C A : Type u} [Show C] [Show A]
    (fast_math_flags : List fast_math) (cconv : Option C) (ret_attrs : List param_attr)
    (addrspace : Option A) (fn : texp T) : DString :=
  concat_DString (sd (string% " "))
    (List.map (fun x => sd (show_fast_math x)) fast_math_flags
     ++ (List.map sd (show_opt_list cconv)
     ++ (List.map show_param_attr ret_attrs
     ++ (List.map sd (show_opt_list addrspace)
     ++ [dshow_texp fn]))))

/-- What a call or invoke prints after its argument list: function attributes and operand
bundles, each preceded by a space (Rocq: `dshow_call_suffix`). -/
def dshow_call_suffix {T : Type} [DShow T] (fn_attrs : List fn_attr) (obs : List (operand_bundle T)) :
    DString :=
  DList_join (List.map (fun x => sd (string% " ") @@ sd (show_fn_attr x)) fn_attrs) @@
  match obs with
  | [] => DList_empty
  | _ :: _ => sd (string% " ") @@ dshow_operand_bundles obs

/-- Rocq: `dshow_instr`. -/
def dshow_instr {T : Type} [DShow T] (i : instr T) : DString :=
  match i with
  | INSTR_Comment s => sd (string% "; ") @@  sd (s ++ string% "\\n") -- include the newline

  | INSTR_Op e => dshow e

  | INSTR_Call fn args anns obs =>
      let tail := find_option ann_tail anns
      let fast_math_flags := filter_option ann_fast_math_flag anns
      let cconv := find_option ann_cconv anns
      let ret_attrs := filter_option ann_ret_attribute anns
      let addrspace := find_option ann_addrspace anns
      let fn_attrs := filter_option ann_fun_attribute anns
      sd (show_opt_prefix (string% "") tail) @@ sd (show_opt_space tail)
        @@ sd (string% "call ") @@
        dshow_callee fast_math_flags cconv ret_attrs addrspace fn
        @@ sd (string% "(") @@
        concat_DString (sd (string% ", ")) (List.map show_call_arg args) @@
        sd (string% ")") @@
        dshow_call_suffix fn_attrs obs

  | INSTR_Alloca t anns =>
      let inalloca := ann_str anns ann_inalloca (fun _ => string% "inalloca")
      let nb := find_option ann_num_elements anns
      let align := find_option ann_align anns
      list_to_DString [string% "alloca ", inalloca] @@ dshow t @@ dshow_opt_prefix (sd (string% ", ")) nb @@
        sd (show_opt_prefix (string% ", align ") align)

  | INSTR_Load t ptr anns =>
      let atomic := ann_str anns ann_atomic (fun _ => string% "atomic")
      let volatile := ann_str anns ann_volatile (fun _ => string% "volatile")
      let ss := ann_str anns ann_syncscope show_syncscope
      let ord := ann_str anns ann_ordering show_ordering
      let align := find_option ann_align anns
      let «meta» := filter_option ann_metadata anns
      let meta_str := DList_join (List.map (fun ml =>
                                              sd (string% ", ")
                                                @@ dshow_metadata_list ml) «meta»)
      concat_DString (sd (string% " ")) (List.map sd [string% "load", atomic, volatile]) @@
      (sd (string% " ")) @@
      dshow t @@ sd (string% ", ") @@ dshow_texp ptr @@
      concat_DString (sd (string% " ")) (List.map sd [ss, ord]) @@
      sd (show_opt_prefix (string% ", align ") align) @@
      meta_str

  | INSTR_Store t ptr anns =>
      let atomic := ann_str anns ann_atomic (fun _ => string% "atomic")
      let volatile := ann_str anns ann_volatile (fun _ => string% "volatile")
      let ss := ann_str anns ann_syncscope show_syncscope
      let ord := ann_str anns ann_ordering show_ordering
      let align := find_option ann_align anns
      let «meta» := filter_option ann_metadata anns
      let meta_str := DList_join (List.map (fun ml =>
                                              sd (string% ", ")
                                                @@ dshow_metadata_list ml) «meta»)
      concat_DString (sd (string% " ")) (List.map sd [string% "store", atomic, volatile]) @@
      (sd (string% " ")) @@
      dshow_texp t @@ sd (string% ", ") @@ dshow_texp ptr @@
      concat_DString (sd (string% " ")) (List.map sd [ss, ord]) @@
      sd (show_opt_prefix (string% ", align ") align) @@
      meta_str

  | INSTR_Fence syncscope ordering =>
      let printable_sync := match syncscope with
                            | none => string% ""
                            | some x => string% "[syncscope(\"" ++ (Show.show x ++ string% "\")]")
      list_to_DString [string% "fence ", printable_sync] @@
        dshow ordering @@
        sd (string% " ; yields void")

  | INSTR_AtomicCmpXchg c => dshow c

  | INSTR_AtomicRMW a => show_atomic_rmw a

  | INSTR_VAArg va_list_and_arg_list t  =>
      sd (string% "va_arg ") @@ dshow va_list_and_arg_list @@ sd (string% ", ") @@ dshow t

  | INSTR_LandingPad t b cs =>
      (sd (string% "landingpad ")) @@ dshow t @@ dnewline @@
        (if b then sd (string% "cleanup ") else DList_empty)
        @@
        DList_join (List.map dshow_clause cs)

/-- Rocq: `dshowInstr`. -/
instance dshowInstr {T : Type} [DShow T] : DShow (instr T) where
  dshow := dshow_instr

/-- Rocq: `dshow_instr_id`. -/
def dshow_instr_id (id : instr_id) : DString :=
  match id with
  | IId rid =>
      sd (string% "%") @@ dshow rid @@ sd (string% " = ")
  | IVoid n =>
      DList_empty

/-- Rocq: `dshowInstrId`. -/
instance dshowInstrId : DShow instr_id where
  dshow := dshow_instr_id

/-- Rocq: `remove_file_info` (`if is_METADATA_File_info m then …`: `some` is Rocq's first
constructor of `option`). -/
def remove_file_info {T : Type} (md : List (metadata T)) : List (metadata T) :=
  match md with
  | [] => []
  | m :: rest =>
    match is_METADATA_File_info m with
    | some _ => remove_file_info rest
    | none => m :: (remove_file_info rest)

/-- Rocq: `dshow_metadata_suffix`. -/
def dshow_metadata_suffix {T : Type} [DShow T] (md : List (metadata T)) : DString :=
  let md' := remove_file_info md
  match md' with
  | [] => DList_empty
  | _ => DList_join (List.map (fun m => sd (string% ", ") @@ (dshow_metadata m)) md')

/-- Rocq: `dshow_id_instr_metadata`. -/
def dshow_id_instr_metadata {T : Type} [DShow T] (inst : (instr_id × instr T) × List (metadata T)) :
    DString :=
  let ((iid, i), md) := inst
  (dshow_instr_id iid)
    @@
    dshow i
    @@
    (dshow_metadata_suffix md)

/-- Rocq: `dshow_id_phi_metadata`. -/
def dshow_id_phi_metadata {T : Type} [DShow T] (inst : (local_id × phi T) × List (metadata T)) :
    DString :=
  let ((iid, p), md) := inst
  sd (string% "%") @@ dshow iid @@ sd (string% " = ")
     @@
     dshow p
     @@
     (dshow_metadata_suffix md)

/-- Rocq: `show_tint_literal`. -/
def show_tint_literal (t : tint_literal) : string :=
  match t with
  | TInt_Literal sz x => string% "i" ++ (Show.show sz ++ (string% " " ++ Show.show x))

/-- Rocq: `showTintLiteral`. -/
instance (priority := 1002) showTintLiteral : Show tint_literal where
  «show» := show_tint_literal

/-- Rocq: `dshow_terminator`. -/
def dshow_terminator {T : Type} [DShow T] (t : terminator T) : DString :=
  match t with
  | TERM_Ret v => sd (string% "ret ") @@ dshow_texp v

  | TERM_Ret_void => sd (string% "ret void")

  | TERM_Br te b1 b2 =>
      sd (string% "br ") @@ dshow_texp te @@
      DList_join [sd (string% ", label %"), dshow b1, sd (string% ", label %"), dshow b2]

  | TERM_Br_1 b => sd (string% "br label %") @@ dshow b

  | TERM_Switch v def_dest brs => sd (string% "switch ") @@ dshow_texp v @@
                                  sd (string% ", label %") @@
                                  dshow def_dest @@ sd (string% " [") @@
                                  List.foldl (fun str (x, y) =>
                                      str @@ list_to_DString [Show.show x, string% ", label %"] @@
                                        dshow y @@ sd (string% " "))
                                    DList_empty brs @@
                                  sd (string% "]")

  | TERM_IndirectBr v brs _ => sd (string% "indirectbr ") @@ dshow_texp v @@ sd (string% ", [") @@
                               concat_DString (sd (string% ", "))
                                 (List.map (fun b => sd (string% "label %") @@ dshow b) brs) @@
                               sd (string% "]")

  | TERM_Resume v => sd (string% "resume ") @@ dshow_texp v

  | TERM_Invoke fn args to_label unwind_label anns obs =>
      let tail := find_option ann_tail anns
      let fast_math_flags := filter_option ann_fast_math_flag anns
      let cconv := find_option ann_cconv anns
      let ret_attrs := filter_option ann_ret_attribute anns
      let addrspace := find_option ann_addrspace anns
      let fn_attrs := filter_option ann_fun_attribute anns
      sd (string% "invoke ")
        @@
        dshow_callee fast_math_flags cconv ret_attrs addrspace fn
        @@ sd (string% "(") @@
        concat_DString (sd (string% ", ")) (List.map show_call_arg args) @@
        sd (string% ")") @@
        dshow_call_suffix fn_attrs obs @@
        sd (string% " to label %") @@ dshow to_label @@ sd (string% " ") @@
        sd (string% "unwind label %") @@ dshow unwind_label

  | TERM_Unreachable => sd (string% "unreachable")

/-- Rocq: `dshowTerminator`. -/
instance dshowTerminator {T : Type} [DShow T] : DShow (terminator T) where
  dshow := dshow_terminator

/-- Rocq: `dshow_id_terminator_metadata`. -/
def dshow_id_terminator_metadata {T : Type} [DShow T]
    (inst : (instr_id × terminator T) × List (metadata T)) : DString :=
  let ((iid, t), md) := inst
  dshow_instr_id iid
     @@
     dshow t
     @@
     (dshow_metadata_suffix md)

/-- Rocq: `dshow_lines`. -/
def dshow_lines {A : Type u} (indent : DString) (dshow_A : A → DString) (lines : List A) : DString :=
  DList_join (List.map (fun a => indent @@ dshow_A a @@ dnewline) lines)

/-- Rocq: `dshow_block`. -/
def dshow_block {T : Type} [DShow T] (indent : string) (b : block T) : DString :=
  let ind := sd indent
  let phis := dshow_lines ind dshow_id_phi_metadata (blk_phis b)
  let code := dshow_lines ind dshow_id_instr_metadata (blk_code b)
  let term := dshow_lines ind dshow_id_terminator_metadata [(blk_term b)]
  DList_join [dshow (blk_id b), sd (string% ":"), dnewline]
       @@ phis
       @@ code
       @@ term

/-- Rocq: `dshowBlock`. -/
instance dshowBlock {T : Type} [DShow T] : DShow (block T) where
  dshow := dshow_block (string% "    ")

/-- Rocq: `dshow_typ_instr`. -/
def dshow_typ_instr {T : Type} [DShow T] (typ_instr : T × instr T) : DString :=
  let (t, i) := typ_instr
  sd (string% "(") @@ dshow t @@ sd (string% ", ") @@ dshow i @@ sd (string% ")")

/-- Rocq: `dshowTypInstr`. -/
instance dshowTypInstr {T : Type} [DShow T] : DShow (T × instr T) where
  dshow := dshow_typ_instr

/-- Rocq: `dshow_arg`. -/
def dshow_arg {T : Type} [DShow T] (arg : (local_id × T) × List param_attr) : DString :=
  let ((i, t), parameter_attributes) := arg
  dshow t @@
    (match parameter_attributes with
     | [] => sd (string% "")
     | _ => sd (string% " ") @@ concat_DString (sd (string% " ")) (List.map dshow (parameter_attributes))) @@
    sd (string% " %") @@ dshow i

/-- Rocq: `dshowArg`. -/
instance dshowArg {T : Type} [DShow T] : DShow ((local_id × T) × List param_attr) where
  dshow := dshow_arg

/-- Rocq: `dshow_arg_list`. -/
def dshow_arg_list {T : Type} [DShow T] (args : List ((local_id × T) × List param_attr))
    (varargs : Bool) : DString :=
  let vararg_str :=
    if Nat.beq (List.length args) 0 then
      (if varargs then sd (string% "...") else sd (string% ""))
    else
      (if varargs then sd (string% ", ...") else sd (string% ""))
  let arg_str := concat_DString (sd (string% ", ")) (List.map dshow args)
  sd (string% "(") @@ arg_str @@ vararg_str @@ sd (string% ")")

/-! ## Definitions, declarations, globals, top-level entities -/

/-- The empty string on `none`, else the printed value and a space (Rocq: `maybe_to_string`). -/
def maybe_to_string {X : Type u} (to_string : X → string) (ox : Option X) : string :=
  match ox with
  | none => string% ""
  | some x => ((to_string x) ++ string% " ")

/-- Rocq: `maybe_to_dstring`. -/
def maybe_to_dstring {X : Type u} (to_string : X → DString) (ox : Option X) : DString :=
  match ox with
  | none => sd (string% "")
  | some x => (to_string x) @@ sd (string% " ")

/-- Rocq: `maybe_show`. -/
def maybe_show {X : Type u} [Show X] (ox : Option X) : string :=
  maybe_to_string Show.show ox

/-- Rocq: `maybe_dshow`. -/
def maybe_dshow {X : Type u} [DShow X] (ox : Option X) : DString :=
  maybe_to_dstring dshow ox

/-- Rocq: `dshow_definition`. -/
def dshow_definition (defn : definition typ (block typ × List (block typ))) : DString :=
  let name  := defn.df_prototype.dc_name
  let ftype := defn.df_prototype.dc_type
  let (return_attributes, argument_attributes) := defn.df_prototype.dc_param_attrs

  match ftype with
  | TYPE_Function ret_t args_t vararg =>
      let arg_names := defn.df_args

      -- Note: if these lists are not equal in length arguments will be dropped... Better to
      -- check and spew garbage, as this may lead to tricky to catch problems otherwise.
      let arg_length := List.length arg_names
      if !(Nat.beq arg_length (List.length args_t) && (Nat.beq arg_length (List.length argument_attributes)))
      then sd (string% "Function \"") @@ dshow name @@
             sd (string% "\" has mismatched arguments and argument attributes length")
      else
        let args := zip3 arg_names args_t argument_attributes

        let blocks :=
          let (b, bs) := df_instrs defn
          concat_DString dnewline (List.map dshow (b :: bs))

        let ret_attributes := concat_DString (sd (string% " ")) (List.map (fun x => dshow x) (return_attributes)) @@
          sd (string% " ")
        let printable_ret_attrs := ret_attributes

        let linkage := maybe_show (dc_linkage defn.df_prototype)
        let visibility := maybe_show (dc_visibility defn.df_prototype)
        let dll_storage := maybe_show (dc_dll_storage defn.df_prototype)
        let cconv := maybe_show (dc_cconv defn.df_prototype)

        let «section» :=
          maybe_to_string
            (fun s => concatStr [string% "section \"", s, string% "\" "])
            (dc_section defn.df_prototype)
        let align :=
          maybe_to_string
            (fun a => concatStr [string% "align ", Show.show a, string% " "])
            (dc_align defn.df_prototype)
        let gc := maybe_show (dc_gc defn.df_prototype)
        let personality :=
          maybe_to_string
            (fun t => concatStr [string% " personality ", Show.show t, string% " "])
            (dc_personality defn.df_prototype)

        DList_join [ list_to_DString [string% "define ", linkage, visibility, dll_storage, cconv] @@
                       printable_ret_attrs @@ dshow ret_t] @@ sd (string% " @") @@ dshow name @@
                     dshow_arg_list args vararg @@
                     list_to_DString [«section», align, gc, personality, string% " {", newline] @@
                     blocks @@
                     list_to_DString [string% "}", newline]

  | _ => sd (string% "Invalid type on function: ") @@ dshow name

/-- Rocq: `dshowDefinition`. -/
instance dshowDefinition : DShow (definition typ (block typ × List (block typ))) where
  dshow := dshow_definition

/-- Rocq: `dshow_declaration` ("Why can I not make show functions implicit?"). -/
def dshow_declaration (decl : declaration typ) : DString :=
  let name := decl.dc_name
  let (ret_attrs, args_attrs) := decl.dc_param_attrs
  match decl.dc_type with
  | TYPE_Function ret_t args_t vararg =>
      let link := maybe_show (dc_linkage decl)
      let vis := maybe_show (dc_visibility decl)
      let dll := maybe_show (dc_dll_storage decl)
      let cc := maybe_show (dc_cconv decl)

      let «section» :=
        maybe_to_string
          (fun s => concatStr [string% "section \\", s, string% "\\", string% " "])
          (dc_section decl)

      let align :=
        maybe_to_string
          (fun a => concatStr [string% ", align ", Show.show a, string% " "])
          (dc_align decl)

      let gc := maybe_show (dc_gc decl)

      let vararg_str :=
        if Nat.beq (List.length args_t) 0 then
          (if vararg then string% "..." else string% "")
        else
          (if vararg then string% ", ..." else string% "")
      sd
        (concatStr [string% "declare ", link, vis, dll, cc]) @@
        DList_join [dintersperse (sd (string% " ")) (List.map dshow ret_attrs)] @@
        sd (string% " ") @@
        dshow ret_t @@ sd (string% " @") @@ dshow name @@ sd (string% "(") @@
        dconcat (sd (string% ", ")) (List.map (fun (x, y) =>
                                                 DList_join
                                                   [dshow x, sd (string% " "),
                                                    match y with
                                                    | [] => sd (string% "")
                                                    | z :: tl => dshow z ])
                       (List.zip args_t args_attrs)) @@
        sd vararg_str @@
        sd (string% ")") @@ sd «section» @@ sd align @@ sd gc
  | _ => sd (string% "Invalid type on function: ") @@ dshow name

/-- Rocq: `dshowDeclaration`. -/
instance dshowDeclaration : DShow (declaration typ) where
  dshow := dshow_declaration

/-- Rocq: `dshow_global`. -/
def dshow_global (g : global typ) : DString :=
  let name  := g.g_ident
  let gtype := g.g_typ
  let linkage := maybe_show (g_linkage g)
  let visibility := maybe_show (g_visibility g)
  let dll_storage := maybe_show (g_dll_storage g)
  let thread_local := maybe_show (g_thread_local_storage g)
  let g_exp := match g.g_exp with
               | none => sd (string% "")
               | some e => dshow_exp true e
  let unnamed_addr := maybe_show (g_unnamed_addr g)
  let addrspace := maybe_show (g_addrspace g)
  let externally_initialized := if g.g_externally_initialized then string% "external " else string% ""
  let g_or_c := if g.g_constant then string% "constant " else string% "global "

  let «section» :=
    maybe_to_string
      (fun s => concatStr [string% ", section \"", s, string% "\""])
      (g_section g)

  let align :=
    maybe_to_string
      (fun a => concatStr [string% ", align ", Show.show a, string% " "])
      (g_align g)

  let partition :=
    maybe_to_string
      (fun a => concatStr [string% ", partition ", Show.show a, string% " "])
      (g_partition g)

  (DList_join
    [sd (string% "@"), dshow name, sd (string% " = "),
     sd linkage, sd visibility,
     sd dll_storage, sd thread_local,
     sd unnamed_addr, sd addrspace,
     sd externally_initialized])
    @@
    (if g.g_alias then
       DList_join
         [ sd (string% "alias "),
           dshow gtype,
           sd (string% ", "),
           dshow gtype,
           sd (string% "* "),
           g_exp,
           sd partition
         ]
     else
       DList_join
       [ sd g_or_c,
         dshow gtype,
         sd (string% " "),
         g_exp,
         sd «section»,
         sd align
       ])

/-- Rocq: `dshowGlobal`. -/
instance dshowGlobal : DShow (global typ) where
  dshow := dshow_global

/-- Rocq: `quoted_dstring`. -/
def quoted_dstring (str : string) : DString :=
  sd (Show.show str)

/-- Rocq: `dshow_tle`. -/
def dshow_tle (tle : toplevel_entity typ (block typ × List (block typ))) : DString :=
  match tle with
  -- Why is show_definition rather than show being used here
  | TLE_Definition defn => dshow defn
  | TLE_Comment msg => sd (string% ";") @@ quoted_dstring msg -- What if the comment is multiple lines?
  | TLE_Target tgt => sd (string% "target triple = ") @@ quoted_dstring tgt
  | TLE_Datalayout layout => sd (string% "target datalayout = ") @@ quoted_dstring layout
  | TLE_Source_filename s => sd (string% "source_filename = ") @@ quoted_dstring s
  | TLE_Declaration decl => dshow decl
  | TLE_Global g => dshow g
  | TLE_Metadata id b md => dshow_metadata id @@ sd (string% " = ") @@
                              dshow_bool b (string% "distinct ") @@
                              dshow_metadata md -- Can't use implicit
  | TLE_Type_decl id t => DList_join [dshow_ident id, sd (string% " = type "), dshow t]
  | TLE_Attribute_group i attrs =>
      DList_join
        [sd (string% "attributes #"), sd (Show.show i), sd (string% " = { "),
         dconcat (sd (string% " ")) (List.map (fun x => sd (Show.show x)) (attrs)), sd (string% " }")
        ]

/-- Rocq: `dshowTLE`. -/
instance dshowTLE : DShow (toplevel_entity typ (block typ × List (block typ))) where
  dshow := dshow_tle

/-- Rocq: `dshowProg`. -/
instance dshowProg : DShow (List (toplevel_entity typ (block typ × List (block typ)))) where
  dshow tles := dconcat (dnewline @@ dnewline) (List.map dshow_tle tles)

/-- Rocq: `show_exp` (`b` is unused: `show` is `dshow_exp false`). -/
def show_exp {T : Type} [DShow T] (b : Bool) (v : exp T) : string := Show.show v

/-- Rocq: `showProg`. -/
def showProg (p : List (toplevel_entity typ (block typ × List (block typ)))) : string := Show.show p

/-- Rocq: `show_tle`. -/
def show_tle (tle : toplevel_entity typ (block typ × List (block typ))) : string := Show.show tle

/-- Rocq: `show_typ`. -/
def show_typ (t : typ) : string := Show.show t

/-- Rocq: `show_raw_id`. -/
def show_raw_id (id : raw_id) : string := Show.show id

/-- Rocq: `showTyp`. -/
instance (priority := 1002) showTyp : Show typ where
  «show» := show_typ

/-- Rocq: `DShow_Z` (`split. intros x. apply (sd (show x)). Defined.`). -/
instance DShow_Z : DShow Z where
  dshow := fun x => sd (Show.show x)

/-- Rocq: `DShow_dtyp`. -/
instance DShow_dtyp : DShow dtyp where
  dshow := fun x => sd (show_dtyp x)

/-- Rocq: `DShow_N`. -/
instance DShow_N : DShow N where
  dshow := fun x => sd (Show.show x)

end Vellvm.Syntax.ShowAST
