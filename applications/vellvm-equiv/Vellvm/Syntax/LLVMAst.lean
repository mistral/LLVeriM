/- SPDX-License-Identifier: MIT
This file is a Lean 4 translation of part of Vellvm (commit 7f0610c), copyright the Vellvm
developers, distributed under the MIT licence (LICENSES/Vellvm-MIT.md). The translation, by Mistral
AI (2026), is distributed under the same licence. THIRD-PARTY.md lists the sources and the changes. -/
import Corelib.Numbers.BinNums
import Corelib.Init.Decimal
import Corelib.Init.Hexadecimal
import Corelib.Init.Number
import Stdlib.Strings.Ascii
import Stdlib.Strings.String
import Stdlib.ZArith.BinIntDef
import Vellvm.Utils.ListUtil

/-!
# VIR front AST (Rocq: `Vellvm.Syntax.LLVMAst`)

The AST produced by Vellvm's (unverified) OCaml parser of LLVM IR, ported literally: same
constructor names, argument order and types, and the same type parameter `T` (the type of types)
that Rocq's `Section TypedSyntax` adds to the types that use it. A front end targets
`toplevel_entities typ (block typ × List (block typ))`.

Notes on the port:
* Rocq's `A * B * C` is `(A * B) * C`; Lean's `A × B × C` is `A × (B × C)`, so the triples of
  `code`, `blk_phis` and `blk_term` are written `(A × B) × C`.
* Constructors and record projections are exported to this namespace, as Rocq names them
  unqualified, except the constructors whose names are Lean root declarations: `icmp.Eq`,
  `icmp.Ne`, `ibinop.Add`, `ibinop.Sub`, `ibinop.Mul`, `ibinop.And`, `ibinop.Or` stay qualified.
* `typ`, `exp` and `metadata` are nested inductive types, for which Lean cannot derive
  `DecidableEq`; neither do the types that contain them. (Vellvm decides equality of none of
  them.) Their derived `Repr` is display only.
* String literals are written with `string% "…"`, also in patterns (`load_metadata_attr`).
  Rocq's `find f l` is `List.find? f l`, `fold_left f l a` is `List.foldl f a l`.
-/

namespace Vellvm.Syntax.LLVMAst

open Vellvm.Utils.ListUtil

/-- The type of internal numeric values. -/
abbrev int_ast : Type := Z

/-- Parsed integer literals: `IntDecimal (Pos d)` for `1234`, `IntDecimal (Neg d)` for `-1234`,
`IntHexadecimal (Pos h)` for `u0x8000`, `IntHexadecimal (Neg h)` for `s0x8000`. -/
abbrev int_syntax : Type := Number.signed_int

/-- Source positions, which the parser attaches to every phi, instruction and terminator. -/
structure file_info : Type where
  mk_file_info ::
  filename : string
  start_line : int_ast
  start_col : int_ast
  end_line : int_ast
  end_col : int_ast
  deriving DecidableEq, Inhabited, Repr

export file_info (mk_file_info filename start_line start_col end_line end_col)

/-- Identifiers: named (`%x`, `@foo`), anonymous (`%0`), or generated (`%_RAW_0`). -/
inductive raw_id : Type where
  | Name (s : string)
  | Anon (n : int_ast)
  | Raw (n : int_ast)
  deriving DecidableEq, Inhabited, Repr

export raw_id (Name Anon Raw)

inductive ident : Type where
  | ID_Global (id : raw_id)
  | ID_Local (id : raw_id)
  deriving DecidableEq, Inhabited, Repr

export ident (ID_Global ID_Local)

/-- Floating point variants. -/
inductive floating_point_variant : Type where
  | FP_half
  | FP_bfloat
  | FP_float
  | FP_double
  | FP_fp128
  | FP_x86_fp80
  | FP_ppc_fp128
  deriving DecidableEq, Inhabited, Repr

export floating_point_variant (FP_half FP_bfloat FP_float FP_double FP_fp128 FP_x86_fp80
  FP_ppc_fp128)

/-- The boolean equality of `Scheme Equality for floating_point_variant`. -/
def floating_point_variant_beq (x y : floating_point_variant) : Bool :=
  match x, y with
  | .FP_half, .FP_half => true
  | .FP_bfloat, .FP_bfloat => true
  | .FP_float, .FP_float => true
  | .FP_double, .FP_double => true
  | .FP_fp128, .FP_fp128 => true
  | .FP_x86_fp80, .FP_x86_fp80 => true
  | .FP_ppc_fp128, .FP_ppc_fp128 => true
  | _, _ => false

/-- The decision procedure of `Scheme Equality for floating_point_variant`. -/
def floating_point_variant_eq_dec (x y : floating_point_variant) : Decidable (x = y) :=
  decEq x y

inductive typ : Type where
  | TYPE_I (sz : positive)
  | TYPE_B (sz : positive)
  | TYPE_Iptr
  | TYPE_Pointer (t : Option typ)
  | TYPE_Void
  | TYPE_FP (fp : floating_point_variant)
  | TYPE_Label
  | TYPE_Token
  | TYPE_Metadata
  | TYPE_X86_mmx
  | TYPE_Array (sz : N) (t : typ)
  | TYPE_Function (ret : typ) (args : List typ) (vararg : Bool)
  | TYPE_Struct (fields : List typ)
  | TYPE_Packed_struct (fields : List typ)
  | TYPE_Opaque
  | TYPE_Vector (sz : N) (t : typ)
  | TYPE_Identified (id : ident)
  deriving Inhabited, Repr

export typ (TYPE_I TYPE_B TYPE_Iptr TYPE_Pointer TYPE_Void TYPE_FP TYPE_Label TYPE_Token
  TYPE_Metadata TYPE_X86_mmx TYPE_Array TYPE_Function TYPE_Struct TYPE_Packed_struct TYPE_Opaque
  TYPE_Vector TYPE_Identified)

inductive linkage : Type where
  | LINKAGE_Private
  | LINKAGE_Internal
  | LINKAGE_Available_externally
  | LINKAGE_Linkonce
  | LINKAGE_Weak
  | LINKAGE_Common
  | LINKAGE_Appending
  | LINKAGE_Extern_weak
  | LINKAGE_Linkonce_odr
  | LINKAGE_Weak_odr
  | LINKAGE_External
  deriving DecidableEq, Inhabited, Repr

export linkage (LINKAGE_Private LINKAGE_Internal LINKAGE_Available_externally LINKAGE_Linkonce
  LINKAGE_Weak LINKAGE_Common LINKAGE_Appending LINKAGE_Extern_weak LINKAGE_Linkonce_odr
  LINKAGE_Weak_odr LINKAGE_External)

inductive preemption_specifier : Type where
  | PREEMPTION_Dso_preemptable
  | PREEMPTION_Dso_local
  deriving DecidableEq, Inhabited, Repr

export preemption_specifier (PREEMPTION_Dso_preemptable PREEMPTION_Dso_local)

inductive dll_storage : Type where
  | DLLSTORAGE_Dllimport
  | DLLSTORAGE_Dllexport
  deriving DecidableEq, Inhabited, Repr

export dll_storage (DLLSTORAGE_Dllimport DLLSTORAGE_Dllexport)

inductive visibility : Type where
  | VISIBILITY_Default
  | VISIBILITY_Hidden
  | VISIBILITY_Protected
  deriving DecidableEq, Inhabited, Repr

export visibility (VISIBILITY_Default VISIBILITY_Hidden VISIBILITY_Protected)

inductive cconv : Type where
  | CC_Ccc
  | CC_Fastcc
  | CC_Coldcc
  | CC_Cc (cc : int_syntax)
  | CC_Webkit_jscc
  | CC_Anyregcc
  | CC_Preserve_mostcc
  | CC_Preserve_allcc
  | CC_Cxx_fast_tlscc
  | CC_Tailcc
  | CC_Swiftcc
  | CC_Swifttailcc
  | CC_cfguard_checkcc
  deriving DecidableEq, Inhabited, Repr

export cconv (CC_Ccc CC_Fastcc CC_Coldcc CC_Cc CC_Webkit_jscc CC_Anyregcc CC_Preserve_mostcc
  CC_Preserve_allcc CC_Cxx_fast_tlscc CC_Tailcc CC_Swiftcc CC_Swifttailcc CC_cfguard_checkcc)

/-- LLVM's number for a calling convention (`llvm/IR/CallingConv.h`), so that `cc 8` and `fastcc`
are the same convention. -/
def cconv_number (c : cconv) : Z :=
  match c with
  | CC_Ccc => 0
  | CC_Fastcc => 8
  | CC_Coldcc => 9
  | CC_Cc n => Z.of_num_int n
  | CC_Webkit_jscc => 12
  | CC_Anyregcc => 13
  | CC_Preserve_mostcc => 14
  | CC_Preserve_allcc => 15
  | CC_Swiftcc => 16
  | CC_Cxx_fast_tlscc => 17
  | CC_Tailcc => 18
  | CC_cfguard_checkcc => 19
  | CC_Swifttailcc => 20

def cconv_eqb (c1 c2 : cconv) : Bool :=
  Z.eqb (cconv_number c1) (cconv_number c2)

inductive param_attr : Type where
  | PARAMATTR_Zeroext
  | PARAMATTR_Signext
  | PARAMATTR_Inreg
  | PARAMATTR_Byval (t : typ)
  | PARAMATTR_Byref (t : typ)
  | PARAMATTR_Preallocated (t : typ)
  | PARAMATTR_Inalloca (t : typ)
  | PARAMATTR_Sret (t : typ)
  | PARAMATTR_Elementtype (t : typ)
  | PARAMATTR_Align (a : int_syntax)
  | PARAMATTR_Noalias
  | PARAMATTR_Nocapture
  | PARAMATTR_Nofree
  | PARAMATTR_Nest
  | PARAMATTR_Returned
  | PARAMATTR_Nonnull
  | PARAMATTR_Dereferenceable (a : int_syntax)
  | PARAMATTR_Dereferenceable_or_null (a : int_syntax)
  | PARAMATTR_Swiftself
  | PARAMATTR_Swiftasync
  | PARAMATTR_Swifterror
  | PARAMATTR_Immarg
  | PARAMATTR_Noundef
  | PARAMATTR_Nofpclass (mask : int_ast)
  | PARAMATTR_Nofreeobj
  | PARAMATTR_Alignstack (a : int_syntax)
  | PARAMATTR_Allocalign
  | PARAMATTR_Allocptr
  | PARAMATTR_Readnone
  | PARAMATTR_Readonly
  | PARAMATTR_Writeonly
  | PARAMATTR_Writable
  | PARAMATTR_Dead_on_unwind
  | PARAMATTR_Dead_on_return (size : Option int_syntax)
  | PARAMATTR_Range (t : typ) (a b : int_syntax)
  | PARAMATTR_Initializes (l : List (int_syntax × int_syntax))
  | PARAMATTR_Captures (p : List string × List string)
  deriving Inhabited, Repr

export param_attr (PARAMATTR_Zeroext PARAMATTR_Signext PARAMATTR_Inreg PARAMATTR_Byval
  PARAMATTR_Byref PARAMATTR_Preallocated PARAMATTR_Inalloca PARAMATTR_Sret PARAMATTR_Elementtype
  PARAMATTR_Align PARAMATTR_Noalias PARAMATTR_Nocapture PARAMATTR_Nofree PARAMATTR_Nest
  PARAMATTR_Returned PARAMATTR_Nonnull PARAMATTR_Dereferenceable PARAMATTR_Dereferenceable_or_null
  PARAMATTR_Swiftself PARAMATTR_Swiftasync PARAMATTR_Swifterror PARAMATTR_Immarg PARAMATTR_Noundef
  PARAMATTR_Nofpclass PARAMATTR_Nofreeobj PARAMATTR_Alignstack PARAMATTR_Allocalign
  PARAMATTR_Allocptr PARAMATTR_Readnone PARAMATTR_Readonly PARAMATTR_Writeonly PARAMATTR_Writable
  PARAMATTR_Dead_on_unwind PARAMATTR_Dead_on_return PARAMATTR_Range PARAMATTR_Initializes
  PARAMATTR_Captures)

/-- The floating-point classes of `nofpclass(...)`, as LLVM's `FPClassTest` bits (snan 1, qnan 2,
ninf 4, nnorm 8, nsub 16, nzero 32, pzero 64, psub 128, pnorm 256, pinf 512), in LLVM's printing
order: compound names first. -/
def nofpclass_names : List (string × int_ast) :=
  [(string% "all", 1023), (string% "nan", 3), (string% "snan", 1), (string% "qnan", 2),
   (string% "inf", 516), (string% "ninf", 4), (string% "pinf", 512),
   (string% "zero", 96), (string% "nzero", 32), (string% "pzero", 64),
   (string% "sub", 144), (string% "nsub", 16), (string% "psub", 128),
   (string% "norm", 264), (string% "nnorm", 8), (string% "pnorm", 256)]

/-- The mask of `nofpclass(w1 w2 ...)`, or `none` if a word is not a class name. -/
def nofpclass_mask (words : List string) : Option int_ast :=
  List.foldl (fun acc w =>
               match acc, List.find? (fun (p : string × int_ast) =>
                                        match p with
                                        | (n, _) => string.eqb n w) nofpclass_names with
               | some m, some (_, bits) => some (Z.lor m bits)
               | _, _ => none) (some 0) words

/-- LLVM rejects an empty mask and bits outside the ten classes. -/
def nofpclass_mask_valid (mask : int_ast) : Bool :=
  Z.ltb 0 mask && Z.leb mask 1023

/-- The class names that `nofpclass` prints for a mask. -/
def nofpclass_words (mask : int_ast) : List string :=
  Prod.snd (List.foldl (fun (acc : int_ast × List string) (p : string × int_ast) =>
                          match acc, p with
                          | (m, ws), (n, bits) =>
                            if Z.eqb (Z.land m bits) bits
                            then (Z.ldiff m bits, ws ++ [n])
                            else (m, ws)) (mask, []) nofpclass_names)

inductive frame_pointer_val : Type where
  | FRAMEPTR_None
  | FRAMEPTR_Non_leaf
  | FRAMEPTR_All
  deriving DecidableEq, Inhabited, Repr

export frame_pointer_val (FRAMEPTR_None FRAMEPTR_Non_leaf FRAMEPTR_All)

inductive mem_loc : Type where
  | LOC_Default
  | LOC_Argmem
  | LOC_Inaccessiblemem
  | LOC_Errnomem
  deriving DecidableEq, Inhabited, Repr

export mem_loc (LOC_Default LOC_Argmem LOC_Inaccessiblemem LOC_Errnomem)

inductive mem_access_kind : Type where
  | ACC_None
  | ACC_Read
  | ACC_Write
  | ACC_Readwrite
  deriving DecidableEq, Inhabited, Repr

export mem_access_kind (ACC_None ACC_Read ACC_Write ACC_Readwrite)

inductive fn_attr : Type where
  | FNATTR_Alignstack (a : int_syntax)
  | FNATTR_Allockind (kind : string)
  | FNATTR_Allocsize (a1 : int_syntax) (a2 : Option int_syntax)
  | FNATTR_Alwaysinline
  | FNATTR_Builtin
  | FNATTR_Cold
  | FNATTR_Convergent
  | FNATTR_Disable_sanitizer_instrumentation
  | FNATTR_Fn_ret_thunk_extern
  | FNATTR_Hot
  | FNATTR_Inaccessiblememonly
  | FNATTR_Inaccessiblemem_or_argmemonly
  | FNATTR_Inlinehint
  | FNATTR_Jumptable
  | FNATTR_Minsize
  | FNATTR_Naked
  | FNATTR_No_jump_tables
  | FNATTR_Nobuiltin
  | FNATTR_Noduplicate
  | FNATTR_Nofree
  | FNATTR_Noimplicitfloat
  | FNATTR_Noinline
  | FNATTR_Nomerge
  | FNATTR_Nonlazybind
  | FNATTR_Noprofile
  | FNATTR_Noredzone
  | FNATTR_Indirect_tls_seg_refs
  | FNATTR_Noreturn
  | FNATTR_Norecurse
  | FNATTR_Willreturn
  | FNATTR_Nosync
  | FNATTR_Nounwind
  | FNATTR_Nocreateundeforpoison
  | FNATTR_Nosanitize_bounds
  | FNATTR_Nosanitize_coverage
  | FNATTR_Null_pointer_is_valid
  | FNATTR_Optforfuzzing
  | FNATTR_Optnone
  | FNATTR_Optsize
  | FNATTR_Readnone
  | FNATTR_Readonly
  | FNATTR_Writeonly
  | FNATTR_Argmemonly
  | FNATTR_Returns_twice
  | FNATTR_Safestack
  | FNATTR_Sanitize_address
  | FNATTR_Sanitize_memory
  | FNATTR_Sanitize_thread
  | FNATTR_Sanitize_hwaddress
  | FNATTR_Sanitize_memtag
  | FNATTR_Speculative_load_hardening
  | FNATTR_Speculatable
  | FNATTR_Ssp
  | FNATTR_Sspstrong
  | FNATTR_Sspreq
  | FNATTR_Strictfp
  | FNATTR_Tls_load_hoist
  /-- `None` and `Some false` are `async`, `Some true` is `sync`. -/
  | FNATTR_Uwtable (sync : Option Bool)
  | FNATTR_Nocf_check
  | FNATTR_Shadowcallstack
  | FNATTR_Mustprogress
  | FNATTR_Vscale_range (min : int_syntax) (max : Option int_syntax)
  /-- The string attributes that have no constructor of their own. -/
  | FNATTR_String (s : string)
  /-- The key-value attributes that have no constructor of their own. -/
  | FNATTR_Key_value (kv : string × string)
  | FNATTR_Attr_grp (g : int_ast)
  /-- A syntactic representation of the constraints of the `memory` attribute. -/
  | FNATTR_Memory (effs : List (mem_loc × mem_access_kind))
  | FNATTR_UNKNOWN (s : string)
  deriving DecidableEq, Inhabited, Repr

export fn_attr (FNATTR_Alignstack FNATTR_Allockind FNATTR_Allocsize FNATTR_Alwaysinline
  FNATTR_Builtin FNATTR_Cold FNATTR_Convergent FNATTR_Disable_sanitizer_instrumentation
  FNATTR_Fn_ret_thunk_extern FNATTR_Hot FNATTR_Inaccessiblememonly
  FNATTR_Inaccessiblemem_or_argmemonly FNATTR_Inlinehint FNATTR_Jumptable FNATTR_Minsize
  FNATTR_Naked FNATTR_No_jump_tables FNATTR_Nobuiltin FNATTR_Noduplicate FNATTR_Nofree
  FNATTR_Noimplicitfloat FNATTR_Noinline FNATTR_Nomerge FNATTR_Nonlazybind FNATTR_Noprofile
  FNATTR_Noredzone FNATTR_Indirect_tls_seg_refs FNATTR_Noreturn FNATTR_Norecurse
  FNATTR_Willreturn FNATTR_Nosync FNATTR_Nounwind FNATTR_Nocreateundeforpoison
  FNATTR_Nosanitize_bounds FNATTR_Nosanitize_coverage FNATTR_Null_pointer_is_valid
  FNATTR_Optforfuzzing FNATTR_Optnone FNATTR_Optsize FNATTR_Readnone FNATTR_Readonly
  FNATTR_Writeonly FNATTR_Argmemonly FNATTR_Returns_twice FNATTR_Safestack FNATTR_Sanitize_address
  FNATTR_Sanitize_memory FNATTR_Sanitize_thread FNATTR_Sanitize_hwaddress FNATTR_Sanitize_memtag
  FNATTR_Speculative_load_hardening FNATTR_Speculatable FNATTR_Ssp FNATTR_Sspstrong FNATTR_Sspreq
  FNATTR_Strictfp FNATTR_Tls_load_hoist FNATTR_Uwtable FNATTR_Nocf_check FNATTR_Shadowcallstack
  FNATTR_Mustprogress FNATTR_Vscale_range FNATTR_String FNATTR_Key_value FNATTR_Attr_grp
  FNATTR_Memory FNATTR_UNKNOWN)

inductive thread_local_storage : Type where
  | TLS_NONE
  | TLS_Localdynamic
  | TLS_Initialexec
  | TLS_Localexec
  deriving DecidableEq, Inhabited, Repr

export thread_local_storage (TLS_NONE TLS_Localdynamic TLS_Initialexec TLS_Localexec)

abbrev local_id : Type := raw_id
abbrev global_id : Type := raw_id
abbrev block_id : Type := raw_id
abbrev function_id : Type := global_id

inductive icmp : Type where
  | Eq | Ne | Ugt | Uge | Ult | Ule | Sgt | Sge | Slt | Sle
  deriving DecidableEq, Inhabited, Repr

-- `Eq` and `Ne` are Lean root declarations: write `icmp.Eq`, `icmp.Ne`.
export icmp (Ugt Uge Ult Ule Sgt Sge Slt Sle)

inductive fcmp : Type where
  | FFalse | FOeq | FOgt | FOge | FOlt | FOle | FOne | FOrd | FUno | FUeq | FUgt | FUge | FUlt
  | FUle | FUne | FTrue
  deriving DecidableEq, Inhabited, Repr

export fcmp (FFalse FOeq FOgt FOge FOlt FOle FOne FOrd FUno FUeq FUgt FUge FUlt FUle FUne FTrue)

inductive ibinop : Type where
  | Add (nuw : Bool) (nsw : Bool)
  | Sub (nuw : Bool) (nsw : Bool)
  | Mul (nuw : Bool) (nsw : Bool)
  | Shl (nuw : Bool) (nsw : Bool)
  | UDiv (exact : Bool)
  | SDiv (exact : Bool)
  | LShr (exact : Bool)
  | AShr (exact : Bool)
  | URem | SRem | And | Or (disjoint : Bool) | Xor
  deriving DecidableEq, Inhabited, Repr

-- `Add`, `Sub`, `Mul`, `And`, `Or` are Lean root declarations: write `ibinop.Add` etc.
export ibinop (Shl UDiv SDiv LShr AShr URem SRem Xor)

inductive fbinop : Type where
  | FAdd | FSub | FMul | FDiv | FRem
  deriving DecidableEq, Inhabited, Repr

export fbinop (FAdd FSub FMul FDiv FRem)

inductive fast_math : Type where
  | Nnan | Ninf | Nsz | Arcp | Contract | Afn | Reassoc | Fast
  deriving DecidableEq, Inhabited, Repr

export fast_math (Nnan Ninf Nsz Arcp Contract Afn Reassoc Fast)

/-- Pure conversions: they cannot interact with the memory model. -/
inductive pure_conversion : Type where
  | Trunc (nuw : Bool) (nsw : Bool)
  | Zext (nneg : Bool)
  | Sext
  | Fptrunc (flags : List fast_math)
  | Fpext (flags : List fast_math)
  | Uitofp (nneg : Bool)
  | Sitofp | Fptoui | Fptosi
  deriving DecidableEq, Inhabited, Repr

export pure_conversion (Trunc Zext Sext Fptrunc Fpext Uitofp Sitofp Fptoui Fptosi)

/-- Impure conversions: they might interact with the memory model. -/
inductive impure_conversion : Type where
  | Inttoptr | Ptrtoint | Ptrtoaddr | Addrspacecast
  deriving DecidableEq, Inhabited, Repr

export impure_conversion (Inttoptr Ptrtoint Ptrtoaddr Addrspacecast)

inductive conversion_type : Type where
  /-- Kept separate because it does not work on vectors. -/
  | CONV_Bitcast
  | CONV_Pure (c : pure_conversion)
  | CONV_Impure (c : impure_conversion)
  deriving DecidableEq, Inhabited, Repr

export conversion_type (CONV_Bitcast CONV_Pure CONV_Impure)

/-- The no-wrap flags of `getelementptr`, as written (`inbounds` implies `nusw` in the semantics,
not here). -/
structure gep_flags : Type where
  mk_gep_flags ::
  gep_inbounds : Bool
  gep_nusw : Bool
  gep_nuw : Bool
  deriving DecidableEq, Inhabited, Repr

export gep_flags (mk_gep_flags gep_inbounds gep_nusw gep_nuw)

def gep_no_flags : gep_flags := mk_gep_flags false false false

section TypedSyntax

abbrev tident (T : Type) : Type := T × ident

/-- Representation of parsed hexadecimal float literals: the letter after `0x`. -/
inductive float_hex_type : Type where
  | FH_X
  | FH_K
  | FH_L
  | FH_M
  | FH_H
  | FH_R
  deriving DecidableEq, Inhabited, Repr

export float_hex_type (FH_X FH_K FH_L FH_M FH_H FH_R)

inductive float_syntax : Type where
  | FS_decimal (d : Decimal.decimal)
  | FS_hex (t : float_hex_type) (u : Hexadecimal.uint)
  deriving DecidableEq, Inhabited, Repr

export float_syntax (FS_decimal FS_hex)

mutual

/-- Values (`EXP_`) and constant expressions (`OP_`), more permissive than LLVM's syntax. -/
inductive exp (T : Type) : Type where
  | EXP_Ident (id : ident)
  | EXP_Integer (x : int_syntax)
  | EXP_Float (f : float_syntax)
  | EXP_Bool (b : Bool)
  | EXP_Null
  | EXP_Zero_initializer
  /-- The parser makes each element `(TYPE_I 8, EXP_Integer (IntDecimal (Pos byte)))`. -/
  | EXP_Cstring (elts : List (T × exp T))
  /-- Accepted by the parser, denoted as `poison`. -/
  | EXP_Undef
  | EXP_Poison
  | EXP_Struct (fields : List (T × exp T))
  | EXP_Packed_struct (fields : List (T × exp T))
  | EXP_Array (elts : List (T × exp T))
  | EXP_Vector (elts : List (T × exp T))
  | OP_IBinop (iop : ibinop) (t : T) (v1 : exp T) (v2 : exp T)
  | OP_ICmp (samesign : Bool) (cmp : icmp) (t : T) (v1 : exp T) (v2 : exp T)
  | OP_FBinop (fop : fbinop) (fm : List fast_math) (t : T) (v1 : exp T) (v2 : exp T)
  | OP_Fneg (flags : List fast_math) (v : T × exp T)
  | OP_FCmp (cmp : fcmp) (fm : List fast_math) (t : T) (v1 : exp T) (v2 : exp T)
  | OP_Conversion (conv : conversion_type) (t_from : T) (v : exp T) (t_to : T)
  | OP_GetElementPtr (flags : gep_flags) (t : T) (ptrval : T × exp T) (idxs : List (T × exp T))
  | OP_ExtractElement (vec : T × exp T) (idx : T × exp T)
  | OP_InsertElement (vec : T × exp T) (elt : T × exp T) (idx : T × exp T)
  | OP_ShuffleVector (vec1 : T × exp T) (vec2 : T × exp T) (idxmask : T × exp T)
  | OP_ExtractValue (vec : T × exp T) (idxs : List int_syntax)
  | OP_InsertValue (vec : T × exp T) (elt : T × exp T) (idxs : List int_syntax)
  /-- `select cnd, v1, v2`. -/
  | OP_Select (fm : List fast_math) (cnd : T × exp T) (v1 : T × exp T) (v2 : T × exp T)
  | OP_Freeze (v : T × exp T)
  | EXP_Asm (sideffect : Bool) (alignstack : Bool) (inteldialect : Bool) (unwind : Bool)
      (template : string) (operand_constraints : string)
  | EXP_Metadata (m : metadata T)
  | EXP_Splat (elt : T × exp T)
  /-- `blockaddress(@fn, %blk)`. -/
  | EXP_BlockAddress (fn : function_id) (blk : block_id)

/-- Metadata; `METADATA_Debug` keeps the contents of `!DI…(…)` as a string, and
`METADATA_File_info` carries Vellvm's source positions. -/
inductive metadata (T : Type) : Type where
  | METADATA_Null
  | METADATA_Id (id : raw_id)
  | METADATA_Const (tv : T × exp T)
  | METADATA_Node (mds : List (metadata T))
  /-- Adjacent elements in instruction metadata. -/
  | METADATA_Pair (md1 md2 : metadata T)
  | METADATA_Debug (DIstr : string) (contents : string)
  | METADATA_File_info (finfo : file_info)

end

deriving instance Inhabited for exp, metadata
deriving instance Repr for exp, metadata

export exp (EXP_Ident EXP_Integer EXP_Float EXP_Bool EXP_Null EXP_Zero_initializer EXP_Cstring
  EXP_Undef EXP_Poison EXP_Struct EXP_Packed_struct EXP_Array EXP_Vector OP_IBinop OP_ICmp
  OP_FBinop OP_Fneg OP_FCmp OP_Conversion OP_GetElementPtr OP_ExtractElement OP_InsertElement
  OP_ShuffleVector OP_ExtractValue OP_InsertValue OP_Select OP_Freeze EXP_Asm EXP_Metadata
  EXP_Splat EXP_BlockAddress)

export metadata (METADATA_Null METADATA_Id METADATA_Const METADATA_Node METADATA_Pair
  METADATA_Debug METADATA_File_info)

abbrev texp (T : Type) : Type := T × exp T

/-- Integer literals, as switch branches require. -/
inductive tint_literal : Type where
  | TInt_Literal (sz : positive) (x : int_syntax)
  deriving DecidableEq, Inhabited, Repr

export tint_literal (TInt_Literal)

inductive instr_id : Type where
  /-- Anonymous or explicitly named instructions. -/
  | IId (id : raw_id)
  /-- Void instructions and terminators, each with a unique number (distinct from `Anon`). -/
  | IVoid (n : int_ast)
  deriving DecidableEq, Inhabited, Repr

export instr_id (IId IVoid)

inductive phi (T : Type) : Type where
  | Phi (fm : List fast_math) (t : T) (args : List (block_id × exp T))
  deriving Inhabited, Repr

export phi (Phi)

inductive ordering : Type where
  | Unordered
  | Monotonic
  | Acquire
  | Release
  | Acq_rel
  | Seq_cst
  deriving DecidableEq, Inhabited, Repr

export ordering (Unordered Monotonic Acquire Release Acq_rel Seq_cst)

structure cmpxchg (T : Type) : Type where
  mk_cmpxchg ::
  c_weak : Option Unit
  c_volatile : Option Unit
  c_ptr : texp T
  c_cmp : texp T
  c_new : texp T
  c_syncscope : Option string
  c_success_ordering : ordering
  c_failure_ordering : ordering
  c_align : Option int_syntax
  deriving Inhabited, Repr

export cmpxchg (mk_cmpxchg c_weak c_volatile c_ptr c_cmp c_new c_syncscope c_success_ordering
  c_failure_ordering c_align)

inductive atomic_rmw_operation : Type where
  | Axchg
  | Aadd
  | Asub
  | Aand
  | Anand
  | Aor
  | Axor
  | Amax
  | Amin
  | Aumax
  | Aumin
  | Afadd
  | Afsub
  | Afmax
  | Afmin
  | Afmaximum
  | Afminimum
  | Auinc_wrap
  | Audec_wrap
  | Ausub_cond
  | Ausub_sat
  deriving DecidableEq, Inhabited, Repr

export atomic_rmw_operation (Axchg Aadd Asub Aand Anand Aor Axor Amax Amin Aumax Aumin Afadd Afsub
  Afmax Afmin Afmaximum Afminimum Auinc_wrap Audec_wrap Ausub_cond Ausub_sat)

structure atomicrmw (T : Type) : Type where
  mk_atomicrmw ::
  a_volatile : Option Unit
  a_operation : atomic_rmw_operation
  a_ptr : texp T
  a_val : texp T
  a_syncscope : Option string
  a_ordering : ordering
  a_align : Option int_syntax
  deriving Inhabited, Repr

export atomicrmw (mk_atomicrmw a_volatile a_operation a_ptr a_val a_syncscope a_ordering a_align)

inductive unnamed_addr : Type where
  | Unnamed_addr
  | Local_Unnamed_addr
  deriving DecidableEq, Inhabited, Repr

export unnamed_addr (Unnamed_addr Local_Unnamed_addr)

inductive tailcall : Type where
  | Tail
  | Musttail
  | Notail
  deriving DecidableEq, Inhabited, Repr

export tailcall (Tail Musttail Notail)

/-- The optional attributes and annotations of globals, declarations, definitions and some
instructions, collected in one type so that they form a single list. -/
inductive annotation (T : Type) : Type where
  | ANN_linkage (l : linkage)
  | ANN_preemption_specifier (p : preemption_specifier)
  | ANN_visibility (v : visibility)
  | ANN_dll_storage (d : dll_storage)
  | ANN_thread_local_storage (t : thread_local_storage)
  | ANN_unnamed_addr (u : unnamed_addr)
  | ANN_addrspace (n : int_syntax)
  | ANN_section (s : string)
  | ANN_partition (s : string)
  | ANN_comdat (l : local_id)
  | ANN_align (n : int_syntax)
  | ANN_no_sanitize
  | ANN_no_sanitize_address
  | ANN_no_sanitize_hwaddress
  | ANN_sanitize_address_dyninit
  | ANN_metadata (l : List (metadata T))
  /-- Declarations and definitions only. -/
  | ANN_cconv (c : cconv)
  /-- Declarations and definitions only. -/
  | ANN_gc (s : string)
  /-- Declarations and definitions only. -/
  | ANN_prefix (t : texp T)
  /-- Declarations and definitions only. -/
  | ANN_prologue (t : texp T)
  /-- Declarations and definitions only. -/
  | ANN_personality (t : texp T)
  /-- `alloca` only. -/
  | ANN_inalloca
  /-- `alloca` only. -/
  | ANN_num_elements (t : texp T)
  /-- `load` and `store`. -/
  | ANN_volatile
  | ANN_tail (t : tailcall)
  | ANN_fast_math_flag (f : fast_math)
  | ANN_ret_attribute (p : param_attr)
  | ANN_fun_attribute (f : fn_attr)
  | ANN_atomic
  | ANN_syncscope (s : string)
  | ANN_ordering (o : ordering)
  deriving Inhabited, Repr

export annotation (ANN_linkage ANN_preemption_specifier ANN_visibility ANN_dll_storage
  ANN_thread_local_storage ANN_unnamed_addr ANN_addrspace ANN_section ANN_partition ANN_comdat
  ANN_align ANN_no_sanitize ANN_no_sanitize_address ANN_no_sanitize_hwaddress
  ANN_sanitize_address_dyninit ANN_metadata ANN_cconv ANN_gc ANN_prefix ANN_prologue
  ANN_personality ANN_inalloca ANN_num_elements ANN_volatile ANN_tail ANN_fast_math_flag
  ANN_ret_attribute ANN_fun_attribute ANN_atomic ANN_syncscope ANN_ordering)

def ann_linkage {T : Type} (a : annotation T) : Option linkage :=
  match a with
  | ANN_linkage l => some l
  | _ => none

def ann_preemption_specifier {T : Type} (a : annotation T) : Option preemption_specifier :=
  match a with
  | ANN_preemption_specifier p => some p
  | _ => none

def ann_visibility {T : Type} (a : annotation T) : Option visibility :=
  match a with
  | ANN_visibility v => some v
  | _ => none

def ann_dll_storage {T : Type} (a : annotation T) : Option dll_storage :=
  match a with
  | ANN_dll_storage d => some d
  | _ => none

def ann_thread_local_storage {T : Type} (a : annotation T) : Option thread_local_storage :=
  match a with
  | ANN_thread_local_storage t => some t
  | _ => none

def ann_unnamed_addr {T : Type} (a : annotation T) : Option unnamed_addr :=
  match a with
  | ANN_unnamed_addr a => some a
  | _ => none

def ann_addrspace {T : Type} (a : annotation T) : Option int_syntax :=
  match a with
  | ANN_addrspace a => some a
  | _ => none

def ann_section {T : Type} (a : annotation T) : Option string :=
  match a with
  | ANN_section s => some s
  | _ => none

def ann_partition {T : Type} (a : annotation T) : Option string :=
  match a with
  | ANN_partition p => some p
  | _ => none

def ann_comdat {T : Type} (a : annotation T) : Option local_id :=
  match a with
  | ANN_comdat s => some s
  | _ => none

def ann_align {T : Type} (a : annotation T) : Option int_syntax :=
  match a with
  | ANN_align n => some n
  | _ => none

def ann_no_sanitize {T : Type} (a : annotation T) : Option Unit :=
  match a with
  | ANN_no_sanitize => some ()
  | _ => none

def ann_no_sanitize_address {T : Type} (a : annotation T) : Option Unit :=
  match a with
  | ANN_no_sanitize_address => some ()
  | _ => none

def ann_no_sanitize_hwaddress {T : Type} (a : annotation T) : Option Unit :=
  match a with
  | ANN_no_sanitize_hwaddress => some ()
  | _ => none

/-- (Rocq's name has `dynint` for `dyninit`.) -/
def ann_sanitize_address_dynint {T : Type} (a : annotation T) : Option Unit :=
  match a with
  | ANN_sanitize_address_dyninit => some ()
  | _ => none

def ann_metadata {T : Type} (a : annotation T) : Option (List (metadata T)) :=
  match a with
  | ANN_metadata l => some l
  | _ => none

def ann_cconv {T : Type} (a : annotation T) : Option cconv :=
  match a with
  | ANN_cconv c => some c
  | _ => none

def ann_gc {T : Type} (a : annotation T) : Option string :=
  match a with
  | ANN_gc s => some s
  | _ => none

def ann_prefix {T : Type} (a : annotation T) : Option (texp T) :=
  match a with
  | ANN_prefix t => some t
  | _ => none

def ann_prologue {T : Type} (a : annotation T) : Option (texp T) :=
  match a with
  | ANN_prologue t => some t
  | _ => none

def ann_personality {T : Type} (a : annotation T) : Option (texp T) :=
  match a with
  | ANN_personality t => some t
  | _ => none

def ann_inalloca {T : Type} (a : annotation T) : Option Unit :=
  match a with
  | ANN_inalloca => some ()
  | _ => none

def ann_num_elements {T : Type} (a : annotation T) : Option (texp T) :=
  match a with
  | ANN_num_elements t => some t
  | _ => none

def ann_volatile {T : Type} (a : annotation T) : Option Unit :=
  match a with
  | ANN_volatile => some ()
  | _ => none

def ann_tail {T : Type} (a : annotation T) : Option tailcall :=
  match a with
  | ANN_tail t => some t
  | _ => none

def ann_fast_math_flag {T : Type} (a : annotation T) : Option fast_math :=
  match a with
  | ANN_fast_math_flag f => some f
  | _ => none

def ann_ret_attribute {T : Type} (a : annotation T) : Option param_attr :=
  match a with
  | ANN_ret_attribute p => some p
  | _ => none

/-- All the return-value attributes among a call's annotations. -/
def ann_ret_attributes {T : Type} (anns : List (annotation T)) : List param_attr :=
  List.flatMap (fun a => match ann_ret_attribute a with | some p => [p] | none => []) anns

def ann_fun_attribute {T : Type} (a : annotation T) : Option fn_attr :=
  match a with
  | ANN_fun_attribute f => some f
  | _ => none

/-- All the function attributes among a call's annotations. -/
def ann_fun_attributes {T : Type} (anns : List (annotation T)) : List fn_attr :=
  List.flatMap (fun a => match ann_fun_attribute a with | some f => [f] | none => []) anns

def fn_attr_is_noreturn (f : fn_attr) : Bool :=
  match f with | FNATTR_Noreturn => true | _ => false

def fn_attr_is_nounwind (f : fn_attr) : Bool :=
  match f with | FNATTR_Nounwind => true | _ => false

def fn_attr_is_nocreateundeforpoison (f : fn_attr) : Bool :=
  match f with | FNATTR_Nocreateundeforpoison => true | _ => false

def ann_atomic {T : Type} (a : annotation T) : Option Unit :=
  match a with
  | ANN_atomic => some ()
  | _ => none

def ann_syncscope {T : Type} (a : annotation T) : Option string :=
  match a with
  | ANN_syncscope s => some s
  | _ => none

def ann_ordering {T : Type} (a : annotation T) : Option ordering :=
  match a with
  | ANN_ordering o => some o
  | _ => none

/-- Projections of parameter and return-value attributes: `align(n)`. -/
def attr_align (a : param_attr) : Option int_syntax :=
  match a with
  | PARAMATTR_Align n => some n
  | _ => none

/-- `dereferenceable(n)` or `dereferenceable_or_null(n)`: whether null is allowed, and `n`. -/
def attr_dereferenceable (a : param_attr) : Option (Bool × int_syntax) :=
  match a with
  | PARAMATTR_Dereferenceable n => some (false, n)
  | PARAMATTR_Dereferenceable_or_null n => some (true, n)
  | _ => none

def attr_nofpclass (a : param_attr) : Option int_ast :=
  match a with
  | PARAMATTR_Nofpclass mask => some mask
  | _ => none

def attr_range (a : param_attr) : Option (int_syntax × int_syntax) :=
  match a with
  | PARAMATTR_Range _ lo hi => some (lo, hi)
  | _ => none

/-- The value-constraining metadata of a load, as the parameter attributes LangRef defines them by
analogy with: `!nonnull`, `!align` (inline: `!align !{i64 N}`), `!nofpclass`, `!noundef`. `!range`
and `!dereferenceable` are read separately. -/
def load_metadata_attr {T : Type} (md : metadata T) : List param_attr :=
  match md with
  | METADATA_Pair (METADATA_Id (Name (string% "nonnull"))) _ => [PARAMATTR_Nonnull]
  | METADATA_Pair (METADATA_Id (Name (string% "noundef"))) _ => [PARAMATTR_Noundef]
  | METADATA_Pair (METADATA_Id (Name (string% "align")))
                  (METADATA_Node [METADATA_Const (_, EXP_Integer n)]) => [PARAMATTR_Align n]
  | METADATA_Pair (METADATA_Id (Name (string% "nofpclass")))
                  (METADATA_Node [METADATA_Const (_, EXP_Integer n)]) =>
      [PARAMATTR_Nofpclass (Z.of_num_int n)]
  | _ => []

def load_metadata_attrs {T : Type} (mds : List (metadata T)) : List param_attr :=
  List.flatMap load_metadata_attr mds

/-- The `[lo, hi)` pairs of a `!range` node: `!range !{i8 0, i8 2, i8 3, i8 6}` lists the ranges
`[0, 2)` and `[3, 6)`. -/
def metadata_range_pairs {T : Type} (mds : List (metadata T)) : List (int_syntax × int_syntax) :=
  match mds with
  | METADATA_Const (_, EXP_Integer lo) :: METADATA_Const (_, EXP_Integer hi) :: mds' =>
      (lo, hi) :: metadata_range_pairs mds'
  | _ => []

/-- The ranges of a load's, call's, or invoke's `!range` node, if it has one. -/
def metadata_range {T : Type} (mds : List (metadata T)) :
    Option (List (int_syntax × int_syntax)) :=
  find_option (fun md =>
                 match md with
                 | METADATA_Pair (METADATA_Id (Name (string% "range"))) (METADATA_Node ns) =>
                     some (metadata_range_pairs ns)
                 | _ => none) mds

/-- A load's `!dereferenceable !{i64 n}` or `!dereferenceable_or_null !{i64 n}` node: whether null
is allowed, and `n`. -/
def load_metadata_dereferenceable {T : Type} (mds : List (metadata T)) :
    Option (Bool × int_syntax) :=
  find_option (fun md =>
                 match md with
                 | METADATA_Pair (METADATA_Id (Name (string% "dereferenceable")))
                                 (METADATA_Node [METADATA_Const (_, EXP_Integer n)]) =>
                     some (false, n)
                 | METADATA_Pair (METADATA_Id (Name (string% "dereferenceable_or_null")))
                                 (METADATA_Node [METADATA_Const (_, EXP_Integer n)]) =>
                     some (true, n)
                 | _ => none) mds

/-- Operand bundles (`preallocated(%foo)` style bundles are not supported). -/
inductive operand (T : Type) : Type where
  | SSA_value (t : texp T)
  | Metadata_string (m : metadata T)
  deriving Inhabited, Repr

export operand (SSA_value Metadata_string)

structure operand_bundle (T : Type) : Type where
  mk_operand_bundle ::
  ob_tag : string
  ob_ops : List (operand T)
  deriving Inhabited, Repr

export operand_bundle (mk_operand_bundle ob_tag ob_ops)

inductive landingpad_clause (T : Type) : Type where
  | CATCH (t : texp T)
  | FILTER (t : texp T)
  deriving Inhabited, Repr

export landingpad_clause (CATCH FILTER)

inductive instr (T : Type) : Type where
  | INSTR_Comment (msg : string)
  /-- `op` must be of the form `OP_…`. -/
  | INSTR_Op (op : exp T)
  /-- Calls returning `void` are treated specially. -/
  | INSTR_Call (fn : texp T) (args : List (texp T × List param_attr)) (anns : List (annotation T))
      (obs : List (operand_bundle T))
  | INSTR_Alloca (t : T) (anns : List (annotation T))
  | INSTR_Load (t : T) (ptr : texp T) (anns : List (annotation T))
  | INSTR_Store (val : texp T) (ptr : texp T) (anns : List (annotation T))
  | INSTR_Fence (syncscope : Option string) (o : ordering)
  | INSTR_AtomicCmpXchg (c : cmpxchg T)
  | INSTR_AtomicRMW (a : atomicrmw T)
  | INSTR_VAArg (va_list_and_arg_list : texp T) (t : T)
  | INSTR_LandingPad (resultty : T) (cleanup : Bool) (cs : List (landingpad_clause T))
  deriving Inhabited, Repr

export instr (INSTR_Comment INSTR_Op INSTR_Call INSTR_Alloca INSTR_Load INSTR_Store INSTR_Fence
  INSTR_AtomicCmpXchg INSTR_AtomicRMW INSTR_VAArg INSTR_LandingPad)

inductive terminator (T : Type) : Type where
  | TERM_Ret (v : texp T)
  | TERM_Ret_void
  | TERM_Br (v : texp T) (br1 : block_id) (br2 : block_id)
  | TERM_Br_1 (br : block_id)
  | TERM_Switch (v : texp T) (default_dest : block_id) (brs : List (tint_literal × block_id))
  /-- Address, possible addresses, and the enclosing function, which the parser leaves `none`
  and `cfg_of_definition` fills in. -/
  | TERM_IndirectBr (v : texp T) (brs : List block_id) (fn : Option function_id)
  | TERM_Resume (v : texp T)
  | TERM_Invoke (fnptrval : texp T) (args : List (texp T × List param_attr)) (to_label : block_id)
      (unwind_label : block_id) (anns : List (annotation T)) (obs : List (operand_bundle T))
  | TERM_Unreachable
  deriving Inhabited, Repr

export terminator (TERM_Ret TERM_Ret_void TERM_Br TERM_Br_1 TERM_Switch TERM_IndirectBr TERM_Resume
  TERM_Invoke TERM_Unreachable)

structure global (T : Type) : Type where
  mk_global ::
  g_ident : global_id
  g_typ : T
  /-- `true` for a constant, `false` for a global. -/
  g_constant : Bool
  /-- The initializer. -/
  g_exp : Option (exp T)
  g_externally_initialized : Bool
  /-- Whether this is an alias. -/
  g_alias : Bool
  /-- In the order that the LLVM IR grammar requires. -/
  g_annotations : List (annotation T)
  deriving Inhabited, Repr

export global (mk_global g_ident g_typ g_constant g_exp g_externally_initialized g_alias
  g_annotations)

def g_linkage {T : Type} (g : global T) : Option linkage :=
  find_option ann_linkage (g_annotations g)

def g_visibility {T : Type} (g : global T) : Option visibility :=
  find_option ann_visibility (g_annotations g)

def g_dll_storage {T : Type} (g : global T) : Option dll_storage :=
  find_option ann_dll_storage (g_annotations g)

def g_thread_local_storage {T : Type} (g : global T) : Option thread_local_storage :=
  find_option ann_thread_local_storage (g_annotations g)

def g_unnamed_addr {T : Type} (g : global T) : Option unnamed_addr :=
  find_option ann_unnamed_addr (g_annotations g)

def g_addrspace {T : Type} (g : global T) : Option int_syntax :=
  find_option ann_addrspace (g_annotations g)

def g_section {T : Type} (g : global T) : Option string :=
  find_option ann_section (g_annotations g)

def g_partition {T : Type} (g : global T) : Option string :=
  find_option ann_partition (g_annotations g)

def g_comdat {T : Type} (g : global T) : Option local_id :=
  find_option ann_comdat (g_annotations g)

def g_align {T : Type} (g : global T) : Option int_syntax :=
  find_option ann_align (g_annotations g)

def g_no_sanitize {T : Type} (g : global T) : Option Unit :=
  find_option ann_no_sanitize (g_annotations g)

def g_no_sanitize_address {T : Type} (g : global T) : Option Unit :=
  find_option ann_no_sanitize_address (g_annotations g)

def g_no_sanitize_hwaddress {T : Type} (g : global T) : Option Unit :=
  find_option ann_no_sanitize_hwaddress (g_annotations g)

def g_sanitize_address_dyninit {T : Type} (g : global T) : Option Unit :=
  find_option ann_sanitize_address_dynint (g_annotations g)

def g_metadata {T : Type} (g : global T) : List (List (metadata T)) :=
  filter_option ann_metadata (g_annotations g)

structure declaration (T : Type) : Type where
  mk_declaration ::
  dc_name : function_id
  /-- Should be a `TYPE_Function`. -/
  dc_type : T
  /-- The attributes of the return value and of each argument. -/
  dc_param_attrs : List param_attr × List (List param_attr)
  dc_attrs : List fn_attr
  dc_annotations : List (annotation T)
  deriving Inhabited, Repr

export declaration (mk_declaration dc_name dc_type dc_param_attrs dc_attrs dc_annotations)

def dc_linkage {T : Type} (d : declaration T) : Option linkage :=
  find_option ann_linkage (dc_annotations d)

def dc_visibility {T : Type} (d : declaration T) : Option visibility :=
  find_option ann_visibility (dc_annotations d)

def dc_dll_storage {T : Type} (d : declaration T) : Option dll_storage :=
  find_option ann_dll_storage (dc_annotations d)

def dc_thread_local_storage {T : Type} (d : declaration T) : Option thread_local_storage :=
  find_option ann_thread_local_storage (dc_annotations d)

def dc_unnamed_addr {T : Type} (d : declaration T) : Option unnamed_addr :=
  find_option ann_unnamed_addr (dc_annotations d)

def dc_addrspace {T : Type} (d : declaration T) : Option int_syntax :=
  find_option ann_addrspace (dc_annotations d)

def dc_section {T : Type} (d : declaration T) : Option string :=
  find_option ann_section (dc_annotations d)

def dc_partition {T : Type} (d : declaration T) : Option string :=
  find_option ann_partition (dc_annotations d)

def dc_comdat {T : Type} (d : declaration T) : Option local_id :=
  find_option ann_comdat (dc_annotations d)

def dc_align {T : Type} (d : declaration T) : Option int_syntax :=
  find_option ann_align (dc_annotations d)

def dc_cconv {T : Type} (d : declaration T) : Option cconv :=
  find_option ann_cconv (dc_annotations d)

/-- The calling convention of a call site's or declaration's annotations; LangRef: "If no calling
convention is specified, the "ccc" (C) calling convention is used." -/
def anns_cconv {T : Type} (anns : List (annotation T)) : cconv :=
  match find_option ann_cconv anns with
  | some c => c
  | none => CC_Ccc

def dc_gc {T : Type} (d : declaration T) : Option string :=
  find_option ann_gc (dc_annotations d)

def dc_prefix {T : Type} (d : declaration T) : Option (texp T) :=
  find_option ann_prefix (dc_annotations d)

def dc_prologue {T : Type} (d : declaration T) : Option (texp T) :=
  find_option ann_prologue (dc_annotations d)

def dc_personality {T : Type} (d : declaration T) : Option (texp T) :=
  find_option ann_personality (dc_annotations d)

def dc_metadata {T : Type} (d : declaration T) : List (List (metadata T)) :=
  filter_option ann_metadata (dc_annotations d)

abbrev code (T : Type) : Type := List ((instr_id × instr T) × List (metadata T))

structure block (T : Type) : Type where
  mk_block ::
  blk_id : block_id
  blk_phis : List ((local_id × phi T) × List (metadata T))
  blk_code : code T
  blk_term : (instr_id × terminator T) × List (metadata T)
  blk_comments : Option (List string)
  deriving Inhabited, Repr

export block (mk_block blk_id blk_phis blk_code blk_term blk_comments)

structure definition (T : Type) (FnBody : Type) : Type where
  mk_definition ::
  df_prototype : declaration T
  df_args : List local_id
  df_instrs : FnBody
  deriving Inhabited, Repr

export definition (mk_definition df_prototype df_args df_instrs)

inductive toplevel_entity (T : Type) (FnBody : Type) : Type where
  | TLE_Comment (msg : string)
  | TLE_Target (tgt : string)
  | TLE_Datalayout (layout : string)
  | TLE_Declaration (decl : declaration T)
  | TLE_Definition (defn : definition T FnBody)
  | TLE_Type_decl (id : ident) (t : T)
  | TLE_Source_filename (s : string)
  | TLE_Global (g : global T)
  | TLE_Metadata (id : metadata T) (distinct : Bool) (md : metadata T)
  | TLE_Attribute_group (i : int_ast) (attrs : List fn_attr)
  deriving Inhabited, Repr

export toplevel_entity (TLE_Comment TLE_Target TLE_Datalayout TLE_Declaration TLE_Definition
  TLE_Type_decl TLE_Source_filename TLE_Global TLE_Metadata TLE_Attribute_group)

abbrev toplevel_entities (T : Type) (FnBody : Type) : Type := List (toplevel_entity T FnBody)

end TypedSyntax

end Vellvm.Syntax.LLVMAst
