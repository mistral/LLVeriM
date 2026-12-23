/- SPDX-License-Identifier: MIT
This file is a Lean 4 translation of part of Vellvm (commit 7f0610c), copyright the Vellvm
developers, distributed under the MIT licence (LICENSES/Vellvm-MIT.md). The translation, by Mistral
AI (2026), is distributed under the same licence. THIRD-PARTY.md lists the sources and the changes. -/
import Stdlib.Strings.String
import Stdlib.ZArith.BinInt
import Flocq.IEEE754.Binary
import Flocq.IEEE754.Bits
import Vellvm.Utils
import Vellvm.Numeric.Rocqlib
import Vellvm.Numeric.Integers
import Vellvm.Numeric.Floats
import Vellvm.Syntax.LLVMAst
import Vellvm.Syntax.DynamicTypes
import Vellvm.Semantics.EOU
import Vellvm.Semantics.VellvmIntegers
import Vellvm.Semantics.Interfaces.Params
import Vellvm.Semantics.DynamicValues
import Vellvm.Semantics.LLVMEvents

/-!
# Intrinsics (Rocq: `Vellvm.Semantics.IntrinsicsDefinitions`)

The intrinsics with a built-in semantics: the integer intrinsics, defined once on mathematical
integers (`ival`, `ires`, `int_intrinsic`), the table of the intrinsic families and the lookup of
an intrinsic by name, and the semantic functions of the pure intrinsics on dynamic values. Ported
literally, in the source order.

Notes on the port:
* Rocq's triples `(a, b, c)` are `((a, b), c)`; `{A}` is implicit as in Rocq.
* Rocq's numerals in patterns are constructors (`IV_Int 1 flag` is `IV_Int xH flag`, `DVALUE_I 1 c`
  is `DVALUE_I xH c`); character literals `"0"%char` are `ascii% '0'`.
* Rocq's `unsigned`, `repr`, `one`, `zero` here are `Integers`' (the `Numeric` import comes after
  `VellvmIntegers`, the extraction shows `Integers.unsigned sz x`): they are written qualified, with
  the width explicit. `equ` is `VellvmIntegers`' (`(coq_VInt_Bounded Coq_xH).equ`).
* `option_map` is Vellvm's `Rocqlib.option_map` (the extraction's), `find` is `List.find?`,
  `fold_left`/`fold_right` are `List.foldl`/`List.foldr`, `existsb` is `List.any`.
* The type synonyms (`int_intrinsic`, `pure_base_function`, …) are `abbrev`s. `semantic_function`
  takes the section's event signature `E` explicitly (`semantic_function E`): Rocq's is the
  implicit `Context {E}`, which nothing determines where the synonym is used as a type.
* Rocq's section `Intrinsics` (`Context {Pa : Params} {E} `{FailureE -< E} …`) is a `section` with
  these `variable`s; each definition takes those it uses, as in the extraction (`llvm_va_start`
  takes `FailureE`, `UBE`, `MemoryE`; `intrinsic_semantics` all but `ExternalCallE`).
* Rocq's `Require Import` of `Conversion`, ExtLib's `Eqv` and `Data.String` provide nothing this
  file uses: they are not imported.
* `ival` and `ires` derive `DecidableEq`, for the tests.
-/

set_option linter.unusedVariables false

namespace Vellvm.Semantics.IntrinsicsDefinitions

open Vellvm.Numeric
open Vellvm.Numeric.Integers (bit_int)
open Vellvm.Numeric.Rocqlib (option_map)
open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes
open Vellvm.Semantics.EOU Vellvm.Semantics.VellvmIntegers
open Vellvm.Semantics.Interfaces.Params Vellvm.Semantics.Interfaces.Pointer
open Vellvm.Semantics.DynamicValues
open Vellvm.Utils.ListUtil (map_monad)
open Vellvm.Semantics.LLVMEvents
open ITree
open Binary Bits

/-! ## Integer intrinsics

The intrinsics on integers (`llvm.smax`, `llvm.uadd.with.overflow`, `llvm.ctlz`,
`llvm.vector.reduce.add`, ...) are overloaded at every width and involve no pointers, so they are
defined once, on mathematical integers, independently of `Params`: an `int_intrinsic` sees its
arguments as `ival`s and answers with an `ires`. A poison argument makes the result poison before
the intrinsic is consulted (`llvm_int_intrinsic`). -/

inductive ival : Type where
  /-- `u` is the unsigned value -/
  | IV_Int (sz : positive) (u : Z)
  | IV_Vector (elts : List (positive × Z))
  /-- or a vector with a poison element -/
  | IV_Poison
  deriving DecidableEq, Repr

export ival (IV_Int IV_Vector IV_Poison)

inductive ires : Type where
  /-- `z` modulo `2^sz` -/
  | IR_Int (sz : positive) (z : Z)
  /-- `{ iN, i1 }` -/
  | IR_Overflow (sz : positive) (z : Z) (overflow : Bool)
  | IR_Poison
  deriving DecidableEq, Repr

export ires (IR_Int IR_Overflow IR_Poison)

/-- From the return type and the arguments; `None` if they are ill-typed. -/
abbrev int_intrinsic : Type := dtyp → List ival → Option ires

/-! Rocq: `Section IntegerIntrinsics`, in `Z_scope`. -/

def imodulus (sz : positive) : Z := Z.pow 2 (Zpos sz)

def isigned (sz : positive) (u : Z) : Z :=
  if Z.ltb (2 * u) (imodulus sz) then u else u - imodulus sz

def imin_signed (sz : positive) : Z := - Z.pow 2 (Zpos sz - 1)
def imax_signed (sz : positive) : Z := Z.pow 2 (Zpos sz - 1) - 1
def imax_unsigned (sz : positive) : Z := imodulus sz - 1

def sclamp (sz : positive) (z : Z) : Z :=
  Z.max (imin_signed sz) (Z.min z (imax_signed sz))

def uclamp (sz : positive) (z : Z) : Z :=
  Z.max 0 (Z.min z (imax_unsigned sz))

/-- Lift an operation on the signed values. -/
def on_signed {A : Type} (f : Z → Z → A) (sz : positive) (a b : Z) : A :=
  f (isigned sz a) (isigned sz b)

def int_binary (f : positive → Z → Z → ires) : int_intrinsic :=
  fun _ args =>
    match args with
    | [IV_Int sz a, IV_Int sz' b] => if Pos.eqb sz sz' then some (f sz a b) else none
    | _ => none

/-- `f` returns the exact result; the intrinsic returns it at the operand width. -/
def int_arith (f : positive → Z → Z → Z) : int_intrinsic :=
  int_binary (fun sz a b => IR_Int sz (f sz a b))

-- https://llvm.org/docs/LangRef.html#standard-c-c-library-intrinsics
def llvm_smax : int_intrinsic := int_arith (on_signed Z.max)
def llvm_smin : int_intrinsic := int_arith (on_signed Z.min)
def llvm_umax : int_intrinsic := int_arith (fun _ => Z.max)
def llvm_umin : int_intrinsic := int_arith (fun _ => Z.min)

-- https://llvm.org/docs/LangRef.html#arithmetic-with-overflow-intrinsics
def signed_overflow (f : Z → Z → Z) : int_intrinsic :=
  int_binary (fun sz a b =>
    let z := on_signed f sz a b
    IR_Overflow sz z (!(Z.eqb z (sclamp sz z))))

def unsigned_overflow (f : Z → Z → Z) : int_intrinsic :=
  int_binary (fun sz a b =>
    let z := f a b
    IR_Overflow sz z (!(Z.eqb z (uclamp sz z))))

def llvm_sadd_with_overflow : int_intrinsic := signed_overflow Z.add
def llvm_ssub_with_overflow : int_intrinsic := signed_overflow Z.sub
def llvm_smul_with_overflow : int_intrinsic := signed_overflow Z.mul
def llvm_uadd_with_overflow : int_intrinsic := unsigned_overflow Z.add
def llvm_usub_with_overflow : int_intrinsic := unsigned_overflow Z.sub
def llvm_umul_with_overflow : int_intrinsic := unsigned_overflow Z.mul

-- https://llvm.org/docs/LangRef.html#saturation-arithmetic-intrinsics
def llvm_sadd_sat : int_intrinsic := int_arith (fun sz a b => sclamp sz (on_signed Z.add sz a b))
def llvm_ssub_sat : int_intrinsic := int_arith (fun sz a b => sclamp sz (on_signed Z.sub sz a b))
def llvm_uadd_sat : int_intrinsic := int_arith (fun sz a b => uclamp sz (a + b))
def llvm_usub_sat : int_intrinsic := int_arith (fun sz a b => uclamp sz (a - b))

/-- A shift by the bit width or more is poison. -/
def shl_sat (f : positive → Z → Z → Z) : int_intrinsic :=
  int_binary (fun sz a b => if Z.leb (Zpos sz) b then IR_Poison else IR_Int sz (f sz a b))

def llvm_sshl_sat : int_intrinsic := shl_sat (fun sz a b => sclamp sz (Z.shiftl (isigned sz a) b))
def llvm_ushl_sat : int_intrinsic := shl_sat (fun sz a b => uclamp sz (Z.shiftl a b))

/-- The intrinsics taking a value and an `i1` immediate. -/
def int_flagged (f : positive → Z → Bool → ires) : int_intrinsic :=
  fun _ args =>
    match args with
    | [IV_Int sz a, IV_Int xH flag] => some (f sz a (!(Z.eqb flag 0)))
    | _ => none

/-- `abs` of the minimum signed value is that value, or poison if `is_int_min_poison`. -/
def llvm_abs : int_intrinsic :=
  int_flagged (fun sz a is_int_min_poison =>
    let s := isigned sz a
    if is_int_min_poison && Z.eqb s (imin_signed sz) then IR_Poison
    else IR_Int sz (Z.abs s))

/-- `ctlz` and `cttz` of zero are the bit width, or poison if `is_zero_poison`. -/
def count_zeros (f : positive → Z → Z) : int_intrinsic :=
  int_flagged (fun sz a is_zero_poison =>
    if Z.eqb a 0
    then if is_zero_poison then IR_Poison else IR_Int sz (Zpos sz)
    else IR_Int sz (f sz a))

def llvm_ctlz : int_intrinsic := count_zeros (fun sz a => Zpos sz - 1 - Z.log2 a)
def llvm_cttz : int_intrinsic := count_zeros (fun _ a => Z.log2 (Z.land a (- a)))

def int_unary (f : positive → Z → Z) : int_intrinsic :=
  fun _ args =>
    match args with
    | [IV_Int sz a] => some (IR_Int sz (f sz a))
    | _ => none

def pos_popcount (p : positive) : Z :=
  match p with
  | xH => 1
  | xO p => pos_popcount p
  | xI p => 1 + pos_popcount p

def llvm_ctpop : int_intrinsic :=
  int_unary (fun _ a => match a with | Zpos p => pos_popcount p | _ => 0)

def llvm_bitreverse : int_intrinsic :=
  int_unary (fun sz a =>
    Prod.snd (Pos.iter (fun ((a, r) : Z × Z) => (Z.div2 a, 2 * r + Z.b2z (Z.odd a))) (a, 0) sz))

/-- Funnel shifts of the concatenation `a:b` by `c` modulo the bit width: `fshl` returns the high
word of the left shift, `fshr` the low word of the right shift. -/
def funnel_shift (f : positive → Z → Z → Z) : int_intrinsic :=
  fun _ args =>
    match args with
    | [IV_Int sz a, IV_Int sz' b, IV_Int sz'' c] =>
        if Pos.eqb sz sz' && Pos.eqb sz sz''
        then some (IR_Int sz (f sz (a * imodulus sz + b) (c % Zpos sz)))
        else none
    | _ => none

def llvm_fshl : int_intrinsic := funnel_shift (fun sz ab c => Z.shiftr (Z.shiftl ab c) (Zpos sz))
def llvm_fshr : int_intrinsic := funnel_shift (fun _ ab c => Z.shiftr ab c)

/-- Three-way comparison: -1, 0 or 1 at the return type. -/
def three_way (f : positive → Z → Z → comparison) : int_intrinsic :=
  fun t args =>
    match t, args with
    | DTYPE_Base (DTYPE_I r), [IV_Int sz a, IV_Int sz' b] =>
        if Pos.eqb sz sz'
        then some (IR_Int r (match f sz a b with | .Lt => -1 | .Eq => 0 | .Gt => 1))
        else none
    | _, _ => none

def llvm_scmp : int_intrinsic := three_way (on_signed Z.compare)
def llvm_ucmp : int_intrinsic := three_way (fun _ => Z.compare)

-- https://llvm.org/docs/LangRef.html#vector-reduction-intrinsics
def vector_reduce (f : positive → Z → Z → Z) : int_intrinsic :=
  fun _ args =>
    match args with
    | [IV_Vector ((sz, a) :: elts)] =>
        some (IR_Int sz (List.foldl (fun acc ((_, b) : positive × Z) => f sz acc b % imodulus sz)
          a elts))
    | _ => none

def llvm_vector_reduce_add : int_intrinsic := vector_reduce (fun _ => Z.add)
def llvm_vector_reduce_mul : int_intrinsic := vector_reduce (fun _ => Z.mul)
def llvm_vector_reduce_and : int_intrinsic := vector_reduce (fun _ => Z.land)
def llvm_vector_reduce_or : int_intrinsic := vector_reduce (fun _ => Z.lor)
def llvm_vector_reduce_xor : int_intrinsic := vector_reduce (fun _ => Z.lxor)
def llvm_vector_reduce_smax : int_intrinsic := vector_reduce (on_signed Z.max)
def llvm_vector_reduce_smin : int_intrinsic := vector_reduce (on_signed Z.min)
def llvm_vector_reduce_umax : int_intrinsic := vector_reduce (fun _ => Z.max)
def llvm_vector_reduce_umin : int_intrinsic := vector_reduce (fun _ => Z.min)

/-! ## The intrinsic families -/

/-- The intrinsics with a built-in semantics. An overloaded intrinsic is one family, whatever its
type mangling: `llvm.fabs.f32` and `llvm.fabs.f64` are both `Intr_fabs`. -/
inductive intrinsic_family : Type where
  | Intr_int (f : int_intrinsic)
  | Intr_fabs
  | Intr_maxnum
  | Intr_minimum
  | Intr_throw
  | Intr_assume
  | Intr_va_start
  | Intr_va_end
  | Intr_va_copy
  | Intr_memcpy
  | Intr_memmove
  | Intr_memset
  | Intr_malloc
  | Intr_free

export intrinsic_family (Intr_int Intr_fabs Intr_maxnum Intr_minimum Intr_throw Intr_assume
  Intr_va_start Intr_va_end Intr_va_copy Intr_memcpy Intr_memmove Intr_memset Intr_malloc Intr_free)

/-- The families named `llvm.<name>`, and whether each is overloaded: an overloaded name is
followed by the mangling of its type parameters (`.f32`, `.p0.p0.i64`), any other name must match
exactly. The semantic functions take the types from their arguments, so the mangling itself is not
interpreted. -/
def intrinsic_table : List ((string × Bool) × intrinsic_family) :=
  [ ((string% "fabs", true), Intr_fabs),
    ((string% "maxnum", true), Intr_maxnum),
    ((string% "minimum", true), Intr_minimum),
    ((string% "memcpy", true), Intr_memcpy),
    ((string% "memmove", true), Intr_memmove),
    ((string% "memset", true), Intr_memset),
    ((string% "vellvm.internal.throw", false), Intr_throw),
    ((string% "assume", false), Intr_assume),
    ((string% "va_start", false), Intr_va_start),
    ((string% "va_end", false), Intr_va_end),
    ((string% "va_copy", false), Intr_va_copy),
    ((string% "smax", true), Intr_int llvm_smax),
    ((string% "smin", true), Intr_int llvm_smin),
    ((string% "umax", true), Intr_int llvm_umax),
    ((string% "umin", true), Intr_int llvm_umin),
    ((string% "sadd.with.overflow", true), Intr_int llvm_sadd_with_overflow),
    ((string% "ssub.with.overflow", true), Intr_int llvm_ssub_with_overflow),
    ((string% "smul.with.overflow", true), Intr_int llvm_smul_with_overflow),
    ((string% "uadd.with.overflow", true), Intr_int llvm_uadd_with_overflow),
    ((string% "usub.with.overflow", true), Intr_int llvm_usub_with_overflow),
    ((string% "umul.with.overflow", true), Intr_int llvm_umul_with_overflow),
    ((string% "sadd.sat", true), Intr_int llvm_sadd_sat),
    ((string% "ssub.sat", true), Intr_int llvm_ssub_sat),
    ((string% "uadd.sat", true), Intr_int llvm_uadd_sat),
    ((string% "usub.sat", true), Intr_int llvm_usub_sat),
    ((string% "sshl.sat", true), Intr_int llvm_sshl_sat),
    ((string% "ushl.sat", true), Intr_int llvm_ushl_sat),
    ((string% "abs", true), Intr_int llvm_abs),
    ((string% "ctlz", true), Intr_int llvm_ctlz),
    ((string% "cttz", true), Intr_int llvm_cttz),
    ((string% "ctpop", true), Intr_int llvm_ctpop),
    ((string% "bitreverse", true), Intr_int llvm_bitreverse),
    ((string% "fshl", true), Intr_int llvm_fshl),
    ((string% "fshr", true), Intr_int llvm_fshr),
    ((string% "scmp", true), Intr_int llvm_scmp),
    ((string% "ucmp", true), Intr_int llvm_ucmp),
    ((string% "vector.reduce.add", true), Intr_int llvm_vector_reduce_add),
    ((string% "vector.reduce.mul", true), Intr_int llvm_vector_reduce_mul),
    ((string% "vector.reduce.and", true), Intr_int llvm_vector_reduce_and),
    ((string% "vector.reduce.or", true), Intr_int llvm_vector_reduce_or),
    ((string% "vector.reduce.xor", true), Intr_int llvm_vector_reduce_xor),
    ((string% "vector.reduce.smax", true), Intr_int llvm_vector_reduce_smax),
    ((string% "vector.reduce.smin", true), Intr_int llvm_vector_reduce_smin),
    ((string% "vector.reduce.umax", true), Intr_int llvm_vector_reduce_umax),
    ((string% "vector.reduce.umin", true), Intr_int llvm_vector_reduce_umin)
  ]

def is_digit (c : ascii) : Bool :=
  match c with
  | ascii% '0' | ascii% '1' | ascii% '2' | ascii% '3' | ascii% '4' | ascii% '5' | ascii% '6'
  | ascii% '7' | ascii% '8' | ascii% '9' => true
  | _ => false

/-- Does `s` start a type mangling: `i32`, `f64`, `p0`, `v4i1`? -/
def starts_mangling (s : string) : Bool :=
  match s with
  | .String c (.String d _) =>
      if ((ascii.eqb c (ascii% 'i') || ascii.eqb c (ascii% 'f')) || ascii.eqb c (ascii% 'p'))
          || ascii.eqb c (ascii% 'v')
      then is_digit d else false
  | _ => false

/-- Is `name` the family name `fam`, followed by a mangling if the family is `overloaded`? -/
def names_intrinsic (overloaded : Bool) (fam name : string) : Bool :=
  match fam, name with
  | EmptyString, EmptyString => true
  | EmptyString, .String c rest =>
      if overloaded then if ascii.eqb c (ascii% '.') then starts_mangling rest else false
      else false
  | .String a fam', .String b name' =>
      if ascii.eqb a b then names_intrinsic overloaded fam' name' else false
  | .String _ _, EmptyString => false

/-- `s` without the prefix `pre`, if it has it. -/
def strip_prefix (pre s : string) : Option string :=
  match pre, s with
  | EmptyString, _ => some s
  | .String a pre', .String b s' => if ascii.eqb a b then strip_prefix pre' s' else none
  | .String _ _, EmptyString => none

def lookup_intrinsic (name : string) : Option intrinsic_family :=
  match strip_prefix (string% "llvm.") name with
  | some name' =>
      option_map Prod.snd
        (List.find? (fun (((fam, overloaded), _) : (string × Bool) × intrinsic_family) =>
          names_intrinsic overloaded fam name') intrinsic_table)
  | none =>
      if string.eqb name (string% "malloc") then some Intr_malloc
      else if string.eqb name (string% "free") then some Intr_free
      else none

def is_intrinsic (id : function_id) : Bool :=
  match id with
  | Name s => match lookup_intrinsic s with | some _ => true | none => false
  | _ => false

def intrinsic_exp {T : Type} (e : exp T) : Option string :=
  match e with
  | EXP_Ident (ID_Global (Name s)) =>
      match lookup_intrinsic s with
      | some _ => some s
      | none => none
  | _ => none

/-! ## The semantic functions of the intrinsics (Rocq: `Section Intrinsics`)

This layer provides a way to (extensibly) add the semantic behavior of intrinsics defined outside
of the core Vellvm operational semantics. An invocation of an intrinsic looks no different than an
external function call; each intrinsic is identified by its name and its denotation is given by a
function from a list of dynamic values to a dynamic value (or possibly an error). The intrinsics of
this layer cannot affect the core interpreter state or the memory model. -/

section Intrinsics

variable [Pa : Params]

variable {E : Type → Type} [FailureE -< E] [UBE -< E] [OOME -< E] [ExternalCallE -< E]
  [MemoryE -< E]

/-- Each (pure) intrinsic is defined by a function of this type; an error is returned only when
the LLVM program is ill-formed. The right-hand `dvalue` of the `+` result is used to throw an
exception. -/
abbrev pure_base_function : Type := List dvalue_base → EOU (dvalue_base ⊕ dvalue_base)
abbrev pure_function : Type := List dvalue → EOU (dvalue ⊕ dvalue)
/-- Rocq's `E` is the section's implicit `Context {E}`; explicit here, as nothing determines it
where `semantic_function` is used as a type. -/
abbrev semantic_function (E : Type → Type) : Type 1 :=
  List dvalue → Option ptr → itree E (dvalue ⊕ dvalue)

/-! Intrinsics semantic functions. Rocq's local notation `retr x` is `pure (.inr x)`.

LANGREF: `llvm.fabs` is explicitly *not* a "floating-point math operation": it "acts directly on
the underlying bit representation and never changes anything except possibly for the sign bit".
`Float.abs` / `Float32.abs` are `Babs` instantiated with `abs_nan`, which clears the sign. -/

def llvm_fabs : pure_base_function :=
  fun args =>
    match args with
    | [DVALUE_Float d] => pure (.inr (DVALUE_Float (Floats.Float32.abs d)))
    | [DVALUE_Double d] => pure (.inr (DVALUE_Double (Floats.Float.abs d)))
    | _ => raise_error (string% "llvm.fabs got incorrect / ill-typed inputs")

/-- Is a NaN payload quiet? The quiet bit is the top bit of the significand: bit 51 for binary64,
bit 22 for binary32. -/
def quiet_nan_pl64 (pl : positive) : Bool := Pos.testbit pl 51
def quiet_nan_pl32 (pl : positive) : Bool := Pos.testbit pl 22

/-- LANGREF (llvm.maxnum): "If both operands are qNaNs, returns a NaN. If one operand is qNaN and
another operand is a number, returns the number. If both operands are numbers, returns the greater
of the two arguments. -0.0 is considered to be less than +0.0 for this intrinsic." A signaling NaN
operand gives a NaN; the `Ceq` case picks +0.0 of the pair +0.0, -0.0. -/
def Float_maxnum (a b : Floats.float) : Floats.float :=
  match a, b with
  | B754_nan _ _ _, B754_nan _ _ _ => build_nan _ _ (binop_nan_pl64 a b)
  | B754_nan _ pl _, _ =>
      if quiet_nan_pl64 pl then b else build_nan _ _ (binop_nan_pl64 a b)
  | _, B754_nan _ pl _ =>
      if quiet_nan_pl64 pl then a else build_nan _ _ (binop_nan_pl64 a b)
  | _, _ =>
    if Floats.Float.cmp .Ceq a b
    then (if Bsign _ _ a then b else a)
    else (if Floats.Float.cmp .Clt a b then b else a)

def Float32_maxnum (a b : Floats.float32) : Floats.float32 :=
  match a, b with
  | B754_nan _ _ _, B754_nan _ _ _ => build_nan _ _ (binop_nan_pl32 a b)
  | B754_nan _ pl _, _ =>
      if quiet_nan_pl32 pl then b else build_nan _ _ (binop_nan_pl32 a b)
  | _, B754_nan _ pl _ =>
      if quiet_nan_pl32 pl then a else build_nan _ _ (binop_nan_pl32 a b)
  | _, _ =>
    if Floats.Float32.cmp .Ceq a b
    then (if Bsign _ _ a then b else a)
    else (if Floats.Float32.cmp .Clt a b then b else a)

def llvm_maxnum : pure_base_function :=
  fun args =>
    match args with
    | [DVALUE_Float a, DVALUE_Float b] => pure (.inr (DVALUE_Float (Float32_maxnum a b)))
    | [DVALUE_Double a, DVALUE_Double b] => pure (.inr (DVALUE_Double (Float_maxnum a b)))
    | _ => raise_error (string% "llvm.maxnum got incorrect / ill-typed inputs")

/-- LANGREF (llvm.minimum): "If either operand is a NaN, returns a NaN. Otherwise returns the
lesser of the two arguments. -0.0 is considered to be less than +0.0 for this intrinsic." -/
def Float_minimum (a b : Floats.float) : Floats.float :=
  match a, b with
  | B754_nan _ _ _, _ | _, B754_nan _ _ _ => build_nan _ _ (binop_nan_pl64 a b)
  | _, _ =>
    if Floats.Float.cmp .Ceq a b
    then (if Bsign _ _ a then a else b)
    else (if Floats.Float.cmp .Clt a b then a else b)

def Float32_minimum (a b : Floats.float32) : Floats.float32 :=
  match a, b with
  | B754_nan _ _ _, _ | _, B754_nan _ _ _ => build_nan _ _ (binop_nan_pl32 a b)
  | _, _ =>
    if Floats.Float32.cmp .Ceq a b
    then (if Bsign _ _ a then a else b)
    else (if Floats.Float32.cmp .Clt a b then a else b)

def llvm_minimum : pure_base_function :=
  fun args =>
    match args with
    | [DVALUE_Float a, DVALUE_Float b] => pure (.inr (DVALUE_Float (Float32_minimum a b)))
    | [DVALUE_Double a, DVALUE_Double b] => pure (.inr (DVALUE_Double (Float_minimum a b)))
    | _ => raise_error (string% "llvm.minimum got incorrect / ill-typed inputs")

/-- Raise: the `inl` branch of the intrinsic's `exc + dvalue` result is turned into an abortive
`LLVMExc` by `denote_instr`. The payload is a placeholder panic object. -/
def llvm_vellvm_internal_throw : pure_base_function :=
  fun args =>
    match args with
    | [] => pure (.inl DVALUE_None)
    | _ => raise_error (string% "llvm_vellvm_internal_throw got incorrect / ill-typed inputs")

/-- LangRef (llvm.assume): "If the condition is violated during execution, the behavior is
undefined." Its operand bundles are checked by `denote_operand_bundles` (Denotation). -/
def llvm_assume : pure_base_function :=
  fun args =>
    match args with
    | [DVALUE_I xH c] =>
        if equ c (Integers.one 1) then pure (.inr DVALUE_None)
        else raise_ub (string% "llvm.assume: the condition is false.")
    | [DVALUE_Poison] => raise_ub (string% "llvm.assume: the condition is poison.")
    | _ => raise_error (string% "llvm.assume got incorrect / ill-typed inputs")

def llvm_va_start : semantic_function E :=
  fun args varargs =>
    match args, varargs with
    | [a], some varargs =>
        match a with
        | DVALUE_Base DVALUE_Poison => raiseUB (string% "Store to poisoned address in va_start.")
        | _ => do
          store (DTYPE_Base DTYPE_Pointer) a (DVALUE_Base (DVALUE_Pointer varargs))
          pure (.inr (DVALUE_Base DVALUE_None))
    | _, _ => raise (string% "va_start: invalid arguments.")

def llvm_va_copy : semantic_function E :=
  fun args varargs =>
    match args with
    | [dest, src] => do
        let vargs ← load (DTYPE_Base DTYPE_Pointer) src
        store (DTYPE_Base DTYPE_Pointer) dest vargs
        pure (.inr (DVALUE_Base DVALUE_None))
    | _ => raise (string% ": va_copy invalid arguments")

def llvm_va_end : semantic_function E :=
  fun args varargs =>
    pure (.inr (DVALUE_Base DVALUE_None))

def dvalue_to_ival (v : dvalue) : Option ival :=
  match v with
  | DVALUE_Base (DVALUE_I sz x) => some (IV_Int sz (Integers.unsigned sz x))
  | DVALUE_Base DVALUE_Poison => some IV_Poison
  | DVALUE_Array true elts =>
      List.foldr (fun elt acc =>
                    match elt, acc with
                    | DVALUE_Base (DVALUE_I sz x), some (IV_Vector l) =>
                        some (IV_Vector ((sz, Integers.unsigned sz x) :: l))
                    | DVALUE_Base (DVALUE_I _ _), some IV_Poison
                    | DVALUE_Base DVALUE_Poison, some _ => some IV_Poison
                    | _, _ => none)
        (some (IV_Vector [])) elts
  | _ => none

def dvalues_to_ivals (vs : List dvalue) : Option (List ival) :=
  match vs with
  | [] => some []
  | v :: vs =>
      match dvalue_to_ival v, dvalues_to_ivals vs with
      | some i, some is => some (i :: is)
      | _, _ => none

def ires_to_dvalue (r : ires) : dvalue :=
  match r with
  | IR_Int sz z => DVALUE_Base (DVALUE_I sz (Integers.repr sz z))
  | IR_Overflow sz z overflow =>
      DVALUE_Struct false [DVALUE_Base (DVALUE_I sz (Integers.repr sz z)),
                           DVALUE_Base (DVALUE_I 1 (if overflow then Integers.one 1
                                                    else Integers.zero 1))]
  | IR_Poison => DVALUE_Base DVALUE_Poison

def is_iv_poison (i : ival) : Bool :=
  match i with | IV_Poison => true | _ => false

def llvm_int_intrinsic (f : int_intrinsic) (t : dtyp) : pure_function :=
  fun args =>
    match dvalues_to_ivals args with
    | some args' =>
        if List.any args' is_iv_poison then pure (.inr (DVALUE_Base DVALUE_Poison))
        else
          match f t args' with
          | some r => pure (.inr (ires_to_dvalue r))
          | none => raise_error (string% "integer intrinsic got incorrect / ill-typed inputs")
    | none => raise_error (string% "integer intrinsic got incorrect / ill-typed inputs")

def pure_base_to_pure : pure_base_function → pure_function :=
  fun f args => do
    let args' ← map_monad dvalue_to_dvalue_base args
    let ans ← f args'
    match ans with
    | .inr x => pure (.inr (DVALUE_Base x))
    | .inl x => pure (.inl (DVALUE_Base x))

def pure_to_semantic : pure_function → semantic_function E :=
  fun f args _ => EOU_to_itree (f args)

def pure_base_to_semantic : pure_base_function → semantic_function E :=
  fun f => pure_to_semantic (pure_base_to_pure f)

/-- The semantics of each family, except for the memory intrinsics, which `handle_intrinsicM`
interprets. -/
def intrinsic_semantics (t : dtyp) (fam : intrinsic_family) : Option (semantic_function E) :=
  match fam with
  | Intr_int f => some (pure_to_semantic (llvm_int_intrinsic f t))
  | Intr_fabs => some (pure_base_to_semantic llvm_fabs)
  | Intr_maxnum => some (pure_base_to_semantic llvm_maxnum)
  | Intr_minimum => some (pure_base_to_semantic llvm_minimum)
  | Intr_throw => some (pure_base_to_semantic llvm_vellvm_internal_throw)
  | Intr_assume => some (pure_base_to_semantic llvm_assume)
  | Intr_va_start => some llvm_va_start
  | Intr_va_end => some llvm_va_end
  | Intr_va_copy => some llvm_va_copy
  | Intr_memcpy | Intr_memmove | Intr_memset | Intr_malloc | Intr_free => none

/-- `t` is the call's return type. -/
def named_intrinsic_semantics (t : dtyp) (name : string) : Option (semantic_function E) :=
  match lookup_intrinsic name with
  | some fam => intrinsic_semantics t fam
  | none => none

end Intrinsics

end Vellvm.Semantics.IntrinsicsDefinitions
