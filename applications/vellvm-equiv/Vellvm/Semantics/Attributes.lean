/- SPDX-License-Identifier: MIT
This file is a Lean 4 translation of part of Vellvm (commit 7f0610c), copyright the Vellvm
developers, distributed under the MIT licence (LICENSES/Vellvm-MIT.md). The translation, by Mistral
AI (2026), is distributed under the same licence. THIRD-PARTY.md lists the sources and the changes. -/
import Stdlib.Strings.String
import Stdlib.ZArith.BinInt
import ITree.Core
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
import Vellvm.Semantics.IntrinsicsDefinitions

/-!
# Value-level checks imposed by LLVM annotations (Rocq: `Vellvm.Semantics.Attributes`)

The checks that annotations on instructions, functions, and call sites impose on the values
flowing through them: explicit alignments, the value attributes of parameters and return values
(and the load metadata that acts like them), the function attributes that constrain how a call
ends, calling conventions, what may be called as a function, and the operand bundles of
`llvm.assume`. `Denotation` applies them at the points where LangRef does. Most of them are pure
(`EOU`); the ones that must read memory (the bytes promised by `dereferenceable`) and the ones
built on them are itrees over any event signature with memory, UB, out-of-memory and failure
events (Rocq's section `MemoryChecks`). Ported literally, in the source order.

Notes on the port:
* Rocq's `unsigned`, `signed` here are `VellvmIntegers`' (`VInt`'s, the import comes after
  `Numeric`; the extraction shows `(coq_VInt_Bounded sz).unsigned x`).
* `option_map` is Vellvm's `Rocqlib.option_map` (the extraction's), `find` is `List.find?`,
  `existsb` is `List.any`, `forallb` is `List.all`; Rocq's local notation `lift` is
  `EOU_to_itree`.
* Rocq's `++` on strings is right associative: its parentheses are written out; Rocq's `""` in a
  string literal is a quote, `\"` here.
* `value_nofpclass` recurses through the elements of aggregates, well-founded on `sizeOf`; its
  local `fix go` is `value_nofpclass.go`, in the same recursion.
* `assume_bundle_check` takes Rocq's section variable `E` explicitly (nothing determines it where
  it is used as a type), as `IntrinsicsDefinitions.semantic_function` does.
-/

set_option linter.unusedVariables false

namespace Vellvm.Semantics.Attributes

open Vellvm.Numeric
open Vellvm.Numeric.Rocqlib (option_map)
open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes
open Vellvm.Utils.ListUtil (find_option)
open Vellvm.Semantics.EOU Vellvm.Semantics.VellvmIntegers
open Vellvm.Semantics.Interfaces.Params Vellvm.Semantics.Interfaces.Pointer
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.IntrinsicsDefinitions
open ITree

/-- The integer a syntactic integer literal denotes. -/
def denote_int_syntax (x : int_syntax) : Z :=
  Z.of_num_int x

/-- The explicit `align N` among an instruction's annotations, in bytes. -/
def explicit_alignment (anns : List (annotation dtyp)) : Option N :=
  option_map (fun a => Z.to_N (denote_int_syntax a)) (find_option ann_align anns)

/-! ## Parameter and return-value attributes, as LangRef reads them

`dereferenceable(n)` counts as `nonnull` and `noundef`, which LangRef says it implies (in
addrspace 0). -/

def attr_is_nonnull (a : param_attr) : Bool :=
  match a with
  | PARAMATTR_Nonnull | PARAMATTR_Dereferenceable _ => true
  | _ => false

def attr_is_noundef (a : param_attr) : Bool :=
  match a with
  | PARAMATTR_Noundef | PARAMATTR_Dereferenceable _ => true
  | _ => false

/-- Is the `sz`-bit integer `x` in the (possibly wrapping) range `[lo, hi)`? LangRef (range): "The
pair a,b represents the range [a,b) ... The range is allowed to wrap. The empty range is
represented using 0,0." -/
def in_wrapping_range (sz : positive) (x lo hi : Z) : Bool :=
  let m := Z.pow 2 (Zpos sz)
  let x := x % m
  let lo := lo % m
  let hi := hi % m
  if Z.eqb lo hi then false                          -- the empty range
  else if Z.ltb lo hi then Z.leb lo x && Z.ltb x hi
  else Z.leb lo x || Z.ltb x hi                      -- wraps around

/-- The floating-point class of a value, as its bit in a `nofpclass` mask (LangRef
llvm.is.fpclass: snan 1, qnan 2, ninf 4, nnorm 8, nsub 16, nzero 32, pzero 64, psub 128,
pnorm 256, pinf 512), read off the IEEE representation with `e` exponent and `m` mantissa bits. -/
def fp_class_of_bits (e m : Z) (bits : Z) : Z :=
  let neg := Z.testbit bits (e + m)
  let exp := Z.land (Z.shiftr bits m) (Z.ones e)
  let mant := Z.land bits (Z.ones m)
  if Z.eqb exp (Z.ones e) then
    if Z.eqb mant 0 then (if neg then 4 else 512)                  -- infinities
    else if Z.testbit mant (m - 1) then 2 else 1                   -- quiet / signaling NaN
  else if Z.eqb exp 0 then
    if Z.eqb mant 0 then (if neg then 32 else 64)                  -- zeros
    else (if neg then 16 else 128)                                 -- subnormals
  else (if neg then 8 else 256)                                    -- normals

/-- The integer operands of `llvm.assume` bundles: an alignment or size (unsigned), or an offset
(signed). -/
def is_power_of_two (n : Z) : Bool :=
  Z.ltb 0 n && Z.eqb (Z.land n (n - 1)) 0

section Attributes

variable [Pa : Params]

/-! ## Alignment checks

LangRef (load/store): "Overestimating the alignment results in undefined behavior."
`assert_aligned_to a align msg` raises UB (reported with `msg`) if `a` is a pointer that is not
aligned to the explicit alignment `align`. Without an explicit alignment, or when `a` is not a
pointer (e.g. poison, which the access itself rejects), it does nothing. `assert_alignment` reads
the alignment from an instruction's annotations (`align N` on load/store). -/

def assert_aligned_to (a : dvalue) (align : Option int_syntax) (msg : string) : EOU Unit :=
  match a, align with
  | DVALUE_Base (DVALUE_Pointer p), some al =>
      if ptr_aligned_to p (Z.to_N (denote_int_syntax al)) then pure ()
      else raise_ub msg
  | _, _ => pure ()

def assert_alignment (a : dvalue) (anns : List (annotation dtyp)) (msg : string) : EOU Unit :=
  assert_aligned_to a (find_option ann_align anns) msg

/-! ## Value attributes on parameters and return values

LangRef: `nonnull`, `align N`, `range(a, b)`, and `nofpclass` turn a violating value into poison
("poison value is returned or passed instead"); `noundef` makes a value that is not well defined
immediate UB. `dereferenceable(n)` "implies nonnull in addrspace(0)" and "implies noundef"; that
its `n` bytes are accessible is checked by `assert_attrs_dereferenceable` in `apply_attrs`.
Vectors of pointers (`align`/`nonnull` per lane) are not yet covered. -/

/-- The poison-producing attributes, one at a time. -/
def value_attr_nonnull (attrs : List param_attr) (v : dvalue) : dvalue :=
  match v with
  | DVALUE_Base (DVALUE_Pointer p) =>
      if List.any attrs attr_is_nonnull && Z.eqb (ptr_to_int p) (ptr_to_int null)
      then DVALUE_Base DVALUE_Poison else v
  | _ => v

def value_attr_align (attrs : List param_attr) (v : dvalue) : dvalue :=
  match v, find_option attr_align attrs with
  | DVALUE_Base (DVALUE_Pointer p), some al =>
      if ptr_aligned_to p (Z.to_N (denote_int_syntax al)) then v
      else DVALUE_Base DVALUE_Poison
  | _, _ => v

def value_attr_range (attrs : List param_attr) (v : dvalue) : dvalue :=
  match v, find_option attr_range attrs with
  | DVALUE_Base (DVALUE_I sz x), some (lo, hi) =>
      if in_wrapping_range sz (unsigned x) (denote_int_syntax lo) (denote_int_syntax hi)
      then v else DVALUE_Base DVALUE_Poison
  | _, _ => v

def fp_class (v : dvalue_base) : Option Z :=
  match v with
  | DVALUE_Double d => some (fp_class_of_bits 11 52 (unsigned (Floats.Float.to_bits d)))
  | DVALUE_Float f => some (fp_class_of_bits 8 23 (unsigned (Floats.Float32.to_bits f)))
  | _ => none

/-- LangRef (nofpclass): "If the value is a floating-point class indicated by the nofpclass test
mask, a poison value is passed or returned instead." It applies to floating-point values, vectors
of them, and aggregates of those, element by element. `dt` is the type of `v`; each element is
visited at its own type, and the result is rebuilt in canonical form (an aggregate all of whose
elements became poison is poison). A value whose shape does not match `dt` is ill typed; the part
with no type is left as it is. -/
def value_nofpclass (mask : Z) (dt : dtyp) (v : dvalue) : dvalue :=
  match v with
  | DVALUE_Base b =>
      match fp_class b with
      | some c => if Z.eqb (Z.land mask c) 0 then v else DVALUE_Base DVALUE_Poison
      | none => v
  | DVALUE_Array vec elts =>
      match dt with
      | DTYPE_Array _ _ t => canonicalize_agg dt (List.map (value_nofpclass mask t) elts)
      | _ => v
  | DVALUE_Struct p fields =>
      match dt with
      | DTYPE_Struct _ dts =>
          let rec go (ts : List dtyp) (vs : List dvalue) : List dvalue :=
            match ts, vs with
            | t :: ts', v :: vs' => value_nofpclass mask t v :: go ts' vs'
            | _, _ => vs
          termination_by sizeOf vs
          canonicalize_agg dt (go dts fields)
      | _ => v
termination_by sizeOf v

def value_attr_nofpclass (attrs : List param_attr) (dt : dtyp) (v : dvalue) : dvalue :=
  match find_option attr_nofpclass attrs with
  | some mask => value_nofpclass mask dt v
  | none => v

/-- The value passed on after the poison-producing attributes; `dt` is its type. `nonnull`,
`align` and `range` rewrite scalars only, and poison at a scalar type needs no type. -/
def value_attrs_poison (attrs : List param_attr) (dt : dtyp) (v : dvalue) : dvalue :=
  value_attr_nofpclass attrs dt
    (value_attr_range attrs (value_attr_align attrs (value_attr_nonnull attrs v)))

/-- Apply a parameter's or return value's attributes to `v` of type `dt`, except for the memory
part of `dereferenceable` (see `apply_attrs`): the value to pass on, or UB (reported with `msg`)
if `noundef` is violated. -/
def apply_value_attrs (attrs : List param_attr) (msg : string) (dt : dtyp) (v : dvalue) :
    EOU dvalue :=
  let v := value_attrs_poison attrs dt v
  if List.any attrs attr_is_noundef && !(dvalue_well_defined v)
  then raise_ub msg
  else pure v

/-! ## Metadata without an attribute counterpart

`!range` on a load, call, or invoke: LangRef "If the loaded or returned value is not in the
specified range, a poison value is returned instead. ... The loaded value or the value returned is
known to be in the union of the ranges defined by each consecutive pair. ... For vector-typed
instructions, the range is applied element-wise." -/

def in_metadata_ranges (sz : positive) (x : Z) (ranges : List (int_syntax × int_syntax)) : Bool :=
  List.any ranges (fun ((lo, hi) : int_syntax × int_syntax) =>
    in_wrapping_range sz x (denote_int_syntax lo) (denote_int_syntax hi))

def value_metadata_range_base (ranges : List (int_syntax × int_syntax)) (v : dvalue) : dvalue :=
  match v with
  | DVALUE_Base (DVALUE_I sz x) =>
      if in_metadata_ranges sz (unsigned x) ranges then v else DVALUE_Base DVALUE_Poison
  | _ => v

def value_metadata_range (ranges : Option (List (int_syntax × int_syntax))) (dt : dtyp)
    (v : dvalue) : dvalue :=
  match ranges, v with
  | none, _ => v
  | some rs, DVALUE_Array true elts =>
      canonicalize_agg dt (List.map (value_metadata_range_base rs) elts)
  | some rs, _ => value_metadata_range_base rs v

/-! ## How a call ends

Check how a call with arguments `args` ended against the function attributes `fattrs` (of the
callee's definition or of the call site). LangRef (noreturn): "This produces undefined behavior at
runtime if the function ever does dynamically return." (nounwind): "If the function does raise an
exception, its runtime behavior is undefined." (nocreateundeforpoison): "the result of the
function (prior to application of return attributes/metadata) will not be undef or poison if all
arguments are not undef and not poison. Otherwise, it is undefined behavior." So this runs before
the return attributes (see `check_call_return`). -/

def check_call_result (fattrs : List fn_attr) (msg : string) (args : List dvalue)
    (res : exc ⊕ dvalue) : EOU Unit :=
  match res with
  | .inl _ =>
      if List.any fattrs fn_attr_is_nounwind
      then raise_ub (msg ++ string% ": unwinding out of a nounwind function.")
      else pure ()
  | .inr v =>
      if List.any fattrs fn_attr_is_noreturn
      then raise_ub (msg ++ string% ": returning from a noreturn function.")
      else if (List.any fattrs fn_attr_is_nocreateundeforpoison
              && List.all args dvalue_well_defined) && !(dvalue_well_defined v)
      then raise_ub (msg ++ string% ": a nocreateundeforpoison function returned undef or poison for well-defined arguments.")
      else pure ()

/-! ## Calling conventions

LangRef (Calling Conventions): "The calling convention of any pair of dynamic caller/callee must
match, or the behavior of the program is undefined." `check_cconv fcc cc fname` compares the
convention `fcc` of the definition of `fname` with the convention `cc` of a call. -/

def check_cconv (fcc cc : cconv) (fname : string) : EOU Unit :=
  if cconv_eqb cc fcc then pure ()
  else raise_ub (string% "Call to " ++ (fname ++
    string% " with a calling convention that does not match its definition."))

/-! ## What may be called

A call through poison is UB, and so is a call through null: null is associated with no object, so
it is not a function. Compare addresses only, as for `free(null)`. Any other pointer may be called;
whether it names a defined function is up to the caller. -/

def check_callee (fv : dvalue) : EOU Unit :=
  match fv with
  | DVALUE_Base DVALUE_Poison => raise_ub (string% "call via poison function pointer")
  | DVALUE_Base (DVALUE_Pointer addr) =>
      if Z.eqb (ptr_to_int addr) (ptr_to_int null)
      then raise_ub (string% "call via null function pointer")
      else pure ()
  | _ => raise_error (string% "function call to non-pointer value")

/-- The integer operands of `llvm.assume` bundles; `None` for poison or a non-integer. -/
def bundle_uint (v : dvalue) : Option Z :=
  match v with
  | DVALUE_Base (DVALUE_I _ x) => some (unsigned x)
  | _ => none

def bundle_sint (v : dvalue) : Option Z :=
  match v with
  | DVALUE_Base (DVALUE_I _ x) => some (signed x)
  | _ => none

end Attributes

section MemoryChecks

variable [Pa : Params] {E : Type → Type} [FailureE -< E] [UBE -< E] [OOME -< E] [MemoryE -< E]

/-! ## Dereferenceable memory

`dereferenceable(n)` / `dereferenceable_or_null(n)` and the `!dereferenceable` /
`!dereferenceable_or_null` load metadata: LangRef "the value loaded is known to be dereferenceable
at the current program point [or null], otherwise the behavior is undefined. The number of bytes
known to be dereferenceable is specified by the integer value in the metadata node." The `n` bytes
are checked by reading them at the byte type, which accepts any content: the read raises UB
exactly when they are not accessible through the pointer. -/

def assert_dereferenceable (or_null : Bool) (n : N) (v : dvalue) (msg : string) : itree E Unit :=
  match v with
  | DVALUE_Base (DVALUE_Pointer p) =>
      if (or_null && Z.eqb (ptr_to_int p) (ptr_to_int null)) || N.eqb n 0
      then pure ()
      else do
        let _ ← load (DTYPE_Array false n (DTYPE_Base (DTYPE_B 8))) v
        pure ()
  | DVALUE_Base DVALUE_Poison => raiseUB msg
  | _ => raise (msg ++ string% " (not a pointer)")

/-- The memory part of the `dereferenceable(n)` and `dereferenceable_or_null(n)` attributes, on a
pointer. (A poison value under `dereferenceable` is already UB through the `noundef` it
implies.) -/
def assert_attrs_dereferenceable (attrs : List param_attr) (v : dvalue) (msg : string) :
    itree E Unit :=
  match find_option attr_dereferenceable attrs, v with
  | some (or_null, n), DVALUE_Base (DVALUE_Pointer _) =>
      assert_dereferenceable or_null (Z.to_N (denote_int_syntax n)) v msg
  | _, _ => pure ()

/-- A load's `!dereferenceable` / `!dereferenceable_or_null` metadata, on the loaded value. -/
def assert_load_dereferenceable (md : List (metadata dtyp)) (v : dvalue) (msg : string) :
    itree E Unit :=
  match load_metadata_dereferenceable md with
  | some (or_null, n) => assert_dereferenceable or_null (Z.to_N (denote_int_syntax n)) v msg
  | none => pure ()

/-! ## Applying attributes

All of a parameter's or return value's attributes: `apply_value_attrs`, then the memory part of
`dereferenceable`. -/

def apply_attrs (attrs : List param_attr) (msg : string) (dt : dtyp) (v : dvalue) :
    itree E dvalue := do
  let v ← EOU_to_itree (apply_value_attrs attrs msg dt v)
  assert_attrs_dereferenceable attrs v msg
  pure v

/-- Apply per-argument attribute lists to a list of arguments. Arguments past the end of `attrss`
(e.g. variadic ones) have no attributes. Each argument comes, and is returned, with its type. -/
def apply_args_attrs (attrss : List (List param_attr)) (msg : string)
    (args : List (dtyp × dvalue)) : itree E (List (dtyp × dvalue)) :=
  match args with
  | [] => pure []
  | (t, v) :: vs =>
      let (attrs, rest) :=
        match attrss with
        | [] => (([] : List param_attr), ([] : List (List param_attr)))
        | a :: r => (a, r)
      do
        let v' ← apply_attrs attrs msg t v
        let vs' ← apply_args_attrs rest msg vs
        pure ((t, v') :: vs')

/-- The result of a call with arguments `args`, after the function attributes `fattrs`, the
`!range` metadata `ranges`, and the return-value attributes `ret_attrs` (of the callee's
definition or of the call site): UB if `check_call_result` fails, otherwise the unwind unchanged or
the returned value, of type `ret_t`, passed through `value_metadata_range` and `apply_attrs`.
`loc` (a location or a function name) prefixes the UB messages. -/
def check_call_return (fattrs : List fn_attr) (ret_attrs : List param_attr)
    (ranges : Option (List (int_syntax × int_syntax))) (loc : string)
    (ret_t : dtyp) (args : List dvalue) (res : exc ⊕ dvalue) : itree E (exc ⊕ dvalue) := do
  EOU_to_itree (check_call_result fattrs loc args res)
  match res with
  | .inl _ => pure res
  | .inr v => do
      let v' ← apply_attrs ret_attrs (loc ++ string% " return value violates noundef.")
                ret_t (value_metadata_range ranges ret_t v)
      pure (.inr v')

/-! ## Operand bundles of `llvm.assume`

LangRef (Assume Operand Bundles): "if any of the provided guarantees are violated at runtime the
behavior is undefined." An `assume_bundle_check` checks the guarantee a bundle states about its
(already evaluated) operands; the string locates its error messages. `denote_operand_bundles`
(Denotation) evaluates the operands and runs the check that `bundle_check` picks. -/

/-- Rocq's `E` is the section's implicit `Context {E}`; explicit here, as nothing determines it
where `assume_bundle_check` is used as a type. -/
abbrev assume_bundle_check (E : Type → Type) : Type 1 := string → List dvalue → itree E Unit

def assume_violated {A : Type} (loc tag : string) : itree E A :=
  raiseUB (loc ++ (string% ": llvm.assume operand bundle \"" ++ (tag ++ string% "\" is violated.")))

def assume_malformed {A : Type} (loc tag : string) : itree E A :=
  raise (loc ++ (string% ": malformed llvm.assume operand bundle \"" ++ (tag ++ string% "\".")))

/-- `"nonnull"(ptr %p)`: "Equivalent to nonnull on %p". -/
def assume_nonnull : assume_bundle_check E :=
  fun loc vs =>
    match vs with
    | [p] =>
        match dvalue_ptr_address p with
        | some a => if Z.eqb a 0 then assume_violated loc (string% "nonnull") else pure ()
        | none => assume_violated loc (string% "nonnull")
    | _ => assume_malformed loc (string% "nonnull")

/-- `"noundef"(%v)`: "Equivalent to noundef on %v". -/
def assume_noundef : assume_bundle_check E :=
  fun loc vs =>
    match vs with
    | [v] => if dvalue_well_defined v then pure () else assume_violated loc (string% "noundef")
    | _ => assume_malformed loc (string% "noundef")

/-- `"align"(ptr %p, i64 %align[, i64 %offset])`: "Equivalent to align(%align) on %p, or %p -
%offset if the %offset argument exists, except that %align may be a non-power-of-two alignment
(including a zero alignment). If %align is not a power of two, the pointer value must be
all-zero." -/
def assume_align : assume_bundle_check E :=
  fun loc vs =>
    match vs with
    | p :: al :: off =>
        let offset : Option Z :=
          match off with
          | [] => some 0
          | [o] => bundle_sint o
          | _ => none
        match dvalue_ptr_address p, bundle_uint al, offset with
        | some a, some n, some o =>
            if (if is_power_of_two n then Z.eqb ((a - o) % n) 0 else Z.eqb a 0)
            then pure () else assume_violated loc (string% "align")
        | _, _, _ => assume_violated loc (string% "align")
    | _ => assume_malformed loc (string% "align")

/-- `"dereferenceable"(ptr %p, i64 %size)`: "Equivalent to dereferenceable(%size) on %p, except
that %size may also be zero, in which case the bundle doesn't imply nonnull"; and likewise
`"dereferenceable_or_null"`. -/
def assume_dereferenceable (or_null : Bool) : assume_bundle_check E :=
  fun loc vs =>
    let tag := if or_null then string% "dereferenceable_or_null" else string% "dereferenceable"
    match vs with
    | [p, sz] =>
        match dvalue_ptr_address p, bundle_uint sz with
        | some _, some n =>
            if Z.eqb n 0 then pure ()
            else assert_dereferenceable or_null (Z.to_N n) p
                   (loc ++ (string% ": llvm.assume operand bundle \"" ++
                     (tag ++ string% "\" is violated.")))
        | _, _ => assume_violated loc tag
    | _ => assume_malformed loc tag

/-- The guarantees an `llvm.assume` bundle can state, by tag. Tags not listed, such as
`"separate_storage"` (an aliasing guarantee, left to the provenance model), `"cold"`, and
`"ignore"`, are not checked. -/
def assume_bundle_checks : List (string × assume_bundle_check E) :=
  [ (string% "nonnull", assume_nonnull),
    (string% "noundef", assume_noundef),
    (string% "align", assume_align),
    (string% "dereferenceable", assume_dereferenceable false),
    (string% "dereferenceable_or_null", assume_dereferenceable true) ]

def is_llvm_assume (f : exp dtyp) : Bool :=
  match intrinsic_exp f with
  | some s => string.eqb s (string% "llvm.assume")
  | none => false

/-- The check a bundle of a call to `f` gets, if any. -/
def bundle_check (f : exp dtyp) (tag : string) : Option (assume_bundle_check E) :=
  if is_llvm_assume f
  then option_map Prod.snd (List.find? (fun ((t, _) : string × assume_bundle_check E) =>
    string.eqb t tag) assume_bundle_checks)
  else none

end MemoryChecks

end Vellvm.Semantics.Attributes
