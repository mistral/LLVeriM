/- SPDX-License-Identifier: MIT
This file is a Lean 4 translation of part of Vellvm (commit 7f0610c), copyright the Vellvm
developers, distributed under the MIT licence (LICENSES/Vellvm-MIT.md). The translation, by Mistral
AI (2026), is distributed under the same licence. THIRD-PARTY.md lists the sources and the changes. -/
import ExtLib.Core.RelDec
import ExtLib.Programming.Eqv
import Flocq.IEEE754.Bits
import Stdlib.Lists.List
import Stdlib.Numbers.HexadecimalString
import Stdlib.Strings.String
import Vellvm.Numeric.Floats
import Vellvm.Semantics.EOU
import Vellvm.Semantics.VellvmIntegers
import Vellvm.Semantics.Interfaces.Params
import Vellvm.Syntax.AstLib
import Vellvm.Syntax.ShowAST
import Vellvm.Utils.BoolUtil
import Vellvm.Utils.ListUtil
import Vellvm.Utils.OptionUtil
import Vellvm.Utils.StringUtil

/-!
# Dynamic values (Rocq: `Vellvm.Semantics.DynamicValues`)

The values that VIR programs compute with: bits of memory (`memory_bit`), byte values
(`dvalue_bv`), base values (`dvalue_base`) and aggregates (`dvalue`), their printers, deciders of
equality and canonical forms, and the operations of the semantics on them (integer and float
arithmetic and comparisons, `insertvalue`/`extractvalue`, vector operations, default values).
Ported literally, in the source order.

Notes on the port:
* Rocq's `Section DValue` (`Context {Pa : Params}`) is a `section` with `variable [Pa : Params]`;
  Lean adds `Pa` to the declarations that use it, as Rocq does (the extraction shows which).
* `{A} + {~A}` is `Decidable`; Rocq's `if d then … else …` on such a decision is
  `if @decide _ d then … else …`, and on a `bool` it is `if b then … else …`. ExtLib's
  `ret`/`bind`/`fmap` are Lean's `pure`/`bind`/`<$>`; Rocq's `x <- m ;; k` and
  `'(a, b, c) <- m ;; k` are `do let x ← m; k` and `do let ((a, b), c) ← m; k` (Rocq's triples
  are `((a, b), c)`).
* Rocq's `++` on strings and lists is right associative: its parentheses are written out. The
  `show`s are written with the instance that Rocq resolves (the extraction shows each):
  StringUtil's `showZ`, `showN`, `showList`, this file's instances, and ShowAST's `showIBinop`,
  `showFBinop`, `dshowDTyp`, `showFloatingPointVariant`.
* Integers of width `sz` are `Integers.bit_int sz` with VellvmIntegers' `VInt` instance
  `VInt_Bounded sz`: Rocq's `unsigned x`, `repr z`, `zero` are VInt's (the extraction:
  `(coq_VInt_Bounded sz).unsigned x`); `Integers.one`/`Integers.zero` take the width explicitly.
  Rocq's `#[global] Existing Instance VMemInt_iptr` is `attribute [instance] IPtr.VMemInt_iptr`.
* Recursions through the lists of `dvalue`/`dtyp` (`show_dvalue`, `dtyp_is_empty`,
  `dvalue_is_canonical`, …) are well-founded on `sizeOf`. For Lean to see that the functions
  that `forallb` (Lean's `List.all`) and `map_monad` apply to the elements of a list are applied
  to members of the list, this file adds `wf_preprocess` lemmas for those two (proof helpers,
  not part of the port), as Lean has for `List.map` and `List.foldl`. The deciders of equality
  of `dvalue` and of its lists are a `mutual` block, as `dtyp_eq_dec` is (`DynamicTypes`).
* Rocq's lemmas are not ported, nor its `Qed` deciders of equality on operators
  (`ibinop_eq_dec`, …, not in the closure: Lean derives `DecidableEq` for those types).
  `dvalue_bv_eq_dec` is a `Qed` lemma in Rocq but in the closure: its computational content is
  ported.
-/

set_option linter.unusedVariables false

universe u v

namespace Vellvm.Semantics.DynamicValues

open Vellvm.Numeric
open Vellvm.Numeric.Integers (bit_int)
open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.AstLib Vellvm.Syntax.ShowAST
open Vellvm.Semantics.EOU Vellvm.Semantics.VellvmIntegers
open Vellvm.Semantics.Interfaces.Params Vellvm.Semantics.Interfaces.IPtr
open Vellvm.Semantics.Interfaces.Provenance Vellvm.Semantics.Interfaces.Pointer
open Vellvm.Semantics.Interfaces.Sizeof (N_eqb_iff)
open Vellvm.Utils Vellvm.Utils.StringUtil Vellvm.Utils.BoolUtil Vellvm.Utils.OptionUtil
open Vellvm.Utils.ListUtil (map_monad vec_loop repeatN repeat_acc N_to_nat_safe)
open BinarySingleNaN (mode mode_NE)
open Bits (b64_plus b64_minus b64_mult b64_div b32_plus b32_minus b32_mult b32_div)

/-! ## Well-founded recursion through `forallb` and `map_monad` (proof helpers, not part of the
port)

As Lean's `List.map_wfParam`/`List.map_unattach`: before proving the termination of a recursion
through `List.all l f` or `map_monad f l`, Lean rewrites them to apply `f` to the members of `l`
(`l.attach`), and the recursive calls in `f` then know that their argument is in `l`. -/

@[wf_preprocess] theorem List_all_wfParam {α : Type u} {xs : List α} {f : α → Bool} :
    (wfParam xs).all f = xs.attach.unattach.all f := by
  simp [wfParam]

@[wf_preprocess] theorem List_all_unattach {α : Type u} {P : α → Prop} {xs : List (Subtype P)}
    {f : α → Bool} :
    xs.unattach.all f = xs.all fun ⟨x, h⟩ =>
      binderNameHint x f <| binderNameHint h () <| f (wfParam x) := by
  induction xs with
  | nil => rfl
  | cons a l ih =>
    obtain ⟨x, h⟩ := a
    simp only [List.unattach_cons, List.all_cons, wfParam, binderNameHint] at ih ⊢
    rw [ih]

@[wf_preprocess] theorem map_monad_wfParam {m : Type → Type v} [Monad m] {A : Type u} {B : Type}
    {xs : List A} {f : A → m B} :
    map_monad f (wfParam xs) = map_monad f xs.attach.unattach := by
  simp [wfParam]

@[wf_preprocess] theorem map_monad_unattach {m : Type → Type v} [Monad m] {A : Type u} {B : Type}
    {P : A → Prop} {xs : List (Subtype P)} {f : A → m B} :
    map_monad f xs.unattach = map_monad (fun ⟨x, h⟩ =>
      binderNameHint x f <| binderNameHint h () <| f (wfParam x)) xs := by
  induction xs with
  | nil => rfl
  | cons a l ih =>
    obtain ⟨x, h⟩ := a
    simp only [List.unattach_cons, map_monad, wfParam] at ih ⊢
    rw [ih]

/-! ## Dynamic values -/

@[reducible] instance Eqv_nat : Eqv Nat := ⟨@Eq Nat⟩

/-- Floating-point rounding mode -/
def FT_Rounding : mode := mode_NE

/-- Rocq's numerals `1`, `8`, … in the patterns are the `N`s they denote; Rocq's `False`, a
`Prop` used as a type, is `PLift False`. -/
def inttyp (x : N) : Type :=
  match x with
  | Npos xH => int1
  | Npos (xO (xO (xO xH))) => int8
  | Npos (xO (xO (xO (xO xH)))) => int16
  | Npos (xO (xO (xO (xO (xO xH))))) => int32
  | Npos (xO (xO (xO (xO (xO (xO xH)))))) => int64
  | _ => PLift False

/-- TODO: This probably should live somewhere else... (Rocq: a `#[local]` instance of
`DecidableClass.Decidable`, with witness `N.eqb x y`; Lean's `Decidable` is the same pair of a
boolean and its specification.) -/
local instance Decidable_eq_N (x y : N) : Decidable (x = y) :=
  Decidable.intro (N.eqb x y) (by
    cases h : N.eqb x y
    · exact fun e => by rw [(N_eqb_iff x y).mpr e] at h; cases h
    · exact (N_eqb_iff x y).mp h)

/-- SAZ: TODO make this into typeclasses the way we did with bitint? -/
abbrev ll_float := Floats.float32
abbrev ll_double := Floats.float

/-! Sizeof is needed for for ConcatBytes case (Rocq: `Section DValue`, `Context {Pa : Params}`) -/

section DValue

variable [Pa : Params]

/-- SAZ: TODO - move `memory_bit` and `dvalue_bv` to the memory model? -/
inductive memory_bit : Type where
  /-- idx'th bit of pointer p -/
  | Bit_ptr (p : ptr) (idx : N)
  /-- poison -/
  | Bit_psn
  /-- actual bit -/
  | Bit_bit (b : bit_int 1)

export memory_bit (Bit_ptr Bit_psn Bit_bit)

def Z_to_memory_bit (z : Z) : memory_bit :=
  Bit_bit (repr z)

/-- A `dvalue_bv bit_sz` is `bit_sz` bits of raw memory data, least significant first, each bit
an integer bit, a bit of a pointer, or poison (LangRef, "Byte Type"): the carrier of `DVALUE_B`,
and at `bit_sz = 8` a byte of memory. `dvalue_bv_canonical` states which representation a bit
pattern must use. -/
inductive dvalue_bv (bit_sz : positive) : Type where
  /-- Chunk number `idx` of pointer `p`, when the pointer's bits are cut into consecutive
  `bit_sz`-bit chunks. None of the bits is poison. -/
  | BYTE_Pointer (p : ptr) (idx : N)
  /-- `bit_sz` integer bits, the value `x`. -/
  | BYTE_I (x : bit_int bit_sz)
  /-- `bit_sz` bits given one by one. -/
  | BYTE_Mixed (bits : List memory_bit)

export dvalue_bv (BYTE_Pointer BYTE_I BYTE_Mixed)

inductive dvalue_base : Type where
  | DVALUE_Pointer (p : ptr)
  | DVALUE_I (sz : positive) (x : bit_int sz)
  | DVALUE_Iptr (x : iptr)
  -- TODO - this version | DVALUE_FP (fp:floating_point_variant) (x:@float_val fp)
  | DVALUE_Double (x : ll_double)
  | DVALUE_Float (x : ll_float)
  /-- There is only one canonical representation of poison values; an aggregate whose fields
  are all poison is `DVALUE_Poison`, not an aggregate of poisons. -/
  | DVALUE_Poison
  | DVALUE_None
  /-- Byte type carrier. Invariant: length bits = sz -/
  | DVALUE_B (sz : positive) (bv : dvalue_bv sz)

export dvalue_base (DVALUE_Pointer DVALUE_I DVALUE_Iptr DVALUE_Double DVALUE_Float DVALUE_Poison
  DVALUE_None DVALUE_B)

/-- The set of dynamic values manipulated by an LLVM program. -/
inductive dvalue : Type where
  | DVALUE_Base (db : dvalue_base)
  | DVALUE_Struct (packed : Bool) (fields : List dvalue)
  | DVALUE_Array (vector : Bool) (elts : List dvalue)

export dvalue (DVALUE_Base DVALUE_Struct DVALUE_Array)

/-- Rocq: `Coercion DVALUE_Base : dvalue_base >-> dvalue`. -/
instance : Coe dvalue_base dvalue := ⟨DVALUE_Base⟩

/-- Partial coercion in the other direction -/
def dvalue_to_dvalue_base (dv : dvalue) : EOU dvalue_base :=
  match dv with
  | DVALUE_Base d => pure d
  | _ => raise_error (string% "dvalue_to_dvalue_base: got non-base value")

def is_poison_bit (b : memory_bit) : Bool :=
  match b with
  | Bit_psn => true
  | _ => false

def is_int_bit (b : memory_bit) : Bool :=
  match b with
  | Bit_bit _ => true
  | _ => false

def is_ptr_bit (b : memory_bit) : Bool :=
  match b with
  | Bit_ptr _ _ => true
  | _ => false

/-- The integer denoted by a list of bits, least significant first. Only meaningful when every
bit is an integer bit; other bits count as 0. -/
def int_bits_to_Z (bits : List memory_bit) : Z :=
  match bits with
  | [] => 0
  | Bit_bit b :: rest => unsigned b + Z.shiftl (int_bits_to_Z rest) 1
  | _ :: rest => Z.shiftl (int_bits_to_Z rest) 1

/-! ## Canonical `dvalue_bv`s -/

/-- `bits` are the consecutive bits `j`, `j+1`, ... of the one pointer `p` -/
def all_pointer_bits_from (p : ptr) (j : N) (bits : List memory_bit) : Bool :=
  match bits with
  | [] => true
  | Bit_ptr q i :: rest =>
      ((if @decide _ (eq_dec_ptr p q) then true else false)
      && N.eqb i j) && all_pointer_bits_from p (1 + j) rest
  | _ => false

/-- `BYTE_Pointer`'s domain: `bit_sz` divides into bytes, and a run of `p`'s bits starting at bit
`j` is chunk `j / bit_sz` exactly when it starts on a chunk boundary. -/
def is_pointer_chunk (bit_sz : positive) (bits : List memory_bit) : Bool :=
  match bits with
  | Bit_ptr p j :: _ =>
      (N.eqb (Npos bit_sz % 8) 0 && N.eqb (j % Npos bit_sz) 0)
      && all_pointer_bits_from p j bits
  | _ => false

/-- only a `BYTE_Mixed` can be all poison; such a value is `DVALUE_Poison` -/
def dvalue_bv_all_poison {sz : positive} (bv : dvalue_bv sz) : Bool :=
  match bv with
  | BYTE_Mixed bits => List.all bits is_poison_bit
  | _ => false

def dvalue_bv_canonical {sz : positive} (bv : dvalue_bv sz) : Bool :=
  match bv with
  | BYTE_I _ => true
  | BYTE_Pointer _ _ => N.eqb ((Npos sz) % 8) 0
  | BYTE_Mixed bits =>
      ((N.eqb (N.of_nat (List.length bits)) (Npos sz)
      && !(is_pointer_chunk sz bits))     -- else `BYTE_Pointer` is canonical
      && !(List.all bits is_int_bit))     -- else `BYTE_I` is canonical
      && !(List.all bits is_poison_bit)   -- else `DVALUE_Poison` is canonical

def dvalue_base_canonical (v : dvalue_base) : Bool :=
  match v with
  | DVALUE_B _ bv => dvalue_bv_canonical bv
  | _ => true

def dvalue_base_has_dtyp_base (v : dvalue_base) (dt : dtyp_base) : Bool :=
  match v, dt with
  | DVALUE_Pointer a, DTYPE_Pointer => true
  | DVALUE_I sz _, DTYPE_I sz' => Pos.eqb sz sz'
  | DVALUE_Iptr _, DTYPE_Iptr => true
  | DVALUE_Double _, DTYPE_FP .FP_double => true
  | DVALUE_Float _, DTYPE_FP .FP_float => true
  | DVALUE_Poison, _ => true  -- poison has any type! (maybe non-void?)
  | DVALUE_None, DTYPE_Void => true -- maybe DVALUE_None has no type?
  | DVALUE_B sz _, DTYPE_B sz' => Pos.eqb sz sz'
  | _, _ => false

def double_to_hex_string (f : Floats.float) : string :=
  string% "0x" ++ HexadecimalString.NilEmpty.string_of_uint
    (N.to_hex_uint (Z.to_N (unsigned (Floats.Float.to_bits f))))

def float_to_hex_string (f : Floats.float32) : string :=
  double_to_hex_string (Floats.Float32.to_double f)

instance showFloat : Show Floats.float where
  «show» := double_to_hex_string

instance showFloat32 : Show Floats.float32 where
  «show» := float_to_hex_string

def show_memory_bit (mb : memory_bit) : string :=
  match mb with
  | Bit_ptr ptr n => show_ptr ptr ++ (string% "[" ++ (Show.show (self := showN) n ++ string% "]"))
  | Bit_psn => string% "p"
  | Bit_bit i => Show.show (self := showZ) (unsigned i)

instance showMemoryBit : Show memory_bit where
  «show» := show_memory_bit

def show_dvalue_bv {sz : positive} (bv : dvalue_bv sz) : string :=
  match bv with
  | BYTE_Pointer p idx =>
      show_ptr p ++ (string% "[" ++ (Show.show (self := showN) idx ++ string% "]"))
  | BYTE_I x =>
      Show.show (self := showZ) (Zpos sz) ++ (string% " " ++ Show.show (self := showZ) (unsigned x))
  -- Invariant: Byte_mixed _must_ not have all pointer / all poison / all bit values
  | BYTE_Mixed bits =>
      string% "[" ++ (Show.show (self := @showList _ showMemoryBit) bits ++ string% "]")

instance showDvalueBV {sz : positive} : Show (dvalue_bv sz) where
  «show» := show_dvalue_bv

def show_dvalue_base (dv : dvalue_base) : string :=
  match dv with
  | DVALUE_Pointer a => string% "addr " ++ show_ptr a
  | DVALUE_I sz x =>
      string% "i" ++ (Show.show (self := showZ) (Zpos sz) ++
        (string% " " ++ Show.show (self := showZ) (unsigned x)))
  | DVALUE_Iptr x => string% "intptr " ++ Show.show (self := showZ) (to_Z x)
  | DVALUE_Double x => string% "double " ++ Show.show (self := showFloat) x
  | DVALUE_Float x => string% "float " ++ Show.show (self := showFloat32) x
  | DVALUE_Poison => string% "poison"
  | DVALUE_None => string% "none"
  | DVALUE_B sz x =>
      string% "b" ++ (Show.show (self := showZ) (Zpos sz) ++
        (string% " " ++ Show.show (self := showDvalueBV) x))

instance showDvalueBase : Show dvalue_base where
  «show» := show_dvalue_base

def show_dvalue (dv : dvalue) : string :=
  match dv with
  | DVALUE_Base db => Show.show (self := showDvalueBase) db
  | DVALUE_Struct p fields =>
      if p then
        string% "<{" ++ (string.concat (string% ", ") (List.map show_dvalue fields) ++ string% "}>")
      else string% "{" ++ (string.concat (string% ", ") (List.map show_dvalue fields) ++ string% "}")
  | DVALUE_Array false elts =>
      string% "[" ++ (string.concat (string% ", ") (List.map show_dvalue elts) ++ string% "]")
  | DVALUE_Array true elts =>
      string% "< " ++ (string.concat (string% ", ") (List.map show_dvalue elts) ++ string% ">")
termination_by sizeOf dv

instance showDValue : Show dvalue where
  «show» := show_dvalue

/-! ## Decidable equality (Rocq: `Section DecidableEquality`) -/

/-- Rocq: `memory_bit_eq_dec`, by `decide equality` (`Defined`), whose term decides the pointers
before the indices (the extraction shows it). -/
def memory_bit_eq_dec (b1 b2 : memory_bit) : Decidable (b1 = b2) :=
  match b1, b2 with
  | Bit_ptr p idx, Bit_ptr p0 idx0 =>
    match eq_dec_ptr p p0 with
    | isTrue hp =>
      match N.eq_dec idx idx0 with
      | isTrue hi => isTrue (hp ▸ hi ▸ rfl)
      | isFalse hi => isFalse (fun h => hi (memory_bit.Bit_ptr.inj h).2)
    | isFalse hp => isFalse (fun h => hp (memory_bit.Bit_ptr.inj h).1)
  | Bit_psn, Bit_psn => isTrue rfl
  | Bit_bit b, Bit_bit b0 =>
    match Integers.eq_dec 1 b b0 with
    | isTrue h => isTrue (h ▸ rfl)
    | isFalse h => isFalse (fun e => h (memory_bit.Bit_bit.inj e))
  | Bit_ptr _ _, Bit_psn => isFalse nofun
  | Bit_ptr _ _, Bit_bit _ => isFalse nofun
  | Bit_psn, Bit_ptr _ _ => isFalse nofun
  | Bit_psn, Bit_bit _ => isFalse nofun
  | Bit_bit _, Bit_ptr _ _ => isFalse nofun
  | Bit_bit _, Bit_psn => isFalse nofun

/-- Rocq: `dvalue_bv_eq_dec`, a lemma proved with `Qed` whose computational content the
extraction keeps, which this is. -/
def dvalue_bv_eq_dec {sz : positive} (bv1 bv2 : dvalue_bv sz) : Decidable (bv1 = bv2) :=
  match bv1, bv2 with
  | BYTE_Pointer p idx, BYTE_Pointer p0 idx0 =>
    match eq_dec_ptr p p0 with
    | isTrue hp =>
      match N.eq_dec idx idx0 with
      | isTrue hi => isTrue (hp ▸ hi ▸ rfl)
      | isFalse hi => isFalse (fun h => hi (dvalue_bv.BYTE_Pointer.inj h).2)
    | isFalse hp => isFalse (fun h => hp (dvalue_bv.BYTE_Pointer.inj h).1)
  | BYTE_I x, BYTE_I x0 =>
    match Integers.eq_dec sz x x0 with
    | isTrue h => isTrue (h ▸ rfl)
    | isFalse h => isFalse (fun e => h (dvalue_bv.BYTE_I.inj e))
  | BYTE_Mixed bits, BYTE_Mixed bits0 =>
    match List.list_eq_dec memory_bit_eq_dec bits bits0 with
    | isTrue h => isTrue (h ▸ rfl)
    | isFalse h => isFalse (fun e => h (dvalue_bv.BYTE_Mixed.inj e))
  | BYTE_Pointer _ _, BYTE_I _ => isFalse nofun
  | BYTE_Pointer _ _, BYTE_Mixed _ => isFalse nofun
  | BYTE_I _, BYTE_Pointer _ _ => isFalse nofun
  | BYTE_I _, BYTE_Mixed _ => isFalse nofun
  | BYTE_Mixed _, BYTE_Pointer _ _ => isFalse nofun
  | BYTE_Mixed _, BYTE_I _ => isFalse nofun

/-- Rocq: `dvalue_base_eq_dec` (`Defined`): the widths are decided first, then the values at the
common width. -/
def dvalue_base_eq_dec (v1 v2 : dvalue_base) : Decidable (v1 = v2) :=
  match v1, v2 with
  | DVALUE_Pointer p, DVALUE_Pointer p0 =>
    match eq_dec_ptr p p0 with
    | isTrue h => isTrue (h ▸ rfl)
    | isFalse h => isFalse (fun e => h (dvalue_base.DVALUE_Pointer.inj e))
  | DVALUE_I sz x, DVALUE_I sz0 x0 =>
    match Pos.eq_dec sz sz0 with
    | isTrue hs => by
      subst hs
      exact match Integers.eq_dec sz x x0 with
        | isTrue h => isTrue (h ▸ rfl)
        | isFalse h => isFalse (fun e => h (eq_of_heq (dvalue_base.DVALUE_I.inj e).2))
    | isFalse hs => isFalse (fun e => hs (dvalue_base.DVALUE_I.inj e).1)
  | DVALUE_Iptr x, DVALUE_Iptr x0 =>
    match eq_dec_iptr x x0 with
    | isTrue h => isTrue (h ▸ rfl)
    | isFalse h => isFalse (fun e => h (dvalue_base.DVALUE_Iptr.inj e))
  | DVALUE_Double x, DVALUE_Double x0 =>
    match Floats.Float.eq_dec x x0 with
    | isTrue h => isTrue (h ▸ rfl)
    | isFalse h => isFalse (fun e => h (dvalue_base.DVALUE_Double.inj e))
  | DVALUE_Float x, DVALUE_Float x0 =>
    match Floats.Float32.eq_dec x x0 with
    | isTrue h => isTrue (h ▸ rfl)
    | isFalse h => isFalse (fun e => h (dvalue_base.DVALUE_Float.inj e))
  | DVALUE_Poison, DVALUE_Poison => isTrue rfl
  | DVALUE_None, DVALUE_None => isTrue rfl
  | DVALUE_B sz bv, DVALUE_B sz0 bv0 =>
    match Pos.eq_dec sz sz0 with
    | isTrue hs => by
      subst hs
      exact match dvalue_bv_eq_dec bv bv0 with
        | isTrue h => isTrue (h ▸ rfl)
        | isFalse h => isFalse (fun e => h (eq_of_heq (dvalue_base.DVALUE_B.inj e).2))
    | isFalse hs => isFalse (fun e => hs (dvalue_base.DVALUE_B.inj e).1)
  | DVALUE_Pointer _, DVALUE_I _ _ | DVALUE_Pointer _, DVALUE_Iptr _
  | DVALUE_Pointer _, DVALUE_Double _ | DVALUE_Pointer _, DVALUE_Float _
  | DVALUE_Pointer _, DVALUE_Poison | DVALUE_Pointer _, DVALUE_None
  | DVALUE_Pointer _, DVALUE_B _ _ => isFalse nofun
  | DVALUE_I _ _, DVALUE_Pointer _ | DVALUE_I _ _, DVALUE_Iptr _
  | DVALUE_I _ _, DVALUE_Double _ | DVALUE_I _ _, DVALUE_Float _
  | DVALUE_I _ _, DVALUE_Poison | DVALUE_I _ _, DVALUE_None
  | DVALUE_I _ _, DVALUE_B _ _ => isFalse nofun
  | DVALUE_Iptr _, DVALUE_Pointer _ | DVALUE_Iptr _, DVALUE_I _ _
  | DVALUE_Iptr _, DVALUE_Double _ | DVALUE_Iptr _, DVALUE_Float _
  | DVALUE_Iptr _, DVALUE_Poison | DVALUE_Iptr _, DVALUE_None
  | DVALUE_Iptr _, DVALUE_B _ _ => isFalse nofun
  | DVALUE_Double _, DVALUE_Pointer _ | DVALUE_Double _, DVALUE_I _ _
  | DVALUE_Double _, DVALUE_Iptr _ | DVALUE_Double _, DVALUE_Float _
  | DVALUE_Double _, DVALUE_Poison | DVALUE_Double _, DVALUE_None
  | DVALUE_Double _, DVALUE_B _ _ => isFalse nofun
  | DVALUE_Float _, DVALUE_Pointer _ | DVALUE_Float _, DVALUE_I _ _
  | DVALUE_Float _, DVALUE_Iptr _ | DVALUE_Float _, DVALUE_Double _
  | DVALUE_Float _, DVALUE_Poison | DVALUE_Float _, DVALUE_None
  | DVALUE_Float _, DVALUE_B _ _ => isFalse nofun
  | DVALUE_Poison, DVALUE_Pointer _ | DVALUE_Poison, DVALUE_I _ _
  | DVALUE_Poison, DVALUE_Iptr _ | DVALUE_Poison, DVALUE_Double _
  | DVALUE_Poison, DVALUE_Float _ | DVALUE_Poison, DVALUE_None
  | DVALUE_Poison, DVALUE_B _ _ => isFalse nofun
  | DVALUE_None, DVALUE_Pointer _ | DVALUE_None, DVALUE_I _ _
  | DVALUE_None, DVALUE_Iptr _ | DVALUE_None, DVALUE_Double _
  | DVALUE_None, DVALUE_Float _ | DVALUE_None, DVALUE_Poison
  | DVALUE_None, DVALUE_B _ _ => isFalse nofun
  | DVALUE_B _ _, DVALUE_Pointer _ | DVALUE_B _ _, DVALUE_I _ _
  | DVALUE_B _ _, DVALUE_Iptr _ | DVALUE_B _ _, DVALUE_Double _
  | DVALUE_B _ _, DVALUE_Float _ | DVALUE_B _ _, DVALUE_Poison
  | DVALUE_B _ _, DVALUE_None => isFalse nofun

mutual

/-- Rocq: `dvalue_eq_dec` (`Defined`, a `fix` on `dvalue`): the packed / vector flags are
decided first (`bool_dec`), then the lists. -/
def dvalue_eq_dec (v1 v2 : dvalue) : Decidable (v1 = v2) :=
  match v1, v2 with
  | DVALUE_Base v1, DVALUE_Base v2 =>
    match dvalue_base_eq_dec v1 v2 with
    | isTrue h => isTrue (h ▸ rfl)
    | isFalse h => isFalse (fun e => h (dvalue.DVALUE_Base.inj e))
  | DVALUE_Struct p fields, DVALUE_Struct p' fields' =>
    match decEq p p' with
    | isTrue hp =>
      match dvalue_list_eq_dec fields fields' with
      | isTrue hl => isTrue (hp ▸ hl ▸ rfl)
      | isFalse hl => isFalse (fun e => hl (dvalue.DVALUE_Struct.inj e).2)
    | isFalse hp => isFalse (fun e => hp (dvalue.DVALUE_Struct.inj e).1)
  | DVALUE_Array v elts, DVALUE_Array v' elts' =>
    match decEq v v' with
    | isTrue hv =>
      match dvalue_list_eq_dec elts elts' with
      | isTrue hl => isTrue (hv ▸ hl ▸ rfl)
      | isFalse hl => isFalse (fun e => hl (dvalue.DVALUE_Array.inj e).2)
    | isFalse hv => isFalse (fun e => hv (dvalue.DVALUE_Array.inj e).1)
  | DVALUE_Base _, DVALUE_Struct _ _ => isFalse nofun
  | DVALUE_Base _, DVALUE_Array _ _ => isFalse nofun
  | DVALUE_Struct _ _, DVALUE_Base _ => isFalse nofun
  | DVALUE_Struct _ _, DVALUE_Array _ _ => isFalse nofun
  | DVALUE_Array _ _, DVALUE_Base _ => isFalse nofun
  | DVALUE_Array _ _, DVALUE_Struct _ _ => isFalse nofun

/-- Rocq's `lsteq_dec := list_eq_dec f` of `dvalue_eq_dec`, inlined (`List.list_eq_dec`'s
recursion): Lean's structural recursion needs it in the same block. -/
def dvalue_list_eq_dec (l1 l2 : List dvalue) : Decidable (l1 = l2) :=
  match l1, l2 with
  | [], [] => isTrue rfl
  | [], _ :: _ => isFalse nofun
  | _ :: _, [] => isFalse nofun
  | y :: l0, a :: l1 =>
    match dvalue_eq_dec y a with
    | isTrue h =>
      match dvalue_list_eq_dec l0 l1 with
      | isTrue h' => isTrue (h ▸ h' ▸ rfl)
      | isFalse h' => isFalse (fun e => h' (List.cons.inj e).2)
    | isFalse h => isFalse (fun e => h (List.cons.inj e).1)

end

def dvalue_eqb (dv1 dv2 : dvalue) : Bool :=
  if @decide _ (dvalue_eq_dec dv1 dv2) then true else false

@[reducible] instance eq_dec_dvalue : RelDec dvalue (@Eq dvalue) :=
  RelDec_from_dec (@Eq dvalue) dvalue_eq_dec

@[reducible] instance eqv_dvalue : Eqv dvalue := ⟨@Eq dvalue⟩

def dvalue_is_poison (dv : dvalue) : Bool :=
  match dv with
  | DVALUE_Base DVALUE_Poison => true
  | _ => false

/-- The address of a pointer value. -/
def dvalue_ptr_address (v : dvalue) : Option Z :=
  match v with
  | DVALUE_Base (DVALUE_Pointer p) => some (ptr_to_int p)
  | _ => none

/-- LangRef (Well-Defined Values): "a value is *well defined* if the value does not have an
undef bit and is not poison ... An aggregate value or vector is well defined if its elements are
well defined." -/
def dvalue_base_well_defined (v : dvalue_base) : Bool :=
  match v with
  | DVALUE_Poison => false
  -- a byte value with some poison bits
  | DVALUE_B _ (BYTE_Mixed bits) => !(List.any bits is_poison_bit)
  | _ => true

def dvalue_well_defined (dv : dvalue) : Bool :=
  match dv with
  | DVALUE_Base v => dvalue_base_well_defined v
  | DVALUE_Struct _ fields => List.all fields dvalue_well_defined
  | DVALUE_Array _ elts => List.all elts dvalue_well_defined
termination_by sizeOf dv

def is_DVALUE_IX (d : dvalue_base) : Bool :=
  match d with
  | DVALUE_I _ _ => true
  | _ => false

class ToDvalueBase (I : Type) : Type where
  tdb : I → dvalue_base

export ToDvalueBase (tdb)

end DValue

set_option warn.classDefReducibility false in
attribute [instance] IPtr.VMemInt_iptr

section DValue

variable [Pa : Params]

instance ToDvalue_iptr : ToDvalueBase iptr where
  tdb := DVALUE_Iptr

instance ToDvalue_Int {sz : positive} : ToDvalueBase (bit_int sz) where
  tdb := DVALUE_I sz

def dvalue_base_int_unsigned (dv : dvalue_base) : Z :=
  match dv with
  | DVALUE_I sz x => unsigned x
  | DVALUE_Iptr x => to_unsigned x
  | _ => 0

/-- SAZ: Could inline this definition since it no longer depends on t -/
def dvp (t : dtyp_base) : dvalue_base := DVALUE_Poison

/-! ## Arithmetic Operations (Rocq: `Section ARITHMETIC`) -/

/-- Evaluate integer opererations to get a dvalue, between "vellvm" integers (`VMemInt`). -/
def eval_int_op {Int : Type} [VMemInt Int] [ToDvalueBase Int] (iop : ibinop) (x y : Int) :
    EOU dvalue_base :=
  match iop with
  | .Add nuw nsw =>
      if (nuw && mequ (madd_carry x y mzero) mone)
           || (nsw && mequ (madd_overflow x y mzero) mone)
      then pure (dvp (mdtyp_of_int (I := Int)))
      else tdb <$> madd x y

  | .Sub nuw nsw =>
      if (nuw && mequ (msub_borrow x y mzero) mone)
           || (nsw && mequ (msub_overflow x y mzero) mone)
      then pure (dvp (mdtyp_of_int (I := Int)))
      else tdb <$> (msub x y)

  | .Mul nuw nsw => do
      let res ← mmul x y

      let res_u' := Z.mul (munsigned x) (munsigned y)
      let res_s' := Z.mul (msigned x) (msigned y)

      let min_s_bound := match (fun m => Z.gtb m res_s') <$> mmin_signed (I := Int) with
                         | none => false
                         | some x => x
      let max_s_bound := match (fun m => Z.gtb res_s' m) <$> mmax_signed (I := Int) with
                         | none => false
                         | some x => x

      if @decide _ (dtyp_base_eq_dec (mdtyp_of_int (I := Int)) DTYPE_Iptr)
      then
        if Z.gtb res_u' (munsigned res)
        then raise_oom (string% "Multiplication overflow on iptr.")
        else pure (tdb res)
      else
        if (nuw && Z.gtb res_u' (munsigned res))
             || (nsw && (min_s_bound || max_s_bound))
        then pure (dvp (mdtyp_of_int (I := Int)))
        else pure (tdb res)

  | .Shl nuw nsw =>
      if @decide _ (dtyp_base_eq_dec (@mdtyp_of_int Int _) DTYPE_Iptr)
      then do
        let res ← mshl x y
        let res_u := munsigned res
        let res_u' := Z.shiftl (munsigned x) (munsigned y)
        -- TODO: Do we need to check for the unsigned case? Return result anyway?
        if Z.gtb res_u' res_u
        then raise_oom (string% "Shl unsigned overflow on iptr.")
        else
          pure (tdb res)
      else
        -- Check the shift amount before computing anything: both `mshl` and `Z.shiftl` build
        -- the full unbounded shifted value.
        if option_pred (fun bw => Z.geb (munsigned y) (Zpos bw)) (mbitwidth (I := Int))
        then pure (dvp (mdtyp_of_int (I := Int)))
        else do
          let res ← mshl x y
          let res_u := munsigned res
          let res_u' := Z.shiftl (munsigned x) (munsigned y)

          -- Unsigned shift x right by bitwidth - y. If shifted x != sign bit * (2^y - 1),
          -- then there is overflow.
          if nuw && Z.gtb res_u' res_u
          then pure (dvp (mdtyp_of_int (I := Int)))
          else
            -- Need to separate this out because mnegative can OOM
            if nsw
            then
              match mbitwidth (I := Int) with
              | none =>
                  pure (tdb res)
              | some bw => do
                  -- TODO: should this OOM here?
                  let nres ← mnegative res
                  if !(Z.eqb (Z.shiftr (munsigned x) (Zpos bw - munsigned y))
                              ((munsigned nres) * (Z.pow 2 (munsigned y) - 1)))
                  then pure (dvp (mdtyp_of_int (I := Int)))
                  else pure (tdb res)
            else pure (tdb res)

  | .UDiv ex =>
      if Z.eqb (munsigned y) 0
      then raise_ub (string% "Unsigned division by 0.")
      else if ex && !(Z.eqb ((munsigned x) % (munsigned y)) 0)
           then pure (dvp (mdtyp_of_int (I := Int)))
           else pure (tdb (mdivu x y))

  | .SDiv ex =>
      if @decide _ (dtyp_base_eq_dec (mdtyp_of_int (I := Int)) DTYPE_Iptr)
      then raise_error (string% "Signed division for iptr.")
      else
        -- What does signed i1 mean?
        if Z.eqb (msigned y) 0
        then raise_ub (string% "Signed division by 0.")
        else
          if from_option false ((fun min => Z.eqb min (msigned x)) <$> mmin_signed (I := Int))
               && Z.eqb (msigned y) (-1)
          then raise_ub (string% "Signed division overflow.")
          else if ex && !(Z.eqb ((msigned x) % (msigned y)) 0)
               then pure (dvp (mdtyp_of_int (I := Int)))
               else tdb <$> mdivs x y

  | .LShr ex =>
      if option_pred (fun bw => Z.geb (munsigned y) (Zpos bw)) (mbitwidth (I := Int))
           && !(dtyp_base_eqb (mdtyp_of_int (I := Int)) DTYPE_Iptr)
      then pure (dvp (mdtyp_of_int (I := Int)))
      else if ex && !(Z.eqb ((munsigned x) % (Z.pow 2 (munsigned y))) 0)
           then pure (dvp (mdtyp_of_int (I := Int)))
           else pure (tdb (mshru x y))

  | .AShr ex =>
      if @decide _ (dtyp_base_eq_dec (mdtyp_of_int (I := Int)) DTYPE_Iptr)
      then raise_error (string% "Arithmetic shift for iptr.")
      else
        if option_pred (fun bw => Z.geb (munsigned y) (Zpos bw)) (mbitwidth (I := Int))
        then pure (dvp (mdtyp_of_int (I := Int)))
        else if ex && !(Z.eqb ((munsigned x) % (Z.pow 2 (munsigned y))) 0)
             then pure (dvp (mdtyp_of_int (I := Int)))
             else pure (tdb (mshr x y))

  | .URem =>
      if Z.eqb (munsigned y) 0
      then raise_ub (string% "Unsigned mod 0.")
      else pure (tdb (mmodu x y))

  | .SRem =>
      if @decide _ (dtyp_base_eq_dec (mdtyp_of_int (I := Int)) DTYPE_Iptr)
      then raise_error (string% "Signed division for iptr.")
      else
        if Z.eqb (msigned y) 0
        then raise_ub (string% "Signed mod 0.")
        else
          -- LangRef: "Overflow also leads to undefined behavior ... by taking the remainder of
          -- a 32-bit division of -2147483648 by -1"
          if from_option false ((fun min => Z.eqb min (msigned x)) <$> mmin_signed (I := Int))
               && Z.eqb (msigned y) (-1)
          then raise_ub (string% "Signed mod overflow.")
          else tdb <$> mmods x y

  | .And =>
      pure (tdb (mand x y))

  | .Or b =>
      if b then
        -- TODO: disjoint causes poison for non-disjoint `or` inputs, checked by seeing whether
        -- `or` and `xor` give the same result.
        if mequ (mor x y) (mxor x y) then
          pure (tdb (mor x y))
        else pure (dvp (mdtyp_of_int (I := Int)))
      else
        pure (tdb (mor x y))

  | .Xor =>
      pure (tdb (mxor x y))

/-- Convert written integer constant to corresponding integer with bitsize bits. Takes the
integer modulo 2^bits. -/
def coerce_integer_to_int (bits : Option positive) (i : Z) : EOU dvalue_base :=
  match bits with
  | some sz => pure (DVALUE_I sz (repr i))
  | none => do
      let i' ← mrepr i
      pure (DVALUE_Iptr i')

/-- Integer iop evaluation, called from eval_iop. Here the values must be integers. Rocq: a
`Defined` term with a hole for the first case, filled by
`destruct (Pos.eq_dec sz1 sz2); subst`: `i1` is cast to the width `sz2` (the extraction calls
`eval_int_op` at `sz2`). -/
def eval_iop_integer_base (iop : ibinop) (v1 v2 : dvalue_base) : EOU dvalue_base :=
  match v1, v2 with
  | DVALUE_I sz1 i1, DVALUE_I sz2 i2 =>
      match Pos.eq_dec sz1 sz2 with
      | isTrue e => eval_int_op iop (e ▸ i1 : bit_int sz2) i2
      | isFalse _ => raise_error (string% "ill_typed-iop: integer bitwidth mismatch.")
  | DVALUE_Iptr i1, DVALUE_Iptr i2 =>
      eval_int_op iop i1 i2
  | _, DVALUE_Poison =>
      if iop_is_div iop
      then raise_ub (string% "Division by poison.")
      else pure DVALUE_Poison
  | DVALUE_Poison, _ =>
      -- A poison dividend does not hide a bad divisor.
      if iop_is_div iop
      then do
        let y ← match v2 with
              | DVALUE_I sz2 i2 => pure (Integers.signed sz2 i2)
              | DVALUE_Iptr i2 => pure (to_Z i2)
              | _ => raise_error (string% "ill_typed-iop: division")
        if Z.eqb y 0
        then raise_ub (string% "Division of poison by 0.")
        else
          if (match iop with | .SDiv _ | .SRem => true | _ => false) && Z.eqb y (-1)
          then raise_ub (string% "Signed division/remainder poison overflow")
          else pure DVALUE_Poison
      else pure DVALUE_Poison
  | _, _ => raise_error (string% "ill_typed-iop")

/-! ## Canonical forms of dvalues

At a non-empty aggregate type, a value all of whose fields of non-empty type are poison is
`DVALUE_Poison`; an empty type has exactly one value, `empty_dvalue_of_dtyp`. -/

/-- A type with no scalar leaves. It stops at the first leaf it finds. -/
def dtyp_is_empty (dt : dtyp) : Bool :=
  match dt with
  | DTYPE_Base _ => false
  | DTYPE_Struct _ fields => List.all fields dtyp_is_empty
  | DTYPE_Array _ sz t => N.eqb sz 0 || dtyp_is_empty t
termination_by sizeOf dt

/-- The one value of an empty type. (At a non-empty type the result is not meaningful: a scalar
leaf is filled in with poison.) -/
def empty_dvalue_of_dtyp (dt : dtyp) : dvalue :=
  match dt with
  | DTYPE_Base _ => DVALUE_Base DVALUE_Poison
  | DTYPE_Struct p fields => DVALUE_Struct p (List.map empty_dvalue_of_dtyp fields)
  | DTYPE_Array v sz t => DVALUE_Array v (List.replicate (N.to_nat sz) (empty_dvalue_of_dtyp t))
termination_by sizeOf dt

/-- Poison at type `dt`. An empty type has no poison value; its only value stands in. -/
def poison_of_dtyp (dt : dtyp) : dvalue :=
  if dtyp_is_empty dt then empty_dvalue_of_dtyp dt else DVALUE_Base DVALUE_Poison

/-- Every field of non-empty type is poison. `dts` are the fields' types; a length mismatch (an
ill-typed value) answers `false`. -/
def fields_all_poison (dts : List dtyp) (vs : List dvalue) : Bool :=
  match dts, vs with
  | [], [] => true
  | t :: dts', v :: vs' =>
      (dtyp_is_empty t || dvalue_is_poison v) && fields_all_poison dts' vs'
  | _, _ => false

/-- The aggregate of type `dt` with fields / elements `vs` is poison. -/
def agg_is_poison (dt : dtyp) (vs : List dvalue) : Bool :=
  !(dtyp_is_empty dt)
  && match dt with
     | DTYPE_Struct _ dts => fields_all_poison dts vs
     | DTYPE_Array _ _ _ => List.all vs dvalue_is_poison
     | DTYPE_Base _ => true

/-- The canonicalising constructor for aggregates: the value of aggregate type `dt` whose fields
/ elements are `vs`, each canonical at its own type. -/
def canonicalize_agg (dt : dtyp) (vs : List dvalue) : dvalue :=
  if agg_is_poison dt vs then DVALUE_Base DVALUE_Poison
  else match dt with
       | DTYPE_Struct p _ => DVALUE_Struct p vs
       | DTYPE_Array v _ _ => DVALUE_Array v vs
       | DTYPE_Base _ => DVALUE_Base DVALUE_Poison

/-- `dvalue_is_canonical dt dv`: `dv` is a value of type `dt` in canonical form (it decides
`dvalue_has_dtyp`). Rocq's local `fix go` on the fields is `dvalue_is_canonical.go`, in the same
well-founded recursion. -/
def dvalue_is_canonical (dt : dtyp) (dv : dvalue) : Bool :=
  match dv, dt with
  | DVALUE_Base DVALUE_Poison, _ => !(dtyp_is_empty dt)
  | DVALUE_Base b, DTYPE_Base tb =>
      dvalue_base_has_dtyp_base b tb && dvalue_base_canonical b
  | DVALUE_Struct p fields, DTYPE_Struct q dts =>
      let rec go (ts : List dtyp) (vs : List dvalue) : Bool :=
        match ts, vs with
        | [], [] => true
        | t :: ts', v :: vs' => dvalue_is_canonical t v && go ts' vs'
        | _, _ => false
      termination_by sizeOf vs
      ((p == q)
      && !(agg_is_poison dt fields))
      && go dts fields
  | DVALUE_Array v elts, DTYPE_Array w sz t =>
      ((((v == w)
      && (if @decide _ (NO_VOID_dec t) then true else false))
      && N.eqb (N.of_nat (List.length elts)) sz)
      && !(agg_is_poison dt elts))
      && List.all elts (dvalue_is_canonical t)
  | _, _ => false
termination_by sizeOf dv

/-! ## Poison at vector type -/

def vector_elts (sz : N) (v : dvalue) : Option (List dvalue) :=
  match v with
  | DVALUE_Array true elts => some elts
  | DVALUE_Base DVALUE_Poison =>
      some (List.replicate (N.to_nat sz) (DVALUE_Base DVALUE_Poison))
  | _ => none

/-- `dt` is the operands' type. The vector case is split off from the scalar dispatcher
`eval_iop_integer_base`. -/
def eval_iop (iop : ibinop) (dt : dtyp) (v1 v2 : dvalue) : EOU dvalue :=
  match dt with
  | DTYPE_Array true sz _ =>
      match vector_elts sz v1, vector_elts sz v2 with
      | some elts1, some elts2 =>
          let n := ListUtil.N.length elts1
          let m := ListUtil.N.length elts2
          if N.eqb n m then do
            let elts1' ← map_monad dvalue_to_dvalue_base elts1
            let elts2' ← map_monad dvalue_to_dvalue_base elts2
            let ans ← vec_loop (eval_iop_integer_base iop) (List.zip elts1' elts2')
            pure (canonicalize_agg dt (List.map DVALUE_Base ans))
          else
            raise_ub (string% "iop: " ++ (Show.show (self := showIBinop) iop ++
              string% " of different-length vectors"))
      | _, _ => raise_error (string% "eval_iop called on illegal dvalue")
  | _ =>
      match v1, v2 with
      | DVALUE_Base v1, DVALUE_Base v2 =>
          DVALUE_Base <$> (eval_iop_integer_base iop v1 v2)
      | _, _ => raise_error (string% "eval_iop called on illegal dvalue")

def eval_int_icmp {Int : Type} [VMI : VMemInt Int] (samesign : Bool) (icmp : icmp) (x y : Int) :
    EOU dvalue_base := do
  let c ← match icmp with
    | .Eq => pure (mcmpu .Ceq x y)
    | .Ne => pure (mcmpu .Cne x y)
    | .Ugt => pure (mcmpu .Cgt x y)
    | .Uge => pure (mcmpu .Cge x y)
    | .Ult => pure (mcmpu .Clt x y)
    | .Ule => pure (mcmpu .Cle x y)
    | .Sgt =>
        if @decide _ (dtyp_base_eq_dec (@mdtyp_of_int Int VMI) DTYPE_Iptr)
        then raise_error (string% "Signed '>' comparison on iptr type.")
        else pure (mcmp .Cgt x y)
    | .Sge =>
        if @decide _ (dtyp_base_eq_dec (@mdtyp_of_int Int VMI) DTYPE_Iptr)
        then raise_error (string% "Signed '>=' comparison on iptr type.")
        else pure (mcmp .Cge x y)
    | .Slt =>
        if @decide _ (dtyp_base_eq_dec (@mdtyp_of_int Int VMI) DTYPE_Iptr)
        then raise_error (string% "Signed '<' comparison on iptr type.")
        else pure (mcmp .Clt x y)
    | .Sle =>
        if @decide _ (dtyp_base_eq_dec (@mdtyp_of_int Int VMI) DTYPE_Iptr)
        then raise_error (string% "Signed '>' comparison on iptr type.")
        else pure (mcmp .Cle x y)
  pure (-- Check for sign
      if samesign && !(msamesign x y) then
        (dvp (DTYPE_I 1))
      else if c
           then DVALUE_I 1 (Integers.one 1)
           else DVALUE_I 1 (Integers.zero 1))

def double_op (fop : fbinop) (v1 : ll_double) (v2 : ll_double) : EOU dvalue_base :=
  match fop with
  | .FAdd => pure (DVALUE_Double (b64_plus FT_Rounding v1 v2))
  | .FSub => pure (DVALUE_Double (b64_minus FT_Rounding v1 v2))
  | .FMul => pure (DVALUE_Double (b64_mult FT_Rounding v1 v2))
  | .FDiv => pure (DVALUE_Double (b64_div FT_Rounding v1 v2))
  | .FRem => raise_error (string% "unimplemented double operation")

def float_op (fop : fbinop) (v1 : ll_float) (v2 : ll_float) : EOU dvalue_base :=
  match fop with
  | .FAdd => pure (DVALUE_Float (b32_plus FT_Rounding v1 v2))
  | .FSub => pure (DVALUE_Float (b32_minus FT_Rounding v1 v2))
  | .FMul => pure (DVALUE_Float (b32_mult FT_Rounding v1 v2))
  | .FDiv => pure (DVALUE_Float (b32_div FT_Rounding v1 v2))
  | .FRem => raise_error (string% "unimplemented float operation")

def eval_fop_base (fop : fbinop) (v1 : dvalue_base) (v2 : dvalue_base) : EOU dvalue_base :=
  match v1, v2 with
  | DVALUE_Float f1, DVALUE_Float f2 => float_op fop f1 f2
  | DVALUE_Double d1, DVALUE_Double d2 => double_op fop d1 d2
  | DVALUE_Poison, _ => pure DVALUE_Poison
  -- Unlike integer division, floating-point division (and remainder) by poison is not UB.
  | DVALUE_Float _, DVALUE_Poison
  | DVALUE_Double _, DVALUE_Poison
    => pure DVALUE_Poison
  | _, _ =>
      raise_error (string% "ill_typed-fop: " ++ (Show.show (self := showFBinop) fop ++
        (string% " " ++ (Show.show (self := showDvalueBase) v1 ++
        (string% " " ++ Show.show (self := showDvalueBase) v2)))))

/-- `dt` is the operands' type; see `vector_elts`. -/
def eval_fop (fop : fbinop) (dt : dtyp) (v1 : dvalue) (v2 : dvalue) : EOU dvalue :=
  match dt with
  | DTYPE_Array true sz _ =>
      match vector_elts sz v1, vector_elts sz v2 with
      | some elts1, some elts2 =>
          let n := ListUtil.N.length elts1
          let m := ListUtil.N.length elts2
          if N.eqb n m then do
            let elts1' ← map_monad dvalue_to_dvalue_base elts1
            let elts2' ← map_monad dvalue_to_dvalue_base elts2
            let ans ← vec_loop (eval_fop_base fop) (List.zip elts1' elts2')
            pure (canonicalize_agg dt (List.map DVALUE_Base ans))
          else
            raise_ub (string% "fop: " ++ (Show.show (self := showFBinop) fop ++
              (string% " different-length vectors of type " ++
              (string% "v1 = " ++ (Show.show (self := showDValue) v1 ++
              (string% "v2 = " ++ Show.show (self := showDValue) v2))))))
      | _, _ => raise_error (string% "eval_fop got illegal value")
  | _ =>
      match v1, v2 with
      | DVALUE_Base dv1, DVALUE_Base dv2 =>
          DVALUE_Base <$> (eval_fop_base fop dv1 dv2)
      | _, _ => raise_error (string% "eval_fop got illegal value")

def eval_fneg_base (v : dvalue_base) : EOU dvalue_base :=
  match v with
  | DVALUE_Float f => pure (DVALUE_Float (Floats.Float32.neg f))
  | DVALUE_Double f => pure (DVALUE_Double (Floats.Float.neg f))
  | DVALUE_Poison => pure DVALUE_Poison
  | _ => raise_error (string% "ill_typed-fneg ")

/-- `dt` is the operand's (and the result's) type. -/
def eval_fneg (dt : dtyp) (v : dvalue) : EOU dvalue :=
  match v with
  | DVALUE_Base db =>
      DVALUE_Base <$> (eval_fneg_base db)
  | DVALUE_Array true elts => do
      let elts' ← map_monad dvalue_to_dvalue_base elts
      let ans ← map_monad (eval_fneg_base) elts'
      pure (canonicalize_agg dt (List.map DVALUE_Base ans))
  | _ => raise_error (string% "eval_fneg got illegal value")

def not_nan32 (f : ll_float) : Bool :=
  !(Binary.is_nan _ _ f)

def ordered32 (f1 f2 : ll_float) : Bool :=
  not_nan32 f1 && not_nan32 f2

def not_nan64 (f : ll_double) : Bool :=
  !(Binary.is_nan _ _ f)

def ordered64 (f1 f2 : ll_double) : Bool :=
  not_nan64 f1 && not_nan64 f2

def float_cmp (fcmp : fcmp) (x : ll_float) (y : ll_float) : dvalue_base :=
  if match fcmp with
     | .FFalse => false
     | .FOeq => ordered32 x y && Floats.Float32.cmp .Ceq x y
     | .FOgt => ordered32 x y && Floats.Float32.cmp .Cgt x y
     | .FOge => ordered32 x y && Floats.Float32.cmp .Cge x y
     | .FOlt => ordered32 x y && Floats.Float32.cmp .Clt x y
     | .FOle => ordered32 x y && Floats.Float32.cmp .Cle x y
     | .FOne => ordered32 x y && Floats.Float32.cmp .Cne x y
     | .FOrd => ordered32 x y
     | .FUno => !(ordered32 x y)
     | .FUeq => !(ordered32 x y) || Floats.Float32.cmp .Ceq x y
     | .FUgt => !(ordered32 x y) || Floats.Float32.cmp .Cgt x y
     | .FUge => !(ordered32 x y) || Floats.Float32.cmp .Cge x y
     | .FUlt => !(ordered32 x y) || Floats.Float32.cmp .Clt x y
     | .FUle => !(ordered32 x y) || Floats.Float32.cmp .Cle x y
     | .FUne => !(ordered32 x y) || Floats.Float32.cmp .Cne x y
     | .FTrue => true
  then DVALUE_I 1 (Integers.one 1) else DVALUE_I 1 (Integers.zero 1)

def double_cmp (fcmp : fcmp) (x : ll_double) (y : ll_double) : dvalue_base :=
  if match fcmp with
     | .FFalse => false
     | .FOeq => ordered64 x y && Floats.Float.cmp .Ceq x y
     | .FOgt => ordered64 x y && Floats.Float.cmp .Cgt x y
     | .FOge => ordered64 x y && Floats.Float.cmp .Cge x y
     | .FOlt => ordered64 x y && Floats.Float.cmp .Clt x y
     | .FOle => ordered64 x y && Floats.Float.cmp .Cle x y
     | .FOne => ordered64 x y && Floats.Float.cmp .Cne x y
     | .FOrd => ordered64 x y
     | .FUno => !(ordered64 x y)
     | .FUeq => !(ordered64 x y) || Floats.Float.cmp .Ceq x y
     | .FUgt => !(ordered64 x y) || Floats.Float.cmp .Cgt x y
     | .FUge => !(ordered64 x y) || Floats.Float.cmp .Cge x y
     | .FUlt => !(ordered64 x y) || Floats.Float.cmp .Clt x y
     | .FUle => !(ordered64 x y) || Floats.Float.cmp .Cle x y
     | .FUne => !(ordered64 x y) || Floats.Float.cmp .Cne x y
     | .FTrue => true
  then DVALUE_I 1 (Integers.one 1) else DVALUE_I 1 (Integers.zero 1)

def eval_fcmp_base (fcmp : fcmp) (v1 : dvalue_base) (v2 : dvalue_base) : EOU dvalue_base :=
  match v1, v2 with
  | DVALUE_Float f1, DVALUE_Float f2 => pure (float_cmp fcmp f1 f2)
  | DVALUE_Double f1, DVALUE_Double f2 => pure (double_cmp fcmp f1 f2)
  | DVALUE_Poison, DVALUE_Poison => pure DVALUE_Poison
  | DVALUE_Poison, DVALUE_Double _ => pure DVALUE_Poison
  | DVALUE_Poison, DVALUE_Float _ => pure DVALUE_Poison
  | DVALUE_Double _, DVALUE_Poison => pure DVALUE_Poison
  | DVALUE_Float _, DVALUE_Poison => pure DVALUE_Poison
  | _, _ => raise_error (string% "ill_typed-fcmp")

/-- `dt` is the operands' type; see `vector_elts`. -/
def eval_fcmp (fcmp : fcmp) (dt : dtyp) (v1 : dvalue) (v2 : dvalue) : EOU dvalue :=
  match dt with
  | DTYPE_Array true sz _ =>
      match vector_elts sz v1, vector_elts sz v2 with
      | some elts1, some elts2 =>
          let n := ListUtil.N.length elts1
          let m := ListUtil.N.length elts2
          if N.eqb n m then do
            let elts1' ← map_monad dvalue_to_dvalue_base elts1
            let elts2' ← map_monad dvalue_to_dvalue_base elts2
            let ans ← vec_loop (eval_fcmp_base fcmp) (List.zip elts1' elts2')
            -- the result is a vector of `i1`
            pure (canonicalize_agg (DTYPE_Array true sz (DTYPE_I 1)) (List.map DVALUE_Base ans))
          else
            raise_ub (string% "fcmp of different-length vectors")
      | _, _ => raise_error (string% "eval_fcmp got illegal value")
  | _ =>
      match v1, v2 with
      | DVALUE_Base dv1, DVALUE_Base dv2 =>
          DVALUE_Base <$> (eval_fcmp_base fcmp dv1 dv2)
      | _, _ => raise_error (string% "eval_fcmp got illegal value")

end DValue

/-! ## Splitting lists -/

/-- monadically split a list into a prefix, an element, and a tail -/
def split_h {A : Type u} (pre : List A) (idx : Z) (l : List A) : Option ((List A × A) × List A) :=
  match l with
  | [] => none
  | h :: tl =>
      if Z.eqb idx 0 then some ((pre, h), tl)
      else split_h (pre ++ [h]) (idx - 1) tl

def split {A : Type u} (pre : List A) (idx : Z) (l : List A) : Option ((List A × A) × List A) :=
  if Z.ltb idx 0 then
    none
  else
    split_h pre idx l

/-- Tail-safe analogue of `split`: `split_h`'s accumulator grows via `pre ++ [h]`, an append,
making it quadratic in `idx` -/
def split_acc_go {A : Type u} (rev_pre : List A) (idx : Z) (l : List A) :
    Option ((List A × A) × List A) :=
  match l with
  | [] => none
  | h :: tl =>
      if Z.eqb idx 0 then some ((List.reverseAux rev_pre [], h), tl)
      else split_acc_go (h :: rev_pre) (idx - 1) tl

def split_acc {A : Type u} (idx : Z) (l : List A) : Option ((List A × A) × List A) :=
  if Z.ltb idx 0 then none else split_acc_go [] idx l

def split_indices (idx : Z) (sz : N) : Option (N × N) :=
  if Z.ltb idx 0 then none else
    let szZ := Z.of_N sz
    if Z.ltb idx szZ then
      some (Z.to_N idx, (Z.to_N (szZ - (idx + 1))))
    else
      none

section DValue

variable [Pa : Params]

/-- `str_t` is the type of `str`. A poison `str` is expanded by that type (`poison_of_dtyp` field
by field), and each level of the result is rebuilt in canonical form. -/
def insert_value (str_t : dtyp) (str : dvalue) (elt : dvalue) (idxs : List Z) : EOU dvalue :=
  match idxs with
  | [] => pure elt
  | i :: tl =>
      match str_t with
      | DTYPE_Struct p ts => do
          let ((pre_t, sub_t), post_t) ←
            option_ub (string% "insertvalue: struct type size inconsistency") (split [] i ts)
          match str with
          | DVALUE_Struct q elts => do
              let ((pre, sub), post) ←
                option_ub (string% "insertvalue: struct dynamic index out of bounds") (split [] i elts)
              let modified_subfield ← insert_value sub_t sub elt tl
              pure (canonicalize_agg str_t (pre ++ ([modified_subfield] ++ post)))

          | DVALUE_Base DVALUE_Poison => do
              let pre_dv := List.map poison_of_dtyp pre_t
              let post_dv := List.map poison_of_dtyp post_t
              let modified_subfield ← insert_value sub_t (poison_of_dtyp sub_t) elt tl
              pure (canonicalize_agg str_t (pre_dv ++ ([modified_subfield] ++ post_dv)))

          | _ => raise_error (string% "insertvalue: type mismatch, found non-struct value")

      | DTYPE_Array false sz t =>
          match str with
          | DVALUE_Array false elts => do
              let ((pre, sub), post) ←
                option_ub (string% "insertvalue array index out of bounds") (split [] i elts)
              let modified_element ← insert_value t sub elt tl
              pure (canonicalize_agg str_t (pre ++ ([modified_element] ++ post)))

          | DVALUE_Base DVALUE_Poison => do
              let (pre, post) ←
                option_ub (string% "insertvalue: array type size inconsistency") (split_indices i sz)
              let modified_element ← insert_value t (poison_of_dtyp t) elt tl
              pure (canonicalize_agg str_t ((repeatN pre (poison_of_dtyp t)) ++
                ([modified_element] ++ (repeatN post (poison_of_dtyp t)))))
          | _ => raise_error (string% "insertvalue: type mismatch, found non-array value")
      | DTYPE_Array true _ _ => raise_error (string% "insertvalue: type mismatch, found vector type")
      | DTYPE_Base _ => raise_error (string% "insertvalue: type mismatch, found base type")

def extract_value (str_t : dtyp) (str : dvalue) (idxs : List Z) : EOU dvalue :=
  match idxs with
  | [] => pure str
  | i :: tl =>
      match str_t with
      | DTYPE_Struct p ts => do
          let ((pre_t, sub_t), post_t) ←
            option_ub (string% "extractvalue: struct type size inconsistency") (split [] i ts)
          match str with
          | DVALUE_Struct q elts => do
              let ((pre, sub), post) ←
                option_ub (string% "extractvalue: struct dynamic index out of bounds") (split [] i elts)
              extract_value sub_t sub tl

          | DVALUE_Base DVALUE_Poison =>
              extract_value sub_t (poison_of_dtyp sub_t) tl

          | _ => raise_error (string% "extractvalue: type mismatch, found non-struct value")

      | DTYPE_Array false sz t =>
          match str with
          | DVALUE_Array false elts => do
              let ((pre, sub), post) ←
                option_ub (string% "extractvalue array index out of bounds") (split [] i elts)
              extract_value t sub tl

          | DVALUE_Base DVALUE_Poison =>
              extract_value t (poison_of_dtyp t) tl

          | _ => raise_error (string% "extractvalue: type mismatch, found non-array value")
      | DTYPE_Array true _ _ => raise_error (string% "extractvalue: type mismatch, found vector type")
      | DTYPE_Base _ => raise_error (string% "extractvalue: type mismatch, found base type")

/-- An index into a vector, for extractelement, insertelement, and the shufflevector mask: "will
be treated as an unsigned integer" (LangRef). -/
def vector_index (dv : dvalue) : Option Z :=
  match dv with
  | DVALUE_Base (DVALUE_I _ i) => some (unsigned i)
  | _ => none

/-- get the idx'th element of a vector, return `poison` if not in bounds. -/
def extract_element (vec : dvalue) (idx : dvalue) : EOU dvalue :=
  match vec with
  | DVALUE_Array true [] =>
      pure (DVALUE_Base DVALUE_Poison)
  -- 0-size vector, always return poison
  | DVALUE_Array true elts =>
      match vector_index idx with
      | some i =>
          match split_acc i elts with
          | none => pure (DVALUE_Base DVALUE_Poison)
          | some ((pre, elt), post) => pure elt
      | none =>
          match idx with
          | DVALUE_Base DVALUE_Poison => pure (DVALUE_Base DVALUE_Poison)
          | _ => raise_error (string% "extractelemnt: non-integer index")
  | DVALUE_Base DVALUE_Poison =>
      pure (DVALUE_Base DVALUE_Poison)
  | _ => raise_error (string% "extractelement: non-vector value")

/-- Insert element needs to know the type of the vector do determine its size when the value is
poison. An out-of-range or poison index makes the whole result poison. -/
def insert_element (vec_t : dtyp) (vec : dvalue) (elt : dvalue) (idx : dvalue) : EOU dvalue :=
  match vec_t with
  | DTYPE_Array true sz t =>
      match vec with
      | DVALUE_Array true elts =>
          match vector_index idx with
          | some i =>
              match split_acc i elts with
              | none => pure (DVALUE_Base DVALUE_Poison)
              | some ((pre, _), post) => pure (canonicalize_agg vec_t (pre ++ ([elt] ++ post)))
          | none =>
              match idx with
              | DVALUE_Base DVALUE_Poison => pure (DVALUE_Base DVALUE_Poison)
              | _ => raise_error (string% "insertelement: non-integer index")
      | DVALUE_Base DVALUE_Poison =>
          let elts : List dvalue := List.replicate (N.to_nat sz) (DVALUE_Base DVALUE_Poison)
          match vector_index idx with
          | some i =>
              match split_acc i elts with
              | none => pure (DVALUE_Base DVALUE_Poison)
              | some ((pre, _), post) => pure (canonicalize_agg vec_t (pre ++ ([elt] ++ post)))
          | none =>
              match idx with
              | DVALUE_Base DVALUE_Poison => pure (DVALUE_Base DVALUE_Poison)
              | _ => raise_error (string% "insertelement: non-integer index")
      | _ => raise_error (string% "insertelement: non-vector value " ++ (Show.show (self := showDValue) vec))
  | _ => raise_error (string% "insertelemnt: non-vector type" ++ (Show.show (self := dshowDTyp) vec_t))

/-- vec_t is the (common) type of `vec1` and `vec2`. A mask element that isn't a resolvable
integer or is out of range of `elts1 ++ elts2` yields poison -/
def shuffle_vector (vec_t : dtyp) (vec1 vec2 mask : dvalue) : EOU dvalue :=
  match vec_t with
  -- only vector types are allowed
  | DTYPE_Array true sz t =>
      match vector_elts sz vec1, vector_elts sz vec2, mask with
      | some elts1, some elts2, DVALUE_Array true idxs =>
          let combined := elts1 ++ elts2
          let lane (idxv : dvalue) : dvalue :=
            match vector_index idxv with
            | some i =>
                match combined[Z.to_nat i]? with
                | some v => v
                | none => DVALUE_Base DVALUE_Poison
            | none => DVALUE_Base DVALUE_Poison
          -- the result has one lane per mask element
          pure (canonicalize_agg (DTYPE_Array true (N.of_nat (List.length idxs)) t)
                 (List.map lane idxs))
      | _, _, DVALUE_Base DVALUE_Poison =>
      -- entirely poison mask
          pure (DVALUE_Base DVALUE_Poison)
      | _, _, _ => raise_error (string% "shufflevector: non-vector operand value")
  | _ => raise_error (string% "shufflevector: non-vector operand type")

/-! ## Typing -/

inductive dvalue_bv_has_sz {sz : positive} : positive → dvalue_bv sz → Prop where
  | BYTE_Pointer_sz : ∀ x idx, dvalue_bv_has_sz sz (BYTE_Pointer x idx)
  | BYTE_Int_sz : ∀ sz' (x : bit_int sz), sz = sz' → dvalue_bv_has_sz sz' (BYTE_I x)
  | BYTE_Mixed_sz (bits : List memory_bit) : ∀ sz', List.length bits = (Pos.to_nat sz') →
      sz = sz' → dvalue_bv_has_sz sz' (BYTE_Mixed bits)

mutual

/-- `dvalue_has_dtyp v dt`: `v` is a value of type `dt`, in canonical form. Rocq's
`List.Forall2 dvalue_has_dtyp fields dts` and `Forall (fun x => dvalue_has_dtyp x dt) xs` are
written as the inductives they are, specialized to `dvalue_has_dtyp`
(`dvalue_has_dtyp_Forall2`, `dvalue_has_dtyp_Forall`), as Lean's nested inductive predicates
need. -/
inductive dvalue_has_dtyp : dvalue → dtyp → Prop where
  | DVALUE_Base_typ :
    ∀ dv t,
      dvalue_base_has_dtyp_base dv t = true →
      dvalue_base_canonical dv = true →
      dvalue_has_dtyp (DVALUE_Base dv) (DTYPE_Base t)

  | DVALUE_Poison_typ_agg :
    ∀ t,
      dtyp_is_empty t = false →
      dvalue_has_dtyp (DVALUE_Base DVALUE_Poison) t

  | DVALUE_Struct_typ :
    ∀ p fields dts,
      agg_is_poison (DTYPE_Struct p dts) fields = false →
      dvalue_has_dtyp_Forall2 fields dts →
      dvalue_has_dtyp (DVALUE_Struct p fields) (DTYPE_Struct p dts)

  -- Do we have to exclude mmx? "There are no arrays, vectors or constants of this type"
  | DVALUE_Array_typ :
    ∀ v xs sz dt,
      NO_VOID dt →
      agg_is_poison (DTYPE_Array v sz dt) xs = false →
      dvalue_has_dtyp_Forall dt xs →
      List.length xs = (N.to_nat sz) →
      dvalue_has_dtyp (DVALUE_Array v xs) (DTYPE_Array v sz dt)

/-- Rocq's `List.Forall2 dvalue_has_dtyp`. -/
inductive dvalue_has_dtyp_Forall2 : List dvalue → List dtyp → Prop where
  | Forall2_nil : dvalue_has_dtyp_Forall2 [] []
  | Forall2_cons : ∀ x y l l', dvalue_has_dtyp x y → dvalue_has_dtyp_Forall2 l l' →
      dvalue_has_dtyp_Forall2 (x :: l) (y :: l')

/-- Rocq's `Forall (fun x => dvalue_has_dtyp x dt)` (`dt` is an index here: the inductives of
a `mutual` block share their parameters). -/
inductive dvalue_has_dtyp_Forall : dtyp → List dvalue → Prop where
  | Forall_nil : ∀ dt, dvalue_has_dtyp_Forall dt []
  | Forall_cons : ∀ dt x l, dvalue_has_dtyp x dt → dvalue_has_dtyp_Forall dt l →
      dvalue_has_dtyp_Forall dt (x :: l)

end

/-- the struct case of `dvalue_is_canonical`, field by field -/
def fields_canonical (ts : List dtyp) (vs : List dvalue) : Bool :=
  match ts, vs with
  | [], [] => true
  | t :: ts', v :: vs' => dvalue_is_canonical t v && fields_canonical ts' vs'
  | _, _ => false

/-! ## Default values -/

def default_dvalue_of_dtyp_i (sz : positive) : dvalue_base :=
  DVALUE_I sz (repr 0)

def default_dvalue_base_of_dtyp_base (dt : dtyp_base) : EOU dvalue_base :=
  match dt with
  | DTYPE_I sz => pure (default_dvalue_of_dtyp_i sz)
  | DTYPE_Iptr => pure (DVALUE_Iptr zero_iptr)
  | DTYPE_Pointer => pure (DVALUE_Pointer null)
  | DTYPE_Void => raise_error (string% "DTYPE_Void is not a true LLVM value")
  | DTYPE_FP .FP_float => pure (DVALUE_Float Floats.Float32.zero)
  | DTYPE_FP .FP_double => pure (DVALUE_Double (Floats.Float32.to_double Floats.Float32.zero))
  | DTYPE_FP fp => raise_error (string% "Unimplemented default type: floating point " ++
      Show.show (self := showFloatingPointVariant) fp)
  | DTYPE_Label => raise_error (string% "Unimplemented default type: label")
  | DTYPE_Token => raise_error (string% "Unimplemented default type: token")
  | DTYPE_Metadata => raise_error (string% "Unimplemented default type: metadata")
  | DTYPE_X86_mmx => raise_error (string% "Unimplemented default type: x86_mmx")
  | DTYPE_Opaque => raise_error (string% "Unimplemented default type: opaque")
  | DTYPE_B sz => pure (DVALUE_B sz (BYTE_I zero))

/-- Handler for PickE which concretizes everything to 0 -/
def default_dvalue_of_dtyp (dt : dtyp) : EOU dvalue :=
  match dt with
  | DTYPE_Base dt => DVALUE_Base <$> (default_dvalue_base_of_dtyp_base dt)
  | DTYPE_Struct p fields => do
      let v ← map_monad default_dvalue_of_dtyp fields
      pure (DVALUE_Struct p v)
  | DTYPE_Array v sz t => do
      let dv ← default_dvalue_of_dtyp t
      pure (DVALUE_Array v (repeat_acc dv (N_to_nat_safe sz)))
termination_by sizeOf dt

end DValue

end Vellvm.Semantics.DynamicValues
