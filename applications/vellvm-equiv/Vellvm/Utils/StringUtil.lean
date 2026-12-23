/- SPDX-License-Identifier: MIT
This file is a Lean 4 translation of part of Vellvm (commit 7f0610c), copyright the Vellvm
developers, distributed under the MIT licence (LICENSES/Vellvm-MIT.md). The translation, by Mistral
AI (2026), is distributed under the same licence. THIRD-PARTY.md lists the sources and the changes. -/
import Stdlib.Strings.String
import Stdlib.ZArith.BinIntDef

/-!
# Strings (Rocq: `Vellvm.Utils.StringUtil`)

The definitions of `StringUtil.v` that the closure needs, ported literally in the source order:
the class `Show` and the printers Vellvm's messages use. The file's other definitions are not in
the closure: `string_fold_left`, `rev_string`, `string_of_list_ascii_tail_rec`,
`list_ascii_of_string_tail_rec` (the closure uses `DList.v`'s copies), `show_nat`, `showUint`,
`showInt`, `showNat`, `digit_of_ascii`, `unthree_digit`.

Notes on the port:
* Rocq's string literals are bytes and know no escapes but `""`: its `"\t"` is the two
  characters `\` and `t`, written `string% "\\t"` here. Rocq's character `"009"` is
  `ascii% '\t'`, `"010"` is `ascii% '\n'`, `"013"` is `ascii% '\r'`.
* Rocq's `++` on strings is `String.append`, right associative; Lean's `++` is left associative,
  so the parentheses of Rocq's parse are written out.
* The method of `Show` is `show`, a keyword in Lean: it is declared `«show»` and written
  `Show.show`. Rocq's `∘` (`Basics.compose`) is Lean's `∘` (`Function.comp`): both are
  `fun x => g (f x)`.
* `if ascii_dec c d then … else …` is a `match` on `ascii.ascii_dec c d`; `n <? 32` on `nat` is
  `Nat.blt n 32`.
-/

universe u v

namespace Vellvm.Utils.StringUtil

/-! ## `Show` (Rocq: `Section Show`, reproduced from QuickChick) -/

/-- The elements of `l` printed with `s`, separated by `"; "` (Rocq: `contents`). -/
def contents {A : Type u} (s : A → string) (l : List A) : string :=
  match l with
  | [] => string% ""
  | [h] => s h
  | h :: t => string.append (string.append (s h) (string% "; ")) (contents s t)

/-- Printers (Rocq: `Show`). -/
class Show (A : Type u) where
  «show» : A → string

export Show («show»)

/-- Rocq: `show_uint`. -/
def show_uint (n : Decimal.uint) : string :=
  match n with
  | .Nil => string% ""
  | .D0 n => string.String (ascii% '0') (show_uint n)
  | .D1 n => string.String (ascii% '1') (show_uint n)
  | .D2 n => string.String (ascii% '2') (show_uint n)
  | .D3 n => string.String (ascii% '3') (show_uint n)
  | .D4 n => string.String (ascii% '4') (show_uint n)
  | .D5 n => string.String (ascii% '5') (show_uint n)
  | .D6 n => string.String (ascii% '6') (show_uint n)
  | .D7 n => string.String (ascii% '7') (show_uint n)
  | .D8 n => string.String (ascii% '8') (show_uint n)
  | .D9 n => string.String (ascii% '9') (show_uint n)

/-- Rocq: `show_int`. -/
def show_int (n : Decimal.int) : string :=
  match n with
  | .Pos n => show_uint n
  | .Neg n => string.String (ascii% '-') (show_uint n)

/-- Rocq: `show_bool`. -/
def show_bool (b : Bool) : string :=
  match b with
  | true => string% "true"
  | false => string% "false"

/-- Rocq: `show_Z`. -/
def show_Z (n : Z) : string :=
  show_int (Z.to_int n)

/-- Rocq: `show_N` (`show_Z ∘ Z.of_N`). -/
def show_N : N → string :=
  show_Z ∘ Z.of_N

/-- Rocq: `showBool`. -/
instance showBool : Show Bool where
  «show» := show_bool

/-- Rocq: `showZ`. -/
instance showZ : Show Z where
  «show» := show_Z

/-- Rocq: `showN`. -/
instance showN : Show N where
  «show» := show_N

/-- Rocq: `from_list`. -/
def from_list (s : List ascii) : string :=
  match s with
  | [] => EmptyString
  | c :: s' => string.String c (from_list s')

/-- The digit of the units of `n` (Rocq: `unit_digit`). -/
def unit_digit (n : Nat) : ascii :=
  ascii.ascii_of_nat (n % 10 + 48)

/-- The last three digits of `n` (Rocq: `three_digit`). -/
def three_digit (n : Nat) : string :=
  let n0 := unit_digit n
  let n1 := unit_digit (n / 10)
  let n2 := unit_digit (n / 100)
  from_list [n2, n1, n0]

/-- The string with its special characters escaped, and a closing quote (Rocq:
`show_quoted_string`). -/
def show_quoted_string (s : string) : string :=
  match s with
  | EmptyString => string% "\""
  | string.String c s' =>
    let quoted_s' := show_quoted_string s'
    let n := ascii.nat_of_ascii c
    match ascii.ascii_dec c (ascii% '\t') with
    | isTrue _ => string% "\\t" ++ quoted_s'
    | isFalse _ =>
      match ascii.ascii_dec c (ascii% '\n') with
      | isTrue _ => string% "\\n" ++ quoted_s'
      | isFalse _ =>
        match ascii.ascii_dec c (ascii% '\r') with
        | isTrue _ => string% "\\r" ++ quoted_s'
        | isFalse _ =>
          match ascii.ascii_dec c (ascii% '"') with
          | isTrue _ => string% "\\\"" ++ quoted_s'
          | isFalse _ =>
            match ascii.ascii_dec c (ascii% '\\') with
            | isTrue _ => string% "\\\\" ++ quoted_s'
            | isFalse _ =>
              if (Nat.blt n 32 || Nat.blt 126 n) then
                string% "\\" ++ (three_digit n ++ quoted_s')
              else
                string.String c quoted_s'

/-- Rocq: `showString`. -/
instance showString : Show string where
  «show» s := string.String (ascii% '"') (show_quoted_string s)

/-- Rocq: `showPair`. -/
instance showPair {A : Type u} {B : Type v} [Show A] [Show B] : Show (A × B) where
  «show» p :=
    match p with
    | (a, b) => string% "(" ++ (Show.show a ++ (string% ", " ++ (Show.show b ++ string% ")")))

/-- Rocq: `showOpt`. -/
instance showOpt {A : Type u} [Show A] : Show (Option A) where
  «show» x :=
    match x with
    | some x => string% "Some " ++ Show.show x
    | none => string% "None"

/-- Rocq: `showList`. -/
instance showList {A : Type u} [Show A] : Show (List A) where
  «show» l := string.append (string% "[") (string.append (contents Show.show l) (string% "]"))

/-- Rocq: `newline`. -/
def newline : string := string.String (ascii% '\n') (string% "")

end Vellvm.Utils.StringUtil
