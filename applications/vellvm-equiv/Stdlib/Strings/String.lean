/- SPDX-License-Identifier: LGPL-2.1-only
This file is a Lean 4 translation of part of Rocq's standard library (Rocq 9.1.1), copyright INRIA,
CNRS and contributors, distributed under the GNU Lesser General Public License version 2.1
(LICENSES/LGPL-2.1.txt). The translation, by Mistral AI (2026), is distributed under the same
licence. THIRD-PARTY.md lists the sources and the changes. -/
import Stdlib.Strings.Ascii

/-!
# Strings (Rocq: `Stdlib.Strings.String`)

Ported literally: a string is a list of `ascii`. Rocq's module `String` is Lean's namespace
`string`, because Lean's `String` is another type; inside that namespace, `String` is the
constructor and Lean's type is `_root_.String`. The definitions the closure needs follow the
type, in the source order; `string_dec` (by `decide equality`) is the derived
`DecidableEq string`.

The last section is not part of the port: `string% "…"` writes Rocq's string literal as the
constructor term it denotes (one `ascii` per UTF-8 byte, as Rocq reads its source), and
`string.ofString`/`string.toString` convert from and to Lean's strings.
-/

/-- A string of ASCII characters (Rocq: `string`). -/
inductive string : Type where
  | EmptyString : string
  | String (a : ascii) (s : string) : string
  deriving DecidableEq, Inhabited

-- Not exported: an alias `String` would clash with Lean's `String`; write `string.String`.
export string (EmptyString)

namespace string

/-- Decidable equality (Rocq: `String.string_dec`, by `decide equality`): the derived
`DecidableEq string`. -/
def string_dec (s1 s2 : string) : Decidable (s1 = s2) := decEq s1 s2

/-- Boolean equality (Rocq: `String.eqb`; `&&&` is `&&`). -/
def eqb (s1 s2 : string) : Bool :=
  match s1, s2 with
  | EmptyString, EmptyString => true
  | String c1 s1', String c2 s2' => ascii.eqb c1 c2 && eqb s1' s2'
  | _, _ => false

/-! ## Compare strings lexicographically -/

/-- Lexicographic comparison (Rocq: `String.compare`). -/
def compare (s1 s2 : string) : comparison :=
  match s1, s2 with
  | EmptyString, EmptyString => .Eq
  | EmptyString, String _ _ => .Lt
  | String _ _, EmptyString => .Gt
  | String c1 s1', String c2 s2' =>
    match ascii.compare c1 c2 with
    | .Eq => compare s1' s2'
    | ne => ne

/-! ## Concatenation of strings -/

/-- Concatenation (Rocq: `String.append`). -/
def append (s1 s2 : string) : string :=
  match s1 with
  | EmptyString => s2
  | String c s1' => String c (append s1' s2)

/-- Rocq: `Infix "++" := append : string_scope`. -/
instance : Append string := ⟨append⟩

/-! ## Length -/

/-- The number of characters (Rocq: `String.length`). -/
def length (s : string) : Nat :=
  match s with
  | EmptyString => 0
  | String _ s' => Nat.succ (length s')

/-! ## Concatenating lists of strings -/

/-- `concat sep sl` concatenates the strings of `sl`, separated by `sep` (Rocq:
`String.concat`). -/
def concat (sep : string) (ls : List string) : string :=
  match ls with
  | [] => EmptyString
  | [x] => x
  | x :: xs => append x (append sep (concat sep xs))

/-! ## Conversion to and from `list ascii` -/

/-- Rocq: `String.string_of_list_ascii`. -/
def string_of_list_ascii (s : List ascii) : string :=
  match s with
  | [] => EmptyString
  | ch :: s => String ch (string_of_list_ascii s)

/-- Rocq: `String.list_ascii_of_string`. -/
def list_ascii_of_string (s : string) : List ascii :=
  match s with
  | EmptyString => []
  | String ch s => ch :: list_ascii_of_string s

end string

/-! ## Literals and bridges (not part of the port) -/

open Lean in
/-- `string% "…"` is Rocq's string literal `"…"%string`: one `ascii` per UTF-8 byte of the
literal, as a constructor term. -/
macro "string% " s:str : term => do
  let mut t ← `(string.EmptyString)
  for byte in s.getString.toUTF8.toList.reverse do
    let n := byte.toNat
    let b (i : Nat) : MacroM (TSyntax `term) := if n.testBit i then `(true) else `(false)
    t ← `(string.String
      (ascii.Ascii $(← b 0) $(← b 1) $(← b 2) $(← b 3)
        $(← b 4) $(← b 5) $(← b 6) $(← b 7)) $t)
  return t

/-- A Lean string as a Rocq string: one `ascii` per UTF-8 byte (what Rocq makes of a literal). -/
def string.ofString (s : _root_.String) : string :=
  s.toUTF8.toList.foldr (fun b t => string.String (ascii.ofNat b.toNat) t) EmptyString

/-- The bytes of a Rocq string. -/
def string.toBytes (s : string) : List UInt8 :=
  (string.list_ascii_of_string s).map (fun a => a.toNat.toUInt8)

/-- A Rocq string as a Lean string: its bytes decoded as UTF-8, or one character per byte if
they are not valid UTF-8. -/
def string.toString (s : string) : _root_.String :=
  let bytes := s.toBytes
  match _root_.String.fromUTF8? (ByteArray.mk bytes.toArray) with
  | some t => t
  | none => _root_.String.ofList (bytes.map (fun b => Char.ofNat b.toNat))

instance : ToString string := ⟨string.toString⟩
instance : Repr string := ⟨fun s _ => s!"string.ofString {repr s.toString}"⟩
