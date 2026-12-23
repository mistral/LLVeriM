/- SPDX-License-Identifier: MIT
This file is a Lean 4 translation of part of Vellvm (commit 7f0610c), copyright the Vellvm
developers, distributed under the MIT licence (LICENSES/Vellvm-MIT.md). The translation, by Mistral
AI (2026), is distributed under the same licence. THIRD-PARTY.md lists the sources and the changes. -/
import Stdlib.Strings.String

/-!
# Difference lists (Rocq: `Vellvm.Utils.DList`)

The definitions of `DList.v` that the closure needs, ported literally in the source order (Rocq's
`Section DList` has no variables). Not in the closure: `DList_to_list`, `DList_singleton`,
`DList_cons`, `DList_from_list`, `DList_map`, the instance `DList_Functor` and `example1`.
`Utils.v` does not re-export this file.

Rocq's `fold_left f l a` is `List.foldl f a l`; `app l` (partially applied) is `(l ++ ·)`.
-/

universe u

namespace Vellvm.Utils.DList

/-- Difference lists (Rocq: `DList`). -/
abbrev DList (A : Type u) : Type u := List A → List A

/-- Rocq: `DList_append`. -/
def DList_append {A : Type u} (dl1 dl2 : DList A) : DList A :=
  fun xs => dl1 (dl2 xs)

/-- Rocq: `DList_empty`. -/
def DList_empty {A : Type u} : DList A :=
  fun xs => xs

/-- Difference strings (Rocq: `DString`). -/
abbrev DString : Type := DList ascii

/-- Rocq: `string_fold_left`. -/
def string_fold_left {A : Type u} (f : A → ascii → A) (s : string) (acc : A) : A :=
  match s with
  | EmptyString => acc
  | string.String ch s =>
    string_fold_left f s (f acc ch)

/-- Rocq: `rev_string`. -/
def rev_string (s : string) : string :=
  string_fold_left (fun acc x => string.String x acc) s EmptyString

/-- Rocq: `rev_tail_rec`. -/
def rev_tail_rec {X : Type u} (xs : List X) : List X :=
  List.foldl (fun acc x => x :: acc) [] xs

/-- Rocq: `string_of_list_ascii_tail_rec`. -/
def string_of_list_ascii_tail_rec (s : List ascii) : string :=
  rev_string (List.foldl (fun acc ch => string.String ch acc) EmptyString s)

/-- Rocq: `list_ascii_of_string_tail_rec`. -/
def list_ascii_of_string_tail_rec (s : string) : List ascii :=
  rev_tail_rec (string_fold_left (fun acc ch => ch :: acc) s [])

/-- Rocq: `DString_to_string`. -/
def DString_to_string (ds : DString) : string :=
  string_of_list_ascii_tail_rec (ds [])

/-- Rocq: `string_to_DString` (`app (list_ascii_of_string_tail_rec s)`). -/
def string_to_DString (s : string) : DString :=
  (list_ascii_of_string_tail_rec s ++ ·)

/-- Rocq: `list_to_DString`. -/
def list_to_DString (ls : List string) : DString :=
  List.foldl (fun x s => DList_append x (string_to_DString s)) DList_empty ls

/-- Rocq: `EmptyDString`. -/
def EmptyDString : DString :=
  string_to_DString EmptyString

/-- The strings of `ls` separated by `sep` (Rocq: `concat_DString`). -/
def concat_DString (sep : DString) (ls : List DString) : DString :=
  match ls with
  | [] => EmptyDString
  | [x] => x
  | x :: xs => DList_append (DList_append x sep) (concat_DString sep xs)

/-- Rocq: `DList_join`. -/
def DList_join {A : Type u} (ls : List (DList A)) : DList A :=
  List.foldl DList_append DList_empty ls

end Vellvm.Utils.DList
