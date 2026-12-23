/- SPDX-License-Identifier: MIT
This file is a Lean 4 translation of part of Vellvm (commit 7f0610c), copyright the Vellvm
developers, distributed under the MIT licence (LICENSES/Vellvm-MIT.md). The translation, by Mistral
AI (2026), is distributed under the same licence. THIRD-PARTY.md lists the sources and the changes. -/
import Std.Data.TreeMap
import Vellvm.Syntax.AstLib
import Vellvm.Utils.IntMaps
import ExtLib.Structures.Maps

/-!
# Maps indexed by `raw_id` (Rocq: `Vellvm.Syntax.RawIdMaps`)

Rocq's `RM := FMapAVL.Make(RawIDOrd)`, an AVL tree ordered by `RawIDOrd.compare` (which follows
`RawIDOrd.cmp`: `Anon < Name < Raw`, then `Z.compare` or `String_as_OT.cmp`), becomes
`Std.TreeMap raw_id elt RM.cmp`, ordered by `RawIDOrd.cmp` (a change of representation). As
in
`Vellvm/Utils/IntMaps.lean`, the namespace `RM` has the operations of the functor's interface
under Rocq's names, each computing what Rocq's specification says of the AVL operation; then come
the definitions of `RawIdMaps.v` that the closure needs: `rmap`, the instance `Map_rmap` and
`rid_lookup`. Not in the closure: `RMF` (`FMapFacts.WProperties_fun(RawIDOrd)(RM)`),
`rmap_to_list`, `rid_member`, `RM_Refine` and the instance `MapOk_rmap` (proofs).
During the port, a test checked the operations against a model of the specification.
-/

universe u v w

namespace Vellvm.Syntax.RawIdMaps

open Vellvm.Syntax.LLVMAst Vellvm.Syntax.AstLib

/-! ## `RM := FMapAVL.Make(RawIDOrd)` -/

namespace RM

/-- The keys (Rocq: `RM.key`, `RawIDOrd.t`). -/
abbrev key : Type := raw_id

/-- The key order, `RawIDOrd.cmp` as an `Ordering` (not part of the port). -/
def cmp (x y : key) : Ordering :=
  Vellvm.Utils.IntMaps.ordering_of_comparison (RawIDOrd.cmp x y)

/-- Finite maps from `raw_id` (Rocq: `RM.t`, `FMapAVL`'s `bst`). -/
def t (elt : Type u) : Type u := Std.TreeMap key elt cmp

instance {elt : Type u} : Inhabited (t elt) := ⟨Std.TreeMap.empty⟩

instance {elt : Type u} [Repr elt] : Repr (t elt) :=
  inferInstanceAs (Repr (Std.TreeMap key elt cmp))

section ops

variable {elt : Type u} {elt' : Type v} {elt'' : Type w}

/-- Rocq: `RM.empty`. -/
def empty : t elt := Std.TreeMap.empty

/-- Rocq: `RM.is_empty`. -/
def is_empty (m : t elt) : Bool := Std.TreeMap.isEmpty m

/-- Bind `x` to `e`, replacing a binding of `x` (Rocq: `RM.add`). -/
def add (x : key) (e : elt) (m : t elt) : t elt := Std.TreeMap.insert m x e

/-- Unbind `x` (Rocq: `RM.remove`). -/
def remove (x : key) (m : t elt) : t elt := Std.TreeMap.erase m x

/-- Rocq: `RM.mem`. -/
def mem (x : key) (m : t elt) : Bool := Std.TreeMap.contains m x

/-- Rocq: `RM.find`. -/
def find (x : key) (m : t elt) : Option elt := Std.TreeMap.get? m x

/-- Rocq: `RM.map`. -/
def map (f : elt → elt') (m : t elt) : t elt' := Std.TreeMap.map (fun _ e => f e) m

/-- Rocq: `RM.mapi`. -/
def mapi (f : key → elt → elt') (m : t elt) : t elt' := Std.TreeMap.map f m

/-- The bindings, by increasing key (Rocq: `RM.elements`). -/
def elements (m : t elt) : List (key × elt) := Std.TreeMap.toList m

/-- The number of bindings (Rocq: `RM.cardinal`). -/
def cardinal (m : t elt) : Nat := Std.TreeMap.size m

/-- Fold over the bindings, by increasing key (Rocq: `RM.fold`). -/
def fold {A : Type v} (f : key → elt → A → A) (m : t elt) (i : A) : A :=
  Std.TreeMap.foldl (fun a k e => f k e a) i m

/-- Each key of `m` or `m'` bound to `f (find k m) (find k m')`, if it is `some` (Rocq:
`RM.map2`; `f` is applied once to each key of `m` or `m'`). -/
def map2 (f : Option elt → Option elt' → Option elt'') (m : t elt) (m' : t elt') : t elt'' :=
  let r : t elt'' :=
    Std.TreeMap.foldl
      (fun acc k e =>
        match f (some e) (find k m') with
        | some e'' => add k e'' acc
        | none => acc)
      empty m
  Std.TreeMap.foldl
    (fun acc k e' =>
      if mem k m then acc
      else
        match f none (some e') with
        | some e'' => add k e'' acc
        | none => acc)
    r m'

/-- The lists of bindings, compared pairwise (FMapList's `Raw.equal`, which `FMapAVL`'s `equal`
computes on the trees' enumerations). -/
def equal_list (cmp : elt → elt → Bool) : List (key × elt) → List (key × elt) → Bool
  | [], [] => true
  | (x, e) :: l, (x', e') :: l' =>
    match RawIDOrd.cmp x x' with
    | .Eq => cmp e e' && equal_list cmp l l'
    | _ => false
  | _, _ => false

/-- The same keys, and values related by `cmp` (Rocq: `RM.equal`). -/
def equal (cmp : elt → elt → Bool) (m m' : t elt) : Bool :=
  equal_list cmp (elements m) (elements m')

end ops

end RM

/-- Polymorphic maps indexed by `raw_id` (Rocq: `rmap`). -/
abbrev rmap (elt : Type u) : Type u := RM.t elt

/-- Rocq: `Map_rmap`; `union` keeps the binding of the first map (`RM.map2`). -/
instance Map_rmap {V : Type u} : Map raw_id V (rmap V) where
  empty := @RM.empty V
  add := @RM.add V
  remove := @RM.remove V
  lookup := @RM.find V
  union := fun m1 m2 =>
    RM.map2 (fun mx my => match mx with | some x => some x | none => my) m1 m2

/-- Rocq: `rid_lookup`. -/
def rid_lookup {V : Type u} (k : RM.key) (m : rmap V) : Option V := RM.find k m

end Vellvm.Syntax.RawIdMaps
