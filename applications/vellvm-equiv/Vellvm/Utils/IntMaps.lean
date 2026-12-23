/- SPDX-License-Identifier: MIT
This file is a Lean 4 translation of part of Vellvm (commit 7f0610c), copyright the Vellvm
developers, distributed under the MIT licence (LICENSES/Vellvm-MIT.md). The translation, by Mistral
AI (2026), is distributed under the same licence. THIRD-PARTY.md lists the sources and the changes. -/
import Std.Data.TreeMap
import Stdlib.Structures.OrderedTypeEx

/-!
# Maps indexed by `Z` (Rocq: `Vellvm.Utils.IntMaps`)

Rocq's `IM := FMapAVL.Make(Z_as_OT)`, an AVL tree ordered by `Z_as_OT.compare` (`Z.compare`),
becomes `Std.TreeMap Z elt IM.cmp`, ordered by the same comparison (the port's one
change of representation). The
namespace `IM` has the operations of the functor's interface (`FMapInterface.S`) under Rocq's
names, each computing what Rocq's specification (`find_1`, `add_1`, `elements_3`, …) says of the
AVL operation:
* `add` binds the key, replacing a previous binding; `remove` unbinds it; `find`, `mem`;
* `elements` lists the bindings by increasing key; `fold f m i` folds `f` over them, in that order;
* `map2 f m m'` binds each key of `m` or `m'` to `f (find k m) (find k m')` when that is defined;
* `equal cmp m m'` compares the lists of bindings, keys by `Z.compare`, values by `cmp`.
`IP` (Rocq: `FMapFacts.WProperties_fun(Z_as_OT)(IM)`) has the functions of `FMapFacts` that the
closure uses, `of_list` first: `fold_right` of `add`, so the first binding of a key wins.
During the port, a test checked the operations against a model of the specification.

Then the definitions of `IntMaps.v` that the closure needs, in the source order. The file's other
definitions are not in the closure (`member`, `add_all`, `add_all_index`, `lookup_all_index`,
`union`, `next_key`, `maximumBy`, the instances of `Traversable`, `Foldable`, …), nor is `IS`
(`FSetAVL.Make(Z_as_OT)`).

Universes: a map of `IM.t elt` may hold values of any universe (`Denotation` keeps
`IntMap function_denotation`, whose interaction trees live in `Type 1`).
-/

universe u v w

namespace Vellvm.Utils.IntMaps

/-- Lean's `Ordering` for Rocq's `comparison` (not part of the port: the representation's). -/
def ordering_of_comparison (c : comparison) : Ordering :=
  match c with
  | .Lt => .lt
  | .Eq => .eq
  | .Gt => .gt

/-! ## `IM := FMapAVL.Make(Z_as_OT)` -/

namespace IM

/-- The keys (Rocq: `IM.key`, `Z_as_OT.t`). -/
abbrev key : Type := Z

/-- The key order, `Z_as_OT.compare` (`Z.compare`) as an `Ordering` (not part of the port). -/
def cmp (x y : key) : Ordering :=
  ordering_of_comparison (Z.compare x y)

/-- Finite maps from `Z` (Rocq: `IM.t`, `FMapAVL`'s `bst`: an AVL tree and its invariant). -/
def t (elt : Type u) : Type u := Std.TreeMap key elt cmp

instance {elt : Type u} : Inhabited (t elt) := ⟨Std.TreeMap.empty⟩

instance {elt : Type u} [Repr elt] : Repr (t elt) :=
  inferInstanceAs (Repr (Std.TreeMap key elt cmp))

section ops

variable {elt : Type u} {elt' : Type v} {elt'' : Type w}

/-- Rocq: `IM.empty`. -/
def empty : t elt := Std.TreeMap.empty

/-- Rocq: `IM.is_empty`. -/
def is_empty (m : t elt) : Bool := Std.TreeMap.isEmpty m

/-- Bind `x` to `e`, replacing a binding of `x` (Rocq: `IM.add`). -/
def add (x : key) (e : elt) (m : t elt) : t elt := Std.TreeMap.insert m x e

/-- Unbind `x` (Rocq: `IM.remove`). -/
def remove (x : key) (m : t elt) : t elt := Std.TreeMap.erase m x

/-- Rocq: `IM.mem`. -/
def mem (x : key) (m : t elt) : Bool := Std.TreeMap.contains m x

/-- Rocq: `IM.find`. -/
def find (x : key) (m : t elt) : Option elt := Std.TreeMap.get? m x

/-- Rocq: `IM.map`. -/
def map (f : elt → elt') (m : t elt) : t elt' := Std.TreeMap.map (fun _ e => f e) m

/-- Rocq: `IM.mapi`. -/
def mapi (f : key → elt → elt') (m : t elt) : t elt' := Std.TreeMap.map f m

/-- The bindings, by increasing key (Rocq: `IM.elements`). -/
def elements (m : t elt) : List (key × elt) := Std.TreeMap.toList m

/-- The number of bindings (Rocq: `IM.cardinal`). -/
def cardinal (m : t elt) : Nat := Std.TreeMap.size m

/-- Fold over the bindings, by increasing key (Rocq: `IM.fold`). -/
def fold {A : Type v} (f : key → elt → A → A) (m : t elt) (i : A) : A :=
  Std.TreeMap.foldl (fun a k e => f k e a) i m

/-- Each key of `m` or `m'` bound to `f (find k m) (find k m')`, if it is `some` (Rocq:
`IM.map2`; `f` is applied once to each key of `m` or `m'`). -/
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
    match Z.compare x x' with
    | .Eq => cmp e e' && equal_list cmp l l'
    | _ => false
  | _, _ => false

/-- The same keys, and values related by `cmp` (Rocq: `IM.equal`). -/
def equal (cmp : elt → elt → Bool) (m m' : t elt) : Bool :=
  equal_list cmp (elements m) (elements m')

end ops

/-! ### The comparison is a lawful total order (lemmas, not part of the port)

They make `Std.TreeMap`'s lemmas available for `IM.t`. -/

theorem cmp_eq_compareOn : cmp = compareOn Z.toInt := by
  funext x y
  unfold cmp compareOn ordering_of_comparison
  cases h : Z.compare x y with
  | Lt =>
    have := (Z.compare_lt_iff_toInt x y).mp h
    exact (Int.compare_eq_lt.mpr this).symm
  | Eq =>
    have := (Z.compare_eq_iff_toInt x y).mp h
    exact (Int.compare_eq_eq.mpr this).symm
  | Gt =>
    have := (Z.compare_gt_iff_toInt x y).mp h
    exact (Int.compare_eq_gt.mpr this).symm

instance : Std.TransCmp cmp := cmp_eq_compareOn ▸ inferInstance

instance : Std.LawfulEqCmp cmp where
  compare_self {a} := by unfold cmp; rw [Z.compare_refl]; rfl
  eq_of_compare {a b} h := by
    unfold cmp ordering_of_comparison at h
    cases e : Z.compare a b <;> rw [e] at h
    · exact Z.compare_eq a b e
    all_goals cases h

end IM

/-! ## `IP := FMapFacts.WProperties_fun(Z_as_OT)(IM)` -/

namespace IP

/-- Rocq: `IP.uncurry`. -/
def uncurry {U : Type u} {V : Type v} {W : Type w} (f : U → V → W) : U × V → W :=
  fun p => f p.1 p.2

/-- The map of a list of bindings, `fold_right` of `add`: the first binding of a key wins (Rocq:
`IP.of_list`). -/
def of_list {elt : Type u} (l : List (IM.key × elt)) : IM.t elt :=
  List.foldr (uncurry IM.add) IM.empty l

/-- Rocq: `IP.to_list`. -/
def to_list {elt : Type u} : IM.t elt → List (IM.key × elt) :=
  IM.elements

end IP

/-! ## Map operations (Rocq: `Section Map_Operations`) -/

section Map_Operations

/-- Polymorphic maps indexed by `Z` (Rocq: `IntMap`). -/
abbrev IntMap (a : Type u) : Type u := IM.t a

/-- Rocq: `add`. -/
def add {a : Type u} (k : Z) (v : a) : IM.t a → IM.t a := IM.add k v

/-- Rocq: `delete`. -/
def delete {a : Type u} (k : Z) (m : IntMap a) : IM.t a := IM.remove k m

/-- Rocq: `lookup`. -/
def lookup {a : Type u} (k : Z) (m : IntMap a) : Option a := IM.find k m

/-- Rocq: `empty`. -/
def empty {a : Type u} : IM.t a := @IM.empty a

/-- Bind `k` to `merge v e` if it is bound to `e`, else to `def v` (Rocq: `add_with`). -/
def add_with {a : Type u} {b : Type v} (k : Z) (v : a) («def» : a → b) (merge : a → b → b)
    (m : IntMap b) : IM.t b :=
  match IM.find k m with
  | none => add k («def» v) m
  | some elt =>
    add k (merge v elt) m

/-- Bind `i`, `i+1`, … to the values of `vs` in turn (Rocq: `add_all_index_acc`). -/
def add_all_index_acc {a : Type u} (vs : List a) (i : Z) (m : IntMap a) : IntMap a :=
  match vs with
  | [] => m
  | v :: tl => add_all_index_acc tl (Z.add i (Zpos xH)) (add i v m)

/-- The greatest key (Rocq: `IM_greatest_key`, which follows the right spine of the AVL tree,
`IM_raw_greatest_key (IM.this m)`: the greatest key of a search tree). -/
def IM_greatest_key {A : Type u} (m : IM.t A) : Option Z :=
  Std.TreeMap.maxKey? m

end Map_Operations

end Vellvm.Utils.IntMaps
