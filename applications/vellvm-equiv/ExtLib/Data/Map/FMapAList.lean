/- SPDX-License-Identifier: BSD-2-Clause
This file is a Lean 4 translation of part of coq-ext-lib 0.13, copyright Gregory M. Malecha,
distributed under the BSD 2-Clause licence (LICENSES/coq-ext-lib-BSD-2-Clause.txt). The translation,
by Mistral AI (2026), is distributed under the same licence. THIRD-PARTY.md lists the sources and
the changes. -/
import ExtLib.Core.RelDec
import ExtLib.Structures.Maps

/-!
# Association lists as maps (Rocq: `ExtLib.Data.Map.FMapAList`)

Not in the closure: no definition of Vellvm 7f0610c uses `alist` (the environments are `rmap`s,
`Vellvm/Syntax/RawIdMaps.lean`). Ported literally on request, at Lean's root: the type, its
operations and the `Map` instance; the alternative definitions `alist_find'`, `fold_alist'` and
the proofs are not.

In Rocq the decider `RD_K` of the key relation `R` is an explicit argument (a section variable
that the types of the other arguments do not determine). `Map_alist` is a definition here, not an
instance: Lean cannot resolve an instance whose instance argument `RelDec K R` leaves `R` open.
-/

universe u v w

section keyed

variable {K : Type u} {R : K → K → Prop} (RD_K : RelDec K R) {V : Type v}

/-- Association lists (Rocq: `alist`). -/
abbrev alist (K : Type u) (V : Type v) : Type (max u v) := List (K × V)

/-- Remove every binding of `k` (Rocq: `alist_remove`). -/
def alist_remove (k : K) (m : alist K V) : alist K V :=
  List.filter (fun x => !(RD_K.rel_dec k x.1)) m

/-- Bind `k` to `v`, after removing its bindings (Rocq: `alist_add`). -/
def alist_add (k : K) (v : V) (m : alist K V) : alist K V :=
  (k, v) :: alist_remove RD_K k m

/-- The first binding of `k` (Rocq: `alist_find`). -/
def alist_find (k : K) (m : alist K V) : Option V :=
  match m with
  | [] => none
  | (k', v) :: ms =>
    if RD_K.rel_dec k k' then
      some v
    else
      alist_find k ms

section fold

variable {T : Type w} (f : K → V → T → T)

/-- Fold over the bindings, first to last (Rocq: `fold_alist`). -/
def fold_alist (acc : T) (map : alist K V) : T :=
  match map with
  | [] => acc
  | (k, v) :: m =>
    let acc := f k v acc
    fold_alist acc m

end fold

/-- `m1`'s bindings added to `m2` (Rocq: `alist_union`). -/
def alist_union (m1 m2 : alist K V) : alist K V :=
  fold_alist (alist_add RD_K) m2 m1

/-- Rocq: `Map_alist` (an instance in Rocq, see the module comment). -/
@[instance_reducible]
def Map_alist : Map K V (alist K V) where
  empty := []
  add := alist_add RD_K
  remove := alist_remove RD_K
  lookup := alist_find RD_K
  union := alist_union RD_K

end keyed
