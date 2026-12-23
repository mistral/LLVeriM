/- SPDX-License-Identifier: LGPL-2.1-only
This file is a Lean 4 translation of part of Rocq's standard library (Rocq 9.1.1), copyright INRIA,
CNRS and contributors, distributed under the GNU Lesser General Public License version 2.1
(LICENSES/LGPL-2.1.txt). The translation, by Mistral AI (2026), is distributed under the same
licence. THIRD-PARTY.md lists the sources and the changes. -/
import Stdlib.ZArith.BinIntDef

/-!
# Binary integers (Rocq: `Stdlib.ZArith.BinInt`)

Rocq's `Module Z` here `Include`s `BinIntDef.Z` and adds, among its lemmas, the definitions below
that the closure needs, in the namespace `Z`. `log2_up` comes from the functor `NZLog2UpProp`
(`Stdlib.Numbers.NatInt.NZLog`), `b2z` and `ones` from `ZBitsProp`
(`Stdlib.Numbers.Integer.Abstract.ZBits`), which `BinInt` includes; they are instantiated here by
hand, with Rocq's `S`, `P`, `1`, `<<` being `Z.succ`, `Z.pred`, `Zpos xH`, `Z.shiftl`.
-/

namespace Z

/-- Decidable equality (Rocq: `Z.eq_dec`, by `decide equality`): the derived `DecidableEq Z`. -/
def eq_dec (x y : Z) : Decidable (x = y) := decEq x y

/-- Base-2 logarithm, rounded up; `0` for `a ≤ 1` (Rocq: `Z.log2_up`, from `NZLog2UpProp`:
`match compare 1 a with Lt => S (log2 (P a)) | _ => 0 end`). -/
def log2_up (a : Z) : Z :=
  match compare (Zpos xH) a with
  | .Lt => succ (log2 (pred a))
  | _ => Z0

/-- A boolean as an integer (Rocq: `Z.b2z`, from `ZBitsProp`: `if b then 1 else 0`). -/
def b2z (b : Bool) : Z := if b then Zpos xH else Z0

/-- `2^n - 1` (Rocq: `Z.ones`, from `ZBitsProp`: `P (1 << n)`). -/
def ones (n : Z) : Z := pred (shiftl (Zpos xH) n)

/-! ## Auxiliary lemmas (not part of the port)

They prove the propositional arguments of `Defined` definitions on `Z` (`Z_as_OT.compare`). -/

theorem compare_antisym (x y : Z) : compare y x = CompOpp (compare x y) := by
  cases x with
  | Z0 => cases y <;> rfl
  | Zpos p =>
    cases y with
    | Z0 => rfl
    | Zpos q => exact Pos.compare_antisym p q
    | Zneg q => rfl
  | Zneg p =>
    cases y with
    | Z0 => rfl
    | Zpos q => rfl
    | Zneg q => show CompOpp (Pos.compare q p) = CompOpp (CompOpp (Pos.compare p q))
                rw [Pos.compare_antisym p q]

theorem compare_eq (x y : Z) : compare x y = .Eq → x = y := by
  cases x with
  | Z0 => cases y <;> intro h <;> first | rfl | cases h
  | Zpos p =>
    cases y with
    | Z0 => intro h; cases h
    | Zpos q => intro h; rw [Pos.compare_eq p q h]
    | Zneg q => intro h; cases h
  | Zneg p =>
    cases y with
    | Z0 => intro h; cases h
    | Zpos q => intro h; cases h
    | Zneg q =>
      intro h
      have : Pos.compare p q = .Eq := by
        revert h; show CompOpp (Pos.compare p q) = .Eq → _
        cases Pos.compare p q <;> intro h <;> first | rfl | cases h
      rw [Pos.compare_eq p q this]

theorem compare_refl (x : Z) : compare x x = .Eq := by
  cases x with
  | Z0 => rfl
  | Zpos p => exact Pos.compare_refl p
  | Zneg p => show CompOpp (Pos.compare p p) = .Eq; rw [Pos.compare_refl]; rfl

/-- Rocq: `Z.gt_lt`. -/
theorem gt_lt (x y : Z) : gt x y → lt y x := by
  unfold gt lt; intro h; rw [compare_antisym, h]; rfl

end Z
