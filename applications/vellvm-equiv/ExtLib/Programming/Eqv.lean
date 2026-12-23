/- SPDX-License-Identifier: BSD-2-Clause
This file is a Lean 4 translation of part of coq-ext-lib 0.13, copyright Gregory M. Malecha,
distributed under the BSD 2-Clause licence (LICENSES/coq-ext-lib-BSD-2-Clause.txt). The translation,
by Mistral AI (2026), is distributed under the same licence. THIRD-PARTY.md lists the sources and
the changes. -/
import ExtLib.Core.RelDec

/-!
# Equivalence relations as a class (Rocq: `ExtLib.Programming.Eqv`)

The definitions of this file that the closure needs, ported literally, at Lean's root: the class
`Eqv` (Rocq's definitional class `Class Eqv T := eqv : T -> T -> Prop`, a structure with one field
here) and `eqv_dec_p` (Rocq's notation `x ~=? y`).
-/

universe u

/-- A relation on `T`, the "equivalence" of `T` (Rocq: `Eqv`). -/
class Eqv (T : Type u) where
  eqv : T → T → Prop

export Eqv (eqv)

/-- `eqv x y` decided by the boolean decider of `eqv` (Rocq: `eqv_dec_p`, notation `x ~=? y`). -/
def eqv_dec_p {T : Type u} [E : Eqv T] [RD : RelDec T E.eqv] [RDC : RelDec_Correct E.eqv RD]
    (x y : T) : Decidable (E.eqv x y) :=
  rel_dec_p x y
