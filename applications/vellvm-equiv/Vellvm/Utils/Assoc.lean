/- SPDX-License-Identifier: MIT
This file is a Lean 4 translation of part of Vellvm (commit 7f0610c), copyright the Vellvm
developers, distributed under the MIT licence (LICENSES/Vellvm-MIT.md). The translation, by Mistral
AI (2026), is distributed under the same licence. THIRD-PARTY.md lists the sources and the changes. -/
import ExtLib.Core.RelDec
import ExtLib.Programming.Eqv

/-!
# Association lists (Rocq: `Vellvm.Utils.Assoc`)

`assoc`, the one definition of `Assoc.v`, ported literally; the lemmas are not. Of the section's
context (`{A B : Type}`, `{RD : RelDec (@eq A)}`, `{RDC : RelDec_Correct RD}`), `assoc` uses `RD`
only.
-/

universe u v

namespace Vellvm.Utils.Assoc

section With_Eqv_Rel_Dec

variable {A : Type u} {B : Type v} [RD : RelDec A (@Eq A)]

/-- The value of the first pair with key `a` (Rocq: `assoc`). -/
def assoc (a : A) (l : List (A × B)) : Option B :=
  match l with
  | [] => none
  | (a', b) :: l' => if RD.rel_dec a a' then some b else assoc a l'

end With_Eqv_Rel_Dec

end Vellvm.Utils.Assoc
