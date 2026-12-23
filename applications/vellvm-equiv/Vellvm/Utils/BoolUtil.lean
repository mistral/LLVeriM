/- SPDX-License-Identifier: MIT
This file is a Lean 4 translation of part of Vellvm (commit 7f0610c), copyright the Vellvm
developers, distributed under the MIT licence (LICENSES/Vellvm-MIT.md). The translation, by Mistral
AI (2026), is distributed under the same licence. THIRD-PARTY.md lists the sources and the changes. -/
/-!
# Booleans (Rocq: `Vellvm.Utils.BoolUtil`)

The one definition of `BoolUtil.v`, ported literally.
-/

universe u

namespace Vellvm.Utils.BoolUtil

/-- `pred` of the value, `false` for `none` (Rocq: `option_pred`). -/
def option_pred {A : Type u} (pred : A → Bool) (ma : Option A) : Bool :=
  match ma with
  | some x => pred x
  | none => false

end Vellvm.Utils.BoolUtil
