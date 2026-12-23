/- SPDX-License-Identifier: MIT
This file is a Lean 4 translation of part of Vellvm (commit 7f0610c), copyright the Vellvm
developers, distributed under the MIT licence (LICENSES/Vellvm-MIT.md). The translation, by Mistral
AI (2026), is distributed under the same licence. THIRD-PARTY.md lists the sources and the changes. -/
/-!
# Options (Rocq: `Vellvm.Utils.OptionUtil`)

The one definition of `OptionUtil.v`, ported literally.
-/

universe u

namespace Vellvm.Utils.OptionUtil

/-- The value, or `def` (Rocq: `from_option`). -/
def from_option {A : Type u} («def» : A) (opt : Option A) : A :=
  match opt with
  | some x => x
  | none => «def»

end Vellvm.Utils.OptionUtil
