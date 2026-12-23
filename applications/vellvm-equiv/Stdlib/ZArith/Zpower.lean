/- SPDX-License-Identifier: LGPL-2.1-only
This file is a Lean 4 translation of part of Rocq's standard library (Rocq 9.1.1), copyright INRIA,
CNRS and contributors, distributed under the GNU Lesser General Public License version 2.1
(LICENSES/LGPL-2.1.txt). The translation, by Mistral AI (2026), is distributed under the same
licence. THIRD-PARTY.md lists the sources and the changes. -/
import Stdlib.ZArith.BinInt

/-!
# Powers of two (Rocq: `Stdlib.ZArith.Zpower`)

The two definitions of the section `Powers_of_2` that the closure needs, ported literally. Rocq's
sections do not qualify names: they are at Lean's root, as `two_power_pos`, which is how Vellvm
and CompCert write them.
-/

/-- `2^n * z`, `z` shifted left by `n` positions (Rocq: `shift_pos`). -/
def shift_pos (n z : positive) : positive := Pos.iter xO z n

/-- `2^x` (Rocq: `two_power_pos`). -/
def two_power_pos (x : positive) : Z := Zpos (shift_pos x xH)
