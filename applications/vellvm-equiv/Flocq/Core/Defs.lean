/- SPDX-License-Identifier: LGPL-3.0-or-later
This file is a Lean 4 translation of part of Flocq 4.2, copyright Sylvie Boldo, Guillaume Melquiond
and contributors, distributed under the GNU Lesser General Public License version 3 or later
(LICENSES/LGPL-3.0.txt, with LICENSES/GPL-3.0.txt). The translation, by Mistral AI (2026), is
distributed under the same licence. THIRD-PARTY.md lists the sources and the changes. -/
import Flocq.Core.Zaux

/-!
# Basic definitions: float (Flocq: `Flocq.Core.Defs`)

The record `float` that the closure needs, ported literally, in the namespace `Defs` of Flocq's
file module. Its constructor keeps Rocq's name `Float` inside the structure (`Defs.float.Float`)
and is not exported, since Lean's root namespace has a type `Float`; `F2R` and the rounding
predicates are over the reals and not ported.
-/

namespace Defs

open Zaux

/-- A floating-point number `Fnum * beta ^ Fexp` (Rocq: `float`, constructor `Float`). -/
structure float (beta : radix) : Type where
  Float ::
  Fnum : Z
  Fexp : Z

export float (Fnum Fexp)

end Defs
