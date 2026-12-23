/- SPDX-License-Identifier: LGPL-3.0-or-later
This file is a Lean 4 translation of part of Flocq 4.2, copyright Sylvie Boldo, Guillaume Melquiond
and contributors, distributed under the GNU Lesser General Public License version 3 or later
(LICENSES/LGPL-3.0.txt, with LICENSES/GPL-3.0.txt). The translation, by Mistral AI (2026), is
distributed under the same licence. THIRD-PARTY.md lists the sources and the changes. -/
import Flocq.Core.Zaux

/-!
# Fixed-precision format (Flocq: `Flocq.Core.FLX`)

Only the class `Prec_gt_0`, in the namespace `FLX` of Flocq's file module: it is a proposition,
erased by the extraction, but it is the type of an argument of Flocq's operations
(`BinarySingleNaN.Bplus`, ...). The format itself is over the reals and not ported.
-/

namespace FLX

/-- The precision is positive (Rocq: `Class Prec_gt_0 := prec_gt_0 : (0 < prec)%Z`, a
definitional class; here a structure with the one field `prec_gt_0`). -/
class Prec_gt_0 (prec : Z) : Prop where
  prec_gt_0 : Z.lt Z0 prec

end FLX
