/- SPDX-License-Identifier: LGPL-3.0-or-later
This file is a Lean 4 translation of part of Flocq 4.2, copyright Sylvie Boldo, Guillaume Melquiond
and contributors, distributed under the GNU Lesser General Public License version 3 or later
(LICENSES/LGPL-3.0.txt, with LICENSES/GPL-3.0.txt). The translation, by Mistral AI (2026), is
distributed under the same licence. THIRD-PARTY.md lists the sources and the changes. -/
import Flocq.Core.Defs
import Stdlib.ZArith.BinInt

/-!
# Basic operations on floats (Flocq: `Flocq.Calc.Operations`)

The definitions the closure needs, ported literally in the source order, in the namespace
`Operations` of Flocq's file module. Rocq sets `Implicit Arguments`, so the radix `beta` is
implicit, inferred from the floats. Rocq's `Zpower` is `Z.pow`, `Zle_bool` is `Z.leb`, and its
triple `(m1, m2, e)` is the pair `((m1, m2), e)`.
-/

namespace Operations

open Zaux Defs

section Float_ops

variable {beta : radix}

/-- Two floats with the same exponent, the smaller one (Rocq: `Falign`). -/
def Falign (f1 f2 : float beta) : (Z × Z) × Z :=
  match f1 with
  | float.Float m1 e1 =>
  match f2 with
  | float.Float m2 e2 =>
  if Z.leb e1 e2
  then ((m1, Z.mul m2 (Z.pow beta (Z.sub e2 e1))), e1)
  else ((Z.mul m1 (Z.pow beta (Z.sub e1 e2)), m2), e2)

/-- Exact addition (Rocq: `Fplus`). -/
def Fplus (f1 f2 : float beta) : float beta :=
  match Falign f1 f2 with
  | ((m1, m2), e) => float.Float (Z.add m1 m2) e

/-- Exact multiplication (Rocq: `Fmult`). -/
def Fmult (f1 f2 : float beta) : float beta :=
  match f1 with
  | float.Float m1 e1 =>
  match f2 with
  | float.Float m2 e2 =>
  float.Float (Z.mul m1 m2) (Z.add e1 e2)

end Float_ops

end Operations
