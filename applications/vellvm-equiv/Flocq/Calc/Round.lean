/- SPDX-License-Identifier: LGPL-3.0-or-later
This file is a Lean 4 translation of part of Flocq 4.2, copyright Sylvie Boldo, Guillaume Melquiond
and contributors, distributed under the GNU Lesser General Public License version 3 or later
(LICENSES/LGPL-3.0.txt, with LICENSES/GPL-3.0.txt). The translation, by Mistral AI (2026), is
distributed under the same licence. THIRD-PARTY.md lists the sources and the changes. -/
import Corelib.Floats.SpecFloat

/-!
# Helper function for computing the rounded value of a real number (Flocq: `Flocq.Calc.Round`)

The definitions the closure needs, ported literally in the source order, in the namespace `Round`
of Flocq's file module. They use none of the section variables (`beta`, `fexp`), so they take
none, as after Rocq closes the sections. `location` is `SpecFloat.location` (Flocq's
`Bracket` notation).
-/

namespace Round

open SpecFloat

/-- `m + 1` if `b`, else `m` (Rocq: `cond_incr`). -/
def cond_incr (b : Bool) (m : Z) : Z := if b then Z.add m (Zpos xH) else m

/-- Whether to round up the magnitude when rounding toward -∞ (Rocq: `round_sign_DN`). -/
def round_sign_DN (s : Bool) (l : location) : Bool :=
  match l with
  | loc_Exact => false
  | _ => s

/-- Whether to round up the magnitude when rounding toward +∞ (Rocq: `round_sign_UP`). -/
def round_sign_UP (s : Bool) (l : location) : Bool :=
  match l with
  | loc_Exact => false
  | _ => !s

/-- Whether to round up when rounding to nearest, `p` deciding ties (Rocq: `round_N`). -/
def round_N (p : Bool) (l : location) : Bool :=
  match l with
  | loc_Exact => false
  | loc_Inexact .Lt => false
  | loc_Inexact .Eq => p
  | loc_Inexact .Gt => true

end Round
