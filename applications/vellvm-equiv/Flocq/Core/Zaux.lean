/- SPDX-License-Identifier: LGPL-3.0-or-later
This file is a Lean 4 translation of part of Flocq 4.2, copyright Sylvie Boldo, Guillaume Melquiond
and contributors, distributed under the GNU Lesser General Public License version 3 or later
(LICENSES/LGPL-3.0.txt, with LICENSES/GPL-3.0.txt). The translation, by Mistral AI (2026), is
distributed under the same licence. THIRD-PARTY.md lists the sources and the changes. -/
import Corelib.Floats.SpecFloat

/-!
# Auxiliary definitions about `Z` (Flocq: `Flocq.Core.Zaux`)

The definitions the closure needs, ported literally in the source order, in the namespace `Zaux`
of Flocq's file module. Flocq's notations `cond_Zopp` and `iter_pos` name `SpecFloat.cond_Zopp`
and `SpecFloat.iter_pos`; Rocq's `Zle_bool` is `Z.leb`.
-/

universe u

namespace Zaux

/-! ## Zpower -/

/-- A radix: an integer at least 2 (Rocq: `radix`; its field `radix_val` is a coercion). -/
structure radix : Type where
  Build_radix ::
  radix_val : Z
  radix_prop : Z.leb (Zpos (xO xH)) radix_val = true

export radix (Build_radix radix_val radix_prop)

/-- Rocq: `radix_val :> Z`, the coercion of a radix to its value. -/
instance : CoeOut radix Z := ⟨radix.radix_val⟩

/-- The radix 2 (Rocq: `radix2`, `Build_radix 2 (refl_equal _)`). -/
def radix2 : radix := Build_radix (Zpos (xO xH)) rfl

/-! ## Iter -/

section Iter

variable {A : Type u} (f : A → A)

/-- `f` iterated `n` times (Rocq: `iter_nat`). -/
def iter_nat (n : Nat) (x : A) : A :=
  match n with
  | n' + 1 => iter_nat n' (f x)
  | 0 => x

end Iter

end Zaux
