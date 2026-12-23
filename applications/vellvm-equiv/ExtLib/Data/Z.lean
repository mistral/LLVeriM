/- SPDX-License-Identifier: BSD-2-Clause
This file is a Lean 4 translation of part of coq-ext-lib 0.13, copyright Gregory M. Malecha,
distributed under the BSD 2-Clause licence (LICENSES/coq-ext-lib-BSD-2-Clause.txt). The translation,
by Mistral AI (2026), is distributed under the same licence. THIRD-PARTY.md lists the sources and
the changes. -/
import ExtLib.Core.RelDec
import Stdlib.ZArith.BinInt

/-!
# Instances for `Z` (Rocq: `ExtLib.Data.Z`)

The decider of equality on `Z`, the one definition of this file that the closure needs (Vellvm's
`eq_dec_int` is it), ported literally at Lean's root, with its correctness instance (`Qed`), which
`rel_dec_p` needs. The deciders of `Z.lt`, `Z.le`, `Z.gt`, `Z.ge` are not in the closure.
-/

/-- Rocq: `RelDec_zeq`. -/
instance RelDec_zeq : RelDec Z (@Eq Z) where
  rel_dec := Z.eqb

/-- Rocq: `RelDec_Correct_zeq` (`Qed`, by `Z.eqb_eq`). -/
instance RelDec_Correct_zeq : RelDec_Correct (@Eq Z) RelDec_zeq where
  rel_dec_correct x y :=
    ⟨fun h => Z.toInt_inj ((Z.eqb_iff_toInt x y).mp h),
     fun h => (Z.eqb_iff_toInt x y).mpr (h ▸ rfl)⟩
