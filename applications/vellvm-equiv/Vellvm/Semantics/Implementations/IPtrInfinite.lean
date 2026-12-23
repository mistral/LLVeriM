/- SPDX-License-Identifier: MIT
This file is a Lean 4 translation of part of Vellvm (commit 7f0610c), copyright the Vellvm
developers, distributed under the MIT licence (LICENSES/Vellvm-MIT.md). The translation, by Mistral
AI (2026), is distributed under the same licence. THIRD-PARTY.md lists the sources and the changes. -/
import Vellvm.Semantics.Interfaces.IPtr
import Vellvm.Utils.StringUtil
import Stdlib.ZArith.BinInt

/-!
# Unbounded integers as pointer integers (Rocq: `Vellvm.Semantics.Implementations.IPtrInfinite`)

The `IPtr` of the interpreter, `IPZ` (`iptr := Z`), and its laws `IPZTheory`, proved in Lean.
Ported literally.

Both are `#[local] Instance`s in Rocq: instances only within this file, definitions elsewhere
(`TopLevel` passes them explicitly, `@ParamsV IPZ IPZTheory`). Here they are `local instance`s:
global constants whose instance attribute is local to this file.
-/

namespace Vellvm.Semantics.Implementations.IPtrInfinite

open Vellvm.Semantics.Interfaces.IPtr Vellvm.Semantics.VellvmIntegers Vellvm.Utils.StringUtil

/-- Rocq: `IPZ`. Its `show_iptr p := show p` resolves, in Rocq, to `showZ` (the extraction:
`showZ p`), which is written here explicitly. -/
local instance IPZ : IPtr where
  iptr := Z
  zero_iptr := (0 : Z)

  eq_dec_iptr := Z.eq_dec
  eqb_iptr := Z.eqb
  to_Z x := x

  VMemInt_iptr := VMemInt_Z

  -- TODO: negatives;;;; ????
  to_unsigned p := p
  from_Z (x : Z) := pure x

  show_iptr p := Show.show (self := showZ) p

/-- Rocq: `IPZTheory` (proved by `constructor; cbn; auto` and two inversions). -/
local instance IPZTheory : @IPtrTheory IPZ where
  from_Z_to_Z z i FROM := by cases FROM; rfl
  from_Z_injective z1 z2 i Z1 Z2 := by cases Z1; cases Z2; rfl
  to_Z_from_Z _ := rfl
  from_Z_0 := rfl
  to_Z_0 := rfl
  to_Z_inj _ _ h := h
  VMemInt_iptr_dtyp := rfl
  VMemInt_iptr_mrepr_from_Z _ := rfl
  to_Z_to_unsigned _ := rfl

end Vellvm.Semantics.Implementations.IPtrInfinite
