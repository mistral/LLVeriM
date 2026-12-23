/- SPDX-License-Identifier: MIT
This file is a Lean 4 translation of part of Vellvm (commit 7f0610c), copyright the Vellvm
developers, distributed under the MIT licence (LICENSES/Vellvm-MIT.md). The translation, by Mistral
AI (2026), is distributed under the same licence. THIRD-PARTY.md lists the sources and the changes. -/
import Vellvm.Semantics.EOU
import Vellvm.Semantics.VellvmIntegers
import Vellvm.Utils.ListUtil

/-!
# Integers of pointer width (Rocq: `Vellvm.Semantics.Interfaces.IPtr`)

The class `IPtr` of the integers that pointers are made of (`iptr`, unbounded `Z` in the
interpreter: `Implementations/IPtrInfinite.lean`), its laws `IPtrTheory`, and `intptr_seq`.
Ported literally, in the source order.

Notes on the port:
* Rocq's `iptr : Set` is a `Type` field, so `IPtr` lives in `Type 1`.
* The class fields are names of the module in Rocq; they are exported to this namespace.
* `{a = b} + {a <> b}` is `Decidable (a = b)`; ExtLib's `ret` is `pure`.
  Rocq's `forall (a b : iptr), bool` is written `iptr → iptr → bool` (the names are unused).
* `IPtrTheory` is a `Prop`-valued class, as in Rocq (the extraction erases it).
-/

namespace Vellvm.Semantics.Interfaces.IPtr

open Vellvm.Semantics.EOU Vellvm.Semantics.VellvmIntegers Vellvm.Syntax.DynamicTypes
open Vellvm.Utils

/-- Integers of pointer width (Rocq: `IPtr`). -/
class IPtr : Type 1 where
  iptr : Type
  zero_iptr : iptr

  VMemInt_iptr : VMemInt iptr

  eq_dec_iptr : ∀ (a b : iptr), Decidable (a = b)
  eqb_iptr : iptr → iptr → Bool

  to_Z : iptr → Z
  to_unsigned : iptr → Z
  from_Z : Z → EOU iptr

  show_iptr : iptr → string

export IPtr (iptr zero_iptr VMemInt_iptr eq_dec_iptr eqb_iptr to_Z to_unsigned from_Z show_iptr)

/-- The laws of an `IPtr` (Rocq: `IPtrTheory`). -/
class IPtrTheory [IP : IPtr] : Prop where
  from_Z_to_Z :
    ∀ (z : Z) (i : iptr),
      from_Z z = pure i →
      to_Z i = z

  from_Z_injective :
    ∀ (z1 z2 : Z) (i : iptr),
      from_Z z1 = pure i →
      from_Z z2 = pure i →
      z1 = z2

  to_Z_from_Z :
    ∀ (i : iptr),
      from_Z (to_Z i) = pure i

  from_Z_0 :
    from_Z 0 = pure zero_iptr

  to_Z_0 :
    to_Z zero_iptr = 0

  to_Z_inj :
    ∀ x y,
      to_Z x = to_Z y →
      x = y

  VMemInt_iptr_dtyp :
    @mdtyp_of_int iptr VMemInt_iptr = DTYPE_Iptr

  VMemInt_iptr_mrepr_from_Z :
    ∀ x,
      @mrepr iptr VMemInt_iptr x = from_Z x

  to_Z_to_unsigned :
    ∀ x,
      to_Z x = to_unsigned x

export IPtrTheory (from_Z_to_Z from_Z_injective to_Z_from_Z from_Z_0 to_Z_0 to_Z_inj
  VMemInt_iptr_dtyp VMemInt_iptr_mrepr_from_Z to_Z_to_unsigned)

/-- The `size` integers from `start` on (Rocq: `intptr_seq`; Rocq's `∘` is Lean's). -/
def intptr_seq [IP : IPtr] (start size : N) : EOU (List iptr) :=
  ListUtil.seq_map_monad_acc (from_Z ∘ Z.of_N) start (ListUtil.N_to_nat_safe size)

end Vellvm.Semantics.Interfaces.IPtr
