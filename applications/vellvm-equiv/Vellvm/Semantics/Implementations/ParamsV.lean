/- SPDX-License-Identifier: MIT
This file is a Lean 4 translation of part of Vellvm (commit 7f0610c), copyright the Vellvm
developers, distributed under the MIT licence (LICENSES/Vellvm-MIT.md). The translation, by Mistral
AI (2026), is distributed under the same licence. THIRD-PARTY.md lists the sources and the changes. -/
import Vellvm.Semantics.Interfaces.Params
import Vellvm.Semantics.Implementations.Provenance
import Vellvm.Semantics.Implementations.Pointer
import Vellvm.Semantics.Implementations.Sizeof

/-!
# The parameters of the interpreter (Rocq: `Vellvm.Semantics.Implementations.ParamsV`)

`ParamsV`, the `Params` of the interpreter for any `IPtr` with its laws: `ProvenanceV`,
`SizeofV`, `PointerV`, `PIV` and their theories. Rocq builds it by
`econstructor; try typeclasses eauto. exact PITheoryV. Defined.`; the instances that
`typeclasses eauto` finds (the extraction shows the computational ones) are written explicitly.
-/

namespace Vellvm.Semantics.Implementations.ParamsV

open Vellvm.Semantics.Interfaces.Params Vellvm.Semantics.Interfaces.IPtr
open Vellvm.Semantics.Implementations.Provenance Vellvm.Semantics.Implementations.Pointer
open Vellvm.Semantics.Implementations.Sizeof

instance ParamsV [IP : IPtr] [IPT : @IPtrTheory IP] : Params where
  IPTR := IP
  PROV := ProvenanceV
  SIZE := SizeofV
  PTR := PointerV
  P2I := PIV
  IPTRT := IPT
  PROVT := ProvenanceVTheory
  SIZET := SizeofTheoryV
  P2IT := PITheoryV

end Vellvm.Semantics.Implementations.ParamsV
