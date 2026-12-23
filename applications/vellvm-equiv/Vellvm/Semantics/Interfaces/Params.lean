/- SPDX-License-Identifier: MIT
This file is a Lean 4 translation of part of Vellvm (commit 7f0610c), copyright the Vellvm
developers, distributed under the MIT licence (LICENSES/Vellvm-MIT.md). The translation, by Mistral
AI (2026), is distributed under the same licence. THIRD-PARTY.md lists the sources and the changes. -/
import Vellvm.Semantics.Interfaces.IPtr
import Vellvm.Semantics.Interfaces.Provenance
import Vellvm.Semantics.Interfaces.Pointer
import Vellvm.Semantics.Interfaces.Sizeof

/-!
# The parameter bundle of the semantics (Rocq: `Vellvm.Semantics.Interfaces.Params`)

`Params` aggregates the parametric components shared across the semantics (intptr
representation, provenance, sizeof, address, and their theories). Most semantics-side
definitions take a `Context {Pa : Params}`, here `[Pa : Params]`. Ported literally.

Rocq's fields `IPTR :: IPtr` … are fields whose projections are instances; here the fields are
declared and `attribute [instance]` makes their projections instances, so that within
`[Pa : Params]` the classes `IPtr`, `Provenance`, … are found as in Rocq. Rocq's `Require Export`
of the four interfaces is the `export` of their namespaces into this one.
-/

namespace Vellvm.Semantics.Interfaces.Params

export Vellvm.Semantics.Interfaces.IPtr (IPtr IPtrTheory)
export Vellvm.Semantics.Interfaces.Provenance (Provenance ProvenanceTheory)
export Vellvm.Semantics.Interfaces.Pointer (Pointer PI PITheory)
export Vellvm.Semantics.Interfaces.Sizeof (Sizeof SizeofTheory)

open Vellvm.Semantics.Interfaces.IPtr Vellvm.Semantics.Interfaces.Provenance
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Semantics.Interfaces.Sizeof
open Vellvm.Syntax.DynamicTypes

/-- The parameters of the semantics (Rocq: `Params`). -/
class Params : Type 1 where
  IPTR : IPtr
  PROV : Provenance
  SIZE : Sizeof
  PTR  : @Pointer PROV
  P2I  : @PI PROV PTR

  IPTRT : @IPtrTheory IPTR
  PROVT : @ProvenanceTheory PROV
  SIZET : @SizeofTheory SIZE
  P2IT  : @PITheory PROV PTR P2I

attribute [instance_reducible] Params.IPTR Params.PROV Params.SIZE Params.PTR Params.P2I
attribute [instance] Params.IPTR Params.PROV Params.SIZE Params.PTR Params.P2I
  Params.IPTRT Params.PROVT Params.SIZET Params.P2IT

export Params (IPTR PROV SIZE PTR P2I IPTRT PROVT SIZET P2IT)

def pointer_size [Pa : Params] : N :=
  store_size_dtyp (DTYPE_Base DTYPE_Pointer)

end Vellvm.Semantics.Interfaces.Params
