/- SPDX-License-Identifier: MIT
This file is a Lean 4 translation of part of Vellvm (commit 7f0610c), copyright the Vellvm
developers, distributed under the MIT licence (LICENSES/Vellvm-MIT.md). The translation, by Mistral
AI (2026), is distributed under the same licence. THIRD-PARTY.md lists the sources and the changes. -/
import Vellvm.Semantics.Handlers
import Vellvm.Semantics.EOU
import Vellvm.Semantics.Operations
import Vellvm.Semantics.Attributes
import Vellvm.Semantics.Denotation
import Vellvm.Semantics.TopLevel
import Vellvm.Semantics.DynamicValues
import Vellvm.Semantics.InterpretationStack
import Vellvm.Semantics.LLVMEvents
import Vellvm.Semantics.IntrinsicsDefinitions

/-!
# The semantics (Rocq: `Vellvm.Semantics`)

Rocq's `Semantics.v` re-exports the main notions required to define the semantics of VIR programs
(`From Vellvm Require Export Handlers Semantics.EOU Semantics.Operations Semantics.Attributes
Semantics.Denotation Semantics.TopLevel Semantics.DynamicValues Semantics.InterpretationStack
Semantics.LLVMEvents Semantics.IntrinsicsDefinitions Semantics.Notations.`); here, imports of
their ports, in Rocq's order. Not imported, having no Lean file: `Semantics.Notations`, whose
module `SemNotations` only declares notations (`ℑs` for `interp_mcfg`, `⟦ e ⟧e` for `denote_exp`,
…), with no definition. Rocq's `Export` makes names available unqualified: open the namespaces
`Vellvm.Semantics.TopLevel`, `Vellvm.Semantics.Denotation`, … where Rocq imports `Semantics`.
-/
