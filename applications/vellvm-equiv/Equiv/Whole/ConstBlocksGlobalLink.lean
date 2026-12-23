import Equiv.Ops.MemF3InitF4Const
import Equiv.Whole.RelF4Walk
import Equiv.Whole.EntryConjF4

/-!
# `ConstBlocksGlobalE` is `RelF4.ConstBlocksGlobal`

`Equiv.Ops.MemF3InitF4Const.ConstBlocksGlobalE` (the entry's `.const`-block clause) is a verbatim
copy of `RelF4.ConstBlocksGlobal` (`Whole/RelF4Walk.lean`). No module imported both, so this file
links the two copies by `Iff.rfl`.

`constGlobals_iff_constBlocksGlobal` closes the triangle with the glue's `GlueF4.ConstGlobals`:
all three clauses are interchangeable, so a consumer that has one has the others
(`GlueF4.constBlocksGlobal_of_constGlobals` is one direction).
-/

namespace Equiv.Whole.ConstBlocksGlobalLink

open Equiv.Bridge (MemMap)
open Vellvm.Syntax.CFG Vellvm.Syntax.DynamicTypes Vellvm.Syntax.LLVMAst
open Vellvm.Semantics.Implementations.IPtrInfinite (IPZ IPZTheory)
open Vellvm.Semantics.Implementations.Memory (MemoryModelPrimitivesV)

attribute [local instance] IPZ IPZTheory MemoryModelPrimitivesV

theorem cbgE_iff_constBlocksGlobal {q : mcfg dtyp} {μ : MemMap} {mem}
    {genv : Vellvm.Semantics.Handlers.Global.global_env} :
    Equiv.Ops.MemF3InitF4Const.ConstBlocksGlobalE q μ mem genv ↔
      Equiv.Whole.RelF4.ConstBlocksGlobal q μ mem genv :=
  Iff.rfl

theorem constGlobals_iff_constBlocksGlobal {q : mcfg dtyp} {μ : MemMap} {mem}
    {genv : Vellvm.Semantics.Handlers.Global.global_env} :
    Equiv.Whole.GlueF4.ConstGlobals μ q genv mem ↔
      Equiv.Whole.RelF4.ConstBlocksGlobal q μ mem genv :=
  Equiv.Whole.EntryConjF4.constGlobals_iff_cbgE.trans cbgE_iff_constBlocksGlobal

end Equiv.Whole.ConstBlocksGlobalLink
