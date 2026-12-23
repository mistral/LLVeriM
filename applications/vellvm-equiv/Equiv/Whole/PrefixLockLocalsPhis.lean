import Equiv.Whole.PrefixLockLocalsExp

/-!
# Layer 4: a block's `φ`s keep the locals stack's tail

`runsTo_phis_locals`: `denote_phis bid phis` evaluates each `φ`'s operand (`denote_exp'`, `NF` by
`PrefixLockLocalsExp.NF.denote_exp'`) or raises, then `lwrite`s the values: an `NF` tree, so by
`PrefixLockLocalsTree.vrun_tail` a run of it keeps `s.2.1.2`.
-/

namespace Equiv.Whole.PrefixLockLocalsPhis

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.TopLevel
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
open Equiv.Whole.PrefixLockLocalsTree Equiv.Whole.PrefixLockLocalsExp

set_option autoImplicit false

/-- One `φ`: its operand's expression, or a `raise` when the predecessor is not listed. -/
theorem NF.denote_phi (bid : block_id) (p : (local_id × phi dtyp) × List (metadata dtyp)) :
    NF (denote_phi bid p) := by
  obtain ⟨⟨id, ⟨_, dt, args⟩⟩, md⟩ := p
  simp only [Vellvm.Semantics.Denotation.denote_phi, ITree.bind_eq, ITree.pure_eq]
  cases Vellvm.Utils.Assoc.assoc bid args with
  | some op => exact .bind (NF.denote_exp' _ _) fun _ => .ret _
  | none => exact NF.raise _

/-- A block's `φ`s: the operands, then one `lwrite` per `φ`. -/
theorem NF.denote_phis (bid : block_id) (phis : List ((local_id × phi dtyp) × List (metadata dtyp))) :
    NF (denote_phis bid phis) := by
  simp only [Vellvm.Semantics.Denotation.denote_phis, ITree.bind_eq, ITree.pure_eq]
  exact .bind (NF.map_monad _ _ fun p _ => NF.denote_phi bid p) fun _ =>
    .bind (NF.map_monad _ _ fun _ _ => NF.ev _ rfl _ fun _ => .ret _) fun _ => .ret _

end Equiv.Whole.PrefixLockLocalsPhis
