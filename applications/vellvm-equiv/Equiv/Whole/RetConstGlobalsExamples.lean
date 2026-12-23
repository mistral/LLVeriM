import Equiv.Whole.EntryConjF4Examples
import Equiv.Whole.ResumeMemLogExamples

/-!
# Rule 6 for `GlueF4.RetConstGlobals` with a `constant` global

`RetConstGlobalsReach`'s instance (`uncalled.ll`) holds only because no mapped block is `.const`, so
it never reaches `ConstGlobals`' `∃ g, g_constant = true` branch. This file exercises that branch:

* `retConstGlobals_iff`: at a `ret` of an F4 atom, `RetConstGlobals q F μ y mem` is exactly
  `ConstGlobals μ q (globals y.st) mem` (`ret` changes no state: `runsTo_ret` and `RunsTo.det`).
* **Instance** `retConstGlobals_C_real`: on `argc_const_f4.ll` (`@c = constant i32 7`), at a
  `ret ptr null` position over the real zero-oracle entry state `s0` (`constGlobals_C_real`), with
  LLVM2Lean's memory `sL` after `mainSetupL` and the entry map `μ0`. `μ0` maps an aid onto `@c`'s
  `.const` block, so the instance goes through the `constant` global.
* **Mutation** `not_retConstGlobals_Cm`: the same position, map and memory, with `@c` not
  `constant` (`qCm`), fail it (`not_constGlobals_Cm`).

The position is not reached by a run (it need not be); the reached-`ret` instance and
mutation are `RetConstGlobalsReach`'s.

`#print axioms`: propext, Classical.choice, Quot.sound.
-/

namespace Equiv.Whole.RetConstGlobalsExamples

open Equiv.Whole.RunHypF3 (VPos VFrm RunsTo FTab)
open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG Vellvm.Semantics.DynamicValues
open Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Equiv.Ops.MemF3InitF4ConstExamples (qC qCm)
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
set_option autoImplicit false

/-- **At a `ret` of an atom, `RetConstGlobals` is `ConstGlobals` at the position's globals.** -/
theorem retConstGlobals_iff (q : mcfg dtyp) (F : FTab) (μ : Equiv.Bridge.MemMap) (y : VPos)
    (mem : LLVM2Lean.IR.Mem) (iid : instr_id) (dt : dtyp) (op : exp dtyp) (md : List (metadata dtyp))
    (v : dvalue) (ht : y.top.term = ((iid, TERM_Ret (dt, op)), md))
    (h : Equiv.Sim.TermF4.atomValT4 (Equiv.Sim.VInstr.locals y.st) (Equiv.Sim.VInstr.globals y.st)
      (some dt) op = some v) :
    GlueF4.RetConstGlobals q F μ y mem ↔
      GlueF4.ConstGlobals μ q (Equiv.Sim.VInstr.globals y.st) mem := by
  have hr : RunsTo F (denote_terminator y.top.term) y.st (.inr v) y.st := by
    rw [ht]; exact ResumeMemLogExamples.runsTo_ret F iid dt op md y.st v h
  constructor
  · intro hK; exact hK v y.st hr
  · intro hC v' st' h'
    obtain ⟨-, rfl⟩ := Equiv.Whole.RunHypF3Reach.RunsTo.det hr h'
    exact hC

/-- A `ret ptr null` position over the Vellvm state `s`. -/
def retNullPos (s : Vellvm.Semantics.InterpretationStack.FusedS) : VPos where
  top := { bmap := Vellvm.Syntax.RawIdMaps.RM.empty, va := none, cur := Anon 0, code := [],
           term := ((IVoid 0, TERM_Ret (DTYPE_Pointer, EXP_Null)), []) }
  callers := []
  st := s
  log := fun _ => none

theorem retConstGlobals_retNull_iff (q : mcfg dtyp) (F : FTab) (μ : Equiv.Bridge.MemMap)
    (s : Vellvm.Semantics.InterpretationStack.FusedS) (mem : LLVM2Lean.IR.Mem) :
    GlueF4.RetConstGlobals q F μ (retNullPos s) mem ↔ GlueF4.ConstGlobals μ q s.2.2 mem :=
  retConstGlobals_iff q F μ (retNullPos s) mem (IVoid 0) DTYPE_Pointer EXP_Null [] _ rfl rfl

/-- **Instance with a `constant` global**: over `argc_const_f4.ll`'s real entry state, where `μ0`
maps an aid onto `@c`'s `.const` block. -/
theorem retConstGlobals_C_real (F : FTab) : ∃ (s0 : Vellvm.Semantics.InterpretationStack.FusedS) (sL : LLVM2Lean.IR.St) (μ0 : Equiv.Bridge.MemMap),
    GlueF4.RetConstGlobals qC F μ0 (retNullPos s0) sL.mem ∧
    (∃ (aid : N) (b : LLVM2Lean.IR.BlockId) (r : _) (k : LLVM2Lean.IR.BlockMeta), μ0.ι.blockOf aid = some (b, r) ∧ sL.mem.meta? b = some k ∧ k.kind = .const) := by
  obtain ⟨s0, -, sL, μ0, -, -, hC, hc⟩ := EntryConjF4Examples.constGlobals_C_real
  exact ⟨s0, sL, μ0, (retConstGlobals_retNull_iff qC F μ0 s0 sL.mem).2 hC, hc⟩

/-- **Mutation**: the same position, map and memory with `@c` not `constant`. -/
theorem not_retConstGlobals_Cm (F : FTab) : ∃ (s0 : Vellvm.Semantics.InterpretationStack.FusedS) (sL : LLVM2Lean.IR.St) (μ0 : Equiv.Bridge.MemMap),
    GlueF4.RetConstGlobals qC F μ0 (retNullPos s0) sL.mem ∧
    ¬ GlueF4.RetConstGlobals qCm F μ0 (retNullPos s0) sL.mem := by
  obtain ⟨s0, -, sL, μ0, -, -, hC, hn⟩ := EntryConjF4Examples.not_constGlobals_Cm
  exact ⟨s0, sL, μ0, (retConstGlobals_retNull_iff qC F μ0 s0 sL.mem).2 hC,
    fun h => hn ((retConstGlobals_retNull_iff qCm F μ0 s0 sL.mem).1 h)⟩

end Equiv.Whole.RetConstGlobalsExamples
