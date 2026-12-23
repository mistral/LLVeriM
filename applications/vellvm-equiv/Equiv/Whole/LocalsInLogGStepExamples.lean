import Equiv.Whole.RelF4Walk
import Equiv.Whole.LocalsInLogGExamples

/-!
# `localsInLogG_step4` (instance and mutation)

Rule 6 for `RelF4.localsInLogG_step4`, the step lemma that keeps `LocalsInLogG`/`MemInLogG`.
* **Instance** `step4_noop`: a step that changes neither the state nor the log (for example a
  `store` of an integer over an integer, or an instruction defining no new pointer) meets all five
  premises, so the lemma applies, given the invariants before the step.
* **Mutation** `not_step4_unlogged`: a step that binds a non-`argv` local to a pointer whose aid is in
  neither the log nor the globals, with no log entry for it (`hleaf` fails), breaks the conclusion
  (`LocalsInLogGExamples.not_localsInLogG_unlogged` at the next position). `hleaf` is the premise
  that excludes it.

`#print axioms`: propext, Classical.choice, Quot.sound.
-/

namespace Equiv.Whole.LocalsInLogGStepExamples

open Equiv.Whole.RelF4 Equiv.Whole.RunHypF3 Equiv.Sim.VInstr
open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG Vellvm.Semantics.DynamicValues
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.InterpretationStack
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

/-- Instance: a step that keeps the state and the log meets every premise. -/
theorem step4_noop (q : mcfg dtyp) (x : VPos) (c : code dtyp) (ex : Option local_id)
    (hLG : LocalsInLogG q x ex) (hMLG : GlueF4.MemInLogG q x) :
    LocalsInLogG q (RelF3.nextPos x c x.st x.log) ex ∧
      GlueF4.MemInLogG q (RelF3.nextPos x c x.st x.log) :=
  localsInLogG_step4 x c x.st x.log rfl (fun _ _ h => h) (fun _ h => .inl h)
    (fun i v hv hi aid ha => .inl ⟨i, v, hv, hi, ha⟩) (fun _ _ _ hr => .inl hr) hLG hMLG

/-- Mutation: a new local holding an aid in neither the log nor the globals (what `hleaf` rules
out) breaks `LocalsInLogG` after the step. -/
theorem not_step4_unlogged (q : mcfg dtyp) (hq : q.m_globals = []) (x : VPos) (c : code dtyp)
    (st' : FusedS) (log' : N → Option LogE) (ex : Option local_id) (i : local_id)
    (hi : ex ≠ some i) (a : Z) (aid : N)
    (hl : Maps.lookup i (locals st') = some (Equiv.Ops.vptr (a, some [aid])))
    (hlog : log' aid = none) :
    ¬ LocalsInLogG q (RelF3.nextPos x c st' log') ex :=
  LocalsInLogGExamples.not_localsInLogG_unlogged q _ ex hq i hi a aid hl hlog

end Equiv.Whole.LocalsInLogGStepExamples
