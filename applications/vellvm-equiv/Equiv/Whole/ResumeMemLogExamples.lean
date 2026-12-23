import Equiv.Whole.LocalsInLogGExamples
import Equiv.Whole.RunHypF3Reach

/-!
# Rule 6 for `GlueF4.RetMemInLogG`

`RetMemInLogG q F y` is the second half of `StepF3G`'s `logK` at F4 (`GlueF4.HeapRetLog4`, next to
`HeapLogged`): every state `y`'s
`ret` terminator ends in satisfies `MemInLogG` over `y`'s log. Alternative 1 provides it at the
callee's returning position (`RelF4.atTerm_ret4`), and alternative 4's resume consumes it
(`RelF4.call_step4_def`).

* `retMemInLogG_iff`: at a `ret` of an F4 atom, `RetMemInLogG` is exactly `MemInLogG` at `y`
  (`ret` changes no state: `VRun_term_ret4` and `RunsTo.det`). So this half of `logK` adds no obligation beyond
  what the callee's `AtTermF4` already carries, and is no weaker than it.
* **Instance** `retMemInLogG_logged`: a returning position whose stored pointer bytes all carry
  logged aids.
* **Mutation** `not_retMemInLogG_unlogged`: the same position with a logged block holding a pointer
  byte whose aid is neither logged nor a global's fails, so the resume premise is not vacuous.

`#print axioms`: propext, Classical.choice, Quot.sound.
-/

namespace Equiv.Whole.ResumeMemLogExamples

open ITree Equiv.Whole.RunHypF3 Equiv.Sim.VInstr
open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG Vellvm.Semantics.DynamicValues
open Vellvm.Semantics.Denotation Vellvm.Semantics.InterpretationStack
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
set_option autoImplicit false

/-- A `ret` of an F4 atom runs to the state it starts in. -/
theorem runsTo_ret (F : FTab) (iid : instr_id) (dt : dtyp) (op : exp dtyp) (md : List (metadata dtyp))
    (s : FusedS) (v : dvalue)
    (h : Equiv.Sim.TermF4.atomValT4 (locals s) (globals s) (some dt) op = some v) :
    RunsTo F (denote_terminator ((iid, TERM_Ret (dt, op)), md)) s (.inr v) s :=
  fun r _ k => Equiv.Sim.TermF4Edge.VRun_term_ret4 r iid dt op md k s v h

/-- **At a `ret` of an atom, `RetMemInLogG` is `MemInLogG`.** -/
theorem retMemInLogG_iff (q : mcfg dtyp) (F : FTab) (y : VPos) (iid : instr_id) (dt : dtyp)
    (op : exp dtyp) (md : List (metadata dtyp)) (v : dvalue)
    (ht : y.top.term = ((iid, TERM_Ret (dt, op)), md))
    (h : Equiv.Sim.TermF4.atomValT4 (locals y.st) (globals y.st) (some dt) op = some v) :
    GlueF4.RetMemInLogG q F y ↔ GlueF4.MemInLogG q y := by
  have hr : RunsTo F (denote_terminator y.top.term) y.st (.inr v) y.st := by
    rw [ht]; exact runsTo_ret F iid dt op md y.st v h
  constructor
  · intro hK; exact hK v y.st hr
  · intro hM v' st' h'
    obtain ⟨-, rfl⟩ := Equiv.Whole.RunHypF3Reach.RunsTo.det hr h'
    exact hM

/-- **Instance**: at a `ret`, every stored pointer byte carries a logged aid. -/
theorem retMemInLogG_logged (q : mcfg dtyp) (F : FTab) (y : VPos) (iid : instr_id) (dt : dtyp)
    (op : exp dtyp) (md : List (metadata dtyp)) (v : dvalue)
    (ht : y.top.term = ((iid, TERM_Ret (dt, op)), md))
    (h : Equiv.Sim.TermF4.atomValT4 (locals y.st) (globals y.st) (some dt) op = some v)
    (hl : ∀ a mb aid0, read_byte_raw_mem y.st.1.state_memory_stack.Memory_stack_memory a =
      some (mb, some aid0) → ∀ aid ∈ GlueF4.mbAids mb, (y.log aid).isSome = true) :
    GlueF4.RetMemInLogG q F y :=
  (retMemInLogG_iff q F y iid dt op md v ht h).2 (LocalsInLogGExamples.memInLogG_logged q y hl)

/-- **Mutation**: at a `ret`, a logged block holding a pointer byte with an aid that is neither logged
nor a global's breaks `RetMemInLogG`. -/
theorem not_retMemInLogG_unlogged (q : mcfg dtyp) (F : FTab) (y : VPos) (hq : q.m_globals = [])
    (iid : instr_id) (dt : dtyp) (op : exp dtyp) (md : List (metadata dtyp)) (v : dvalue)
    (ht : y.top.term = ((iid, TERM_Ret (dt, op)), md))
    (h : Equiv.Sim.TermF4.atomValT4 (locals y.st) (globals y.st) (some dt) op = some v)
    (a a' : Z) (j : N) (aid0 aid : N)
    (hr : read_byte_raw_mem y.st.1.state_memory_stack.Memory_stack_memory a =
      some (BYTE_Pointer (a', some [aid]) j, some aid0))
    (h0 : (y.log aid0).isSome = true) (hlog : y.log aid = none) :
    ¬ GlueF4.RetMemInLogG q F y := fun hK =>
  LocalsInLogGExamples.not_memInLogG_unlogged q y hq a a' j aid0 aid hr h0 hlog
    ((retMemInLogG_iff q F y iid dt op md v ht h).1 hK)

end Equiv.Whole.ResumeMemLogExamples
