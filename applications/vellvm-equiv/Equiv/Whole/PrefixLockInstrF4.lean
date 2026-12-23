import Equiv.Whole.RunHypF3Reach
import Equiv.Whole.UBFreePrefixLockProofF4

/-!
# Layer 3, instruction case

The path comparison of `prefixLock_stmt`'s layer 3 follows the
`Reach4` path and the lock's path step by step. At a non-call instruction without a library head
(`InstrStep`, i.e. `VStep.instr` under `NoLibHead`), both paths take the same step:

* `InstrStep.det`: two such steps from one position reach the same position. The instruction runs
  to one state (`RunsTo.det`), and `logAfter` fixes the log (`logAfter_det`: an `alloca`'s count by
  `EvalTo.det`, its result pointer by the final state's locals).
* `InstrStep.transport`: the step reads only the frame, the state and the log, which `SimPos` makes
  equal, so the lock takes the same step over its own callers, to a `SimPos` position.

**The case** (`instr_case_of_follow`, `instr_case`): `instr_case_stmt` for any lock state `Lk` that
the lock's step keeps unless LLVM2Lean's run is already UB (`Done`). Layer 4 discharges that premise
with `walkStep4X_stmt` (its first alternative is a `VSteps4` from the same position whose first step,
when there is one, is this one, by `InstrStep.det`), `LUb` (LLVM2Lean's segment is UB: `Done`) and
`Bad4` (layer 1 and `converse4_stmt`: `Done`).

Standard axioms only; no `sorry`.
-/

namespace Equiv.Whole.PrefixLockInstrF4

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.TopLevel
open Equiv.Sim.VInstr
open Equiv.Whole.RunHypF3 (FTab VPos VStep RunsTo VInstrT LogE logAfter AllocaCount)
open Equiv.Whole.UBFreePrefixLockProofF4 (SimPos InstrStep instr_case_stmt)

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

/-- An `alloca`'s element count is a function of the state. -/
theorem AllocaCount.det {F : FTab} {anns : List (annotation dtyp)} {s : FusedS} {n1 n2 : N}
    (h1 : AllocaCount F anns s n1) (h2 : AllocaCount F anns s n2) : n1 = n2 := by
  unfold AllocaCount at h1 h2
  rcases hf : Vellvm.Utils.ListUtil.find_option ann_num_elements anns with _ | ⟨t, e⟩
  · rw [hf] at h1 h2; exact h1.trans h2.symm
  · rw [hf] at h1 h2
    obtain ⟨v, vb, hv, hvb, rfl⟩ := h1
    obtain ⟨v', vb', hv', hvb', rfl⟩ := h2
    cases Equiv.Whole.RunHypF3Reach.EvalTo.det hv hv'
    rw [hvb] at hvb'; cases hvb'
    rfl

/-- **`logAfter` is a function of the step**: two logs after the same instruction are equal. -/
theorem logAfter_det {F : FTab} {i : VInstrT} {s s' : FusedS} {log l1 l2 : N → Option LogE}
    (h1 : logAfter F i s s' log l1) (h2 : logAfter F i s s' log l2) : l1 = l2 := by
  unfold logAfter at h1 h2
  split at h1
  · rename_i x t anns heq
    rw [heq] at h2
    simp only at h2
    obtain ⟨n, v, base, aid, hn, hv, hp, rfl⟩ := h1
    obtain ⟨n', v', base', aid', hn', hv', hp', rfl⟩ := h2
    cases AllocaCount.det hn hn'
    rw [hv] at hv'; cases hv'
    rw [hp] at hp'; cases hp'
    rfl
  · split at h2
    · rename_i hne _ _ _ _ heq
      exact (hne _ _ _ heq).elim
    · exact h1.trans h2.symm

/-- An instruction step is a `VStep.instr`: its premises, read off the step. -/
theorem InstrStep.inv {q : mcfg dtyp} {F : FTab} {x x' : VPos} (h : InstrStep q F x x') :
    ∃ i c, x.top.code = i :: c ∧ Equiv.Whole.RunHypF3.isCall i = false ∧
      RunsTo F (denote_instr i x.top.va) x.st () x'.st ∧ logAfter F i x.st x'.st x.log x'.log ∧
      x'.top = { x.top with code := c } ∧ x'.callers = x.callers := by
  obtain ⟨hv, -, i0, c0, hc0, hic0⟩ := h
  cases hv with
  | instr fr i c cs s s' log log' hc hic hr hla => exact ⟨i, c, hc, hic, hr, hla, rfl, rfl⟩
  | call fr i c cs s s1 log dt cc fv args kV dfg b0 hc hic _ _ _ _ _ =>
    rw [hc] at hc0; cases hc0; rw [hic] at hic0; cases hic0
  | jump fr cs s s' s'' log tgt b hc _ _ _ => rw [hc] at hc0; cases hc0
  | ret fr c cs s s2 s3 log v fm hc _ _ _ => rw [hc] at hc0; cases hc0

/-- **Two instruction steps from one position agree.** -/
theorem InstrStep.det {q : mcfg dtyp} {F : FTab} {x y y' : VPos} (h1 : InstrStep q F x y)
    (h2 : InstrStep q F x y') : y = y' := by
  obtain ⟨i1, c1, hc1, -, hr1, hl1, ht1, hcs1⟩ := InstrStep.inv h1
  obtain ⟨i2, c2, hc2, -, hr2, hl2, ht2, hcs2⟩ := InstrStep.inv h2
  rw [hc1] at hc2; cases hc2
  have est := (Equiv.Whole.RunHypF3Reach.RunsTo.det hr1 hr2).2
  obtain ⟨yt, yc, ys, yl⟩ := y
  obtain ⟨yt', yc', ys', yl'⟩ := y'
  simp only at ht1 ht2 hcs1 hcs2 est hl1 hl2
  subst ht1 ht2 hcs1 hcs2 est
  cases logAfter_det hl1 hl2
  rfl

/-- **The lock takes the real instruction step**: a step from `x` is one from any `z` with `x`'s
frame, state and log, to `x'`'s frame, state and log over `z`'s callers. -/
theorem InstrStep.transport {q : mcfg dtyp} {F : FTab} {x x' z : VPos} (h : InstrStep q F x x')
    (ht : x.top = z.top) (hs : x.st = z.st) (hl : x.log = z.log) :
    InstrStep q F z ⟨x'.top, z.callers, x'.st, x'.log⟩ := by
  obtain ⟨i, c, hc, hic, hr, hla, htop, -⟩ := InstrStep.inv h
  have hn := h.2.1
  obtain ⟨zt, zc, zs, zl⟩ := z
  simp only at ht hs hl
  subst ht hs hl
  rw [htop]
  refine ⟨.instr x.top i c zc x.st x'.st x.log x'.log hc hic hr hla, ?_, i, c, hc, hic⟩
  intro i' c' h'
  exact hn i' c' h'

/-- The transported step's result simulates the real one. -/
theorem simPos_transport {q : mcfg dtyp} {F : FTab} {x x' z : VPos} (h : InstrStep q F x x')
    (hs : SimPos F x z) : SimPos F x' ⟨x'.top, z.callers, x'.st, x'.log⟩ := by
  obtain ⟨-, -, -, hc⟩ := hs
  obtain ⟨-, -, -, -, -, -, -, hcs⟩ := InstrStep.inv h
  exact ⟨rfl, rfl, rfl, by rw [hcs]; exact hc⟩

/-- **The instruction case** (`instr_case_stmt`), primary form for layer 4: whenever the lock is at
an `Lk` position related to a real one that takes an instruction step, either LLVM2Lean's run is
already UB (`Done`) or the lock takes *some* instruction step to an `Lk` position. That step is the
transported one (`InstrStep.det`). -/
theorem instr_case_of_follow {q : mcfg dtyp} {F : FTab} {Ok Lk : VPos → Prop} {Done : Prop}
    (hLk : ∀ x x' z, Ok x → Lk z → SimPos F x z → InstrStep q F x x' →
      Done ∨ ∃ z', InstrStep q F z z' ∧ Lk z') :
    instr_case_stmt q F Ok Lk Done := by
  intro x x' z hx hz hs h _
  rcases hLk x x' z hx hz hs h with hd | ⟨z', hzz, hz'⟩
  · exact .inl hd
  have ht := InstrStep.transport h hs.1 hs.2.1 hs.2.2.1
  cases InstrStep.det hzz ht
  exact .inr ⟨_, hz', simPos_transport h hs⟩

/-- **The instruction case**, for a lock state `Lk` that an instruction step keeps unless
LLVM2Lean's run is already UB (`Done`). The lock follows the real step. -/
theorem instr_case {q : mcfg dtyp} {F : FTab} {Ok Lk : VPos → Prop} {Done : Prop}
    (hLk : ∀ z z', Lk z → InstrStep q F z z' → Done ∨ Lk z') :
    instr_case_stmt q F Ok Lk Done := by
  intro x x' z _ hz hs h _
  have ht := InstrStep.transport h hs.1 hs.2.1 hs.2.2.1
  rcases hLk z _ hz ht with hd | hz'
  · exact .inl hd
  exact .inr ⟨_, hz', simPos_transport h hs⟩

end Equiv.Whole.PrefixLockInstrF4
