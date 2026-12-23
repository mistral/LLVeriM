import Equiv.Whole.RunHypF3Reach
import Equiv.Whole.UBFreePrefixLockProofF4

/-!
# Layer 3, jump case

The path comparison of `prefixLock_stmt`'s layer 3 follows the
`Reach4` path and the lock's path step by step. At a terminator that jumps (`VStep.jump`), both
paths take the same jump:

* `JumpStep.det`: two jumps from one position reach the same position. The terminator runs to one
  target and state (`RunsTo.det`), the target names one block of the frame's map, and its `φ`s run
  to one state (`RunsTo.det`). The log and the callers are kept.
* `JumpStep.transport`: a jump reads only the frame and the state, which `SimPos` makes equal, so
  the lock takes the same jump over its own callers, to a `SimPos` position.

**The case** (`jump_case_of_follow`, `jump_case`): `jump_case_stmt` for any lock state `Lk` that the
lock's jump keeps unless LLVM2Lean's run is already UB (`Done`). This is the place where layer 4's
`Lk` is advanced across the jump (`RelF4.atTerm_step4`: LLVM2Lean takes the same branch, or its
segment ends in UB).

Standard axioms only; no `sorry`.
-/

namespace Equiv.Whole.PrefixLockJumpF4

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.TopLevel Vellvm.Syntax.RawIdMaps
open Equiv.Sim.VInstr
open Equiv.Whole.RunHypF3 (FTab VPos VStep RunsTo)
open Equiv.Whole.UBFreePrefixLockProofF4 (SimPos JumpStep jump_case_stmt)

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

/-- A jump step is a `VStep.jump`: its premises, read off the step. -/
private theorem JumpStep.inv {q : mcfg dtyp} {F : FTab} {x x' : VPos} (h : JumpStep q F x x') :
    ∃ s' tgt b, x.top.code = [] ∧ RunsTo F (denote_terminator x.top.term) x.st (.inl tgt) s' ∧
      RM.find tgt x.top.bmap = some b ∧
      RunsTo F (denote_phis x.top.cur b.blk_phis) s' () x'.st ∧
      x'.top = ⟨x.top.bmap, x.top.va, tgt, b.blk_code, b.blk_term⟩ ∧
      x'.callers = x.callers ∧ x'.log = x.log := by
  obtain ⟨hv, hc, hcs⟩ := h
  cases hv with
  | instr fr i c cs s s' log log' hc' _ _ _ => rw [hc'] at hc; cases hc
  | call fr i c cs s s1 log dt cc fv args kV dfg b0 hc' _ _ _ _ _ _ => rw [hc'] at hc; cases hc
  | jump fr cs s s' s'' log tgt b hc' ht hf hp =>
    exact ⟨s', tgt, b, hc', ht, hf, hp, rfl, rfl, rfl⟩
  | ret fr c cs s s2 s3 log v fm _ _ _ _ =>
    -- a return pops a caller; `JumpStep` keeps them
    exact absurd hcs (by simp)

/-- **Two jumps from one position agree.** -/
private theorem JumpStep.det {q : mcfg dtyp} {F : FTab} {x y y' : VPos} (h1 : JumpStep q F x y)
    (h2 : JumpStep q F x y') : y = y' := by
  obtain ⟨s1, t1, b1, -, ht1, hf1, hp1, htop1, hc1, hl1⟩ := JumpStep.inv h1
  obtain ⟨s2, t2, b2, -, ht2, hf2, hp2, htop2, hc2, hl2⟩ := JumpStep.inv h2
  obtain ⟨et, es⟩ := Equiv.Whole.RunHypF3Reach.RunsTo.det ht1 ht2
  cases et; cases es
  rw [hf1] at hf2; cases hf2
  have est := (Equiv.Whole.RunHypF3Reach.RunsTo.det hp1 hp2).2
  obtain ⟨yt, yc, ys, yl⟩ := y
  obtain ⟨yt', yc', ys', yl'⟩ := y'
  simp only at htop1 htop2 hc1 hc2 hl1 hl2 est
  subst htop1 htop2 hc1 hc2 hl1 hl2 est
  rfl

/-- **The lock takes the real jump**: a jump from `x` is one from any `z` with `x`'s frame, state
and log, to `x'`'s frame, state and log over `z`'s callers. -/
private theorem JumpStep.transport {q : mcfg dtyp} {F : FTab} {x x' z : VPos} (h : JumpStep q F x x')
    (ht : x.top = z.top) (hs : x.st = z.st) (hl : x.log = z.log) :
    JumpStep q F z ⟨x'.top, z.callers, x'.st, x'.log⟩ := by
  obtain ⟨s', tgt, b, hc, hT, hf, hp, htop, -, hlog⟩ := JumpStep.inv h
  obtain ⟨zt, zc, zs, zl⟩ := z
  simp only at ht hs hl
  subst ht hs hl
  rw [htop, hlog]
  exact ⟨.jump x.top zc x.st s' x'.st x.log tgt b hc hT hf hp, hc, rfl⟩

/-- The transported jump's result simulates the real one. -/
private theorem simPos_transport {q : mcfg dtyp} {F : FTab} {x x' z : VPos} (h : JumpStep q F x x')
    (hs : SimPos F x z) : SimPos F x' ⟨x'.top, z.callers, x'.st, x'.log⟩ := by
  obtain ⟨-, -, -, hc⟩ := hs
  exact ⟨rfl, rfl, rfl, by rw [h.2.2]; exact hc⟩

/-- **The jump case** (`jump_case_stmt`), primary form for layer 4: whenever the lock is at an `Lk`
position related to a real one that jumps, either LLVM2Lean's run is already UB (`Done`) or the
lock takes *some* jump to an `Lk` position. That jump is the transported one (`JumpStep.det`). -/
theorem jump_case_of_follow {q : mcfg dtyp} {F : FTab} {Ok Lk : VPos → Prop} {Done : Prop}
    (hLk : ∀ x x' z, Ok x → Lk z → SimPos F x z → JumpStep q F x x' →
      Done ∨ ∃ z', JumpStep q F z z' ∧ Lk z') :
    jump_case_stmt q F Ok Lk Done := by
  intro x x' z hx hz hs h _
  rcases hLk x x' z hx hz hs h with hd | ⟨z', hzz, hz'⟩
  · exact .inl hd
  have ht := JumpStep.transport h hs.1 hs.2.1 hs.2.2.1
  cases JumpStep.det hzz ht
  exact .inr ⟨_, hz', simPos_transport h hs⟩

/-- **The jump case**, for a lock state `Lk` that a jump keeps unless LLVM2Lean's run is already
UB (`Done`). The lock follows the real jump. -/
theorem jump_case {q : mcfg dtyp} {F : FTab} {Ok Lk : VPos → Prop} {Done : Prop}
    (hLk : ∀ z z', Lk z → JumpStep q F z z' → Done ∨ Lk z') :
    jump_case_stmt q F Ok Lk Done := by
  intro x x' z _ hz hs h _
  have ht := JumpStep.transport h hs.1 hs.2.1 hs.2.2.1
  rcases hLk z _ hz ht with hd | hz'
  · exact .inl hd
  exact .inr ⟨_, hz', simPos_transport h hs⟩

end Equiv.Whole.PrefixLockJumpF4
