import Equiv.Whole.UBFreeOracleIndepAAuxGlobFnStepMem

/-!
# The jump and `ret` arms

Proofs of
two of the seven arm Props of `UBFreeOracleIndepAAuxGlobFnStep.lean`:

* `globFnStepJumpCase : GlobFnStepJumpCase`. `br` jumps (`takeJump`: a block fetch and the jump's
  F4 arguments, `keeps_opdEvalList_any`), so the memory is unchanged. `condBr`/`switch` first
  evaluate the condition (`keeps_opdEval_any`) and test it (`mkeeps_asCond`), which also keep the
  memory. `unreachable` is UB and has no `.ok` run.
* `globFnStepRetCase : GlobFnStepRetCase`. `ret` evaluates its operand (`keeps_opdEval_any`), checks
  the plain return attributes (`checkAttrs_empty`, `mfix_applyPoison`) and leaves the frame:
  `leave_ret_ok` gives `popFrame`, which ends only the top frame's own blocks
  (`memGlobKeep_popFrame`).

`globMemStep_of_loadOp` then gives `GlobMemStep` from the two remaining arms (load, op).

**Circularity.** No `hρ`/`hG` premise: operands are evaluated with `UBFreeOracleIndepAFnStep`'s register-free
`keeps_opdEval_any`, and `takeJump` by `mem_takeJump_any` (the memory half of `UBFreeOracleIndepAFnStep`'s
`takeJump_ok` without its ownership conclusion). Nothing here uses `auxReach_stmt` or
`invOwn4_stmt`; both theorems are closed.

Instance `memGlobKeep_popFrame` at `Mem.empty.pushFrame` (the `ret` of a frame that owns
nothing keeps block 0 live and unowned); mutation `not_memGlobKeep_endAll_unowned`: ending a block
the popped frame does not own (block 0 of `Mem.empty`) breaks `MemGlobKeep`, so the `ret` arm's
conclusion rests on `popFrame` ending only the frame's own blocks.
-/

namespace Equiv.Whole.UBFreeOracleIndepAAux

open LLVM2Lean FVM LLVM2Lean.IR Equiv.Whole Equiv.Whole.UBFreeOracleIndepARoute
open Equiv.Whole.UBFreeOracleIndepAReach FVM.SemM
open Equiv.Whole.UBFreeOracleIndepAFrame
open Equiv.Whole.UBFreeOracleIndepAOps
open Equiv.Whole.UBFreeOracleIndepAFnStep (blockL4_of attrs_of varargs_of leave_ret_ok
  mkeeps_asCond opdL4_of_opdL checkAttrs_empty)

set_option autoImplicit false

section
variable [Who]

/-- **An F4 jump's arguments keep the address table and the memory** (no register premise). -/
theorem keeps_opdEvalList_any {a : Addrs} {mm : Mem} (ρ : Env) (os : List Opd)
    (h : os.all Equiv.Corr.opdL4 = true) :
    Keeps a mm (fun _ => True) (Opd.evalList ρ os : M (List Val)) :=
  (Keeps.mapM' (Pa := fun o => Equiv.Corr.opdL4 o = true) (Pb := fun _ => True)
    (fun o ho => keeps_opdEval_any ρ o ho) os (List.all_eq_true.mp h)).mono fun _ _ => trivial

/-- **`takeJump` at an F4 jump keeps the memory** (no register premise): the block fetch reads,
and the arguments are F4 operands. -/
theorem mem_takeJump_any {fn : Func} {fr : FnFrame} {ρ : Env} {j : Jump} {o : Orc}
    {s s' : St} {l : List Event} {cf : CallFrame}
    (hj : Equiv.Corr.jumpL4 j = true)
    (h : (takeJump fn fr ρ [] [] j : M CallFrame).run o s = .ret l (.ok cf, s')) :
    s'.mem = s.mem := by
  unfold takeJump at h
  obtain ⟨_, tb, s1, _, h1, hA⟩ := run_bind_ok_inv h
  obtain ⟨-, rfl⟩ := UBFreeOracleIndepAFnStep.block?_run h1
  obtain ⟨_, vs, s2, _, h2, hB⟩ := run_bind_ok_inv hA
  rw [run_pure] at hB; cases hB
  exact (keeps_opdEvalList_any (a := s1.addrs) (mm := s1.mem) _ j.args hj o _ _ _ _ rfl rfl h2).2.1

end

/-- **The jump arm**: `br`, `condBr` and `switch` keep the memory (condition by
`keeps_opdEval_any` and `mkeeps_asCond`, then `mem_takeJump_any`); `unreachable` has no `.ok`
run. -/
theorem globFnStepJumpCase : GlobFnStepJumpCase := by
  intro m f args o hset fr st s hx hW hP l y s' hrun
  letI : Who := Who.main
  have hm := UBFreeOracleIndepAReachInit.inF4L_of_setting hset
  unfold fnStep at hrun
  obtain ⟨_, fn, s1, _, h1, hr1⟩ := run_bind_ok_inv hrun
  obtain ⟨hfe, rfl⟩ := UBFreeOracleIndepAFnStep.func?_run h1
  obtain ⟨_, b, s2, l2, h2, hr2⟩ := run_bind_ok_inv hr1
  obtain ⟨hb, rfl⟩ := UBFreeOracleIndepAFnStep.block?_run h2
  clear hrun hr1 h1 h2
  have hfn : fn ∈ m.funcs := Array.mem_of_getElem? hfe
  obtain ⟨-, hterm⟩ := blockL4_of hm hfn (Array.mem_of_getElem? hb)
  obtain ⟨hi, ht⟩ := hP fn b hfe hb
  rw [hi] at hr2
  dsimp only at hr2
  rcases ht with ⟨j, ht⟩ | ⟨c, j1, j2, ht⟩ | ⟨w, c, jd, cs, ht⟩ | ht <;>
    rw [ht] at hr2 hterm <;> dsimp only at hr2
  · obtain ⟨_, cf, s3, _, h3, h4⟩ := run_bind_ok_inv hr2
    rw [run_pure] at h4; cases h4
    rw [← mem_takeJump_any hterm h3]; exact memGlobKeep_refl _
  · simp only [Equiv.Corr.termL4, Bool.and_eq_true] at hterm
    obtain ⟨⟨hco, ht1⟩, ht2⟩ := hterm
    obtain ⟨_, cv0, s3, _, h3, h4⟩ := run_bind_ok_inv hr2
    have hm3 := (keeps_opdEval_any fr.env c (opdL4_of_opdL c hco)
      o _ _ _ s3 rfl rfl h3).2.1
    obtain ⟨_, cv, s4, _, h5, h6⟩ := run_bind_ok_inv h4
    have hm4 : s4.mem = s3.mem := (mkeeps_asCond 1 _ cv0).run h5
    obtain ⟨_, cf, s5, _, h7, h8⟩ := run_bind_ok_inv h6
    rw [run_pure] at h8; cases h8
    have hm5 := mem_takeJump_any (by split <;> assumption) h7
    rw [hm5, hm4, hm3]; exact memGlobKeep_refl _
  · simp only [Equiv.Corr.termL4, Bool.and_eq_true] at hterm
    obtain ⟨⟨hco, hjd⟩, hcs⟩ := hterm
    obtain ⟨_, cv0, s3, _, h3, h4⟩ := run_bind_ok_inv hr2
    have hm3 := (keeps_opdEval_any fr.env c (opdL4_of_opdL c hco)
      o _ _ _ s3 rfl rfl h3).2.1
    obtain ⟨_, cv, s4, _, h5, h6⟩ := run_bind_ok_inv h4
    have hm4 : s4.mem = s3.mem := (mkeeps_asCond w _ cv0).run h5
    obtain ⟨_, cf, s5, _, h7, h8⟩ := run_bind_ok_inv h6
    rw [run_pure] at h8; cases h8
    have hjj : Equiv.Corr.jumpL4 (((cs.find? (·.1 == cv)).map (·.2)).getD jd) = true := by
      cases hf : cs.find? (·.1 == cv) with
      | none => simpa using hjd
      | some p => simpa using List.all_eq_true.mp hcs p (List.mem_of_find?_eq_some hf)
    have hm5 := mem_takeJump_any hjj h7
    rw [hm5, hm4, hm3]; exact memGlobKeep_refl _
  · exact absurd hr2 (by simp [ub, SemM.run_throw])

/-- **The `ret` arm**: the operand and the plain return attributes keep the memory, and `leave`
is `popFrame` (`leave_ret_ok`), which ends only the top frame's own blocks
(`memGlobKeep_popFrame`). -/
theorem globFnStepRetCase : GlobFnStepRetCase := by
  intro m f args o hset fr st s hx hW hP l y s' hrun
  letI : Who := Who.main
  have hm := UBFreeOracleIndepAReachInit.inF4L_of_setting hset
  unfold fnStep at hrun
  obtain ⟨_, fn, s1, _, h1, hr1⟩ := run_bind_ok_inv hrun
  obtain ⟨hfe, rfl⟩ := UBFreeOracleIndepAFnStep.func?_run h1
  obtain ⟨_, b, s2, l2, h2, hr2⟩ := run_bind_ok_inv hr1
  obtain ⟨hb, rfl⟩ := UBFreeOracleIndepAFnStep.block?_run h2
  clear hrun hr1 h1 h2
  have hfn : fn ∈ m.funcs := Array.mem_of_getElem? hfe
  obtain ⟨-, hterm⟩ := blockL4_of hm hfn (Array.mem_of_getElem? hb)
  obtain ⟨hpa, hra, -⟩ := attrs_of hm hfn
  obtain ⟨hi, v, ht⟩ := hP fn b hfe hb
  rw [hi] at hr2
  dsimp only at hr2
  rw [ht] at hr2 hterm
  cases v with
  | none =>
    dsimp only at hr2
    exact memGlobKeep_popFrame (leave_ret_ok (varargs_of hm hfn) hpa hra hr2).2
  | some op =>
    dsimp only at hr2
    obtain ⟨_, v0, s3, _, h3, h4⟩ := run_bind_ok_inv hr2
    have hm3 := (keeps_opdEval_any fr.env op hterm o _ _ _ s3
      rfl rfl h3).2.1
    obtain ⟨_, v, s4, _, h5, h6⟩ := run_bind_ok_inv h4
    rw [hra, checkAttrs_empty] at h5
    have hm4 : s4.mem = s3.mem := (UBFreeOracleIndepAReachResume.mfix_applyPoison v0).run h5
    have hp := (leave_ret_ok (varargs_of hm hfn) hpa hra h6).2
    rw [hm4, hm3] at hp
    exact memGlobKeep_popFrame hp

/-- **`GlobMemStep` for the load and op arms**: `globMemStep_of_rest` with
the jump and `ret` arms discharged here. -/
theorem globMemStep_of_loadOp (hL : GlobFnStepLoadCase) (hO : GlobFnStepOpCase) : GlobMemStep :=
  globMemStep_of_rest hL hO globFnStepJumpCase globFnStepRetCase

/-! ## Rule 6 -/

/-- Instance: the `ret` of a frame that owns nothing (`popFrame` of `Mem.empty.pushFrame`) keeps
`MemGlobKeep`, with block 0 live and unowned before. -/
theorem memGlobKeep_ret_empty : ∃ mm', Mem.empty.pushFrame.popFrame = .ok mm' ∧
    MemGlobKeep Mem.empty.pushFrame mm' ∧ BlkLive mm' 0 := by
  refine ⟨_, rfl, memGlobKeep_popFrame rfl, ?_⟩
  exact (memGlobKeep_popFrame (mm := Mem.empty.pushFrame) rfl 0
    (memGlobKeep_pushFrame_empty.2.1) memGlobKeep_pushFrame_empty.2.2).1

/-- Mutation: ending a block the popped frame does not own (block 0 of `Mem.empty`, live and in
no frame) is not `MemGlobKeep`. `popFrame` ends only `fr.blks`, which is what the `ret` arm
relies on. -/
theorem not_memGlobKeep_endAll_unowned : ¬ MemGlobKeep Mem.empty (Mem.empty.endAll [0]) := by
  have e : Mem.empty.endAll [0] = Mem.empty.setLive 0 .dead := rfl
  rw [e]; exact not_memGlobKeep_dead

end Equiv.Whole.UBFreeOracleIndepAAux
