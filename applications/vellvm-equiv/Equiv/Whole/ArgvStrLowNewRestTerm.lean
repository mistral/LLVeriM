import Equiv.Whole.ArgvStrLowNewRestSeam
import Equiv.Whole.ArgvStrAvoidTerm
import Equiv.Whole.UBFreeF4ConverseWalkInstr

/-!
# Rest arm: the terminator class

`sizeTermArm : SizeTermArmStmt` (the seam `ArgvStrLowNewRestSeam`): `fnStep` past the last
instruction of a block of a module of the setting (`InF6`, `CorrP`), from a well-formed memory,
ends with no more blocks than it started with.

The terminator is one `CorrP` relates (`TermRel`, read off `Scope.of_corrWith` and the block's
`BlockRel`, the first lines of `ArgvStrAvoidTerm.termRel_of_strCtx`), so it is `ret`, `ret void`,
`br`, `condBr`, `switch` or `unreachable`; `resume`, `indirectbr`, `invoke` and the rest have no
`TermRel` case.

* `br`/`condBr`/`switch`: the operand's evaluation, `asCond` and `takeJump` keep the view of the
  memory (LLVM2Lean's `viewK_opdEval`, `viewK_asCond`, `viewK_takeJump`), so they keep the block
  count (`view_run`, through `SzWalk.SzK.of_view`); `Mem.Wf` is the view's precondition.
* `ret`: the operand's evaluation keeps the view, `checkAttrs` at the empty return attributes is
  `applyPoison {}`, which keeps the memory (`mfix_applyPoison`), and `leave` pops the frame
  (`leave_ret_ok`, at a function with no parameter or return attributes that is not variadic), which
  keeps the count (`size_popFrame`).
* `unreachable`: UB, no returning run.

Port of `UBFreeOracleIndepAEnvAvoidStep.fnStepTermCase`'s memory part, with `CorrP`'s `TermRel`
in place of `termL4`, as `ArgvStrAvoidTerm.termCase` does. Nothing is assumed: no `axiom`, no
`sorry`.
-/

open LLVM2Lean FVM LLVM2Lean.IR LLVM2Lean.IR.CallKept

set_option autoImplicit false

namespace Equiv.Whole.ArgvStrEq

section
variable [Who]

/-- **A run of a view-keeping step** (`ViewK`) from a well-formed memory returns a well-formed
memory with no more blocks (`SzWalk.SzK.of_view`). -/
theorem view_run {α : Type} {x : M α} (hx : ViewK α x) {o : Orc} {s s' : St} {l : List Event}
    {a : α} (hw : s.mem.Wf) (h : x.run o s = .ret l (.ok a, s')) :
    s'.mem.Wf ∧ s'.mem.blocks.size ≤ s.mem.blocks.size := by
  have k := (Equiv.Whole.UBFreeF4Converse4.SzWalk.SzK.of_view hx s.mem.blocks.size).run (o := o)
    (s := s) ⟨hw, Nat.le_refl _⟩
  rw [h] at k
  exact k

end

/-- The terminator of a block of a defined function of a module related by `CorrP` is one
`TermRel` relates (`ArgvStrAvoidTerm.termRel_of_strCtx`'s first lines, from `CorrP` alone). -/
theorem termRel_of_corrP {p : Equiv.Fragment.Prog} {m : Module} (hc : Equiv.Corr.CorrP p m)
    {g : FnId} {fn : Func} (hg : m.funcs[g]? = some fn) {l : Nat} {b : Block}
    (hb : fn.blocks[l]? = some b) :
    ∃ bs w sc src vt, Equiv.Corr.TermRel m bs w sc src fn.ty.ret vt b.term := by
  obtain ⟨⟨ws, hCW⟩, -⟩ := hc
  obtain ⟨d, w, -, -, hR, -⟩ := Equiv.Whole.Scope.of_corrWith hCW hg
  obtain ⟨bid, vb, -, -, hB⟩ := hR.blocks l b hb
  obtain ⟨sc0, -, -, -, -, -, hT⟩ := hB
  exact ⟨_, _, _, _, _, hT⟩

/-- **The terminator class** (proved): `fnStep` past the last instruction adds no block. -/
theorem sizeTermArm : SizeTermArmStmt := by
  intro p m hp hc fr fn b hfn hb hi o s s' l y hw hrun
  letI : Who := Who.main
  unfold fnStep at hrun
  obtain ⟨_, fn', s1, _, h1, hr1⟩ := run_bind_ok_inv hrun
  obtain ⟨hfe, e1⟩ := UBFreeOracleIndepAFnStep.func?_run h1
  rw [hfn] at hfe; cases hfe
  obtain ⟨_, b', s2, _, h2, hr2⟩ := run_bind_ok_inv hr1
  obtain ⟨hbe, e2⟩ := UBFreeOracleIndepAFnStep.block?_run h2
  rw [hb] at hbe; cases hbe
  rw [e2, e1] at hr2
  rw [hi] at hr2
  simp only at hr2
  obtain ⟨hpa, hra, hva⟩ := fnFacts_of_corrP hp hc hfn
  obtain ⟨bs, w, sc, src, vt, hT⟩ := termRel_of_corrP hc hfn hb
  generalize b.term = t at hT hr2
  cases hT with
  | ret _ _ =>
    obtain ⟨_, v0, s3, _, h3, h4⟩ := run_bind_ok_inv hr2
    obtain ⟨-, hs3⟩ := view_run viewK_opdEval hw h3
    obtain ⟨_, v, s4, _, h5, h6⟩ := run_bind_ok_inv h4
    rw [hra, UBFreeOracleIndepAFnStep.checkAttrs_empty] at h5
    have hm4 : s4.mem = s3.mem := (mfix_applyPoison v0).run h5
    obtain ⟨-, hpf⟩ := UBFreeOracleIndepAFnStep.leave_ret_ok hva hpa hra h6
    rw [UBFreeOracleIndepAEnvAvoid.size_popFrame hpf, hm4]
    exact hs3
  | retVoid _ =>
    obtain ⟨-, hpf⟩ := UBFreeOracleIndepAFnStep.leave_ret_ok hva hpa hra hr2
    rw [UBFreeOracleIndepAEnvAvoid.size_popFrame hpf]
    exact Nat.le_refl _
  | condBr _ _ _ =>
    obtain ⟨_, cv0, s3, _, h3, h4⟩ := run_bind_ok_inv hr2
    obtain ⟨hw3, hs3⟩ := view_run viewK_opdEval hw h3
    obtain ⟨_, cv, s4, _, h5, h6⟩ := run_bind_ok_inv h4
    obtain ⟨hw4, hs4⟩ := view_run viewK_asCond hw3 h5
    obtain ⟨_, cf, s5, _, h7, h8⟩ := run_bind_ok_inv h6
    obtain ⟨-, hs5⟩ := view_run viewK_takeJump hw4 h7
    rw [SemM.run_pure] at h8; cases h8
    exact Nat.le_trans hs5 (Nat.le_trans hs4 hs3)
  | br _ =>
    obtain ⟨_, cf, s3, _, h3, h4⟩ := run_bind_ok_inv hr2
    obtain ⟨-, hs3⟩ := view_run viewK_takeJump hw h3
    rw [SemM.run_pure] at h4; cases h4
    exact hs3
  | switch _ _ _ =>
    obtain ⟨_, cv0, s3, _, h3, h4⟩ := run_bind_ok_inv hr2
    obtain ⟨hw3, hs3⟩ := view_run viewK_opdEval hw h3
    obtain ⟨_, cv, s4, _, h5, h6⟩ := run_bind_ok_inv h4
    obtain ⟨hw4, hs4⟩ := view_run viewK_asCond hw3 h5
    obtain ⟨_, cf, s5, _, h7, h8⟩ := run_bind_ok_inv h6
    obtain ⟨-, hs5⟩ := view_run viewK_takeJump hw4 h7
    rw [SemM.run_pure] at h8; cases h8
    exact Nat.le_trans hs5 (Nat.le_trans hs4 hs3)
  | unreachable => exact absurd hr2 (by simp [ub, SemM.run_throw])

end Equiv.Whole.ArgvStrEq
