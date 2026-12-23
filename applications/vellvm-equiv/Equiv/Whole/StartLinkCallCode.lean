import Equiv.Whole.StartLinkStepCall
import Equiv.Whole.StartLinkByteReadReach
import Equiv.Whole.UBFreeOracleIndepAFnStepRetPlaced
import Equiv.Whole.UBFreeOracleIndepAFnStepRetEnv

/-!
# A4a of `stepSim_stmt .call`: the callee of a reached call exists

This file proves `callCodeReach_stmt` (A4a), exactly as stated in `StartLinkStepCall.lean`.
It adds no premise and changes no statement.

**Route.** The callee fact is already part of the machine-stack invariant of checker soundness,
transported along `ReachL` by `UBFreeOracleIndepAFnStepRetPlaced.machOk_of_reach`. At a
`.call ct st` configuration, `MachOk` gives `Pre m g ct s` (`Sound/Frame.lean`), whose second
conjunct is `ct.ArgsOk m` (`Sound/Invariant.lean`). `CallTarget.ArgsOk` names a defined function
of `m` at `.fn g`, a declaration of `m` at `.decl d`, and nothing at a block address. Those are the
three disjuncts of `CallCodeReach`.

**Inputs, all proved.**
* `machOk_of_reach` (InSetting + `FrameStepsW {} m`), at the unlinked oracle `oU = o`;
* `UBFreeOracleIndepAFnStepRetEnv.frameSteps_setting : FrameStepsSettingStmt`;
* `StartLinkByteReadReach.inSetting_of_hyp` (`Hyp` + premise (h) `ArgcFileOk`).

Standard axioms only.
-/

open LLVM2Lean LLVM2Lean.IR FVM
open Equiv.Whole.UBFreeOracleIndepAFnStepRetPlaced

namespace Equiv.Whole.StartLinkCallCode
set_option autoImplicit false

/-- **The callee of a `MachOk` call configuration exists in `m`**: `Pre`'s `ArgsOk`. -/
theorem callCode_of_machOk {m : Module} {c₀ ct : CallTarget} {st : List CallFrame} {s : St}
    (h : MachOk m c₀ (.call ct st) s) :
    (∃ g fn, ct.code = .fn g ∧ m.funcs[g]? = some fn) ∨
      (∃ d dc, ct.code = .decl d ∧ m.decls[d]? = some dc) ∨ ∃ g l, ct.code = .block g l := by
  obtain ⟨_, _, _, hA⟩ := h
  unfold CallTarget.ArgsOk at hA
  revert hA
  cases hc : ct.code with
  | fn g => intro ⟨fn, hfn, _⟩; exact .inl ⟨g, fn, rfl, hfn⟩
  | decl d => intro ⟨dc, hdc, _⟩; exact .inr (.inl ⟨d, dc, rfl, hdc⟩)
  | block g l => intro _; exact .inr (.inr ⟨g, l, rfl⟩)

/-- **A4a**: `callCodeReach_stmt` (StartLinkStepCall), proved. -/
theorem callCodeReach : StartLinkStepCall.callCodeReach_stmt := by
  intro p m lm file f args o h hAc xU ct st hr hx
  have hC := StartLinkByteReadReach.inSetting_of_hyp h hAc
  obtain ⟨c₀, hM⟩ := machOk_of_reach hC
    (UBFreeOracleIndepAFnStepRetEnv.frameSteps_setting m f args o hC) hr
  obtain ⟨mc, s⟩ := xU
  simp only at hx
  subst hx
  exact callCode_of_machOk hM

end Equiv.Whole.StartLinkCallCode
