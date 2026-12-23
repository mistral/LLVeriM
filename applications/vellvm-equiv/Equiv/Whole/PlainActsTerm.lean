import Equiv.Whole.PlainActsOpd
import Equiv.Whole.ArgvStrAccessFreeTerm
import Equiv.Ops.PlainActsF4Leaves

/-!
# `PlainActs`: the terminator arm

The `KeepsPF` twin of `ArgvStrAccessFreeTerm.keepsFree_fnStep_term`: past a block's last
instruction, under `TermPlain` (`termPlain_of_corrP`), the terminator keeps `PF`. The jumps
evaluate plain operands and look up a block (`keepsPF_takeJump`), the conditions are `Fixes afProj`
(`fixes_asCond`), the return checks `Fixes StG.nonHeap` (`fixes_checkAttrs`), and a `ret` runs
`leave`, which writes the activations (`keepsPF_leave`, `PlainActsF4Leaves`).
-/

open LLVM2Lean FVM LLVM2Lean.IR

set_option autoImplicit false

namespace Equiv.Whole.PlainActs

open Equiv.Ops (KeepsPF PF afProj keepsPF_nh keepsPF_leave)
open Equiv.Whole.ArgvStrEq

section Pieces
variable [Who]

omit [Who] in
theorem keepsPF_block? (fn : Func) (l : Label) : KeepsPF (fn.block? l : M Block) := by
  unfold Func.block?; split
  · exact FixesFrom.of_fixes (Fixes.pure' _)
  · exact FixesFrom.of_fixes (Fixes.throwThe' _)

theorem keepsPF_takeJump (fn : Func) (fr : FnFrame) (ρ : Env) (j : Jump) (hj : JumpPlain j) :
    KeepsPF (takeJump fn fr ρ [] [] j : M CallFrame) := by
  unfold takeJump
  refine FixesFrom.bind (keepsPF_block? _ _) fun _ => ?_
  refine FixesFrom.bind (keepsPF_opdEvalList _ hj) fun _ => ?_
  exact FixesFrom.of_fixes (Fixes.pure' _)

end Pieces

section Arm
variable [Who]

/-- **The terminator arm of `PFArms.fnStep`** under `TermPlain`. -/
theorem keepsPF_fnStep_term {m : Module} {fr : FnFrame} {fn : Func} {b : Block}
    (hfn : m.funcs[fr.fn]? = some fn) (hb : fn.blocks[fr.blk]? = some b)
    (hi : b.insts[fr.pc]? = none) (hT : TermPlain b.term) :
    KeepsPF (IR.fnStep (H := Mem) {} m fr : M StepRes) := by
  simp only [IR.fnStep, Module.func?, hfn, Func.block?, hb, pure_bind, hi]
  generalize b.term = t at hT ⊢
  cases t with
  | br j =>
    exact FixesFrom.bind (keepsPF_takeJump _ _ _ j hT) fun _ =>
      FixesFrom.of_fixes (Fixes.pure' _)
  | condBr c t e =>
    refine FixesFrom.bind (keepsPF_opdEval _ hT.1) fun _ => ?_
    refine FixesFrom.bind (Equiv.Ops.KeepsPF.of_afProj (fixes_asCond _ _ _)) fun cv => ?_
    refine FixesFrom.bind (keepsPF_takeJump _ _ _ _ ?_) fun _ =>
      FixesFrom.of_fixes (Fixes.pure' _)
    split
    · exact hT.2.1
    · exact hT.2.2
  | switch w c d cs =>
    refine FixesFrom.bind (keepsPF_opdEval _ hT.1) fun _ => ?_
    refine FixesFrom.bind (Equiv.Ops.KeepsPF.of_afProj (fixes_asCond _ _ _)) fun cv => ?_
    exact FixesFrom.bind (keepsPF_takeJump _ _ _ _ (jumpPlain_switch hT.2.1 hT.2.2)) fun _ =>
      FixesFrom.of_fixes (Fixes.pure' _)
  | ret o =>
    cases o with
    | none => exact keepsPF_leave _ _ _
    | some o =>
      refine FixesFrom.bind (keepsPF_opdEval _ hT) fun _ => ?_
      refine FixesFrom.bind (keepsPF_nh (fixes_checkAttrs _ _ _)) fun _ => ?_
      exact keepsPF_leave _ _ _
  | unreachable => exact keepsPF_nh (fixes_ub _)
  | _ => exact hT.elim

end Arm

/-- **The terminator arm of `PFArms.fnStep`** at a module in `CorrP`. -/
theorem keepsPF_fnStep_term_corrP {p : Equiv.Fragment.Prog} {m : Module}
    (hc : Equiv.Corr.CorrP p m)
    {fr : FnFrame} {fn : Func} {b : Block}
    (hfn : m.funcs[fr.fn]? = some fn) (hb : fn.blocks[fr.blk]? = some b)
    (hi : b.insts[fr.pc]? = none) :
    (letI : Who := Who.main; KeepsPF (IR.fnStep (H := Mem) {} m fr : M StepRes)) :=
  letI : Who := Who.main
  keepsPF_fnStep_term hfn hb hi (termPlain_of_corrP hc hfn hb)

end Equiv.Whole.PlainActs
