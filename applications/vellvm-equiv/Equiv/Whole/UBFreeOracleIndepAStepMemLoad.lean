import Equiv.Whole.UBFreeOracleIndepAStepMemSelf
import Equiv.Whole.Defs

/-!
# Oracle independence (A): the `load` case, frame-level tools

Tools for `LoadCaseH` (and `StoreCaseH`):

* `fnStep_inst_eq`: at an instruction that is neither a call nor an `alloca`, `fnStep` is the
  generic arm (`checkInstEffect`, `Inst.exec`, `checkCasWrite`, `poisonInits`, `nosyncLate`).
* `fnSim_of_RSI`: an `RSI I Eq` self-simulation of `fnStep` gives `FnSim` from two states that
  satisfy `I`, at a `LibOk` oracle (whose environment answers are `Orc.zero`'s).

**Status: statements and proofs**, with no `sorry`. `LoadCaseH` itself is open.
-/

namespace Equiv.Whole.UBFreeOracleIndepAStepMem
open LLVM2Lean FVM LLVM2Lean.IR FVM.SemM
open Equiv.Whole Equiv.Whole.UBFreeOracleIndepB
set_option autoImplicit false

/-- **The generic arm of `fnStep`** at an instruction that is not a call or an `alloca`. -/
theorem fnStep_inst_eq {m : Module} {fr : FnFrame} {fn : Func} {b : Block} {i : Inst}
    (hf : m.funcs[fr.fn]? = some fn) (hb : fn.blocks[fr.blk]? = some b)
    (hi : b.insts[fr.pc]? = some i) (hc : ∀ c, i ≠ .call c)
    (ha : ∀ t cw count align sd, i ≠ .alloca t cw count align sd) :
    (haveI : Who := Who.main; (fnStep {} m fr : M StepRes)) =
      (haveI : Who := Who.main; (do
        let (ur, pz) ← checkInstEffect fr.env i
        let v ← i.exec fr.env ur ({} : SemCfg).fp (i.i2pSlice fn fr.blk) m.target
        checkCasWrite fr.env i v
        poisonInits pz
        nosyncLate m i
        return .inl (.fn { fr with pc := fr.pc + 1, env := fr.env.push v }) : M StepRes)) := by
  cases i with
  | call c => exact absurd rfl (hc c)
  | alloca t cw count align sd => exact absurd rfl (ha t cw count align sd)
  | _ => simp only [fnStep, Module.func?, hf, pure_bind, Func.block?, hb, hi]


/-- **`FnSim` from an invariant self-simulation of `fnStep`.** -/
theorem fnSim_of_RSI {m : Module} {file : String} {fr : FnFrame} {o : Orc} {s s' : St}
    {I : St → Prop}
    (h : RSI I Eq (haveI : Who := Who.main; (fnStep {} m fr : M StepRes))
      (haveI : Who := Who.main; (fnStep {} m fr : M StepRes)))
    (ho : LibOk m file o) (hI : I s) (hI' : I s') (hs : StRen s s') : FnSim m fr o s s' := by
  intro l r t hr
  have he : o.env = Orc.zero.env := funext fun n => ho.2 n
  rcases h.toRS o Orc.zero s s' l r t he hI hI' hs hr with h1 | h1 | h1
  · exact .inl h1
  · exact .inr (.inl h1)
  · exact .inr (.inr h1)

end Equiv.Whole.UBFreeOracleIndepAStepMem
