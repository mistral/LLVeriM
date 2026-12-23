import Equiv.Whole.StartLinkNoVaArms
import Equiv.Whole.StartLinkNoVaCall
import Equiv.Whole.StartLinkHideFrame

/-!
# `StartActNoVa_stmt`: the linked start activation has no `va_start` area

The statement is
`StartLinkHideFrame.StartActNoVa_stmt`.

Route: the invariant `PV s = PF s && NoVa s.acts` (every live activation has `va = none`) holds at
every linked `ReachL` configuration (`pv_reachLm_of`: `Arms lm PV FrameInv.free` and
`PlainActsWalk.reachL_arms`); the last activation is one of them (`noVa_getLast`). The only writer
of `Act.va` is `va_start`, which `CallPlain.intr` (memcpy/memmove/memset, from `InF4`/`CorrP`)
and the start function's body rule out. Nothing beyond `Hyp` (`inF4`, `corr`, `link`) is used.

`startActNoVa_of` takes the call arm and the `envStep` arm as arguments; `startActNoVa_of_env`
plugs in the call arm (`keepsPV_fnStep_call_main`, StartLinkNoVaCall). The closed theorem
`startActNoVa : StartActNoVa_stmt` is in StartLinkNoVaEnv (`startActNoVa_of_env keepsPV_envStep_lm`),
so both arguments are discharged there and are not premises of anything. no `sorry`.
-/

open LLVM2Lean FVM LLVM2Lean.IR

set_option autoImplicit false

namespace Equiv.Whole.StartLinkNoVa

open Equiv.Ops
open Equiv.Whole.ArgvStrEq (CallPlain)
open Equiv.Whole.StartLinkStepEnv (Hyp oL)

/-- `StartActNoVa_stmt` from the call arm and the `envStep` arm at the linked module. -/
theorem startActNoVa_of
    (hCall : ∀ {m : Module} {fr : FnFrame} {fn : Func} {b : Block} {c : Call},
      m.funcs[fr.fn]? = some fn → fn.blocks[fr.blk]? = some b →
      b.insts[fr.pc]? = some (.call c) → CallPlain c →
      (letI : Who := Who.main; KeepsPV (IR.fnStep (H := Mem) {} m fr : M StepRes)))
    (hE : ∀ {p : Equiv.Fragment.Prog} {m lm : Module}, Equiv.Fragment.InF4 p →
      Equiv.Corr.CorrP p m → Start.link m = .ok lm → ∀ e : EnvFrame, e.attrs.mem = {} →
      (letI : Who := Who.main; KeepsPV (IR.envStep (H := Mem) {} lm e : M StepRes))) :
    StartLinkHideFrame.StartActNoVa_stmt := by
  intro p m lm file f args o h xL hx
  exact noVa_getLast (noVa_of_PV
    (pv_reachLm_of h.inF4 h.corr h.link hCall (hE h.inF4 h.corr h.link) hx))

/-- `StartActNoVa_stmt` from the `envStep` arm alone (the call arm is
`keepsPV_fnStep_call_main`). -/
theorem startActNoVa_of_env
    (hE : ∀ {p : Equiv.Fragment.Prog} {m lm : Module}, Equiv.Fragment.InF4 p →
      Equiv.Corr.CorrP p m → Start.link m = .ok lm → ∀ e : EnvFrame, e.attrs.mem = {} →
      (letI : Who := Who.main; KeepsPV (IR.envStep (H := Mem) {} lm e : M StepRes))) :
    StartLinkHideFrame.StartActNoVa_stmt :=
  startActNoVa_of keepsPV_fnStep_call_main hE

end Equiv.Whole.StartLinkNoVa
