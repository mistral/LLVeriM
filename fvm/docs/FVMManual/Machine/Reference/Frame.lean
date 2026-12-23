import VersoManual
import FVM.Core
import Std.Tactic.Do

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

set_option pp.rawOnError true
-- The repository wraps Lean at 100 columns; Verso warns from 60 by default.
set_option verso.code.warnLineLength 100

#doc (Manual) "`FVM.Core.Machine.Frame`" =>
%%%
tag := "machine-layer-fvmmachineframe"
%%%

Frame semantics, the big step, the machine, and their equality. The equality and the theorems
built on it need {name}`LawfulMonad`, {name Lean.Order.CCPO}`CCPO`,
{name Lean.Order.MonoBind}`MonoBind` and {name}`FVM.BindAdm`; {name}`FVM.runM_le_denM` and
{name}`FVM.denM_fix` need no {name}`FVM.BindAdm`.

- {name}`FVM.FrameSem` `m C Fr R`: the structure with fields {name FVM.FrameSem.init}`init`,
  {name FVM.FrameSem.fstep}`fstep` and {name FVM.FrameSem.resume}`resume`.
- {name}`FVM.bigK` `F call` and {name}`FVM.bigStep` `F call fr := F.fstep fr >>= bigK F call`: the
  big-step frame step. {name}`FVM.bigStep_mono`, and {name}`FVM.monotone_bigStep`, registered for
  `partial_fixpoint`.
- {name}`FVM.callBig` `F c`: `F.init c >>= fun fr => iter (bigStep F (callBig F)) fr`, by
  `partial_fixpoint`. {name}`FVM.callBig_unfold` unfolds it; {name}`FVM.callBig_induct` is its
  fixpoint induction with the frame loop written through {name}`FVM.bigStep`, and
  {name}`FVM.callBig_induct_le` the same induction whose step also has the approximation below
  {name}`FVM.callBig`.
- {name}`FVM.MState` `C Fr R`, with constructors {name FVM.MState.call}`call`,
  {name FVM.MState.exec}`exec` and {name FVM.MState.ret}`ret`, and {name}`FVM.MState.depth`.
- {name}`FVM.mstep` `F s`: one machine step, with the transitions {name}`FVM.execK` and
  {name}`FVM.retK`, and `@[simp]` equations per configuration ({name}`FVM.mstep_call`,
  {name}`FVM.mstep_exec`, {name}`FVM.mstep_ret_nil`, {name}`FVM.mstep_ret_cons`).
- {name}`FVM.mstep_depth`: a step is a computation followed by a pure transition that changes the
  depth by at most one. In {name}`FVM.mstep`, that computation is at most one primitive.
- {name}`FVM.mstep_of`: a property of computations that `<$>` and {name Pure.pure}`pure` keep
  holds of every machine step once it holds of the three primitives. It is provisional
  ({ref "effects-layer-keeping-an-invariant"}[Keeping an invariant]).
- {name}`FVM.runM` `F := iter (mstep F)`, with {name}`FVM.runM_unfold`; {name}`FVM.resumeM`
  `F st r := runM F (.ret r st)`.
- {name}`FVM.contBig` `F susp r`, {name}`FVM.resumeBig` `F st r` and {name}`FVM.denM` `F s`: the
  big-step meanings of a suspended frame, a stack and a configuration.
- {name}`FVM.runM_eq_denM`, in two halves. {name}`FVM.runM_le_denM` follows from the least-fixpoint
  property ({name}`FVM.denM_fix`: {name}`FVM.denM` is a fixpoint of the machine's body).
  {name}`FVM.denM_le_runM` follows by fixpoint induction, through {name}`FVM.callBig_le_runM`
  (outer, on {name}`FVM.callBig`), {name}`FVM.iter_bigStep_le_runM` (inner, on the frame loop) and
  {name}`FVM.resumeBig_le_resumeM`. The outer property uses the machine itself as the continuation.
- Corollaries: {name}`FVM.resumeM_eq_resumeBig`; {name}`FVM.runM_call`,
  `runM F (.call c st) = callBig F c >>= resumeM F st`; {name}`FVM.runM_call_nil`,
  `runM F (.call c []) = callBig F c`; {name}`FVM.runM_call_cons`; {name}`FVM.runM_exec` and
  {name}`FVM.runM_exec_nil` (a running frame is its activation's frame loop, then the stack);
  {name}`FVM.runM_ret_nil` (`@[simp]`).

Tests: `FVM.Tests.Core.Machine.Frame` instantiates the main theorems, and checks by evaluation, in
three monads, that the machine and the big step agree; `FVM.Tests.Core.Machine.Contracts` proves a
contract by {name}`FVM.callBig_induct_le`.

{docstring FVM.FrameSem}

{docstring FVM.bigK}

{docstring FVM.bigStep}

{docstring FVM.callBig}

{docstring FVM.MState}

{docstring FVM.MState.depth}

{docstring FVM.mstep}

{docstring FVM.mstep_depth}

{docstring FVM.runM}

{docstring FVM.runM_unfold}

{docstring FVM.resumeM}

{docstring FVM.contBig}

{docstring FVM.resumeBig}

{docstring FVM.denM}

{docstring FVM.runM_eq_denM}

{docstring FVM.iter_induct_kont}

{docstring FVM.callBig_induct_le}
