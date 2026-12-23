import Equiv.Whole.StartLinkX1

/-!
# `StartActPlain_stmt` and `accessFreeL_stmt`: the linked run's activations

Two statements are proved together, as **one**
induction on the linked run
`ReachL lm (Start.startFn lm) (pure []) (oL m lm file o)` (`oL = withStart (startOf m lm file) o`):

* `StartLinkStepEnvKit.StartActPlain_stmt`. The last
  activation, `xL.2.acts.getLast?`, is plain (`PlainActs [a]`: no parameter shadows, no external
  limits, kinds-free) and has `nofree = false`. `getLast?` is the start function's activation
  `sa` (`StRen.acts`). The statement is **vacuous before the start function's entry**: the set-up
  and the initial `.call` have `acts = []`. It is also vacuous **after its pop**: the start
  function's `ret` leaves `acts = []` again.
* `StartLinkStepMem.accessFreeL_stmt`: every reached linked configuration is on the fast path
  (`StG.accessFree`).

**Route.** The module-generic `accessFree ∧ PlainActs` walk (`PlainActsWalk`, `PlainActsF4`) is
instantiated at `lm`:
* `m`'s functions and declarations use `linkExt`;
* the start function's own steps use `startFunc` (calls of the start built-ins, stores, the call
  of `main`, `ret`);
* the `.start op` built-ins have their own `envStep` arm.

The last-activation conjunct (`lastNF`) is carried alongside. It is not a fact about every
activation, because `m`'s inert attributes allow `nofree`.

## Non-vacuity witness

`x1_actPlainAFL`, checked by `#guard`, runs the linked run of `x1.ll` (StartLinkX1: `x1M`, at the
`LibOk` oracle `x1o`, file `"x1"`) to its end, one configuration per machine step (15 of them). At
**every** configuration it checks that `accessFree = true` and that the last activation, when there
is one, is plain with `nofree = false`. It also checks that:
* the run ends;
* the start activation `sa` is live at at least two thirds of the configurations (11 of 15), so
  the conjunct is not vacuous there;
* some configuration has `main`'s activation on top of `sa` (two activations), so `getLast?` is
  checked below a pushed activation and not only on a singleton stack.

The run covers the start function's entry (`sa` pushed), the call of `main`, `main`'s `alloca`s,
stores and load (the link adds the errno object, since `x1.ll` declares `malloc`), `main`'s return
to `sa`, and `sa`'s pop, after which `acts = []` (the vacuous tail).

x1's `main` takes no parameter, so its start function calls no start built-in. A second witness,
`mf_actPlainAFL`, covers those calls. It runs the linked run of
`argc_malloc_free.ll` (`main(argc, argv)` calls `malloc`, stores, calls `free`) at `Orc.zero`
(`LibOk` by `libOk_zero`), 26 configurations, and makes the same checks. Its start function calls
the `argc` and `argv` built-ins on `sa`, and `main` calls `malloc` and `free` above `sa`. Neither
kind of call pushes an activation: `acts` stays at 1, then at 2.

## Status

Witness checked.
-/

open LLVM2Lean LLVM2Lean.IR FVM
open Equiv.Whole.StartLink (withStart startOf)

namespace Equiv.Whole.StartLinkActPlainAFL

set_option autoImplicit false

/-! ## The witness -/

/-- A last activation as `StartActPlain_stmt` wants it: plain and not `nofree`. -/
def lastActOkB (a : Act) : Bool :=
  a.params.isEmpty && a.ext.isNone && a.kindsFree && !a.nofree

/-- The two conclusions at one configuration. -/
def cfgOkB (x : MCfg) : Bool :=
  x.2.accessFree && x.2.acts.getLast?.all lastActOkB

/-- The configurations of a run from `x`, for at most `n` steps (`LibOkExact.stepL`), and whether
it ended within them (no continuing step). -/
def trace (m : Module) (o : Orc) : Nat → MCfg → List MCfg × Bool
  | 0, x => ([x], false)
  | n + 1, x => match LibOkExact.stepL m o x with
    | some x' => let (xs, e) := trace m o n x'; (x :: xs, e)
    | none => ([x], true)

/-- The linked run of `m` (with `lm` its link) at `withStart (startOf m lm file) o`, from the
start configuration (`LibOkExact.startCfg`, the `start` case of `ReachL`). -/
def linkedTrace (fuel : Nat) (m lm : Module) (file : String) (o : Orc) : List MCfg × Bool :=
  haveI : Who := Who.main
  match LibOkExact.startCfg lm (Start.startFn lm) (pure []) (withStart (startOf m lm file) o) with
  | some x => trace lm (withStart (startOf m lm file) o) fuel x
  | none => ([], false)

/-- **The witness on x1's linked run**: the run ends, and both conclusions hold at each of its
configurations. The start activation is live at two thirds of them at least (the conjunct is not
vacuous), and `main`'s activation is on top of it at one of them at least. -/
def x1_actPlainAFL : Bool :=
  match Start.link StartLinkX1.x1M with
  | .ok lm =>
    let (xs, ended) := linkedTrace 2000 StartLinkX1.x1M lm "x1" StartLinkX1.x1o
    ended && xs.all cfgOkB &&
      decide (2 * xs.length ≤ 3 * (xs.filter fun (x : MCfg) => !x.2.acts.isEmpty).length) &&
      xs.any (fun (x : MCfg) => decide (2 ≤ x.2.acts.length))
  | .error _ => false
#guard x1_actPlainAFL

/-- `argc_malloc_free.ll` (ArgvStrAccEnvExamples' `mMF`; in F6 and in CorrP there). -/
def mfM : Module := ll_file% "docs/hypotheses/argc-drop-chain-pin-decl/argc_malloc_free.ll"

/-- **The witness on `argc_malloc_free.ll`'s linked run**, at `Orc.zero`. It makes the same checks
as `x1_actPlainAFL`. The start function calls the `argc` and `argv` built-ins. -/
def mf_actPlainAFL : Bool :=
  match Start.link mfM with
  | .ok lm =>
    let (xs, ended) := linkedTrace 2000 mfM lm "mf" FVM.Orc.zero
    ended && xs.all cfgOkB &&
      decide (2 * xs.length ≤ 3 * (xs.filter fun (x : MCfg) => !x.2.acts.isEmpty).length) &&
      xs.any (fun (x : MCfg) => decide (2 ≤ x.2.acts.length)) &&
      decide (Start.startOps mfM ((mfM.funcs.find? (·.name == "main")).getD default) = [.argc, .argv])
  | .error _ => false
#guard mf_actPlainAFL

end Equiv.Whole.StartLinkActPlainAFL
