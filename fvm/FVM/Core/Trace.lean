import FVM.Core.Trace.Step
import FVM.Core.Trace.StepActivation
import FVM.Core.Trace.StepQuietProgress
import FVM.Core.Trace.StepTermination
import FVM.Core.Trace.StepSafety
import FVM.Core.Trace.T
import FVM.Core.Trace.Hist
import FVM.Core.Trace.WP
import FVM.Core.Trace.Fuel
import FVM.Core.Trace.Partial
import FVM.Core.Trace.Erase
import FVM.Core.Trace.Classify
import FVM.Core.Trace.Map
import FVM.Core.Trace.Activation
import FVM.Core.Trace.View
import FVM.Core.Trace.Stack
import FVM.Core.Trace.Adequacy
import FVM.Core.Trace.Exec

/-!
# The trace layer

A base that records the events of a run, also of a run that never ends, and what it shows about
runs (docs: trace layer). The base itself, `T`, is described with the other bases
(docs: bases, "Events and the trace base").

The event steps, the lower part of the layer, without `T` (`Trace.Step` imports nothing):
* `Trace.Step`: an event step `TStep` and its step sequences as event lists (`Star`, `Halts`,
  `SilentForever`, `Diverges`, silent divergence `ReachesSilentDiv`, the measure rule),
  and two event steps that agree on a set of states (`AgreeOn`);
* `Trace.StepActivation`: activations that owe progress or a return, on an event step with depths:
  silent divergence of an activation, the per-activation rule, and the search for silent cycles;
* `Trace.StepQuietProgress`: steps that a language counts as progress though they emit nothing,
  runs quiet forever above a depth (`TStep.QuietAbove`), the quiet divergence of an activation
  (`TStep.ActQuietDiv`), which is a silent divergence, the same in the region of a requirement that
  binds only part of an activation (`TStep.ActQuietDivIn`), and the quiet check of a silent cycle;
* `Trace.StepTermination`: a step sequence that terminates, halting with no bad result
  (`TStep.Terminates`), its relation to divergence, the measure rule for termination, and a check
  with fuel that proves termination or refutes it by a bad result or a lasso; a program's claim to
  terminate asks it of each oracle's run (docs: effects layer, "Proving termination");
* `Trace.StepSafety`: a step sequence that is safe for a property of states, every state it
  reaches meeting it (`TStep.Always`), the invariant rule, exact, and a search with fuel for a
  reached state that a test picks, whose hit refutes safety and whose clear verdict proves it.

The trace base, which imports no event step (docs: bases):
* `Trace.T`: `T E α`, generic in the event type, with its monad and order instances;
* `Trace.Hist`: histories that meet an event predicate (`SafeHist`), and `InfOften` and `EvAlways`
  on the indices of an infinite sequence;
* `Trace.WP`: `T`'s `Std.WP` interpretation and the divergence postcondition `DivPost`;
* `Trace.Fuel`, `Trace.Partial`: its `Stuck` and `PartialWP` instances;
* `Trace.Erase`: the erasure of `T` to the log base `LogBase E`, which commutes with `iter`;
* `Trace.View`: `T E` as a base with a result view (positions are histories) and its logic;
  `T.view_nil_eq_some` reads a view back as `.ret l a`.

The run of an event step in the trace base, and what it shows:
* `Trace.Classify`: the fixpoint of a step without gaps has none, and every run of a loop whose
  step has runs without gaps is one of three kinds; two event steps that agree have the same
  run (`TStep.AgreeOn.run_eq`), and a step that takes another's steps except where it stops has
  the other's run, or stops after following the other's steps, with their events, to a state
  where it stops (`TStep.run_eq_or_stops`);
* `Trace.Map`: every event of a run mapped (`T.mapEv`), which commutes with `iter`, and the events
  of a stream filtered (`Str.filterMap`), a continuous map whose image has no gap;
* `Trace.Activation`: what silent divergence of an activation implies for the run's value in `T`;
* `Trace.Stack`: `SemT ε σ E := SemB ε σ (T E)`, the monad `SemB` over the trace base: `wp` read
  off a run, `emit`, and primitives that never diverge (`SemT.NoDiv`, `FrameSem.PrimsNoDiv`);
* `Trace.Adequacy`: adequacy of the machine over `SemT`: with primitives that never diverge, the
  machine is the run of its event step `SemT.machineStep` (`SemT.runM_run_eq`), every run is one of
  the three kinds, divergence is an infinite step sequence, and the absence of silent divergence is
  a `wp`; `StepNoDiv` and `toTStep`; a loop over `SemT` whose step has no gap has none
  (`SemT.iter_gapFree`);
* `Trace.Exec`: the executable driver, a fuelled loop over a step whose recursive call is a tail
  call (`Exec.loop`), which tells a result, a timeout and a step whose value is a `.div` apart
  (`Exec.Halt`), with its adequacy (`Exec.loop_done`, `Exec.loop_outOfFuel`); its observer reads a
  summary of each configuration taken before the configuration's step, so that compiled code can
  update the configuration in place when the summary keeps no part of it.

A semantics with a reader is a frame semantics over a reader added around `SemT`; fixing the
reader value removes it (docs: machine layer, "Fixing the reader"), so these theorems apply at each
reader value.
-/
