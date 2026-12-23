import FVM.Core.Order
import FVM.Core.Iter
import FVM.Core.IterMorph
import FVM.Core.Iteration
import FVM.Core.Logic
import FVM.Core.Machine
import FVM.Core.Trace
import FVM.Core.Effects
import FVM.Core.Choice
import FVM.Core.Memory

/-!
# FVM: a formal virtual machine

The core: the generic layers on which a language is given its meaning, which every semantics built
on FVM uses (docs: core). Each layer depends on a language only through type classes, a few
structures (`FrameSem`, the lens `Memory.Lens` of the memory layer), and, in the trace layer, an
event step with its depth and requirement predicates. Each imports only the lower layers, which
`scripts/layers.py` checks; lowest first:

* the base layer: `FVM.Core.Order` (`BindAdm`, the `MonoBind` bridge), `FVM.Core.Iter` (`iter`, the
  one loop operator), `FVM.Core.IterMorph` (monad morphisms commute with `iter`);
* the iteration layer, `FVM.Core.Iteration`: the laws of `iter`, systems of equations solved one
  unknown at a time (`bekic`), fuel (docs: iteration layer);
* the program-logic layer, `FVM.Core.Logic`: the program logic on Std.WP: admissibility, Floyd
  rules, jumps as exceptions, contracts of recursive functions (docs: program-logic layer);
* the machine layer, `FVM.Core.Machine`: one frame semantics, big step = explicit-stack machine,
  contract transfer, the compression equation, a budget as a parameter, result views and the monad
  `SemB` (docs: machine layer);
* the trace layer, `FVM.Core.Trace` (docs: trace layer), with a lower part, the event steps:
  * the event steps, `FVM.Core.Trace.Step*` (`Step`, `StepActivation`, `StepQuietProgress`,
    `StepSafety`, `StepTermination`), which import nothing of the rest of the layer: event steps and
    their step sequences, stated with event lists and no monad; activations that owe progress or a
    return, and the per-activation rule (docs: trace layer, "Step sequences"; trace layer,
    "Requirements of activations");
  * the rest of `FVM.Core.Trace`: the trace base `T E` with its divergence postconditions (docs:
    bases), then the three kinds of run of a step without gaps, and `SemT`, the monad `SemB` over
    `T` (adequacy of the machine);
* the effects layer, `FVM.Core.Effects`: the semantic monad `SemM ε σ E = ReaderT Orc (SemT ε σ E)`,
  whose reader holds two oracles, one for internal choices and one for environment answers; its
  erasure to `LogM`, the semantic monad over the log base; the bridges by which the theorems of the
  machine and trace layers hold at every oracle (docs: bases, "One theorem on four monads"), FVM's
  budget theory (`FVM.Core.Effects.BudgetRel`), and what is new at every oracle (docs: effects
  layer);
* the choice layer, `FVM.Core.Choice`: decoders from an oracle's answer into the allowed set of each
  choice, refinement, and its congruence (docs: choice layer);
* the memory layer, `FVM.Core.Memory`: memory models as deterministic handlers with footprints and
  laws, a separation logic over any of them, and a program logic on `SemM` for programs that reach
  the memory through a lens (docs: memory layer).

What a semantics may do without is a library beside the core, which the core never imports. The
execution graphs and memory models, the pool of threads, the pool logic and the graph of a pool run
are such libraries, `FVM.Libraries.Concurrency.*`, since a sequential language uses none of them.

FVM's three bases, `Option`, the log base `LogBase Ev` (`FVM.Core.Machine.View`) and the trace base
`T E` (`FVM.Core.Trace.T`), are described together in a chapter of their own (docs: bases).

This module also states FVM's version, `FVM.version`, which a language checks against the release
it requires.
-/

namespace FVM

/-- **FVM's version**: `version` in FVM's `lakefile.toml`, whose release is tagged
`fvm-v<version>`; the `package` stage of `scripts/check.sh` checks that the two agree. A Lake
workspace holds one FVM, which Lake picks without a word when two packages require different
releases, so a language states in its root module the release it is checked against,
`example : FVM.version = "0.6.0" := rfl`, which fails at once under another FVM (docs: building a
language on FVM, "Keeping in step with FVM"). -/
def version : String := "0.6.0"

end FVM
