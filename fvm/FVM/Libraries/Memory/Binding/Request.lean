import FVM.Libraries.Memory.Binding.Request.Basic
import FVM.Libraries.Memory.Binding.Request.Lawful

/-!
# The request binding

Part of the library `Memory.Binding`, naming no language: a binding over generic requests (reads,
writes, read-modify-write updates, fences with an optional bookkeeping write), generic in locations,
values and modes, lawful on whole runs for every split model fit for the admissible labels. An
update's mode may depend on the value it reads (one mode when the value passes a test, another
otherwise), so that an operation can synchronise only when it sees the value it waits for. A
language gives its admissibility test on a mode and a location, an update passing it with both of
its modes; both memories end an inadmissible request in an error of its choice, so its model need
only be fit, on one thread, for the runs it admits: a model that leaves some one-thread runs
nondeterministic (a read through a second path to memory that may see an older write of its own
thread) qualifies once those accesses are inadmissible.

* `Request.Basic`: the requests, the guessing and sequential memories, the binding
  (`Request.binding`) and the binding under the race rule (`Request.bindingRule`), and the
  statement (`LawfulWStatement`). The model's obligations
  (`SplitModel.FitWOn`, from `SplitModel.FitW` with updates by `SplitModel.FitW.fitWOn`), over
  admissible labels and graphs (`Lab.AdmBy`, `Graph.AdmBy`) and reads and updates that see the
  latest write (`SeesLatestR`), are the models' (`FVM.Libraries.Concurrency.Model.Extension.Fit`).
* `Request.Lawful`: lawfulness under the whole-run judgement (`Request.binding_lawfulW`), in order
  for a truncation-exact model (`Request.binding_lawful`), and under the race rule on whole runs
  for a model that also reads only events (`Request.bindingRule_lawfulW`).
-/
