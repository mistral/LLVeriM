import FVM.Libraries.Concurrency.Model.Extension.Extend
import FVM.Libraries.Concurrency.Model.Extension.OneThread
import FVM.Libraries.Concurrency.Model.Extension.Update
import FVM.Libraries.Concurrency.Model.Extension.Group
import FVM.Libraries.Concurrency.Model.Extension.JointUpd
import FVM.Libraries.Concurrency.Model.Extension.Fit

/-!
# Extending a consistent graph

What a model must give a language bound to it, proved for SC: a consistent graph
extended by an event that is a sink stays consistent, one thread sees the latest write, and an
update is atomic towards the writes it acts with (docs: graphs and models, "Extending a consistent
graph"). Everything is in the namespace `FVM.Concurrency`.

* `Extend`: extension of a graph by one read, write, update or fence that is a sink (`ExtOk`,
  `newSink_snoc`, `poSink_snoc`, `snoc_pre`), under SC with initial values;
* `OneThread`: on one thread, the reads of a consistent graph see the latest write
  (`seesLatest_of_noPoCom`, `seesLatest_of_graph`);
* `Update`: extension by an update or a fence (`ExtOk.update`, `ExtOk.fence`); under SC an
  update appended after a write that is not coherence-last is never consistent
  (`not_pre_snoc_upd`);
* `Group`: extension by a group of events (`ExtList.snocs_pre`, `ExtList.snocs_pre_noTear`);
* `JointUpd`: update atomicity among joint sources (`atomicityJ`);
* `Fit`: what a language judged on whole runs asks of its model, and SC, which meets it
(`SplitModel.Fit`, `SplitModel.FitW`), and what it asks when it admits some labels only
(`SplitModel.FitWOn`, `Lab.AdmBy`, `SeesLatestR`).


The modules import only the graph and model modules and each other, so they are part of the
library `Concurrency.Model`.
-/
