import FVM.Libraries.GpuKit.Book
import FVM.Libraries.GpuKit.Geometry
import FVM.Libraries.GpuKit.Host
import FVM.Libraries.GpuKit.Logic
import FVM.Libraries.GpuKit.LogicSync
import FVM.Libraries.GpuKit.LogicAgreed
import FVM.Libraries.GpuKit.Places
import FVM.Libraries.GpuKit.TransactionPlan

/-!
# GpuKit: the language-free half of a GPU kernel's launch

A library over the five concurrency libraries (`Concurrency.Graph`, `Concurrency.Model`,
`Concurrency.Pool`, `Concurrency.PoolGraph` and `Concurrency.PoolLogic`), which the core does not
import. It holds what a launch of a GPU kernel needs whatever the kernel's language:

* `FVM/Libraries/GpuKit/Book.lean`: a launched thread's barrier bookkeeping (`BarBook`: its
  barriers and rendezvous, the iteration counts of its loops, the answered mark), the key of an
  arrival (`flatKey`), and the thread's end, a drop from each of its barriers (`exitDrop`) and a
  quit from each of its rendezvous (`exitQuit`), in the order the language chooses;
* `FVM/Libraries/GpuKit/Geometry.lean`: a launch's geometry (`Geometry`: levels, outermost first,
  each with an extent per dimension and its units' barriers and rendezvous), a thread's place
  (`Geometry.placeOf`), the objects' order and ids (`Geometry.barPlan`, `Geometry.rdvPlan`,
  `Geometry.bar`, `Geometry.rdv`), the threads' ids (`Geometry.tidOf`), a unit's members by their
  index in it (`Geometry.memberTid`) and the place of a thread number (`Geometry.geo`);
* `FVM/Libraries/GpuKit/Places.lean`: the graph of a run agrees with a geometry's places
  (`Graph.PlacesAgree`) when every access carries its thread's place, from the log
  (`poolRunGraph_placesAgree`) or step by step (`Reach.placesAgree`, `Reach.placesAgree_geo`);
* `FVM/Libraries/GpuKit/Host.lean`: the host's launch skeleton, one barrier per group with the
  strictness and the exit order the language chooses, or the barriers and rendezvous of a
  geometry's plans (`hostCreateN`, `hostCreateAll`), the spawns and the joins in linear order, the
  status, generic in the host's controls.
* `FVM/Libraries/GpuKit/Logic.lean`: a launch as a pool program (`launchProg`: the host's skeleton
  over a plan, recording its threads' ids, and the language's thread step), its set-up stage
  (`afterSetup`, `reach_setup`), and a launch's specification without rendezvous (`LaunchSpec`:
  the thread program's `BarSpec`, one protocol per barrier, each thread's slots and resource;
  `GeoLaunchSpec` over a geometry).
* `FVM/Libraries/GpuKit/LogicSync.lean`: the launch rule, in the combined logic of barriers and
  rendezvous (`syncLaunchSpec`): from the thread program's `SyncSpec` and one protocol per barrier
  and per rendezvous, whose members are the threads' ids (`Launch.tid`, `SyncLaunchSpec`), so no
  barrier, rendezvous or join fault (`sync_launch_no_bar_fault`, `sync_launch_no_join_fault`); a
  launch without rendezvous is its case (`LaunchSpec.toSync`, `launch_no_bar_fault`,
  `launch_no_join_fault`).
* `FVM/Libraries/GpuKit/LogicAgreed.lean`: the launch rule with agreed groups closed at a meeting
  (`agmLaunchSpec`): from the thread program's `AgMSyncSpec` at a plan of groups (`AgMLaunchSpec`),
  the rule's specification by its parts of the launch, so no barrier, rendezvous or join fault,
  safety by kind and a safe run (`agm_launch_no_bar_fault`, `agm_launch_run_safe`), and the host's
  end (`agm_launch_done`). Provisional.
* `FVM/Libraries/GpuKit/TransactionPlan.lean`: a barrier whose phases wait for transactions, from a
  plan of its numbers and payloads (`TransactionPlan`), as the pool logic's barrier and transaction
  protocols (`toBarProtocol`, `toTxProtocol`), their obligations proved once. Provisional.

The language supplies the rest: the host's setup (its geometry), its barriers' strictness and
exit order, a launched thread's state and step, and the key's sites from its frames (docs: GPU
kernel launches, "What a language supplies").

**Credits.** The dynamic instance of a barrier call follows Collingbourne, Donaldson, Ketema and
Qadeer (ESOP 2013) (docs: credits, "GPU kernel launches").
-/
