import FVM.Libraries.Concurrency.PoolLogic.Logic.Ghost
import FVM.Libraries.Concurrency.PoolLogic.Logic.Hand
import FVM.Libraries.Concurrency.PoolLogic.Logic
import FVM.Libraries.Concurrency.PoolLogic.Kit
import FVM.Libraries.Concurrency.PoolLogic.Simple
import FVM.Libraries.Concurrency.PoolLogic.VCGen
import FVM.Libraries.Concurrency.PoolLogic.LogicAfterUB
import FVM.Libraries.Concurrency.PoolLogic.PhaseRule
import FVM.Libraries.Concurrency.PoolLogic.TxRule
import FVM.Libraries.Concurrency.PoolLogic.RdvRule.Defs
import FVM.Libraries.Concurrency.PoolLogic.RdvRule.Object
import FVM.Libraries.Concurrency.PoolLogic.RdvRule.Stuck
import FVM.Libraries.Concurrency.PoolLogic.RdvRule.Pool
import FVM.Libraries.Concurrency.PoolLogic.RdvRule.Moves
import FVM.Libraries.Concurrency.PoolLogic.RdvRule
import FVM.Libraries.Concurrency.PoolLogic.RdvRule.Spec
import FVM.Libraries.Concurrency.PoolLogic.SyncRule.Defs
import FVM.Libraries.Concurrency.PoolLogic.SyncRule.Pool
import FVM.Libraries.Concurrency.PoolLogic.SyncRule.Moves
import FVM.Libraries.Concurrency.PoolLogic.SyncRule.Steady
import FVM.Libraries.Concurrency.PoolLogic.SyncRule.Hand
import FVM.Libraries.Concurrency.PoolLogic.SyncRule
import FVM.Libraries.Concurrency.PoolLogic.SyncRule.Spec
import FVM.Libraries.Concurrency.PoolLogic.SyncRule.Lift
import FVM.Libraries.Concurrency.PoolLogic.SyncRule.Empty
import FVM.Libraries.Concurrency.PoolLogic.AgreedRule.Defs
import FVM.Libraries.Concurrency.PoolLogic.AgreedRule.Ghost
import FVM.Libraries.Concurrency.PoolLogic.AgreedRule.Act
import FVM.Libraries.Concurrency.PoolLogic.AgreedRule
import FVM.Libraries.Concurrency.PoolLogic.AgreedMeet.Defs
import FVM.Libraries.Concurrency.PoolLogic.AgreedMeet.Act
import FVM.Libraries.Concurrency.PoolLogic.AgreedMeet.Ghost
import FVM.Libraries.Concurrency.PoolLogic.AgreedMeet
import FVM.Libraries.Concurrency.PoolLogic.AgreedMeet.Parts

/-!
# The pool logic

A program logic for the pool's threads, whose specification and invariant are proved adequate once,
for any number of threads (docs: pool logic). Everything is in the namespace `FVM.Concurrency`.

* `PoolLogic.Logic.Ghost`: join permissions and the ghost state (`Perms`, `Ghost`), ghost
  components (`PGhost`; the join permissions, `joinGhost`, the default), and the shared resource
  beside an assertion (`withS`); the threads' resources are a separating conjunction over their
  ids, the memory layer's `MProp.sepAll`;
* `PoolLogic.Logic`: the pool specification (`PSpec`) at any ghost component, the pool invariant
  (`PInv`), and adequacy for any number of threads (`adequacy`, `adequacy_done`, `safety_kind`,
  `no_join_fault`, `no_bar_fault`, `run_safe`, `safe_no_report`); a detach consumes the right to
  join, as a join does (`wtOf`);
* `PoolLogic.Kit`: the facts every client would prove again: exclusion, the shared resource
  beside an assertion, and consequences of adequacy (`fault_err`, `adequacy_excl`);
* `PoolLogic.Simple`: specifications whose assertions read only the owned memory (`SSpec`,
  `SSpec.toPSpec`), and the transport of a specification (`PSpec.transport`);
* `PoolLogic.VCGen`: the memory layer's symbolic executor `lvcgen` on the pool's steps, and the
  tactic `ghost_simp`;
* `PoolLogic.LogicAfterUB`: no undefined behaviour reported under the judgements with silenced
  threads, for a program the logic proves safe (`PSpec.not_reportsJ`,
  `PSpec.not_reportsJ_ubAlways`);
* `PoolLogic.PhaseRule`: the logic at a second ghost component, the barriers' (`barGhost`), where a
  barrier's protocol fixes what each member hands in and takes out at each phase and the phase
  rule redistributes it (`BarProtocol`, `BarSpec`, `BarPSpec`); a thread waiting at a barrier, which
  has the assertion `False` at the join permissions, has one there, and no barrier fault is reached,
  a pool stuck at a strict barrier included (`BarPSpec.adequacy`, `BarPSpec.no_bar_fault`).
* `PoolLogic.TxRule`: the accounting of a phase's pending count (`TxProtocol`, `TxAcct`): slots
  that raise it with their arrival and completions by any thread that lower it, against the
  barrier; a complete phase has every completion in, and its members take out what the slots and
  the completions handed in (`TxAcct.full_all`, `TxAcct.leave`).
* `PoolLogic.RdvRule.Defs`, `PoolLogic.RdvRule.Object`: the meeting rule's protocols, slots, views
  and ghost state at rendezvous (`RdvProtocol`, `RSlot`, `RdvView`, `RdvGhost`, `MeetOk`,
  `MeetsOk`), and one rendezvous's moves against its protocol (`MeetOk.meet`, `MeetOk.leave`,
  `MeetOk.quit`): a meeting's attending members redistribute what they hand in, whatever
  payloads they bring, and resume with the meeting's gather, every attending member with the
  payload it brought; a member that does not attend a meeting quits before it, and the meeting
  completes without it;
* `PoolLogic.RdvRule.Stuck`: a pool agreeing with the rendezvous's ghost state is not stuck while
  a thread waits for a meeting that has not completed (`MeetsOk.no_stuck`);
* `PoolLogic.RdvRule.Pool`, `PoolLogic.RdvRule.Moves`, `PoolLogic.RdvRule`: the logic at the
  rendezvous's ghost component (`rdvGhost`, `RdvPSpec`), whose views know each thread's count of
  creations so a specification names the threads it spawns; every move keeps the component's
  agreement (`RdvOkAll`), the meeting rule answers the rendezvous requests (`rdvGhost_bar_step`),
  and no rendezvous fault is reached, a pool stuck at a strict rendezvous included
  (`RdvPSpec.no_bar_fault`);
* `PoolLogic.RdvRule.Spec`: the meeting rule's front end, a specification by its parts
  (`RdvSpec`, `RdvSpec.toRdvPSpec`) as `BarSpec` is the phase rule's: stability asked of each
  assertion and derived for the rendezvous requests' (`rdvStatusAssn_stable`), how a step ends
  carried by its postcondition (`rdvNextAssn`, with `RdvEndOk`), and a spawn's child named by the
  thread's count of creations.
* `PoolLogic.SyncRule.Defs`, `PoolLogic.SyncRule.Pool`, `PoolLogic.SyncRule.Moves`,
  `PoolLogic.SyncRule.Steady` (steady threads: a holder blocked on a join of one),
  `PoolLogic.Logic.Hand`, `PoolLogic.SyncRule.Hand` (the hand-over: a join hands the joiner the
  joined thread's join permissions its index names, `syncGhost`'s option `hd`),
  `PoolLogic.SyncRule`: the logic at one component holding the barriers' and the rendezvous's
  ghost states (`syncGhost`, `SyncPSpec`), for programs that synchronise at both: each request is
  answered by its kind's rule, the level rule holds across kinds (`CrossOk`), and no barrier or
  rendezvous fault is reached, a pool stuck at either included (`sync_no_stuck`,
  `SyncPSpec.no_bar_fault`).
* `PoolLogic.SyncRule.Spec`: the combined logic's front end, a specification by its parts
  (`SyncSpec`, `SyncSpec.toSyncPSpec`) as `BarSpec` and `RdvSpec` are: stability asked of each
  assertion and derived for both kinds' request assertions (`syncStatusAssn_stable`), how a step
  ends carried by its postcondition (`syncNextAssn`, with `SyncEndOk`), both leaves as fields
  (`leave`, `gathered`), and a spawn's child named by the thread's count of creations.
* `PoolLogic.SyncRule.Lift`: a barrier specification as a combined one whose threads hold no
  rendezvous slot (`BarSpec.toSyncSpec`), so that a front end for barriers alone reaches the
  combined logic's theorems.
* `PoolLogic.AgreedRule.Defs`, `PoolLogic.AgreedRule.Ghost`, `PoolLogic.AgreedRule.Act`,
  `PoolLogic.AgreedRule`: the agreed rule, for threads that write one value to the same cells with
  no order between them: a group of cells held in full by the ghost state at the values they hold
  (`AgG`), tokens in the threads' views (`AgV`), beside any component (`agGhost`); a member's step
  borrows the cells and leaves each at its old value or at the group's (`AgAct`, `AgG.act`), and
  adequacy holds for any number of threads (`AgPSpec`, `AgPInv.step`, `AgPSpec.adequacy`), with
  safety, safety by kind and the absence of join, barrier and rendezvous faults
  (`AgPSpec.safety_kind`, `AgPSpec.run_safe`).
* `PoolLogic.AgreedMeet.Defs`, `PoolLogic.AgreedMeet.Act`, `PoolLogic.AgreedMeet.Ghost`,
  `PoolLogic.AgreedMeet`: agreed groups closed at a meeting: a plan keyed by the rendezvous's
  protocol names the group a meeting closes and the meeting that opens it (`AgPlan`); a thread
  holding a member's slot between the two meetings writes the cells, a member past the closing
  meeting takes its share (`AgMAct`, `AgMG.act`), beside the combined component (`agMeetGhost`),
  whose moves change the slots as the meeting rule does (`RdvSlotStep`); adequacy and safety
  (`AgMSpec`, `AgMInv.step`, `AgMSpec.adequacy`, `AgMSpec.run_safe`).
* `PoolLogic.AgreedMeet.Parts`: the rule's specification by its parts (`AgMSyncSpec`, as
  `SyncSpec` is the combined logic's): stability per assertion, the step's end and both leaves as
  fields, the rest derived (`AgMSyncSpec.toAgMSpec`); a writer's view after its write
  (`AgMAct.view_stay`).

The pool logic imports the library `Concurrency.Pool` and the memory layer's program logic, as its
row of `scripts/layers.py` allows.
-/
