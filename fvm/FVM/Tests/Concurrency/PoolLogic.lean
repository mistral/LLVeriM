import FVM.Tests.Concurrency.PoolLogic.Logic
import FVM.Tests.Concurrency.PoolLogic.Mutex
import FVM.Tests.Concurrency.PoolLogic.Kit
import FVM.Tests.Concurrency.PoolLogic.Simple
import FVM.Tests.Concurrency.PoolLogic.LogicAfterUB
import FVM.Tests.Concurrency.PoolLogic.PhaseRule
import FVM.Tests.Concurrency.PoolLogic.TxRule
import FVM.Tests.Concurrency.PoolLogic.TxBound
import FVM.Tests.Concurrency.PoolLogic.TxPool
import FVM.Tests.Concurrency.PoolLogic.TxTwoPhases
import FVM.Tests.Concurrency.PoolLogic.TxPoll
import FVM.Tests.Concurrency.PoolLogic.TxPollTwoPhases
import FVM.Tests.Concurrency.PoolLogic.TxObservers
import FVM.Tests.Concurrency.PoolLogic.ObsPhase
import FVM.Tests.Concurrency.PoolLogic.TxObserverCarry
import FVM.Tests.Concurrency.PoolLogic.RdvRule
import FVM.Tests.Concurrency.PoolLogic.RdvGone
import FVM.Tests.Concurrency.PoolLogic.RdvSpec
import FVM.Tests.Concurrency.PoolLogic.RdvMemory
import FVM.Tests.Concurrency.PoolLogic.SyncRule
import FVM.Tests.Concurrency.PoolLogic.Levels
import FVM.Tests.Concurrency.PoolLogic.SyncLoop
import FVM.Tests.Concurrency.PoolLogic.MeetViews
import FVM.Tests.Concurrency.PoolLogic.MeetCarry
import FVM.Tests.Concurrency.PoolLogic.SyncSteady
import FVM.Tests.Concurrency.PoolLogic.SyncSteadyRun
import FVM.Tests.Concurrency.PoolLogic.SyncHand
import FVM.Tests.Concurrency.PoolLogic.SyncHandRun
import FVM.Tests.Concurrency.PoolLogic.SyncProgress
import FVM.Tests.Concurrency.PoolLogic.SpinTerm
import FVM.Tests.Concurrency.PoolLogic.SpinMeet
import FVM.Tests.Concurrency.PoolLogic.SpinWork
import FVM.Tests.Concurrency.PoolLogic.Agreed
import FVM.Tests.Concurrency.PoolLogic.AgreedMeet
import FVM.Tests.Concurrency.PoolLogic.AgreedMeetRun

/-!
# Tests of `FVM.Libraries.Concurrency.PoolLogic`

One module per module of the pool logic, except `Logic.Ghost`, split out of `Logic` and tested
with it, and `VCGen`, which the tests of `Kit` run; and `Mutex`, a lock proved with the logic,
which the tests of `Kit` reuse. Four more test the barrier and rendezvous rules: `Levels`, the
level rule at sequences that alternate between objects; `SyncLoop`, a meeting and a phase in a
loop; `RdvMemory`, a cell handed from one member to another through a meeting, and groups that
change at a rendezvous that is not strict; and `RdvGone`, member lists that share only a member
that has quit, its quit ordered by an earlier meeting or by nothing. `MeetViews` tests the
barriers' ghost state across the moves of a meeting that carries barrier entries, and `MeetCarry` a
program whose meeting elects a leader and carries it a barrier's slot and completion right: the
leader spends the right, arrives, completing the phase, and frees the barrier. `SyncSteadyRun`
proves a program whose main thread blocks on the join of a steady helper while it holds a barrier
slot and a rendezvous slot, neither over, which only the combined rule at steady threads allows
(`SyncSteady` tests that rule's end condition on abstract views). `SyncHandRun` proves a program
whose root joins a thread spawned by a thread it joined, through the join permission that thread
hands over (`SyncHand` follows the hand-over on the ghost state). `Agreed` tests the
agreed rule (`AgreedRule.Defs`, `AgreedRule.Ghost`, `AgreedRule.Act`, `AgreedRule`): two threads
write one value into a cell with no order between their writes, then each reads it back; and a
group closed by the holder of its one token, who gets the cell back. `AgreedMeet` tests agreed
groups closed at a meeting (`AgreedMeet.Defs`, `AgreedMeet.Act`, `AgreedMeet.Ghost`, `AgreedMeet`):
a plan for a rendezvous of two members whose second meeting closes a group on one cell that the
first opens; `AgreedMeetRun` a program whose two threads write one value into the cell with no
order between their writes, between the two meetings, after which the opener takes the cell and
reads the value.
-/
