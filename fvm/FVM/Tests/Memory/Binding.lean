import FVM.Tests.Memory.Binding.Basic
import FVM.Tests.Memory.Binding.Check
import FVM.Tests.Memory.Binding.ToyLang
import FVM.Tests.Memory.Binding.Toy
import FVM.Tests.Memory.Binding.Pool
import FVM.Tests.Memory.Binding.Behave
import FVM.Tests.Memory.Binding.RC11
import FVM.Tests.Memory.Binding.Reorder
import FVM.Tests.Memory.Binding.ArbMoves
import FVM.Tests.Memory.Binding.Whole
import FVM.Tests.Memory.Binding.Coh
import FVM.Tests.Memory.Binding.RaceVal
import FVM.Tests.Memory.Binding.RaceRule
import FVM.Tests.Memory.Binding.UpdNone
import FVM.Tests.Memory.Binding.Bridge
import FVM.Tests.Memory.Binding.GroupBridge
import FVM.Tests.Memory.Binding.RunPo
import FVM.Tests.Memory.Binding.BarShape
import FVM.Tests.Memory.Binding.BarAcyclic
import FVM.Tests.Memory.Binding.Rendezvous
import FVM.Tests.Memory.Binding.Liveness
import FVM.Tests.Memory.Binding.Sim
import FVM.Tests.Memory.Binding.Safe
import FVM.Tests.Memory.Binding.Transfer
import FVM.Tests.Memory.Binding.Post
import FVM.Tests.Memory.Binding.Judged
import FVM.Tests.Memory.Binding.CohRC11
import FVM.Tests.Memory.Binding.PlainRaces
import FVM.Tests.Memory.Binding.LogicRace
import FVM.Tests.Memory.Binding.LogicRaceSync
import FVM.Tests.Memory.Binding.LogicRaceAt
import FVM.Tests.Memory.Binding.LogicRacePo
import FVM.Tests.Memory.Binding.SyncHandoff
import FVM.Tests.Memory.Binding.SyncComplete
import FVM.Tests.Memory.Binding.SyncExchange
import FVM.Tests.Memory.Binding.LogicRaceBarrier
import FVM.Tests.Memory.Binding.LogSteps
import FVM.Tests.Memory.Binding.DRF
import FVM.Tests.Memory.Binding.Bytes.Toy
import FVM.Tests.Memory.Binding.Bytes.Untorn
import FVM.Tests.Memory.Binding.Request

/-!
# Tests of `Memory.Binding`

By default one module per library module (`FVM.Libraries.Memory.Binding.X` is tested in
`FVM.Tests.Memory.Binding.X`), over toy languages bound to SC, RC11 and coherence-only
(`ToyLang`, `Toy`, `RC11`, `Coh`) and the graph models' decision procedure
(`FVM.Tests.Concurrency.Model.Check`, `Check`). The enumerations of `CohRC11` are kernel
decisions, so its slowest modules import parts, one per source of a racing update.
-/
