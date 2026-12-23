import FVM.Tests.Core
import FVM.Tests.IEEEFloat
import FVM.Validations.IEEEFloat
import FVM.Tests.FrontendKit
import FVM.Tests.TestKit
import FVM.Tests.Concurrency.Graph
import FVM.Tests.Concurrency.Model
import FVM.Tests.Concurrency.Pool
import FVM.Tests.Concurrency.PoolLogic
import FVM.Tests.Concurrency.PoolGraph
import FVM.Tests.Memory.WeakModels
import FVM.Validations.Memory.WeakModels
import FVM.Tests.Memory.Races
import FVM.Tests.Memory.Binding
import FVM.Tests.Memory.Product
import FVM.Tests.SyncObjects
import FVM.Tests.GpuKit
import FVM.Tests.OS
import FVM.Validations.OS

/-! The test driver (`lake test`): the tests of the core and of every library, and the validation
of every library that has one (the recorded results of its experiments), one import each. -/
