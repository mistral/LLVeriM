import LLVM2Lean.IR.Gpu.Region
import LLVM2Lean.IR.Gpu.Globals
import LLVM2Lean.IR.Gpu.Barrier

/-!
# The GPU launch's pieces (docs: threads and GPU launches, "A launch")

A thread's place in a launch (`GpuCtx`), what its special registers read and their `range` facts
(`GpuCtx.read_range`) are in `Sem/GpuCtx.lean`; a step reads the place as a read-only parameter
(`Who.place`, `Sem/HeapClass.lean`), not from the state.

* `Gpu/Region.lean`: the regions of the launch's memory, checked on every content request of the
  launch's heap (`Regioned H`), the launch's guard (`launchGuard`: a launched thread's free, and
  under `noaliasExact` its `noalias` activation, are `unsupported`), and nothing changed outside a
  launch (`Regioned.access_run_unscoped`).
* `Gpu/Globals.lean`: the launch configuration and its failure (`LaunchCfg.failure?`), the
  threads' places (`LaunchCfg.ctx`), the module's memory at launch (`initLaunchModule`) and each
  group's blocks (`allocGroup`).
* `Gpu/Barrier.lean`: a launched thread's barrier calls (`barrierAt?`, `Module.usesBarrier`), the
  natural loops of a function (`Func.loopsAround`, `Func.reducible`), the edges a step takes
  (`stepEdge`), the key of an arrival (`barKey`: the dynamic instance, each frame's site with its
  iteration vector), and what the key buys on the strict barrier (`barKey_ne_of_site`,
  `barKey_ne_of_iter`, `arrive_diverge`, `arrive_uniform`).
-/
