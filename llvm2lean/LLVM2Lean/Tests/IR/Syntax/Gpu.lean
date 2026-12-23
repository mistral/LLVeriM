import LLVM2Lean.IR.Syntax.Gpu

/-!
# Tests for `LLVM2Lean.IR.Syntax.Gpu`: the GPU intrinsics' table, convergence and launch annotations

The table of GPU intrinsics has one entry per name, the names Clang 23 writes (as in the kernels
`LLVM2Lean/Tests/IR/Concurrency/Launch/*.ll`), and only the barrier is `convergent`. Launch annotations take
one to three positive extents.
-/

namespace LLVM2Lean.Tests.IR.Syntax.Gpu
open LLVM2Lean.IR

/-! ## The table -/

-- Twelve special registers, the barrier, four space tests; no name twice.
#guard GpuIntrinsic.all.length == 17
#guard (GpuIntrinsic.all.map (·.name)).eraseDups.length == 17
#guard (GpuIntrinsic.sreg .tid .x).name == "llvm.nvvm.read.ptx.sreg.tid.x"
#guard (GpuIntrinsic.sreg .nctaid .z).name == "llvm.nvvm.read.ptx.sreg.nctaid.z"
#guard GpuIntrinsic.barrierSync.name == "llvm.nvvm.barrier.cta.sync.aligned.all"
#guard (GpuIntrinsic.isspacep 3).name == "llvm.nvvm.isspacep.shared"
#guard (GpuIntrinsic.isspacep 5).name == "llvm.nvvm.isspacep.local"
#guard (GpuIntrinsic.isspacep 1).name == "llvm.nvvm.isspacep.global"
#guard (GpuIntrinsic.isspacep 4).name == "llvm.nvvm.isspacep.const"
-- Every name of the corpus's thread identity, barrier and space tests is in the table.
#guard ["llvm.nvvm.read.ptx.sreg.tid.x", "llvm.nvvm.read.ptx.sreg.tid.y",
    "llvm.nvvm.read.ptx.sreg.ntid.x", "llvm.nvvm.read.ptx.sreg.ctaid.x",
    "llvm.nvvm.read.ptx.sreg.ctaid.y", "llvm.nvvm.read.ptx.sreg.nctaid.x",
    "llvm.nvvm.barrier.cta.sync.aligned.all", "llvm.nvvm.isspacep.global",
    "llvm.nvvm.isspacep.shared", "llvm.nvvm.isspacep.local"].all fun n =>
  GpuIntrinsic.all.any (·.name == n)

/-! ## Convergence -/

#guard GpuIntrinsic.barrierSync.convergent
#guard (GpuIntrinsic.all.filter (·.convergent)) == [.barrierSync]

/-! ## Launch annotations -/

#guard ({} : LaunchBounds).ok
#guard ({ reqntid := some [16, 16] } : LaunchBounds).ok
#guard ({ maxntid := some [256] } : LaunchBounds).ok
#guard !({ reqntid := some [] } : LaunchBounds).ok
#guard !({ reqntid := some [1, 2, 3, 4] } : LaunchBounds).ok
#guard !({ maxntid := some [32, 0] } : LaunchBounds).ok

/-! ## Global kinds -/

#guard GlobalKind.plain == default
#guard (([GlobalKind.plain, .externInit, .builtinVar, .dynShared].map (·.describe)).eraseDups.length == 4)
#guard ptxKernelCC == 71

end LLVM2Lean.Tests.IR.Syntax.Gpu
