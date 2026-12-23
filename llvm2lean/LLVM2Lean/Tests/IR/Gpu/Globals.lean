import LLVM2Lean.IR.Gpu.Globals
import LLVM2Lean.IR.Spec.MemModel.Init
import LLVM2Lean.Tests.Frontend.Elab.Gpu
import LLVM2Lean.Tests.IR.Syntax.Sound

/-!
# Tests for `LLVM2Lean.IR.Gpu.Globals`: what a launch gives a kernel module

On the CUDA-shaped module of the front end's tests (`Tests.Frontend.Elab.Gpu.kernelSrc`: a shared
tile, an `externally_initialized` constant, CUDA's `threadIdx`, dynamic shared memory, a kernel
annotated `"nvvm.reqntid"="16,16"`):
* the launch-bounds check, and PTX's limits;
* the sequential guard: `initModule` is `unsupported` on it;
* the launch's initialisation (`initLaunchModule`): the constant holds the environment's bytes,
  `threadIdx` is null, the shared globals have no block of the host's;
* two groups' tables (`allocGroup`): a tile and a dynamic shared block per group, of the group's
  region, the rest shared.
-/

namespace LLVM2Lean.Tests.IR.Gpu.Globals

open LLVM2Lean FVM LLVM2Lean.IR
open LLVM2Lean.Tests.Frontend.Elab.AddrSpace (elabGpu nv)
open LLVM2Lean.Tests.Frontend.Elab.Gpu (kernelSrc withKernelAttrs)
/-- The tests run as the main thread of a sequential run. -/
local instance : Who := Who.main

/-- The module, elaborated in the GPU mode: globals `tile`, `coef`, `threadIdx`, `dyn`. -/
def m : IR.Module := match elabGpu kernelSrc with
  | .ok m => m
  | .error _ => {}

#guard m.globals.toList.map (·.name) == ["tile", "coef", "threadIdx", "dyn"]
#guard m.launchOnly && m.globals.toList.map (·.perGroup) == [true, false, false, true]
#guard !m.launchInitBlocked
-- No writable global of space 0: CUDA's globals are in spaces 1, 3 and 4.
#guard !m.launchLocalizable

/-! ## The configuration -/

/-- The kernel's annotations: `reqntid` 16 × 16. -/
def kb : LaunchBounds := (m.kernels.head?.map (·.launch)).getD {}

/-- The same annotations, written out (the elaborated module does not reduce in the kernel). -/
def kb' : LaunchBounds := { reqntid := some [16, 16] }

#guard kb == kb'
#guard kb.admits { x := 16, y := 16, z := 1 } && !kb.admits { x := 16, y := 8, z := 1 } &&
  !kb.admits { x := 256, y := 1, z := 1 }

/-- The launch `<<<dim3(2), dim3(16, 16), 64>>>`. -/
def cfg : LaunchCfg :=
  { grid := { x := 2, y := 1, z := 1 }
    block := { x := 16, y := 16, z := 1 }
    dynShared := 64 }

#guard cfg.failure? kb == none && cfg.threads == 512 && cfg.groups == 2
-- Another group shape fails the launch, as does one beyond PTX's limits.
#guard (({ cfg with block := { x := 32, y := 8, z := 1 } } : LaunchCfg).failure? kb).isSome
#guard (({ cfg with block := { x := 32, y := 32, z := 2 } } : LaunchCfg).failure? {}).isSome
#guard (({ cfg with block := { x := 1025, y := 1, z := 1 } } : LaunchCfg).failure? {}).isSome
#guard (({ cfg with grid := { x := 1, y := 65536, z := 1 } } : LaunchCfg).failure? {}).isSome
#guard (({ cfg with grid := { x := 0, y := 1, z := 1 } } : LaunchCfg).failure? {}).isSome
-- `maxntid` bounds the product of the extents.
#guard ({ maxntid := some [256] } : LaunchBounds).admits { x := 128, y := 2, z := 1 } &&
  !({ maxntid := some [256] } : LaunchBounds).admits { x := 32, y := 16, z := 1 }

/-- `failure?_eq_none` on the launch: it does not fail, so its group shape is the annotated one. -/
example : cfg.shapeOk = true ∧ kb'.admits cfg.block = true :=
  LaunchCfg.failure?_eq_none.mp (by decide)

/-! ## The sequential guard -/

/-- A run's outcome: `ok`, `unsupported`, or anything else. -/
def outcome {α : Type} (r : T Event (Except Outcome α × St)) : String :=
  match r with
  | .ret _ (.ok _, _) => "ok"
  | .ret _ (.error (.unsupported _), _) => "unsupported"
  | _ => "other"

#guard outcome ((initModule m : M Unit).run Orc.zero { mem := Mem.empty }) == "unsupported"
#guard outcome ((MemInst.initModuleL m : M Unit).run Orc.zero { mem := Mem.empty }) == "unsupported"
/-- **`Module.launchOnly_x86` on `guardedM`** (an x86-64 module with calls, an `invoke` and
definitions): the guard of `initModule` never fires on a well-formed x86-64 module. -/
example : LLVM2Lean.Tests.IR.Syntax.Ast.guardedM.launchOnly = false :=
  Module.launchOnly_x86 LLVM2Lean.Tests.IR.Syntax.Sound.guardedM_wf rfl

-- The same module without its GPU globals and kernel initialises as before.
#guard outcome ((initModule { m with kernels := [], globals := #[] } : M Unit).run Orc.zero
  { mem := Mem.empty }) == "ok"

/-! ## The launch's initialisation and two groups -/

/-- Environment answers `65, 66, …`. -/
def envOrc : Orc := { Orc.zero with env := fun i => 65 + i }

/-- The host's initialisation, then the tables of groups 0 and 1. -/
def launchInit : M (Addrs × Addrs × Addrs) := do
  initLaunchModule m
  let base := (← get).addrs
  let a₀ ← allocGroup m cfg.dynShared 0 base
  let a₁ ← allocGroup m cfg.dynShared 1 base
  return (base, a₀, a₁)

def result : Option ((Addrs × Addrs × Addrs) × St) :=
  match (launchInit.run envOrc { mem := Mem.empty }) with
  | .ret _ (.ok r, s) => some (r, s)
  | _ => none

def blk (a : Addrs) (i : Nat) : BlockId := ((a.globals[i]?).map (·.blk)).getD 0

#guard match result with
  | some ((base, a₀, a₁), s) =>
    -- The host's table: no tile, no dynamic block, `threadIdx` null; the constant has a block.
    blk base 0 == 0 && blk base 2 == 0 && blk base 3 == 0 && blk base 1 != 0 &&
    -- Each group has its tile and its dynamic block, of its region, in space 3.
    blk a₀ 0 != blk a₁ 0 && blk a₀ 3 != blk a₁ 3 &&
    [blk a₀ 0, blk a₀ 3].all (s.mem.regionAt · == .group 0) &&
    [blk a₁ 0, blk a₁ 3].all (s.mem.regionAt · == .group 1) &&
    [blk a₀ 0, blk a₀ 3, blk a₁ 0, blk a₁ 3].all
      (fun b => (s.mem.meta? b).map (·.space) == some 3) &&
    (s.mem.meta? (blk a₀ 0)).map (·.size) == some 64 &&
    (s.mem.meta? (blk a₀ 3)).map (·.size) == some cfg.dynShared &&
    -- The tile's bytes are poison (a fresh block has none).
    s.mem.readBytes (blk a₀ 0) 0 4 == Byte.poisons 4 &&
    -- The constant and `threadIdx` are the host's, in every group.
    blk a₀ 1 == blk base 1 && blk a₁ 1 == blk base 1 && blk a₁ 2 == 0 &&
    -- The constant holds the environment's bytes, not its initialiser, and is escaped; it is of
    -- region `all`.
    s.mem.readBytes (blk base 1) 0 8 ==
      (List.range 8).map (fun i => Byte.bits (BitVec.ofNat 8 (65 + i)) 0) &&
    (s.mem.meta? (blk base 1)).map (·.escaped) == some true &&
    s.mem.regionAt (blk base 1) == .all
  | none => false

/-- A module whose global initialiser takes the shared tile's address: no single address, so
the launch does not initialise it. -/
def blocked : IR.Module :=
  let p : Global :=
    { name := "p", ty := .ptr 3, isConst := false, init := some (.global 0 3), space := 1 }
  { m with globals := m.globals.push p }

#guard blocked.launchInitBlocked
#guard outcome ((initLaunchModule blocked : M Unit).run Orc.zero { mem := Mem.empty }) ==
  "unsupported"

/-- A module with a writable global of space 0, the alloca space of NVPTX's layout: GlobalOpt may
make it a local of a function every launched thread runs (`opt -O2` does on an `nvptx64` module
whose helper stores and then loads it), so the launch is refused (`Module.launchLocalizable`). -/
def generic : IR.Module :=
  let g : Global := { name := "G", ty := .int 32, isConst := false, init := some (.int 32 0) }
  { m with globals := m.globals.push g }

#guard generic.launchLocalizable
#guard outcome ((initLaunchModule generic : M Unit).run Orc.zero { mem := Mem.empty }) ==
  "unsupported"
/-- The same global as a constant. -/
def constG : Global := { name := "C", ty := .int 32, isConst := true, init := some (.int 32 0) }

/-- The same global in space 1, CUDA's `__device__`. -/
def deviceG : Global :=
  { name := "D", ty := .int 32, isConst := false, init := some (.int 32 0), space := 1 }

-- Not when it is a constant, or of space 1.
#guard !({ m with globals := m.globals.push constG } : IR.Module).launchLocalizable
#guard !({ m with globals := m.globals.push deviceG } : IR.Module).launchLocalizable

/-- `c109b` of `corpus/llvm-readings/`, as the front end reads it: a kernel whose helper `@f`
stores the thread's id to an internal global of space 0, waits at the barrier and loads it back,
and whose helper `@h` does the same with a global of space 1. `opt -O2` makes `@G` a local of `@f`,
which then returns 1 on every thread, and keeps `@H`. -/
def probeSrc : String := nv "
@G = internal global i32 0, align 4
@H = internal addrspace(1) global i32 0, align 4

define internal i32 @f(i32 %id) noinline {
entry:
  store i32 %id, ptr @G, align 4
  call void @llvm.nvvm.barrier.cta.sync.aligned.all(i32 0)
  %v = load i32, ptr @G, align 4
  %own = icmp eq i32 %v, %id
  %r = zext i1 %own to i32
  ret i32 %r
}

define internal i32 @h(i32 %id) noinline {
entry:
  store i32 %id, ptr addrspace(1) @H, align 4
  call void @llvm.nvvm.barrier.cta.sync.aligned.all(i32 0)
  %v = load i32, ptr addrspace(1) @H, align 4
  %own = icmp eq i32 %v, %id
  %r = zext i1 %own to i32
  ret i32 %r
}

define ptx_kernel void @k(ptr %out) {
entry:
  %t = call i32 @llvm.nvvm.read.ptx.sreg.tid.x()
  %r = call i32 @f(i32 %t)
  %r2 = call i32 @h(i32 %t)
  %s = add i32 %r, %r2
  %i = zext i32 %t to i64
  %p = getelementptr inbounds i32, ptr %out, i64 %i
  store i32 %s, ptr %p, align 4
  ret void
}

declare void @llvm.nvvm.barrier.cta.sync.aligned.all(i32)
declare i32 @llvm.nvvm.read.ptx.sreg.tid.x()
"

/-- The probe, elaborated in the GPU mode. -/
def probe : IR.Module := match elabGpu probeSrc with
  | .ok m => m
  | .error _ => {}

/-- The probe with `@G` in space 1 too, as CUDA's `__device__` puts it. -/
def probe1 : IR.Module :=
  let src := probeSrc.replace "@G = internal global" "@G = internal addrspace(1) global"
  match elabGpu (src.replace "ptr @G" "ptr addrspace(1) @G") with
  | .ok m => m
  | .error _ => {}

-- The front end accepts both; the launch refuses the first at its start, and starts the second.
#guard probe.globals.size == 2 && probe1.globals.size == 2 && probe.kernels.length == 1
#guard probe.launchLocalizable && !probe1.launchLocalizable
#guard outcome ((initLaunchModule probe : M Unit).run Orc.zero { mem := Mem.empty }) ==
  "unsupported"
#guard outcome ((initLaunchModule probe1 : M Unit).run Orc.zero { mem := Mem.empty }) == "ok"

end LLVM2Lean.Tests.IR.Gpu.Globals
