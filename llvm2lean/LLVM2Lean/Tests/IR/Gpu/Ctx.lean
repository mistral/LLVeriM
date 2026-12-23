import LLVM2Lean.IR.Gpu.Globals

/-!
# Tests for `LLVM2Lean.IR.Sem.GpuCtx`: thread identity

The ranges of the special registers against LLVM 23's intrinsic table, the reads of
`llvm.nvvm.read.ptx.sreg.<r>.<d>` in a launched thread (`Who.place`) and outside a launch
(`unsupported`), the barrier call (a no-op only once answered), the space tests
(`isspacepOf`), and `GpuCtx.read_range` applied to a thread of a CUDA-shaped launch, whose context
is within PTX's limits by `LaunchCfg.ctx_ok`.
-/

namespace LLVM2Lean.Tests.IR.Gpu.Ctx

open LLVM2Lean FVM LLVM2Lean.IR
/-- The tests run as the main thread of a sequential run. -/
local instance : Who := Who.main

/-! ## The ranges -/

-- `declare noundef range(i32 lo, hi) i32 @llvm.nvvm.read.ptx.sreg.<r>.<d>()`, as LLVM 23.1.5's
-- `llvm-as | llvm-dis` prints the twelve declarations (`nctaid.x`'s bound `2^31` printed as
-- `-2147483648`).
#guard (SReg.all.flatMap fun r => Dim.all.map fun d => r.range d) ==
  [(0, 1024), (0, 1024), (0, 64), (1, 1025), (1, 1025), (1, 65),
   (0, 2147483647), (0, 65535), (0, 65535), (1, 2147483648), (1, 65536), (1, 65536)]

/-! ## The reads -/

/-- A launch of 4 × 2 groups of 16 × 16 threads (CUDA's `<<<dim3(4, 2), dim3(16, 16)>>>`). -/
def cfg : LaunchCfg := { grid := { x := 4, y := 2, z := 1 }, block := { x := 16, y := 16, z := 1 } }

/-- Thread 1000: thread `1000 % 256 = 232` of group `3`, so `tid = (8, 14, 0)` and
`ctaid = (3, 0, 0)`. -/
def c : GpuCtx := cfg.ctx 1000

#guard c.tid == { x := 8, y := 14, z := 0 } && c.ctaid == { x := 3, y := 0, z := 0 }
#guard c.read .tid .x == 8 && c.read .tid .y == 14 && c.read .ntid .y == 16 &&
  c.read .ctaid .x == 3 && c.read .nctaid .x == 4 && c.read .nctaid .z == 1
#guard decide c.ok && cfg.shapeOk

/-- The signature of every special-register read. -/
def ftyI32 : FnTy := { params := [], ret := .int 32 }

/-- A special-register read by the thread `w`: its value, `unsupported`, or anything else. -/
def readIn (w : Who) (r : SReg) (d : Dim) : String :=
  match ((Intrinsic.exec (.gpu (.sreg r d)) [] ftyI32 : M Val).run Orc.zero
    { mem := Mem.empty }) with
  | .ret _ (.ok (.int 32 (.val x)), _) => toString x.toNat
  | .ret _ (.error (.unsupported _), _) => "unsupported"
  | _ => "other"

/-- A launched thread, at place `c`. -/
@[reducible] def launched : Who := Who.launched (.child .root 0) c

#guard readIn launched .tid .x == "8" && readIn launched .tid .y == "14" &&
  readIn launched .tid .z == "0" && readIn launched .ntid .x == "16" &&
  readIn launched .ctaid .x == "3" && readIn launched .nctaid .y == "2"
-- Outside a launch there is no thread identity.
#guard readIn Who.main .tid .x == "unsupported"
-- The barrier call runs only in the step the launch's barrier has answered (`Who.passed`,
-- `IR/Concurrency/Launch.lean`): then as a no-op; otherwise `unsupported`, in a launch too.
#guard match ((haveI : Who := launched; Intrinsic.exec (.gpu .barrierSync) [.int 32 (.val 0)]
    { params := [.int 32], ret := .void } : M Val).run Orc.zero { mem := Mem.empty }) with
  | .ret _ (.error (.unsupported _), _) => true
  | _ => false
#guard match ((haveI : Who := { launched with passed := true }; Intrinsic.exec
    (.gpu .barrierSync) [.int 32 (.val 0)] { params := [.int 32], ret := .void } : M Val).run Orc.zero
      { mem := Mem.empty }) with
  | .ret [] (.ok .unit, _) => true
  | _ => false

/-! ## The space tests -/

/-- `isspacep.<sp>` of the value `p` in state `s`: `0`, `1`, `poison`, `unsupported`, or anything
else. -/
def spaceIn (s : St) (sp : AddrSpace) (p : Val) : String :=
  match ((Intrinsic.exec (.gpu (.isspacep sp)) [p] { params := [.ptr], ret := .int 1 } : M Val).run
      Orc.zero s) with
  | .ret _ (.ok (.int 1 (.val x)), _) => toString x.toNat
  | .ret _ (.ok (.int 1 .poison), _) => "poison"
  | .ret _ (.error (.unsupported _), _) => "unsupported"
  | _ => "other"

/-- A memory with a block of each kind the space tests tell apart: a shared global (home 3), a
global (home 1), an `alloca` (home 0, stack), a generic-space global (home 0) and a function. -/
def spaces : Mem :=
  { Mem.empty with blocks := Mem.empty.blocks ++ #[
    { size := 4, align := 4, addr := 0x1000, kind := .global, live := .alive, space := 3 },
    { size := 4, align := 4, addr := 0x2000, kind := .global, live := .alive, space := 1 },
    { size := 4, align := 4, addr := 0x3000, kind := .stack, live := .alive },
    { size := 4, align := 4, addr := 0x4000, kind := .global, live := .alive },
    { size := 1, align := 1, addr := 0x5000, kind := .func, live := .alive }] }

/-- A pointer to the `k`-th of those blocks. -/
def at_ (k : Nat) : Val := .ptr (.val { blk := Mem.empty.blocks.size + k, off := 0 })

/-- The launched thread over that memory. -/
def withSpaces : St := { launched with mem := spaces }

-- Shared, global, local: each block is in exactly its window.
#guard ([3, 1, 5, 4].map fun sp => spaceIn withSpaces sp (at_ 0)) == ["1", "0", "0", "0"]
#guard ([3, 1, 5, 4].map fun sp => spaceIn withSpaces sp (at_ 1)) == ["0", "1", "0", "0"]
#guard ([3, 1, 5, 4].map fun sp => spaceIn withSpaces sp (at_ 2)) == ["0", "0", "1", "0"]
-- A global of the generic space is in the global window (`NVPTXGenericToNVVM`).
#guard spaceIn withSpaces 1 (at_ 3) == "1"
-- Poison gives poison; a function, the null pointer and an address without provenance are
-- `unsupported`.
#guard spaceIn withSpaces 3 (.ptr .poison) == "poison"
#guard spaceIn withSpaces 1 (at_ 4) == "unsupported"
#guard spaceIn withSpaces 1 (.ptr (.val Ptr.null)) == "unsupported"
#guard spaceIn withSpaces 1 (.ptr (.noprov 0x2000)) == "unsupported"
-- A pointer with the shared block's provenance but outside it (`[0, size]`): its address may lie
-- in any window, `unsupported`; one past the end is answered by the block.
#guard ([3, 1, 5, 4].map fun sp => spaceIn withSpaces sp
  (.ptr (.val { blk := Mem.empty.blocks.size, off := BitVec.ofNat 64 (2 ^ 40) }))) ==
  ["unsupported", "unsupported", "unsupported", "unsupported"]
#guard spaceIn withSpaces 3
  (.ptr (.val { blk := Mem.empty.blocks.size, off := BitVec.ofInt 64 (-4096) })) == "unsupported"
#guard spaceIn withSpaces 3 (.ptr (.val { blk := Mem.empty.blocks.size, off := 4 })) == "1"

/-! ## The range facts, applied -/

/-- **`GpuCtx.read_range` on a thread of the launch**: every thread `i < 2048` of `cfg` reads its
registers within LLVM's ranges, so the `range` attribute of the declarations never makes a read
poison. -/
example (i : Nat) (hi : i < cfg.threads) (r : SReg) (d : Dim) :
    (r.range d).1 ≤ (cfg.ctx i).read r d ∧ (cfg.ctx i).read r d < (r.range d).2 :=
  GpuCtx.read_range (LaunchCfg.ctx_ok (by decide) hi) r d

/-- The value a read returns fits in 31 bits, so `zext` and `sext` of it agree. -/
example (i : Nat) (hi : i < cfg.threads) : (cfg.ctx i).read .tid .x < 2 ^ 31 :=
  GpuCtx.read_lt (LaunchCfg.ctx_ok (by decide) hi) .tid .x

/-- The thread's place: group `1000 / 256`, thread `1000` (`LaunchCfg.place_ctx`). -/
example : c.place = { group := 3, thread := 1000 } := cfg.place_ctx 1000

end LLVM2Lean.Tests.IR.Gpu.Ctx
