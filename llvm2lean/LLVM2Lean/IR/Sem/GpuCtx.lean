import LLVM2Lean.IR.Syntax.Gpu

/-!
# A thread's place in a GPU launch (docs: threads and GPU launches, "A launch")

A thread of a launch knows four things about where it runs, each a triple of naturals indexed by
`Dim` (`Dims`): its index in its block (`tid`), the extents of its block (`ntid`), its block's index
in the grid (`ctaid`) and the extents of the grid (`nctaid`). The launch fixes them when it spawns
the thread, and the thread reads them through `llvm.nvvm.read.ptx.sreg.<r>.<d>`
(`GpuIntrinsic.sreg`). The place is not part of the state: it is a read-only parameter of the
thread's steps (`Who.place`, `IR/Sem/HeapClass.lean`), `none` outside a launch, so that a sequential
run reads nothing and no step can change it.

LLVM's intrinsic table gives each read a `range` return attribute (`SReg.range`), which makes a
value outside it poison. The launch only spawns threads whose place is within PTX's limits
(`GpuCtx.ok`), so every read lands in its range (`GpuCtx.read_range`) and the attribute never
fires.

The thread's barrier bookkeeping is not here: it is the launch's, in the thread's control
(`BarBook`, `IR/Gpu/Barrier.lean`; `LCtl.thr`, `IR/Concurrency/Launch.lean`).
-/

namespace LLVM2Lean.IR

/-- A position or an extent in the three dimensions of a launch: a block's thread index, a grid's
block index, or the extents of either. -/
structure Dims where
  /-- The first dimension. -/
  x : Nat := 0
  /-- The second dimension. -/
  y : Nat := 0
  /-- The third dimension. -/
  z : Nat := 0
  deriving DecidableEq, Repr, Inhabited

namespace Dims

/-- The component in dimension `d`. -/
def get (v : Dims) : Dim → Nat
  | .x => v.x
  | .y => v.y
  | .z => v.z

/-- The number of points of an extent: the product of its components. -/
def prod (v : Dims) : Nat := v.x * v.y * v.z

/-- Componentwise `<`: a position inside an extent. -/
def lt (a b : Dims) : Prop := ∀ d, a.get d < b.get d

instance (a b : Dims) : Decidable (a.lt b) :=
  decidable_of_iff (a.x < b.x ∧ a.y < b.y ∧ a.z < b.z)
    ⟨fun ⟨hx, hy, hz⟩ d => by cases d <;> assumption, fun h => ⟨h .x, h .y, h .z⟩⟩

/-- Componentwise `≤`. -/
def le (a b : Dims) : Prop := ∀ d, a.get d ≤ b.get d

instance (a b : Dims) : Decidable (a.le b) :=
  decidable_of_iff (a.x ≤ b.x ∧ a.y ≤ b.y ∧ a.z ≤ b.z)
    ⟨fun ⟨hx, hy, hz⟩ d => by cases d <;> assumption, fun h => ⟨h .x, h .y, h .z⟩⟩

/-- The row-major index of the position `p` in the extent `e`, `x` varying fastest
(`p.x + e.x * (p.y + e.y * p.z)`), as CUDA numbers the threads of a block
(CUDA C++ Programming Guide §5.2, "Thread Hierarchy"). -/
def linear (e p : Dims) : Nat := p.x + e.x * (p.y + e.y * p.z)

/-- The position of row-major index `i` in the extent `e` (inverse of `linear` below `e.prod`). -/
def ofLinear (e : Dims) (i : Nat) : Dims :=
  { x := i % e.x, y := i / e.x % e.y, z := i / e.x / e.y }

end Dims

/-- The largest extents of a block PTX accepts, per dimension: 1024, 1024, 64 (the bounds of
`ntid` in LLVM's intrinsic table, `IntrinsicsNVVM.td` at `llvmorg-23.1.3`; PTX ISA §10.2). -/
def maxNtid : Dims := { x := 1024, y := 1024, z := 64 }

/-- The largest extents of a grid PTX accepts, per dimension: `2^31 - 1`, 65535, 65535 (the
bounds of `nctaid` in the same table). -/
def maxNctaid : Dims := { x := 2147483647, y := 65535, z := 65535 }

/-- The largest number of threads of a block (CUDA's `maxThreadsPerBlock`, 1024 on every
architecture `nvptx64` targets): a launch with more fails. -/
def maxThreadsPerBlock : Nat := 1024

/-- **A thread's place in a launch**: the values its special registers hold (`SReg`). -/
structure GpuCtx where
  /-- `%tid`: the thread's index in its block. -/
  tid : Dims
  /-- `%ntid`: the extents of the block. -/
  ntid : Dims
  /-- `%ctaid`: the block's index in the grid. -/
  ctaid : Dims
  /-- `%nctaid`: the extents of the grid, in blocks. -/
  nctaid : Dims
  deriving DecidableEq, Repr, Inhabited

namespace GpuCtx

/-- The register `r`, all dimensions. -/
def reg (c : GpuCtx) : SReg → Dims
  | .tid => c.tid
  | .ntid => c.ntid
  | .ctaid => c.ctaid
  | .nctaid => c.nctaid

/-- What `llvm.nvvm.read.ptx.sreg.<r>.<d>` returns in this context. -/
def read (c : GpuCtx) (r : SReg) (d : Dim) : Nat := (c.reg r).get d

/-- The context is one a launch spawns: the thread inside its block, the block inside the grid,
both extents positive and within PTX's limits. -/
def ok (c : GpuCtx) : Prop :=
  c.tid.lt c.ntid ∧ c.ntid.le maxNtid ∧ c.ctaid.lt c.nctaid ∧ c.nctaid.le maxNctaid

instance (c : GpuCtx) : Decidable c.ok := inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

end GpuCtx

/-- The `range` LLVM's intrinsic table gives the read of `r` in dimension `d`, as `[lo, hi)`
(`declare noundef range(i32 lo, hi) i32 @llvm.nvvm.read.ptx.sreg.<r>.<d>()` in LLVM 23.1.5's
`llvm-dis`; the `nctaid.x` bound `2^31` is printed as `-2147483648`, a range being unsigned
here). A read outside it would be poison. -/
def SReg.range (r : SReg) (d : Dim) : Nat × Nat :=
  match r with
  | .tid => (0, maxNtid.get d)
  | .ntid => (1, maxNtid.get d + 1)
  | .ctaid => (0, maxNctaid.get d)
  | .nctaid => (1, maxNctaid.get d + 1)

/-- **Every special-register read of a thread a launch spawns lies in LLVM's range**, so the
`range` attribute of the intrinsic never makes it poison. -/
theorem GpuCtx.read_range {c : GpuCtx} (h : c.ok) (r : SReg) (d : Dim) :
    (r.range d).1 ≤ c.read r d ∧ c.read r d < (r.range d).2 := by
  obtain ⟨ht, hn, hc, hg⟩ := h
  have := ht d; have := hn d; have := hc d; have := hg d
  cases r <;> simp only [SReg.range, read, reg] <;> omega

/-- Every special-register read of a thread a launch spawns fits in 31 bits, so it is the same
`i32` signed or unsigned. -/
theorem GpuCtx.read_lt {c : GpuCtx} (h : c.ok) (r : SReg) (d : Dim) : c.read r d < 2 ^ 31 := by
  have := (c.read_range h r d).2
  have : (r.range d).2 ≤ 2 ^ 31 := by
    cases r <;> cases d <;> decide
  omega

end LLVM2Lean.IR
