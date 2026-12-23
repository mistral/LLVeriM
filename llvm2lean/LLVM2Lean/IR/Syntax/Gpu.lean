import LLVM2Lean.IR.Basic

/-!
# The GPU constructs of the `nvptx64` instance

(docs: threads and GPU launches, "GPU kernels in the front end")

What the front end's GPU mode (`Elab.Options.gpu`, target `nvptx64`) records of a kernel module,
for the launch that will run it:

* the GPU intrinsics of thread identity, of the work-group barrier and of address-space tests
  (`GpuIntrinsic`), with whether LLVM's intrinsic table makes each one `convergent`;
* how a global's object is given when the module alone does not give it (`GlobalKind`);
* a kernel's launch annotations (`LaunchBounds`). A kernel is a defined function of the
  `ptx_kernel` calling convention (`ptxKernelCC`), listed in `Module.kernels` with its
  annotations.

The launch (`IR/Concurrency/Launch.lean`) gives them their meaning: a special-register read
returns the thread's place (`GpuCtx`), a barrier call is an arrival at the group's strict barrier
(`IR/Gpu/Barrier.lean`), a space test reads the window of the pointer's block (`isspacepOf`,
`IR/Sem/Intrinsic.lean`), and the launch initialises a kernel module and gives the globals of the
other kinds (`IR/Gpu/Globals.lean`). Outside a launch each is `unsupported`. The checker
(`Module.gpuOk`) keeps every one of them to the `nvptx64` target, so that an x86-64 module is the
one of the fragment without GPU mode (`Module.x86_noGpu`).
-/

namespace LLVM2Lean.IR

/-- A dimension of a grid or of a block of threads. -/
inductive Dim where
  /-- The first dimension. -/
  | x
  /-- The second dimension. -/
  | y
  /-- The third dimension. -/
  | z
  deriving DecidableEq, Repr, Inhabited

/-- The suffix that names a dimension in an intrinsic's name. -/
def Dim.name : Dim → String
  | .x => "x"
  | .y => "y"
  | .z => "z"

/-- The dimensions, in order. -/
def Dim.all : List Dim := [.x, .y, .z]

/-- A special register of thread identity or of the launch's shape that a kernel reads with
`llvm.nvvm.read.ptx.sreg.<r>.<d>` (`NVPTXUsage.rst:232-268` at `llvmorg-23.1.3`). LLVM's table
makes these reads pure and speculatable, with ranges (`IntrinsicsNVVM.td:2290-2372`): the values
are those of the thread and its launch, fixed for the whole run of the thread. -/
inductive SReg where
  /-- `%tid`: the thread's index in its block (CUDA's `threadIdx`). -/
  | tid
  /-- `%ntid`: the extent of the block (CUDA's `blockDim`). -/
  | ntid
  /-- `%ctaid`: the block's index in the grid (CUDA's `blockIdx`). -/
  | ctaid
  /-- `%nctaid`: the extent of the grid, in blocks (CUDA's `gridDim`). -/
  | nctaid
  deriving DecidableEq, Repr, Inhabited

/-- The register's name in an intrinsic's name. -/
def SReg.name : SReg → String
  | .tid => "tid"
  | .ntid => "ntid"
  | .ctaid => "ctaid"
  | .nctaid => "nctaid"

/-- The registers, in order. -/
def SReg.all : List SReg := [.tid, .ntid, .ctaid, .nctaid]

/-- The NVPTX intrinsics of the GPU mode. Each has one signature (no overload):

* `sreg r d`, `llvm.nvvm.read.ptx.sreg.<r>.<d>() → i32`: a special register (`SReg`) in
  dimension `d`. The fourth dimension `.w`, always 0, is not represented.
* `barrierSync`, `llvm.nvvm.barrier.cta.sync.aligned.all(i32 %id) → void`, what Clang emits for
  `__syncthreads()`: the executing thread waits for every non-exited thread of its block at the
  logical barrier `%id` (`NVPTXUsage.rst:384-399`). `.aligned` requires every thread of the block
  to execute this same instruction: in code that the threads do not all reach, the behaviour is
  undefined (`NVPTXUsage.rst:413-419`). The other forms (`.count`, without `.aligned`,
  `arrive`, `red`) and the names LLVM upgrades to this one (`barrier0`, `barrier.n`, `bar.sync`,
  `AutoUpgrade.cpp:2934-2938`) are not represented.
* `isspacep s`, `llvm.nvvm.isspacep.<space>(ptr %p) → i1`: whether the generic pointer `%p`
  points into the space `s` (1 global, 3 shared, 4 const, 5 local), "and therefore could be
  safely address space casted to this space" (`NVPTXUsage.rst:1053-1077`). -/
inductive GpuIntrinsic where
  /-- `llvm.nvvm.read.ptx.sreg.<r>.<d>`: the register `r` in dimension `d`. -/
  | sreg (r : SReg) (d : Dim)
  /-- `llvm.nvvm.barrier.cta.sync.aligned.all`: the block's barrier (`convergent`). -/
  | barrierSync
  /-- `llvm.nvvm.isspacep.<space>`: whether a generic pointer points into space `s`. -/
  | isspacep (s : AddrSpace)
  deriving DecidableEq, Repr, Inhabited

/-- The spaces `isspacep` tests, with the suffix that names each (`IntrinsicsNVVM.td:2156-2159`;
`shared.cluster`, a space the target does not have, is not represented). -/
def isspacepSpaces : List (String × AddrSpace) :=
  [("global", 1), ("shared", 3), ("const", 4), ("local", 5)]

/-- The intrinsic's LLVM name. -/
def GpuIntrinsic.name : GpuIntrinsic → String
  | .sreg r d => s!"llvm.nvvm.read.ptx.sreg.{r.name}.{d.name}"
  | .barrierSync => "llvm.nvvm.barrier.cta.sync.aligned.all"
  | .isspacep s =>
    s!"llvm.nvvm.isspacep.{((isspacepSpaces.find? (·.2 == s)).map (·.1)).getD s!"{s}"}"

/-- Every GPU intrinsic of the GPU mode, the table the front end reads names from. -/
def GpuIntrinsic.all : List GpuIntrinsic :=
  (SReg.all.flatMap fun r => Dim.all.map (.sreg r)) ++ [.barrierSync] ++
    isspacepSpaces.map (.isspacep ·.2)

/-- LLVM's intrinsic table makes the intrinsic `convergent` (`IntrConvergent`): the barrier
(`IntrinsicsNVVM.td:1888-1904`). A convergent operation communicates with the threads that
execute it together, a set that control flow decides (`ConvergentOperations.rst:22-24` at
`llvmorg-23.1.3`); the special-register reads and the space tests are pure. -/
def GpuIntrinsic.convergent : GpuIntrinsic → Bool
  | .barrierSync => true
  | .sreg .. | .isspacep _ => false

/-- How a global's object is given. Outside `plain`, the module alone does not give it: the
launch does (`initLaunchModule`; docs: threads and GPU launches, "GPU kernels in the front end"),
and only a launch initialises such a module (`initModule_launchOnly`). -/
inductive GlobalKind where
  /-- An ordinary global: the module allocates its block and writes its initialiser. -/
  | plain
  /-- `externally_initialized`: "global variables defined within the module are not modified
  from their initial values before the start of the global initializer … This assumption may be
  suppressed by marking the variable with `externally_initialized`" (`LangRef c46feed:878-885`).
  Its contents when the program starts are not its initialiser: on a GPU the host writes CUDA's
  `__constant__` and `__device__` variables before the launch. -/
  | externInit
  /-- One of CUDA's built-in variables `threadIdx`, `blockIdx`, `blockDim`, `gridDim`, which
  Clang declares `extern_weak` in space 1 at type `%struct.__cuda_builtin_<name>_t`
  (`__clang_cuda_builtin_vars.h:104-109` at `llvmorg-23.1.3`). Its fields are read through
  getters that call `GpuIntrinsic.sreg`, and taking its address does not compile, so Clang never
  accesses the global; an `extern_weak` symbol that no module defines is null
  (`LangRef c46feed:284-287`). -/
  | builtinVar
  /-- Dynamic shared memory, CUDA's `extern __shared__ T a[]`: an external global of type
  `[0 x T]` in space 3, whose size is the launch's (its third configuration argument), one object
  per block, shared by every such global of the module. -/
  | dynShared
  deriving DecidableEq, Repr, Inhabited

/-- What a kind of global is, for messages. -/
def GlobalKind.describe : GlobalKind → String
  | .plain => "a global"
  | .externInit => "an externally_initialized global, whose contents the host writes"
  | .builtinVar => "a CUDA built-in variable"
  | .dynShared => "dynamic shared memory, whose size is the launch's"

/-- The launch annotations of a kernel (`NVPTXUsage.rst:76-112`), each the extents `x[, y[, z]]`
of a block as written, a missing extent being 1 (`AutoUpgrade.cpp:6100-6127`):

* `reqntid`, `"nvvm.reqntid"`: the exact extents of the block;
* `maxntid`, `"nvvm.maxntid"`: a bound on the number of threads of a block, the product of the
  extents.

"Specifying a different CTA dimension at launch will result in a runtime error or kernel launch
failure", and so does exceeding `maxntid`: a launch that violates one fails before any thread
runs; it is not UB. -/
structure LaunchBounds where
  /-- `"nvvm.reqntid"`: the extents every launch must give the block. -/
  reqntid : Option (List Nat) := none
  /-- `"nvvm.maxntid"`: extents whose product bounds the number of threads of a block. -/
  maxntid : Option (List Nat) := none
  deriving DecidableEq, Repr, Inhabited

/-- Extents as LLVM writes them: one to three, each positive. -/
def extentsOk (es : List Nat) : Bool := 0 < es.length && es.length ≤ 3 && es.all (0 < ·)

/-- The annotations are well formed (`extentsOk`). -/
def LaunchBounds.ok (b : LaunchBounds) : Bool :=
  b.reqntid.all extentsOk && b.maxntid.all extentsOk

/-- The calling convention `ptx_kernel` (`CallingConv::PTX_Kernel`, 71): the function is a kernel,
entered by the host's launch once per thread of a grid; no call can enter it
(`NVPTXUsage.rst:31-58`; LLVM's verifier rejects a call of that convention, and a call of
another convention is UB, `LangRef c46feed:14311-14312`). -/
def ptxKernelCC : Nat := 71

end LLVM2Lean.IR
