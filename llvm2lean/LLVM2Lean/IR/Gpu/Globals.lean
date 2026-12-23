import LLVM2Lean.IR.Sem.Run
import LLVM2Lean.IR.Gpu.Region
import LLVM2Lean.IR.Syntax.Sound

/-!
# What a launch gives a kernel module (docs: threads and GPU launches, "A launch")

The pieces of a launch that do not run the threads, as functions the launch calls:

* **the configuration** (`LaunchCfg`: the grid, the group, the dynamic shared bytes) and its
  check: PTX's limits (`LaunchCfg.shapeOk`) and the kernel's `reqntid`/`maxntid` annotations
  (`LaunchBounds.admits`). A violation is a **launch failure** (`LaunchCfg.failure?`), which the
  host sees as an error before any thread runs, not UB;
* **the threads' places** (`LaunchCfg.ctx i`, the `i`-th thread row-major, group by group): each
  within PTX's limits (`LaunchCfg.ctx_ok`), at place `(i / groupSize, i)` (`LaunchCfg.place_ctx`);
* **the module's memory at launch** (`initLaunchModule`): `initModule`'s allocations, but
  * an `externally_initialized` global's contents are the environment's answers, one per byte
    (the host writes it before the launch, `GlobalKind.externInit`): data bytes, its block
    escaped. A pointer the host writes is not represented: its bytes are data, so a load of it
    gives a pointer without provenance, whose accesses are `unsupported`, UB at address 0
    (`Mem.noprovAccess`; a loss: a kernel that uses a pointer the host wrote ends `unsupported`);
  * a CUDA built-in variable (`GlobalKind.builtinVar`) is the null pointer: it is `extern_weak`,
    no module defines it, and an undefined `extern_weak` symbol is null (`LangRef c46feed:284-287`);
    Clang never accesses it;
  * a shared global (a `plain` one of space 3) and dynamic shared memory have no block here: each
    group has its own (`allocGroup`). The host's table holds the null pointer for them, and a
    module whose other globals' initialisers take their address is `unsupported`;
  * a module with a writable global of space 0 is `unsupported` (`Module.launchLocalizable`): LLVM
    may make it a local of a function every thread runs;
* **a group's blocks** (`allocGroup`): a fresh block of region `group g` and home space 3 for each
  shared global, contents poison (a fresh block has no bytes), and one block of the launch's
  dynamic shared size for all the module's dynamic shared globals together (CUDA's
  `extern __shared__` arrays all name the one per-group buffer).
-/

namespace LLVM2Lean.IR

open LLVM2Lean FVM

/-! ## The configuration -/

/-- **A launch's configuration**, CUDA's `<<<grid, block, shmem>>>`: the extents of the grid in
groups, the extents of a group in threads, and the bytes of dynamic shared memory per group. -/
structure LaunchCfg where
  /-- The grid's extents, in groups. -/
  grid : Dims
  /-- A group's extents, in threads. -/
  block : Dims
  /-- The bytes of dynamic shared memory of each group. -/
  dynShared : Nat := 0
  /-- The pool ids of the groups' barriers, in group order: filled by the host as it creates them,
  before the threads (`LCtl.creating`, `IR/Concurrency/Launch.lean`), and empty for a module that
  calls no barrier (`Module.usesBarrier`). Not part of what the host program chooses
  (`readLaunchCfg` leaves it empty). -/
  bars : List Concurrency.Tid := []
  deriving DecidableEq, Repr, Inhabited

namespace LaunchCfg

/-- The number of threads of a group. -/
def groupSize (c : LaunchCfg) : Nat := c.block.prod

/-- The number of groups. -/
def groups (c : LaunchCfg) : Nat := c.grid.prod

/-- The number of threads of the launch. -/
def threads (c : LaunchCfg) : Nat := c.groups * c.groupSize

/-- The extents `(1, 1, 1)`, the smallest a grid or a group may have. -/
def ones : Dims := { x := 1, y := 1, z := 1 }

/-- **The configuration is within PTX's limits**: positive extents, a group within `maxNtid` and
`maxThreadsPerBlock` threads, a grid within `maxNctaid`. A launch outside them fails. -/
def shapeOk (c : LaunchCfg) : Bool :=
  decide (ones.le c.block) && decide (c.block.le maxNtid) && c.block.prod ≤ maxThreadsPerBlock &&
    decide (ones.le c.grid) && decide (c.grid.le maxNctaid)

/-- **The place of the launch's thread `i`**: threads are numbered row-major, group after group,
so thread `i` is thread `i % groupSize` of group `i / groupSize`. -/
def ctx (c : LaunchCfg) (i : Nat) : GpuCtx :=
  { tid := c.block.ofLinear (i % c.groupSize), ntid := c.block,
    ctaid := c.grid.ofLinear (i / c.groupSize), nctaid := c.grid }

end LaunchCfg

namespace Dims

/-- `linear` undoes `ofLinear`. -/
theorem linear_ofLinear (e : Dims) (i : Nat) : e.linear (e.ofLinear i) = i := by
  simp only [linear, ofLinear, Nat.mod_add_div]

/-- Below the number of points of an extent of positive first two components, `ofLinear` is a
position inside it. -/
theorem ofLinear_lt {e : Dims} (hx : 0 < e.x) (hy : 0 < e.y) {i : Nat} (hi : i < e.prod) :
    (e.ofLinear i).lt e := by
  have h1 : i / e.x < e.y * e.z := by
    rw [Nat.div_lt_iff_lt_mul hx]; simp only [prod] at hi
    rw [Nat.mul_comm (e.y * e.z), ← Nat.mul_assoc]; exact hi
  have h2 : i / e.x / e.y < e.z := by
    rw [Nat.div_lt_iff_lt_mul hy, Nat.mul_comm]; exact h1
  intro d
  cases d
  · exact Nat.mod_lt _ hx
  · exact Nat.mod_lt _ hy
  · exact h2

end Dims

namespace LaunchCfg

/-- **Thread `i` is at place `(i / groupSize, i)`**: its group is the `i / groupSize`-th and its
index over the launch is `i`. -/
theorem place_ctx (c : LaunchCfg) (i : Nat) :
    (c.ctx i).place = { group := i / c.groupSize, thread := i } := by
  simp only [GpuCtx.place, ctx, Dims.linear_ofLinear, groupSize]
  congr 1
  exact Nat.div_add_mod' i _

/-- **Every thread of a launch within PTX's limits has a place a launch spawns** (`GpuCtx.ok`),
so its special-register reads lie in LLVM's ranges (`GpuCtx.read_range`). -/
theorem ctx_ok {c : LaunchCfg} (h : c.shapeOk = true) {i : Nat} (hi : i < c.threads) :
    (c.ctx i).ok := by
  simp only [shapeOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hb1, hb⟩, -⟩, hg1⟩, hg⟩ := h
  have hpos : ∀ e : Dims, ones.le e → 0 < e.x ∧ 0 < e.y ∧ 0 < e.prod := fun e he => by
    have := he .x; have := he .y; have := he .z
    simp only [ones, Dims.get, Dims.prod] at *
    exact ⟨by omega, by omega, Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)⟩
  obtain ⟨bx, by_, bp⟩ := hpos _ hb1
  obtain ⟨gx, gy, -⟩ := hpos _ hg1
  refine ⟨Dims.ofLinear_lt bx by_ (Nat.mod_lt _ bp), hb, Dims.ofLinear_lt gx gy ?_, hg⟩
  simp only [threads, groupSize, groups] at hi
  exact (Nat.div_lt_iff_lt_mul bp).mpr hi

end LaunchCfg

/-- Extents as LLVM writes them, `x[, y[, z]]`, with a missing extent 1
(`AutoUpgrade.cpp:6100-6127`). -/
def extentsDims (es : List Nat) : Dims := { x := es.getD 0 1, y := es.getD 1 1, z := es.getD 2 1 }

/-- **The kernel's annotations admit a group of extents `block`**: exactly the `reqntid` extents,
and at most as many threads as the `maxntid` extents allow ("Specifying a different CTA dimension
at launch will result in a runtime error or kernel launch failure", `NVPTXUsage.rst:76-112`). -/
def LaunchBounds.admits (b : LaunchBounds) (block : Dims) : Bool :=
  b.reqntid.all (fun es => extentsDims es == block) &&
    b.maxntid.all (fun es => block.prod ≤ (extentsDims es).prod)

/-- **Why a launch of a kernel with annotations `b` fails**, if it does: a configuration outside
PTX's limits, or one the annotations do not admit. A failure is the host's error before any thread
runs, not UB. -/
def LaunchCfg.failure? (c : LaunchCfg) (b : LaunchBounds) : Option String :=
  if !c.shapeOk then some "launch configuration outside the target's limits"
  else if !b.admits c.block then
    some "launch configuration that the kernel's nvvm.reqntid or nvvm.maxntid does not admit"
  else none

theorem LaunchCfg.failure?_eq_none {c : LaunchCfg} {b : LaunchBounds} :
    c.failure? b = none ↔ c.shapeOk = true ∧ b.admits c.block = true := by
  unfold failure?
  cases c.shapeOk <;> cases b.admits c.block <;> simp

/-! ## The module's memory at launch -/

/-- **No well-formed x86-64 module is one only a launch initialises**, so the guard of
`initModule` changes no x86-64 run (from `Module.x86_noGpu`: no kernel, plain globals only). -/
theorem Module.launchOnly_x86 {m : Module} (hm : m.wf = .ok ()) (hT : m.target = .x86) :
    m.launchOnly = false := by
  obtain ⟨hk, hg, -⟩ := Module.x86_noGpu hm hT
  have : m.globals.toList.any (·.kind != .plain) = false :=
    List.any_eq_false.mpr fun g hmem => by simp [hg g hmem]
  simp only [Module.launchOnly, hk, List.isEmpty_nil, Bool.not_true, Bool.false_or,
    ← Array.any_toList, this]

mutual
/-- The globals whose address a constant takes, its subexpressions' included. -/
def Const.globalRefs : Const → List GlobalId
  | .global g _ => [g]
  | .vec _ cs | .arr _ cs | .struct _ cs => Const.globalRefsList cs
  | .bin _ _ _ a b => a.globalRefs ++ b.globalRefs
  | .cast _ _ _ _ c => c.globalRefs
  | .gep _ _ base idxs => base.globalRefs ++ Const.globalRefsList idxs
  | _ => []
/-- `Const.globalRefs` of a list. -/
def Const.globalRefsList : List Const → List GlobalId
  | [] => []
  | c :: cs => c.globalRefs ++ Const.globalRefsList cs
end

/-- **The global has one object per group** of a launch: a shared (space 3) `plain` global, or
dynamic shared memory. -/
def Global.perGroup (g : Global) : Bool :=
  g.kind == .dynShared || (g.kind == .plain && g.space == 3)

/-- **A module the launch cannot initialise**: an initialiser of a global with one object takes the
address of a global with one object per group, which has no single address. -/
def Module.launchInitBlocked (m : Module) : Bool :=
  m.globals.any fun g => !g.perGroup &&
    (g.init.any fun c => c.globalRefs.any fun i => (m.globals[i]?).any (·.perGroup))

/-- **A global LLVM may make a local of a function** in a launch's module: a writable `plain`
global of space 0, not named `llvm.` (`Transforms/IPO/GlobalOpt.cpp:1652-1653` at
`llvmorg-23.1.6`). Space 0 is the alloca address space on NVPTX: the layout the front end fixes for
it (`nvptxDataLayout`, `TargetParser/TargetDataLayout.cpp:458-475`) has no `A` specification, and
`DataLayout::getAllocaAddrSpace` is then 0 (`include/llvm/IR/DataLayout.h:115`). GlobalOpt makes a
global a local of the one `norecurse` function that accesses it when every load of it follows a
store (`GlobalOpt.cpp:1482-1489`, `:1364-1427`), and only a global of the alloca space
(`GlobalOpt.cpp:1485`): `opt -O2` on an `nvptx64` kernel's helper localizes a global of space 0 and
keeps the same pattern on one of space 1 (`corpus/llvm-readings/`, `c109b`). FunctionAttrs infers
`norecurse` and the inliner merges accessors on the way (ledger R09). Every thread of a launch runs
the kernel, so two activations of the function overlap, and each would read its own store where the
source reads another thread's. Not an `externally_initialized` one, which GlobalOpt leaves
(`GlobalOpt.cpp:1486`), nor a constant, which it never writes (`:1679`). Clang puts CUDA's and HIP's
device globals, function-local statics included, in space 1 (`__device__`), 3 (`__shared__`) or 4
(`__constant__`), so a module from them has none: only a hand-written module is refused. -/
def Global.allocaSpace (g : Global) : Bool :=
  g.kind == .plain && g.space == 0 && !g.isConst && !"llvm.".isPrefixOf g.name

/-- **A module whose launch is refused**: it has a global LLVM may make a local of a function
(`Global.allocaSpace`). Across `pthread_create`'s threads the registry refuses such a global's
read at run time, where an activation wrote it first and another thread's activation of the same
function wrote it since (`Reg.armedForeign`); a launch's threads step without the registry
(`tstepT`), so the launch refuses the module at its start, more than LLVM changes: a global no two
activations share or that a function reads before writing is refused too. -/
def Module.launchLocalizable (m : Module) : Bool := m.globals.any Global.allocaSpace

variable {H : Type} [LHeap H]

section
variable [Who]

/-- **The module's memory at a launch** (run by the host before it spawns the threads):
`initModule`'s allocations and address table, but an `externally_initialized` global holds the
environment's bytes (`envBytes`; its block escaped, as the host holds its address), a built-in
variable is the null pointer, and a global with one object per group (`Global.perGroup`) has no
block here (its entry is the null pointer until `allocGroup` gives each group's). `unsupported`
when an initialiser takes the address of such a global (`Module.launchInitBlocked`), and when the
module has a global LLVM may make a local of a function every thread runs
(`Module.launchLocalizable`). -/
def initLaunchModule (m : Module) : MG H Unit := do
  if m.launchInitBlocked then
    unsupported "an initialiser takes the address of a shared global: one object per group"
  if m.launchLocalizable then
    unsupported "a writable global of address space 0, the alloca space: GlobalOpt may make it a \
      local of a norecurse function the launched threads run at once (GlobalOpt.cpp:1482-1489)"
  let mut globals := #[]
  for g in m.globals do
    if g.perGroup || g.kind == .builtinVar then
      globals := globals.push Ptr.null
    else
      let c ← chooseInt
      globals := globals.push (← LHeap.access ‹Who› (.allocGlobal g.ty.allocSize g.blockAlign g.isConst c
        (g.isConst && g.unnamedAddr) g.space .all))
  let funcs ← allocCode m.funcs.size m.unnamedFns.contains
  let decls ← allocCode m.decls.size
  let mut blocks := []
  for (fn, f) in m.funcs.toList.zipIdx do
    for l in List.range fn.addrCount do
      let c ← chooseInt
      blocks := ((f, l), (← LHeap.access ‹Who› (.allocFunc c false true))) :: blocks
  modify fun s => s.setAddrs
    { globals, funcs, decls, blocks, named := m.namedBlocks globals funcs decls,
      allOptnone := m.allOptnone }
  for (g, p) in m.globals.toList.zip globals.toList do
    if g.perGroup || g.kind == .builtinVar then continue
    if g.kind == .externInit then
      let v ← envBytes g.ty.allocSize
      LHeap.access ‹Who› (.initGlobal p.blk (.arr g.ty.allocSize (.int 8)) v)
      LHeap.access ‹Who› (.expose p.blk)
    else if let some c := g.init then
      let v ← c.eval
      LHeap.access ‹Who› (.initGlobal p.blk g.ty v)

/-- A fresh block of a group: `size` bytes at alignment `align`, home space 3, region `group g`
given at allocation (`Fixed.region`), contents poison (a fresh block has no bytes). -/
def allocShared (size align g : Nat) : MG H Ptr := do
  let c ← chooseInt
  LHeap.access ‹Who› (.allocGlobal size align false c false 3 (.group g))

/-- **Group `g`'s address table**: `base` (the host's, `initLaunchModule`) with each shared global
at a fresh block of the group (`allocShared`), and every dynamic shared global at one block of
`dyn` bytes, the launch's dynamic shared size, aligned for the most aligned of them.
Every thread of the group gets this table. -/
def allocGroup (m : Module) (dyn g : Nat) (base : Addrs) : MG H Addrs := do
  let gs := m.globals.toList.zipIdx
  let mut globals := base.globals
  let dyns := gs.filter (·.1.kind == .dynShared)
  unless dyns.isEmpty do
    let p ← allocShared dyn (dyns.foldl (fun a (gl, _) => max a gl.blockAlign) 1) g
    for (_, i) in dyns do
      globals := globals.modify i fun _ => p
  for (gl, i) in gs do
    if gl.kind == .plain && gl.space == 3 then
      let p ← allocShared gl.ty.allocSize gl.blockAlign g
      globals := globals.modify i fun _ => p
  return { base with globals }

end

end LLVM2Lean.IR
