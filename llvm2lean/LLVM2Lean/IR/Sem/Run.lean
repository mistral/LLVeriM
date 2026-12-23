import LLVM2Lean.IR.Sem.Env
import LLVM2Lean.IR.Syntax.LocKept
import LLVM2Lean.IR.Sem.Libc.Start

/-!
# Module initialisation and whole-program runs

(docs: modules and global values, "Globals, functions and labels as blocks"; calls, "Function
pointers and code blocks")

`initModule` allocates one block per global variable (read-only for constants), per defined
function, per external declaration and per label of a definition (each basic block, and each
address-taken one the front end dropped as unreachable: `Func.addrCount`), each at an address
drawn from the internal oracle (docs: pointers, "Block addresses as internal choices"), records them
in `Addrs`, then writes the global initialisers (which
may refer to any of those addresses) and, in a declaration's block, the environment's bytes
(`Val.ofEnv`; docs: modules and global values, "Global variables"). A block's `unnamed` and
`label` flags are set when it is
allocated (`Mem.allocGlobal`, `Mem.allocFunc`) and never change afterwards, as the generic memory
layer's rely `GRel` requires of every static field of a block. The blocks the environment can name
(`Addrs.named`, `Module.namedBlocks`) are recorded with them. `run` initialises the module
and runs a call on the explicit-stack machine above the start frame (`rootStack`), which runs the
`__cxa_atexit` handlers when the call returns; without handlers that is the big step `Module.call`
(`runM_call`; docs: program logic, "Whole program runs"). An uncaught exception at the entry point
is `trap`.

`runAt` fixes the oracles and the initial memory and returns the `T`-result: the whole-program run
of the tests, which the fuelled driver agrees with from the same setup (`Exec.runAt_of_done`); the
interpreter's own setup also allocates `argv` (`Exec.run_done`).
-/

namespace LLVM2Lean.IR

open LLVM2Lean FVM

variable {H : Type} [LHeap H] [Who]

/-- **`n` environment answers as `n` bytes of data**, a value of `[n x i8]`: answer `k` is the
byte `k mod 256`, so the zero oracle gives zero bytes, and a missing answer is `0`. A pointer
loaded from such bytes has no provenance (`noprov`). -/
def Val.ofEnv (n : Nat) (ks : List Nat) : Val :=
  .agg ((List.range n).map fun i => .int 8 (.val (BitVec.ofNat 8 (ks.getD i 0))))

omit [Who] in
/-- `Val.ofEnv n ks` is a value of `[n x i8]`, whatever the answers. -/
theorem Val.admits_ofEnv (n : Nat) (ks : List Nat) :
    (Ty.arr n (.int 8)).admits (Val.ofEnv n ks) = true := by
  simp [Val.ofEnv, Ty.admits]

omit [Who] in
/-- `[n x i8]` stores `n` bytes. -/
theorem Ty.storeSize_arr_i8 (n : Nat) : (Ty.arr n (.int 8)).storeSize = n := by
  have h1 : (Ty.int 8).allocSize = 1 := rfl
  simp [Ty.storeSize_arr, h1]

omit [Who] in
/-- **Writing `n` environment bytes into a block of at least `n` bytes** (`Val.ofEnv`) cannot
fail. -/
theorem Mem.initGlobal_ofEnv {m : Mem} {b : BlockId} {k : BlockMeta} {n : Nat} (ks : List Nat)
    (hk : m.meta? b = some k) (hn : n ≤ k.size) :
    m.initGlobal b (.arr n (.int 8)) (Val.ofEnv n ks) =
      .ok (m.writeBytes b 0 (encodeInit (.arr n (.int 8)) (Val.ofEnv n ks) k.size)) := by
  have hs : (Ty.arr n (.int 8)).storable = true := rfl
  have hz : (Ty.arr n (.int 8)).storeSize ≤ k.size := by rw [Ty.storeSize_arr_i8]; exact hn
  unfold Mem.initGlobal
  simp only [hs, not_true_eq_false, ↓reduceIte, hk, Val.admits_ofEnv, hz, and_self]

/-- **The environment's contents of `n` bytes**: one answer per byte, read as data
(`Val.ofEnv`). -/
def envBytes (n : Nat) : MG H Val := do
  let ks ← chooseEnvs n
  return Val.ofEnv n ks

/-- Allocate `n` zero-size, read-only code blocks (functions, declarations), the `i`-th one
`unnamed i` (`Mem.allocFunc`). -/
def allocCode (n : Nat) (unnamed : Nat → Bool := fun _ => false) : MG H (Array Ptr) := do
  let mut ps := #[]
  for i in [0:n] do
    let c ← chooseInt
    ps := ps.push (← LHeap.access ‹Who› (.allocFunc c (unnamed i) false))
  return ps

/-- **The alignment of global `g`'s block**. Its `align`, raised to its type's ABI alignment for a
definition of this module outside a section (`DataLayout::getPreferredAlign`: "If an alignment is
specified, increase it to match the ABI alignment of the IR type", unless "a section is specified",
where it "always precisely honor[s] explicit alignment"; a declaration's or an `odr` definition's
object may be another module's, so only its `align` is known), or else "the alignment of the global
is set by the target to whatever it feels convenient" (LangRef "Global Variables",
`LangRef c46feed:887-890`), on which LLVM's optimizer relies: for a definition no other module's may
replace, the target's choice, `DataLayout::getPreferredAlign` (`Ty.globalAlign`;
`Value::getPointerAlignment` for a strong definition: "we'll be giving it the preferred
alignment"; GlobalOpt then `infer-alignment` give `align 16` accesses to a `[152 x i8]` global,
GCC torture `20071120-1`); for a declaration or a `linkonce_odr`/`weak_odr` definition ("we have to
assume that it may only have the minimum ABI alignment"), its type's ABI alignment. -/
def Global.blockAlign (g : Global) : Nat :=
  match g.align with
  | some a => if g.init.isSome && !g.odr && !g.inSection then max a g.ty.abiAlign else a
  | none => if g.init.isSome && !g.odr then g.ty.globalAlign else g.ty.abiAlign

/-- **A module only a GPU launch initialises** (docs: threads and GPU launches, "GPU kernels in the
front end"): it has a kernel, or a global whose object the launch gives (a `GlobalKind` other than
`plain`: an `externally_initialized` global, whose contents the host writes before the launch; a
CUDA built-in variable; dynamic shared memory, whose size is the launch's). Its sequential
initialisation is `unsupported` (`initModule`): it would write an initialiser the host overrides,
or give a launch-sized object a size. The launch initialises it (`IR/Gpu/Globals.lean`). No
well-formed x86-64 module is one (`Module.x86_noGpu`). -/
def Module.launchOnly (m : Module) : Bool :=
  !m.kernels.isEmpty || m.globals.any (·.kind != .plain)

/-- **The environment answers `initModule` reads**: the contents of the declarations, one
answer per byte of each (`envBytes`). -/
def Module.declaredBytes (m : Module) : Nat :=
  (m.globals.toList.filter (·.init.isNone)).foldl (fun n g => n + g.ty.allocSize) 0

/-- **The blocks the environment can name** (docs: calls, "Blocks the environment can name"),
`globals`, `funcs` and `decls` being the module's blocks (`Addrs`): those of the globals and the
definitions that are not local to the module (`Module.localGlobals`, `Module.localFns`: `internal`
or `private` linkage, and no alias, ifunc or `@llvm.used` names them; "This corresponds to the
notion of the `static` keyword in C", `LangRef c46feed:224-227`), of the declarations, and the null
block (`0`, from which the environment makes its pointers without provenance, `envPtr`). A block
address is local to its function. -/
def Module.namedBlocks (m : Module) (globals funcs decls : Array Ptr) : List BlockId :=
  0 :: (globals.toList.zipIdx.filterMap fun (p, g) =>
      if m.localGlobals.contains g then none else some p.blk) ++
    (funcs.toList.zipIdx.filterMap fun (p, f) =>
      if m.localFns.contains f then none else some p.blk) ++
    decls.toList.map (·.blk)

/-- Initialise the module's memory and address table (docs: modules and global values, "Globals,
functions and labels as blocks"; calls, "Function pointers and code blocks"). A global's block has
its address space as its home (`Global.space`, `Fixed.space`). `unnamed_addr` constants and
functions may be merged or duplicated (LangRef "Global Variables", "Functions"), so their blocks are
`unnamed`: their addresses are not observable (`Mem.unnamedAt`). A label address, reachable or not,
is defined only as an `indirectbr` operand or compared with null, and its bits may not be inspected
(LangRef `blockaddress`), so its block is a `label` (`Mem.labelAt`). Both flags are given at
allocation, as is `kept`, a global exempt from the localization refusal (`Module.locKept`, asked
only in a module that declares `pthread_create`, `Module.declaresCreate`). The
table records the blocks the environment can name (`Module.namedBlocks`). A module
only a launch initialises (`Module.launchOnly`) is `unsupported` here.

A declaration's contents are those of the module that defines it (LangRef "Global Variables"),
which this module does not hold: they are the environment's, one answer per byte, read once here
and then held in memory like any other byte (`Val.ofEnv`), in global order after the initialisers
of the globals before it. A pointer loaded from them has no provenance: an access through it is
`unsupported`, UB at address 0 (`Mem.noprovAccess`). From the first environment step on, the block
is named and escapes, so a step that may write other memory havocs it as any escaped block. -/
def initModule (m : Module) : MG H Unit :=
  if m.launchOnly then
    unsupported "a module with a GPU kernel or a global the launch gives: initialised by a launch"
  else do
    let mut globals := #[]
    for g in m.globals do
      let c ← chooseInt
      -- `globals.size` is `g`'s index
      globals := globals.push (← LHeap.access ‹Who› (.allocGlobal g.ty.allocSize g.blockAlign g.isConst c
        (g.isConst && g.unnamedAddr) g.space .all (m.declaresCreate && m.locKept globals.size)))
    let funcs ← allocCode m.funcs.size m.unnamedFns.contains
    let decls ← allocCode m.decls.size
    let mut blocks := []
    for (fn, f) in m.funcs.toList.zipIdx do
      for l in List.range fn.addrCount do
        let c ← chooseInt
        blocks := ((f, l), (← LHeap.access ‹Who› (.allocFunc c false true))) :: blocks
    modify fun s => s.setAddrs
      { globals, funcs, decls, blocks, named := m.namedBlocks globals funcs decls,
        allOptnone := m.allOptnone, errno := Start.errnoAddr m globals }
    for (g, p) in m.globals.toList.zip globals.toList do
      match g.init with
      | some c =>
        let v ← c.eval
        LHeap.access ‹Who› (.initGlobal p.blk g.ty v)
      | none =>
        let ks ← chooseEnvs g.ty.allocSize
        LHeap.access ‹Who›
          (.initGlobal p.blk (.arr g.ty.allocSize (.int 8)) (Val.ofEnv g.ty.allocSize ks))

/-- The stack below the entry function of a whole-program run: the start frame
(`EnvFrame.start`), which runs the exit handlers when the entry function returns (C17 5.1.2.2.3,
7.22.4.4). -/
def rootStack : List CallFrame := [.env EnvFrame.start]

/-- Run a call of `f` with `args` from the initial state: initialise the module, then the
machine (docs: program logic, "Whole program runs") above the start frame (`rootStack`), so that the
exit handlers run when `f` returns. An exception unwinding out of the entry function is `trap` (the
C++ runtime calls `std::terminate`, which runs no handler; docs: calls, "How a frame ends: return or
unwind"; calls, "Uncaught exceptions: cleanups, then trap"). -/
def run (cfg : SemCfg) (m : Module) (f : FnId) (args : List Val) : MG H Ret :=
  haveI : Who := Who.main
  do
    initModule m
    match ← runM (sem cfg m) (.call { code := .fn f, args } rootStack) with
    | .unwind _ => throw .trap
    | r => return r

/-- **Run the program `m`** (docs: modules and global values, "The start link"): link it with the
C library's start file and data (`Start.link`), then run the linked module from its start
function, which calls `main` with its arguments (`IR.run`, unchanged). The link's ctype tables
take the extent of `cfg`'s target fact `ctype-signed-char`. A module the link refuses is
`unsupported`. -/
def runProgram (cfg : SemCfg) (m : Module) : MG H Ret :=
  match Start.link m cfg.ctypeSignedChar with
  | .ok lm => run cfg lm (Start.startFn lm) []
  | .error why => unsupported s!"the start link: {why}"

/-- The whole-program run at fixed oracles from an empty memory, the tests' entry point. The
fuelled driver `Exec.run` runs the same machine and, from the same setup (`Exec.callSetup`), agrees
with it on every run that ends within its fuel (`Exec.runAt_of_done`); the interpreter's own setup
also allocates `argv` (`Exec.run_done`). -/
def runAt (cfg : SemCfg) (m : Module) (f : FnId) (args : List Val) (o : Orc := Orc.zero) :
    T Event (Except Outcome Ret × St) :=
  (run cfg m f args).run o { mem := Mem.empty }

end LLVM2Lean.IR
