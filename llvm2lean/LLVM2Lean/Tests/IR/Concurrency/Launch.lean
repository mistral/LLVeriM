import LLVM2Lean.IR.Concurrency.Launch
import LLVM2Lean.Tests.Frontend.Elab.AddrSpace

/-!
# Tests of the GPU launch as a pool program (`LLVM2Lean/IR/Concurrency/Launch.lean`)

The corpus kernels without barriers (CUDA sources compiled by Clang 23.1.5 for
`nvptx64-nvidia-cuda`, `Launch/*.ll`), launched in the pool over the whole memory with
the region check (`Regioned Mem`), at -O0 and -O2. The expected outputs are computed by hand from
the CUDA sources, on inputs whose floating-point arithmetic is exact (small integers). The launches
run over the sequentially consistent heap with no race rule, so they are LangRef's results only
for race-free kernels (`k01`; not `k07`, whose threads race on `g_counter`; `Launch/Rule.lean`
runs `k07` under the race rule):

* `k01_vecadd`: `c[i] = a[i] + b[i]` over a grid-stride loop, so with 4 threads and 6 elements the
  first two threads go round twice;
* `k07_local_const`: a `__constant__` table (`externally_initialized`: its bytes are the host's,
  here the environment's answers equal to the CUDA initialiser), a per-thread `float tmp[32]`
  indexed dynamically, a device function, and a `__device__` counter every thread writes. CUDA
  contracts by default: its products, stored to `tmp` and returned by the device function, reach
  a `contract` addition through memory or a call, so its runs are `unsupported` at the first such
  addition (docs: floating point, "Floating-point contraction across passes"); the launch's values
  are checked on the kernel without its `contract` flags (`k07O0nc`, `k07O2nc`).

And the launch's own rules: a configuration the kernel's annotations do not admit is a launch
failure (no thread runs, not UB); an access to another group's shared block is UB; a function that
is not a kernel is not launched. Lake does not track the `.ll` files (`include_str`): touch this
file after editing one.
-/

namespace LLVM2Lean.Tests.IR.Concurrency.Launch

open LLVM2Lean FVM LLVM2Lean.IR FVM.Concurrency FVM.Memory.Binding FVM.Memory.WeakModels FVM.Memory.Races
open LLVM2Lean.Tests.Frontend.Elab.AddrSpace (elabGpu)
variable {w : Who}

/-! ## Helpers -/

/-- The IEEE single-precision bits of a natural number below `2^24` (exact). -/
def f32 (n : Nat) : Nat :=
  if n = 0 then 0 else ((127 + n.log2) <<< 23) ||| ((n - 2 ^ n.log2) <<< (23 - n.log2))

#guard f32 1 == 0x3F800000 && f32 2 == 0x40000000 && f32 3 == 0x40400000 && f32 181 == 0x43350000

/-- The four little-endian bytes of a 32-bit value. -/
def le32 (x : Nat) : List Nat := [x % 256, x / 256 % 256, x / 65536 % 256, x / 16777216 % 256]

/-- The bytes of `float`s of integer values. -/
def floats (ns : List Nat) : List Nat := ns.flatMap (le32 ∘ f32)

/-- The bytes of `i32`s. -/
def ints (ns : List Nat) : List Nat := ns.flatMap le32

/-- The blocks of home space 1 of a heap, in allocation order: the module's global-memory globals,
then the host's buffers (`launchBuffer`). -/
def space1 (h : Heap) : List BlockId :=
  (List.range h.blocks.size).filter fun b => (h.blocks[b]?).any (·.space == 1)

/-- The last `n` blocks of space 1: the host's buffers. -/
def buffers (h : Heap) (n : Nat) : List BlockId := (space1 h).drop ((space1 h).length - n)

/-- Block `b` of the heap holds `bytes` from offset 0. -/
def holds (h : Heap) (b : BlockId) (bytes : List Nat) : Bool :=
  (h.toMem {}).readBytes b 0 bytes.length == bytes.map fun x => Byte.ofBits (BitVec.ofNat 8 x)

/-- **A launch** of `src`'s first kernel (`m` changed by `adj`) at configuration `c`, the
`externally_initialized` globals' bytes `rest`, the kernel's arguments the buffers `bufs` then the
values `scalars`, under the scheduler `sched`: its end, if the module elaborates and checks. -/
def launch (src : String) (c : LaunchCfg) (rest : List Nat) (bufs : List (List Nat))
    (scalars : List Val := []) (sched : Nat → Nat := fun _ => 0)
    (adj : IR.Module → IR.Module := id)
    (kernel : Option FnId := none) : Option LOut :=
  match elabGpu src with
  | .error _ => none
  | .ok m =>
    let m := adj m
    if !m.check then none else
    match kernel <|> m.kernels.head?.map (·.fn) with
    | none => none
    | some k =>
      let args : MG (Regioned Mem) (List Val) := do
        let ps ← bufs.mapM launchBuffer
        return ps ++ scalars
      match Concurrency.run (launchProg (H := Mem) {} m k) (launchPOrc c rest sched)
          (launchInit args { mem := Mem.empty }) with
      | .ret _ o => some o
      | .div _ => none

/-- How a launch ended, over any heap: `ok` (every thread ended, the host's status success),
`launch failure` (the host's status failure, only the host in the pool), a thread's UB with its
message, another error, or a stop with the host not finished. -/
def describe {μ σ C : Type} : Option (Out σ μ Outcome Event C Ret) → String
  | none => "no run"
  | some (.ok (), k) =>
    match (k.get .root).map (·.status) with
    | some (Status.done (Ret.ret v)) =>
      if v == launchOkVal then s!"ok {k.thr.length}"
      else if v == launchFailVal && k.thr.length == 1 then "launch failure"
      else "other status"
    | _ => "stuck"
  | some (.error (i, .err (.ub msg)), _) => s!"ub in {i.enc}: {msg}"
  | some (.error (i, .err (.unsupported msg)), _) => s!"unsupported in {i.enc}: {msg}"
  | some (.error (i, .err _), _) => s!"error in {i.enc}"
  | some (.error (i, .join t _), _) => s!"join fault {i.enc} {t.enc}"
  | some (.error (i, .bar _ why), _) => s!"barrier fault {i.enc}: {repr why}"

/-- The final heap of a launch that ended. -/
def heapOf : Option LOut → Heap
  | some (_, k) => k.mem
  | none => { blocks := #[], contents := {} }

/-! ## `k01_vecadd` -/

/-- `k01_vecadd` at -O0. -/
def k01O0 : String := include_str "Launch/k01_vecadd.nvptx.O0.ll"
/-- `k01_vecadd` at -O2. -/
def k01O2 : String := include_str "Launch/k01_vecadd.nvptx.O2.ll"

/-- `<<<2, 2>>>`: two groups of two threads. -/
def c22 : LaunchCfg := { grid := { x := 2, y := 1, z := 1 }, block := { x := 2, y := 1, z := 1 } }
/-- `<<<1, 1>>>`: one thread. -/
def c11 : LaunchCfg := { grid := { x := 1, y := 1, z := 1 }, block := { x := 1, y := 1, z := 1 } }
/-- `<<<1, 4>>>`: one group of four threads. -/
def c14 : LaunchCfg := { grid := { x := 1, y := 1, z := 1 }, block := { x := 4, y := 1, z := 1 } }
/-- `<<<1, 2>>>`: one group of two threads. -/
def c12 : LaunchCfg := { grid := { x := 1, y := 1, z := 1 }, block := { x := 2, y := 1, z := 1 } }

/-- `vecadd(a, b, c, 6)` with `a = 1..6`, `b = 10, 20, …, 60`, `c` zero. -/
def vecadd (src : String) (c : LaunchCfg) (sched : Nat → Nat := fun _ => 0)
    (adj : IR.Module → IR.Module := id) : Option LOut :=
  launch src c []
    [floats [1, 2, 3, 4, 5, 6], floats [10, 20, 30, 40, 50, 60], floats (List.replicate 6 0)]
    [.int 32 (.val 6)] sched adj

/-- The launch ended with every thread, and `c = a + b`. -/
def vecaddOk (o : Option LOut) (threads : Nat) : Bool :=
  describe o == s!"ok {threads + 1}" &&
    (buffers (heapOf o) 3).getLast?.any (holds (heapOf o) · (floats [11, 22, 33, 44, 55, 66]))

-- Two groups of two threads, at -O0 and -O2, under the lowest-first and two other schedules.
#guard vecaddOk (vecadd k01O0 c22) 4
#guard vecaddOk (vecadd k01O2 c22) 4
#guard vecaddOk (vecadd k01O0 c22 (fun n => n)) 4
#guard vecaddOk (vecadd k01O2 c22 (fun n => n % 3)) 4
-- One thread does the whole loop; one group of four.
#guard vecaddOk (vecadd k01O0 c11) 1
#guard vecaddOk (vecadd k01O2 c11) 1
#guard vecaddOk (vecadd k01O2 c14) 4

/-! ## Launch failures -/

/-- `k01` annotated `"nvvm.maxntid"="2"`: at most two threads per group. -/
def maxntid2 (m : IR.Module) : IR.Module :=
  { m with kernels := m.kernels.map fun k => { k with launch := { maxntid := some [2] } } }

-- Two threads per group are admitted, four are a launch failure: no thread runs, and `c` is not
-- even allocated (the host stops before the module's memory).
#guard vecaddOk (vecadd k01O2 c22 (adj := maxntid2)) 4
#guard describe (vecadd k01O2 c14 (adj := maxntid2)) == "launch failure"
#guard (heapOf (vecadd k01O2 c14 (adj := maxntid2))).blocks.size == Mem.empty.blocks.size
-- Outside PTX's limits: an empty grid, a group of 2048 threads.
#guard describe (vecadd k01O2 { c22 with grid := { x := 0, y := 1, z := 1 } }) == "launch failure"
#guard describe (vecadd k01O0 { c22 with block := { x := 2048, y := 1, z := 1 } }) ==
  "launch failure"

/-! ## `k07_local_const` -/

/-- `k07_local_const` at -O0. -/
def k07O0 : String := include_str "Launch/k07_local_const.nvptx.O0.ll"
/-- `k07_local_const` at -O2. -/
def k07O2 : String := include_str "Launch/k07_local_const.nvptx.O2.ll"
/-- `k07_local_const` at -O0, without its `contract` flags: no contraction to refuse. -/
def k07O0nc : String := k07O0.replace " contract " " "
/-- `k07_local_const` at -O2, without its `contract` flags. -/
def k07O2nc : String := k07O2.replace " contract " " "

#guard (k07O0nc.splitOn "contract").length == 1 && (k07O2nc.splitOn "contract").length == 1

/-- `localconst(in, out, idx)` with `in` all `1.0`, `idx = 0, 1`, `coef`'s bytes the CUDA
initialiser `1, …, 8` and `g_counter`'s zero, as the host would write them. Thread `t` computes
`tmp[j] = coef[j % 8]`, so `out[t] = tmp[t] + poly(coef, 1, 8) + poly(tmp, 1, 32)
= (t + 1) + 36 + 144`, and writes `g_counter = 1`. -/
def localconst (src : String) (c : LaunchCfg) (sched : Nat → Nat := fun _ => 0) : Option LOut :=
  launch src c (floats [1, 2, 3, 4, 5, 6, 7, 8] ++ ints [0])
    [floats (List.replicate 64 1), floats [0, 0], ints [0, 1]] [] sched

/-- The launch ended with every thread, `out = 181, 182` and `g_counter = 1`. -/
def localconstOk (o : Option LOut) (threads : Nat) : Bool :=
  describe o == s!"ok {threads + 1}" &&
    ((buffers (heapOf o) 3)[1]?).any (holds (heapOf o) · (floats [181, 182])) &&
    ((space1 (heapOf o)).head?).any (holds (heapOf o) · (ints [1]))

-- Every thread stores `1` to `g_counter`, non-atomically: a write–write race already in one group
-- of two threads, and with two groups also on `out[t]` (both groups' threads `0` and `1` write it).
-- The launch runs over `Mem` (sequential consistency) with no race rule (`Launch.lean`, "Launch
-- results, without and with the race rule"), so these values are SC results; under LangRef a
-- later read of `g_counter` would be `undef`. No read races here, so under the rule the values are
-- the same and only the races are reported (`Launch/Rule.lean`).
#guard localconstOk (localconst k07O0nc c12) 2
#guard localconstOk (localconst k07O2nc c12) 2
#guard localconstOk (localconst k07O0nc c22) 4
#guard localconstOk (localconst k07O2nc c22 (fun n => n)) 4
-- With its `contract` flags, as compiled: a product reaches a `contract` addition through `tmp`
-- or a return, which LLVM may fuse once a pass has forwarded it, so the first thread to reach one
-- ends `unsupported` (`Elab.contractCrosses`).
#guard describe (localconst k07O0 c12) == s!"unsupported in 1: {contractionRefused}"
#guard describe (localconst k07O2 c12) == s!"unsupported in 1: {contractionRefused}"
#guard describe (localconst k07O0 c22) == s!"unsupported in 1: {contractionRefused}"
#guard describe (localconst k07O2 c22 (fun n => n)) == s!"unsupported in 7: {contractionRefused}"

/-! ## Regions -/

/-- A kernel whose group-0 threads store `7` to their group's `tile`, thread 0 publishing the
tile's generic address through `slot`, and whose other groups' threads load through the published
address: another group's shared block. -/
def leakSrc : String := LLVM2Lean.Tests.Frontend.Elab.AddrSpace.nv "
@tile = internal addrspace(3) global i32 undef, align 4

define ptx_kernel void @leak(ptr %slot) {
entry:
  %g = call i32 @llvm.nvvm.read.ptx.sreg.ctaid.x()
  %t = call i32 @llvm.nvvm.read.ptx.sreg.tid.x()
  %first = icmp eq i32 %g, 0
  br i1 %first, label %own, label %other
own:
  %tp = addrspacecast ptr addrspace(3) @tile to ptr
  store i32 7, ptr %tp, align 4
  %t0 = icmp eq i32 %t, 0
  br i1 %t0, label %publish, label %done
publish:
  store ptr %tp, ptr %slot, align 8
  br label %done
other:
  %p = load ptr, ptr %slot, align 8
  %v = load i32, ptr %p, align 4
  br label %done
done:
  ret void
}

declare noundef range(i32 0, 2147483647) i32 @llvm.nvvm.read.ptx.sreg.ctaid.x()
declare noundef range(i32 0, 1024) i32 @llvm.nvvm.read.ptx.sreg.tid.x()
"

-- Under the lowest-first schedule group 0 runs first; thread 2, of group 1, loads through group
-- 0's tile: UB of the region rule.
#guard describe (launch leakSrc c22 [] [List.replicate 8 0]) ==
  s!"ub in {(Tid.root.child 2).enc}: access to a block of another group's or another thread's " ++
    "region of the launch"
-- With one group, nobody loads: the launch ends.
#guard describe (launch leakSrc c12 [] [List.replicate 8 0]) == "ok 3"

-- A function that is not a kernel (`leak`'s module has one function, the kernel, at `0`; id `1`
-- is none).
#guard (describe (launch leakSrc c12 [] [List.replicate 8 0] (kernel := some 1))).startsWith
  "unsupported in 0"

/-! ## The theorems, instantiated -/

/-- **`launch_one` on a module without the thread library**: the empty module's launch at its
thread's machine state runs as the kernel's loop. -/
example (po : POrc) (n : Nat) (p : GpuCtx) (g : FVM.GpuKit.BarBook) (hs : StG (Regioned Mem))
    (hh h : List Event) (s : KSt) (st : StG (Regioned Mem)) :
    Out.kernel <$> iter (poolStep (launchProg (H := Mem) {} {} 0) po) (n, kCfg p g hs hh h s st) =
      T.mapEv tagK ((iter (haveI : Who := Who.launched kTid p; kstep {} {} kTid) s).run
        (po.thr kTid) st) >>= kernelEnd :=
  launch_one {} {} 0 rfl rfl po n p g hs hh h s st

-- A one-thread launch of `k01` read as its thread's end (`Out.kernel`): the kernel returned.
#guard match vecadd k01O2 c11 with
  | some o => (Out.kernel o).any fun (r, _) => (r matches .ok (.ret .unit))
  | none => false

/-- **`hostStart_noKernel`**: a function that is not a kernel is not launched. -/
example (args : MG (Regioned Mem) (List Val)) (o : Orc) (s : StG (Regioned Mem)) :
    (hostStart ({} : IR.Module) 0 args).run o s =
      .ret [] (.error (.unsupported "a launch of a function that is not a kernel"), s) :=
  hostStart_noKernel (Module.kernel?_eq_none rfl 0) args o s

/-- **The sequential guard on a kernel module**: a module with a kernel is one only a launch
initialises, so its sequential run is `unsupported`. -/
example (cfg : SemCfg) (o : Orc) (s : St) (f : FnId) :
    (IR.run cfg ({ kernels := [{ fn := 0 }] } : IR.Module) f []).run o s =
      .ret [] (.error (.unsupported
        "a module with a GPU kernel or a global the launch gives: initialised by a launch"), s) :=
  run_launchOnly cfg (Module.launchOnly_of_kernel (by simp)) f [] o s

/-- **`launch_one_run` at a `<<<1, 1>>>` launch under the lowest-first scheduler** (`launchPOrc`'s
default): the configuration has one thread and the scheduler picks the host at steps 2 and 3, so
the launch's run is the host's setup then the kernel's loop, for any module without the thread
library and any setup the host's first step makes. -/
example (cfg : SemCfg) (m : IR.Module) (k : FnId) (hm : m.threaded = false)
    (hb : m.usesBarrier = false) (args : MG (Regioned Mem) (List Val)) (s₀ : StG (Regioned Mem)) {l : List Event}
    {ct : CallTarget} {tabs : List Addrs} {s₁ : StG (Regioned Mem)}
    (hst : (haveI : Who := Who.ofTid .root; hostStart m k args).run ((launchPOrc c11).thr .root) s₀ =
      .ret l (.ok (.cont (.spawning c11 ct tabs 0)), s₁)) :
    Out.kernel <$> Concurrency.run (launchProg (H := Mem) cfg m k) (launchPOrc c11)
        (launchInit args s₀) =
      T.prepend (tagEv .root l ++ [(.root, .spawn kTid)])
        (T.mapEv tagK ((iter (haveI : Who := Who.launched kTid (c11.ctx 0); kstep cfg m kTid)
          (.call ct [])).run
          ((launchPOrc c11).thr kTid) (launchChild c11 tabs 0 s₁)) >>= kernelEnd) :=
  launch_one_run cfg m k hm hb (launchPOrc c11) args s₀ c11 rfl rfl rfl rfl hst

end LLVM2Lean.Tests.IR.Concurrency.Launch
