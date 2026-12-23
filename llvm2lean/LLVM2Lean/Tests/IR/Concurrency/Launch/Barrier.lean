import LLVM2Lean.Tests.IR.Concurrency.Launch

/-!
# Tests of the barriers of a GPU launch (`LLVM2Lean/IR/Concurrency/Launch.lean`, "Barriers")

A module that calls `llvm.nvvm.barrier.cta.sync.aligned.all(i32 0)` is launched with one strict
barrier per group, each thread arriving at its group's barrier with the key of the barrier's
dynamic instance (`IR/Gpu/Barrier.lean`) and dropping its slot when the kernel returns:

* small hand-written kernels: a message across the barrier, a barrier in a device function called
  twice, a loop of uniform trip count, nested loops; an early `return` before a barrier
  (UB, `BarFail.exit`: PTX's `.aligned` makes it so); threads of a group
  at two different barrier calls, or at one call in different iterations of a loop around it or
  around a call below it (UB, `BarFail.diverge`); an irreducible cycle (`unsupported`);
* the corpus kernels with barriers (CUDA sources compiled by Clang 23.1.5 for
  `nvptx64-nvidia-cuda`, `Launch/*.ll`) at -O0 and -O2: `k03_reduce` (the tree reduction, then a
  system-scope `atomicrmw fadd`), `k06_dynshared` (dynamic shared memory), `k09_divergent` (a
  divergent barrier, a loop of thread-dependent trip count), `k02_tiled_matmul`, under several
  schedules. Expected outputs are computed by hand from the CUDA sources, on inputs whose
  floating-point arithmetic is exact.

The launches run over the sequentially consistent heap with no race rule (`Launch.lean`, "Launch
results, without and with the race rule"): the expected values are LangRef's because these kernels
are race-free, their shared accesses separated by the barrier (and `k03`'s `out` written by an
atomic), except where a test says otherwise: `swap` launched with two groups races on `out`.
`Launch/Rule.lean` checks it for `swap` (one group), `k03` and `k06`: no race, and the same values
under the rule; for the two-group `swap`, the two races on `out` and no racing read.

Lake does not track the `.ll` files (`include_str`): touch this file after editing one.
-/

namespace LLVM2Lean.Tests.IR.Concurrency.Launch.Barrier

open LLVM2Lean FVM LLVM2Lean.IR FVM.Concurrency FVM.Memory.Binding FVM.Memory.WeakModels FVM.Memory.Races
open FVM.GpuKit
open LLVM2Lean.Tests.IR.Concurrency.Launch
variable {w : Who}

/-- The schedules every barrier test runs under: lowest-first, round-robin by step, and two
others. -/
def scheds : List (Nat → Nat) := [fun _ => 0, fun n => n, fun n => n % 3, fun n => n * 7 + 1]

/-- A barrier fault of a launch, with its reason. -/
def barFault (o : Option LOut) (why : BarFail) : Bool :=
  match o with
  | some (.error (_, .bar _ w), _) => w == why
  | _ => false

/-- The kind of a launch's fault under the pool's classifier (`Fault.kind`) with the launch's pool
kinds (`launchKinds`, `launchProg`'s, below). -/
def faultKind (o : Option LOut) : Option FVM.Memory.ErrKind :=
  match o with
  | some (.error (_, f), _) => some (f.kind MemInst.kind launchKinds)
  | _ => none

/-- A launch's pool kinds are `launchKinds`: every barrier fault UB, an exit-order breach included,
where FVM's default (`PoolKinds.default`) makes it `unsupported` (`BarFail.defaultKind`). -/
example {H : Type} [LShared H] [HeapMem H] (cfg : SemCfg) (m : IR.Module) (k : FnId) :
    (launchProg (H := H) cfg m k).poolKinds = launchKinds := rfl
example : launchKinds.bar .exit = .ub := rfl
example : PoolKinds.default.bar .exit = .unsupported := rfl

/-- **An exit-order breach at a strict barrier** (`BarFail.exit`) is UB: a thread ends without the
barrier instance another thread of its group executes, which PTX's `.aligned` makes undefined
(docs: threads and GPU launches, "Barrier exit-order breaches"). -/
def exitUB (o : Option LOut) : Bool :=
  barFault o .exit && faultKind o == some .ub

/-- A divergence at a strict barrier (`BarFail.diverge`) is UB. -/
def divergeUB (o : Option LOut) : Bool :=
  barFault o .diverge && faultKind o == some .ub

/-! ## Hand-written kernels -/

/-- Each thread stores `t + 1` to the shared `s[t]`, waits at the barrier, then copies its
neighbour's `s[(t + 1) % 2]` to `out[t]`: the barrier orders the neighbour's store before the
load, so `out = [2, 1]` under every schedule. -/
def swapSrc : String := LLVM2Lean.Tests.Frontend.Elab.AddrSpace.nv "
@s = internal addrspace(3) global [2 x i32] undef, align 4

define ptx_kernel void @swap(ptr %out) {
entry:
  %t = call i32 @llvm.nvvm.read.ptx.sreg.tid.x()
  %t1 = add i32 %t, 1
  %ti = zext i32 %t to i64
  %sp = getelementptr inbounds [4 x i8], ptr addrspace(3) @s, i64 %ti
  store i32 %t1, ptr addrspace(3) %sp, align 4
  call void @llvm.nvvm.barrier.cta.sync.aligned.all(i32 0)
  %n = and i32 %t1, 1
  %ni = zext i32 %n to i64
  %np = getelementptr inbounds [4 x i8], ptr addrspace(3) @s, i64 %ni
  %v = load i32, ptr addrspace(3) %np, align 4
  %op = getelementptr inbounds [4 x i8], ptr %out, i64 %ti
  store i32 %v, ptr %op, align 4
  ret void
}

declare void @llvm.nvvm.barrier.cta.sync.aligned.all(i32) #0
declare noundef range(i32 0, 1024) i32 @llvm.nvvm.read.ptx.sreg.tid.x()

attributes #0 = { convergent nocallback nounwind }
"

#guard scheds.all fun sch =>
  let o := launch swapSrc c12 [] [ints [0, 0]] (sched := sch)
  describe o == "ok 3" && (buffers (heapOf o) 1).head?.any (holds (heapOf o) · (ints [2, 1]))
-- Two groups: each has its own barrier and its own `s`, but `out` is indexed by the thread's id
-- in its group, so both groups' threads `t` write `out[t]`, non-atomically and unordered: a
-- write–write race on `out` (with equal values). The launch runs over `Mem` with no race rule, so
-- `[2, 1]` is the SC result; under LangRef a later read of `out` would be `undef`. No read races,
-- so the rule keeps the values and reports the two races (`Launch/Rule.lean`, `swap`).
#guard scheds.all fun sch =>
  let o := launch swapSrc c22 [] [ints [0, 0]] (sched := sch)
  describe o == "ok 5" && (buffers (heapOf o) 1).head?.any (holds (heapOf o) · (ints [2, 1]))

/-- Thread `0` returns before the barrier the other threads reach: under the strict barrier of
`.aligned`, a fault whichever comes first (its drop while another waits, or an arrival after its
drop: `BarFail.exit`), of kind UB (`exitUB`). -/
def earlySrc : String := LLVM2Lean.Tests.Frontend.Elab.AddrSpace.nv "
define ptx_kernel void @early(ptr %out) {
entry:
  %t = call i32 @llvm.nvvm.read.ptx.sreg.tid.x()
  %z = icmp eq i32 %t, 0
  br i1 %z, label %done, label %wait
wait:
  call void @llvm.nvvm.barrier.cta.sync.aligned.all(i32 0)
  br label %done
done:
  ret void
}

declare void @llvm.nvvm.barrier.cta.sync.aligned.all(i32) #0
declare noundef range(i32 0, 1024) i32 @llvm.nvvm.read.ptx.sreg.tid.x()

attributes #0 = { convergent nocallback nounwind }
"

#guard scheds.all fun sch => exitUB (launch earlySrc c12 [] [ints [0]] (sched := sch))
#guard scheds.all fun sch => exitUB (launch earlySrc c14 [] [ints [0]] (sched := sch))
-- One thread per group: the barrier completes with its one member, no UB.
#guard describe (launch earlySrc c11 [] [ints [0]]) == "ok 2"

/-- Thread `0` waits at one barrier call, the others at another: arrivals of one phase with
different keys (`BarFail.diverge`). -/
def splitSrc : String := LLVM2Lean.Tests.Frontend.Elab.AddrSpace.nv "
define ptx_kernel void @split(ptr %out) {
entry:
  %t = call i32 @llvm.nvvm.read.ptx.sreg.tid.x()
  %z = icmp eq i32 %t, 0
  br i1 %z, label %a, label %b
a:
  call void @llvm.nvvm.barrier.cta.sync.aligned.all(i32 0)
  br label %done
b:
  call void @llvm.nvvm.barrier.cta.sync.aligned.all(i32 0)
  br label %done
done:
  ret void
}

declare void @llvm.nvvm.barrier.cta.sync.aligned.all(i32) #0
declare noundef range(i32 0, 1024) i32 @llvm.nvvm.read.ptx.sreg.tid.x()

attributes #0 = { convergent nocallback nounwind }
"

#guard scheds.all fun sch => divergeUB (launch splitSrc c12 [] [ints [0]] (sched := sch))

/-- A device function with a barrier, called twice from one call site in a loop of uniform trip
count, and once from another call site: every thread's arrivals carry the same keys, phase by
phase (the callee's activations are new ones, the caller's loop counts the calls). With `bad`, thread `0` calls it from the second
call site first: its first arrival's key names another call site (`BarFail.diverge`). -/
def callsSrc (bad : Bool) : String := LLVM2Lean.Tests.Frontend.Elab.AddrSpace.nv ("
define void @sync() #1 {
  call void @llvm.nvvm.barrier.cta.sync.aligned.all(i32 0)
  ret void
}

define ptx_kernel void @calls(ptr %out) #1 {
entry:
  %t = call i32 @llvm.nvvm.read.ptx.sreg.tid.x()
  %z = icmp eq i32 %t, 0
  %first = and i1 %z, " ++ (if bad then "true" else "false") ++ "
  br i1 %first, label %tail, label %loop
loop:
  %i = phi i32 [ 0, %entry ], [ %i1, %loop ]
  call void @sync() #1
  %i1 = add i32 %i, 1
  %c = icmp ult i32 %i1, 2
  br i1 %c, label %loop, label %tail
tail:
  call void @sync() #1
  ret void
}

declare void @llvm.nvvm.barrier.cta.sync.aligned.all(i32) #0
declare noundef range(i32 0, 1024) i32 @llvm.nvvm.read.ptx.sreg.tid.x()

attributes #0 = { convergent nocallback nounwind }
attributes #1 = { convergent }
")

#guard scheds.all fun sch => describe (launch (callsSrc false) c12 [] [ints [0]] (sched := sch)) ==
  "ok 3"
#guard scheds.all fun sch => barFault (launch (callsSrc true) c12 [] [ints [0]] (sched := sch))
  .diverge

/-- A barrier call in a loop of three iterations, reached at iteration `i` when `i = 2` or `i`'s
parity is `w`'s. With `w = t` (`bad`), thread `0` reaches it at iterations `0` and `2`, thread `1`
at `1` and `2`: both reach it twice, so a count of each thread's visits to the site would pair
their arrivals, but the first arrivals are at different iterations, different dynamic instances:
`BarFail.diverge`, as PTX's `.aligned` makes it (the condition around the barrier is not
uniform). With `w = 0`, both reach it at iterations `0` and `2`: no UB. -/
def itersSrc (bad : Bool) : String := LLVM2Lean.Tests.Frontend.Elab.AddrSpace.nv ("
define ptx_kernel void @iters(ptr %out) {
entry:
  %t = call i32 @llvm.nvvm.read.ptx.sreg.tid.x()
  br label %loop
loop:
  %i = phi i32 [ 0, %entry ], [ %i1, %latch ]
  %par = and i32 %i, 1
  %mine = icmp eq i32 %par, " ++ (if bad then "%t" else "0") ++ "
  %last = icmp eq i32 %i, 2
  %go = or i1 %mine, %last
  br i1 %go, label %bar, label %latch
bar:
  call void @llvm.nvvm.barrier.cta.sync.aligned.all(i32 0)
  br label %latch
latch:
  %i1 = add i32 %i, 1
  %c = icmp ult i32 %i1, 3
  br i1 %c, label %loop, label %done
done:
  ret void
}

declare void @llvm.nvvm.barrier.cta.sync.aligned.all(i32) #0
declare noundef range(i32 0, 1024) i32 @llvm.nvvm.read.ptx.sreg.tid.x()

attributes #0 = { convergent nocallback nounwind }
")

#guard scheds.all fun sch => barFault (launch (itersSrc true) c12 [] [ints [0]] (sched := sch))
  .diverge
#guard scheds.all fun sch => describe (launch (itersSrc false) c12 [] [ints [0]] (sched := sch)) ==
  "ok 3"

/-- The same through a call: the loop calls a device function whose barrier call is
unconditional, at the iterations `itersSrc` reaches its barrier at. The callee's site and its
activation agree; the caller's site differs in its iteration count (the call-site stack carries
each frame's iteration vector): `BarFail.diverge` with `w = t`, no UB with `w = 0`. -/
def callItersSrc (bad : Bool) : String := LLVM2Lean.Tests.Frontend.Elab.AddrSpace.nv ("
define void @sync() #1 {
  call void @llvm.nvvm.barrier.cta.sync.aligned.all(i32 0)
  ret void
}

define ptx_kernel void @citers(ptr %out) #1 {
entry:
  %t = call i32 @llvm.nvvm.read.ptx.sreg.tid.x()
  br label %loop
loop:
  %i = phi i32 [ 0, %entry ], [ %i1, %latch ]
  %par = and i32 %i, 1
  %mine = icmp eq i32 %par, " ++ (if bad then "%t" else "0") ++ "
  %last = icmp eq i32 %i, 2
  %go = or i1 %mine, %last
  br i1 %go, label %call, label %latch
call:
  call void @sync() #1
  br label %latch
latch:
  %i1 = add i32 %i, 1
  %c = icmp ult i32 %i1, 3
  br i1 %c, label %loop, label %done
done:
  ret void
}

declare void @llvm.nvvm.barrier.cta.sync.aligned.all(i32) #0
declare noundef range(i32 0, 1024) i32 @llvm.nvvm.read.ptx.sreg.tid.x()

attributes #0 = { convergent nocallback nounwind }
attributes #1 = { convergent }
")

#guard scheds.all fun sch => barFault (launch (callItersSrc true) c12 [] [ints [0]] (sched := sch))
  .diverge
#guard scheds.all fun sch =>
  describe (launch (callItersSrc false) c12 [] [ints [0]] (sched := sch)) == "ok 3"

/-- Nested loops of uniform trip counts (two by two) with the barrier in the inner body: four
phases, each thread's inner count starting again at `0` in each outer iteration; no UB. -/
def nestSrc : String := LLVM2Lean.Tests.Frontend.Elab.AddrSpace.nv "
define ptx_kernel void @nest(ptr %out) {
entry:
  br label %outer
outer:
  %i = phi i32 [ 0, %entry ], [ %i1, %olatch ]
  br label %inner
inner:
  %j = phi i32 [ 0, %outer ], [ %j1, %inner ]
  call void @llvm.nvvm.barrier.cta.sync.aligned.all(i32 0)
  %j1 = add i32 %j, 1
  %cj = icmp ult i32 %j1, 2
  br i1 %cj, label %inner, label %olatch
olatch:
  %i1 = add i32 %i, 1
  %ci = icmp ult i32 %i1, 2
  br i1 %ci, label %outer, label %done
done:
  ret void
}

declare void @llvm.nvvm.barrier.cta.sync.aligned.all(i32) #0

attributes #0 = { convergent nocallback nounwind }
"

#guard scheds.all fun sch => describe (launch nestSrc c12 [] [ints [0]] (sched := sch)) == "ok 3"

/-- An irreducible cycle in a module with a barrier: the launch is `unsupported` (its cycles are
not all natural loops, so the iteration vector would not name each visit of a site). -/
def irrSrc : String := LLVM2Lean.Tests.Frontend.Elab.AddrSpace.nv "
define ptx_kernel void @irr(ptr %out) {
entry:
  %t = call i32 @llvm.nvvm.read.ptx.sreg.tid.x()
  %z = icmp eq i32 %t, 0
  br i1 %z, label %a, label %b
a:
  %x = phi i32 [ 0, %entry ], [ %y1, %b ]
  %x1 = add i32 %x, 1
  %ca = icmp ult i32 %x1, 3
  br i1 %ca, label %b, label %done
b:
  %y = phi i32 [ 0, %entry ], [ %x1, %a ]
  %y1 = add i32 %y, 1
  br label %a
done:
  call void @llvm.nvvm.barrier.cta.sync.aligned.all(i32 0)
  ret void
}

declare void @llvm.nvvm.barrier.cta.sync.aligned.all(i32) #0
declare noundef range(i32 0, 1024) i32 @llvm.nvvm.read.ptx.sreg.tid.x()

attributes #0 = { convergent nocallback nounwind }
"

#guard (describe (launch irrSrc c12 [] [ints [0]])).startsWith "unsupported"

/-! ## `k03_reduce`: the tree reduction -/

/-- `k03_reduce` at -O0. -/
def k03O0 : String := include_str "k03_reduce.nvptx.O0.ll"
/-- `k03_reduce` at -O2. -/
def k03O2 : String := include_str "k03_reduce.nvptx.O2.ll"

/-- `reduce(in, out, n)` with `in = 1..n` and `out` zero: each group sums its slice of `in` in
shared memory by halving strides, one barrier per level, and thread `0` adds the group's sum to
`out` with a `monotonic` `atomicrmw fadd`. -/
def reduce (src : String) (c : LaunchCfg) (n : Nat) (sched : Nat → Nat := fun _ => 0) :
    Option LOut :=
  launch src c [] [floats ((List.range n).map (· + 1)), floats [0]] [.int 32 (.val (.ofNat 32 n))]
    sched

/-- The launch ended with every thread and `out` holds `total`. -/
def reduceOk (o : Option LOut) (threads total : Nat) : Bool :=
  describe o == s!"ok {threads + 1}" &&
    (buffers (heapOf o) 1).head?.any (holds (heapOf o) · (floats [total]))

#guard scheds.all fun sch => reduceOk (reduce k03O2 c14 4 sch) 4 10
#guard scheds.all fun sch => reduceOk (reduce k03O0 c14 4 sch) 4 10
-- Two groups of four over `1..8`: `10 + 26`.
#guard reduceOk (reduce k03O2 { c14 with grid := { x := 2, y := 1, z := 1 } } 8) 8 36
#guard reduceOk (reduce k03O0 { c14 with grid := { x := 2, y := 1, z := 1 } } 8 (fun n => n)) 8 36
-- Fewer elements than threads: the others contribute `0`.
#guard reduceOk (reduce k03O2 c14 3 (fun n => n % 3)) 4 6

/-! ## `k06_dynshared`: dynamic shared memory across a barrier -/

/-- `k06_dynshared` at -O0. -/
def k06O0 : String := include_str "k06_dynshared.nvptx.O0.ll"
/-- `k06_dynshared` at -O2. -/
def k06O2 : String := include_str "k06_dynshared.nvptx.O2.ll"

/-- `scale(in, out, 4, 2.0)` on `<<<1, 4>>>` with 16 bytes of dynamic shared memory: each thread
stores `in[t]` to `dyn[t]`, waits, then writes `2 * dyn[(t + 1) % 4]`, so `out = [4, 6, 8, 2]`. -/
def scale (src : String) (sched : Nat → Nat := fun _ => 0) : Option LOut :=
  launch src { c14 with dynShared := 16 } [] [floats [1, 2, 3, 4], floats [0, 0, 0, 0]]
    [.int 32 (.val 4), .int 32 (.val (.ofNat 32 (f32 2)))] sched

#guard scheds.all fun sch =>
  let o := scale k06O2 sch
  describe o == "ok 5" && (buffers (heapOf o) 1).head?.any (holds (heapOf o) · (floats [4, 6, 8, 2]))
#guard scheds.all fun sch =>
  let o := scale k06O0 sch
  describe o == "ok 5" && (buffers (heapOf o) 1).head?.any (holds (heapOf o) · (floats [4, 6, 8, 2]))

/-! ## `k09_divergent`: barrier divergence -/

/-- `k09_divergent` at -O0. -/
def k09O0 : String := include_str "k09_divergent.nvptx.O0.ll"
/-- `k09_divergent` at -O2. -/
def k09O2 : String := include_str "k09_divergent.nvptx.O2.ll"

/-- `divergent(p)` with `p` the `i32`s `ps`, on a group of `ps.length` threads. -/
def divergent (src : String) (ps : List Nat) (sched : Nat → Nat := fun _ => 0) : Option LOut :=
  launch src { c11 with block := { x := ps.length, y := 1, z := 1 } } [] [ints ps] [] sched

-- Two threads, both below 16 and two iterations each: uniform, `p[0] = s[1] = 2 + 2`.
#guard scheds.all fun sch =>
  let o := divergent k09O2 [2, 2] sch
  describe o == "ok 3" && (buffers (heapOf o) 1).head?.any fun b =>
    holds (heapOf o) b (ints [4])
#guard scheds.all fun sch => describe (divergent k09O0 [2, 2] sch) == "ok 3"
-- A thread-dependent trip count: thread 0 leaves the loop and ends while thread 1 reaches the
-- barrier again (`BarFail.exit`).
#guard scheds.all fun sch => exitUB (divergent k09O2 [1, 2] sch)
#guard scheds.all fun sch => exitUB (divergent k09O0 [1, 2] sch)
-- Seventeen threads: thread 16 skips the first barrier. With no iteration it ends while the
-- others wait (`exit`); with one it reaches the loop's barrier while the others are at the first
-- (`diverge`, or `exit` if a thread ends first).
#guard exitUB (divergent k09O2 (List.replicate 17 0))
#guard exitUB (divergent k09O0 (List.replicate 17 0))
#guard divergeUB (divergent k09O2 (List.replicate 16 0 ++ [1]))

/-! ## `k02_tiled_matmul`: two barriers per tile, in a loop -/

/-- `k02_tiled_matmul` at -O0. -/
def k02O0 : String := include_str "k02_tiled_matmul.nvptx.O0.ll"
/-- `k02_tiled_matmul` at -O2. -/
def k02O2 : String := include_str "k02_tiled_matmul.nvptx.O2.ll"

/-- `<<<1, (4, 4)>>>`: one group of sixteen threads in two dimensions. -/
def c44 : LaunchCfg := { grid := { x := 1, y := 1, z := 1 }, block := { x := 4, y := 4, z := 1 } }

/-- `matmul(A, B, C, 4)` on `<<<1, (4, 4)>>>`, `A = 1..16`, `B` the identity. The kernel's tile is
fixed at `T = 16`: each thread fills `As[ty][tx]` and `Bs[ty][tx]`, waits, sums
`As[ty][k] * Bs[k][tx]` over `k < 16`, and waits again. A group of 4×4 threads writes only the
tiles' first four rows and columns, so the sums read shared slots nobody wrote: poison (a fresh
shared block holds no bytes), not UB, and every `C` byte is poison. The launch checks the barriers'
phases (two per iteration of the tile loop, sixteen members, two dimensions). A full tile, 256
threads, runs in the compiled interpreter (`llvm2lean-run --gpu --launch 1:16,16 --launch-ints 16
--launch-buf 1024`: 20 s, 8×8 0.6 s), too slow for a `#guard` here. Each pool step evaluates the
stuck test (`Cfg.stuck`) at most once (`Cfg.readyListOnce`, by `@[csimp]`), not once for each
thread waiting at a strict barrier, which is what keeps these runs that short. -/
def matmul (src : String) (sched : Nat → Nat := fun _ => 0) : Option LOut :=
  launch src c44 []
    [floats ((List.range 16).map (· + 1)),
      floats ((List.range 16).map fun k => if k / 4 = k % 4 then 1 else 0),
      floats (List.replicate 16 0)] [.int 32 (.val 4)] sched

/-- Every byte of `C` (the last buffer) is poison. -/
def matmulOk (o : Option LOut) : Bool :=
  describe o == "ok 17" && (buffers (heapOf o) 1).head?.any fun b =>
    ((heapOf o).toMem {}).readBytes b 0 64 |>.all fun
      | .bits _ pm => pm == 0xff
      | _ => false

#guard matmulOk (matmul k02O2)
#guard matmulOk (matmul k02O0 (fun n => n % 3))

/-! ## `k08_generic`: generic pointers and `isspacep` -/

/-- `k08_generic` at -O0. -/
def k08O0 : String := include_str "k08_generic.nvptx.O0.ll"
/-- `k08_generic` at -O2. -/
def k08O2 : String := include_str "k08_generic.nvptx.O2.ll"

/-- `generic(g, kinds)` on a group of `n` threads, `g` holding 68 floats `1`: each thread classifies
a shared, a global and a local pointer with `isspacep` (`which`: 1 shared, 2 global, 3 local), so
`kinds[3t .. 3t + 2] = 1, 2, 3`. Between its two barriers every thread runs `axpy` on the same
`g[64..67]` and `s[0..3]`, non-atomically: a race when `n > 1`, so only `kinds` (no race) is
checked; the values of `g` are SC results (under the rule, `Launch/Rule.lean`, the racing reads
read poison). -/
def generic (src : String) (n : Nat) (sched : Nat → Nat := fun _ => 0) : Option LOut :=
  launch src { c11 with block := { x := n, y := 1, z := 1 } } []
    [floats (List.replicate 68 1), ints (List.replicate (3 * n) 0)] [] sched

/-- The launch ended with every thread and `kinds` is `1, 2, 3` per thread. -/
def genericOk (o : Option LOut) (n : Nat) : Bool :=
  describe o == s!"ok {n + 1}" &&
    (buffers (heapOf o) 1).head?.any (holds (heapOf o) · (ints ((List.replicate n [1, 2, 3]).flatten)))

#guard genericOk (generic k08O2 1) 1
#guard genericOk (generic k08O0 1) 1
#guard scheds.all fun sch => genericOk (generic k08O2 4 sch) 4
#guard scheds.all fun sch => genericOk (generic k08O0 4 sch) 4

/-! ## The theorems, on the launch's program

`barArrive_run`, `LaunchCfg.book_bar` and `lstep_thr_noBarrier` are applied to concrete calls,
launches and modules. `launch_no_diverge` is stated here for the launch of any module, its
hypothesis that arrivals stay uniform in every reachable configuration (`ArrUniform`) kept as a
hypothesis, which holds at the launch's start. `Launch/Uniform.lean` discharges it for every
configuration a launch reaches, and applies the theorem, for `swap` written as a module term (calls
of intrinsics only, one barrier call outside loops: `launch_arrUniform_leaf`) and for a kernel with
no barrier call (`launch_arrUniform_noBarrier`). `Launch/Frame.lean` reaches the same conclusion
through the reduction to machine steps (`launch_no_diverge_frame`, uniformity per phase) for `swap` and for
`loop`, a module term whose one barrier call is in a loop (`swap_no_diverge`, `loop_no_diverge`),
and `Launch/K03.lean` for `k03` at -O2 as a module term, one barrier site outside its loop and one
inside (`k03_no_diverge`). No divergence is shown for a kernel whose barrier call is below a call
(`calls`, `citers`), for `k02` (two barrier calls in a loop), or the loops above written as
sources (`iters`, `nest`). -/

/-- The call `llvm.nvvm.barrier.cta.sync.aligned.all(i32 0)`. -/
def barCall : Call :=
  { callee := .intrinsic (.gpu .barrierSync), fty := { params := [.int 32], ret := .void },
    args := [{ ty := .int 32, val := .const (.int 32 0) }] }

/-- **`barArrive_run` on the barrier call**: launched thread `root.child 1` (thread `0` of a launch
with one group) whose bookkeeping names barrier `root.child 0` arrives there with the key of the
call's dynamic instance, the call marked answered in its control. -/
example (m : IR.Module) (o : Orc) (s : StG (Regioned Mem)) (s₀ : KSt) (f : FnFrame)
    (st : List CallFrame) (p : GpuCtx) (g : BarBook)
    (hb : g.bars.head? = some (Tid.root.child 0))
    (hn : (StG.enterThread (Tid.root.child 1).enc s).acts.any (·.nosync) = false) :
    (barArrive m (Tid.root.child 1) p g s₀ f st barCall).run o s =
      .ret [] (.ok (.block (.bar (.arrive (Tid.root.child 0) (barKey m g f st)
        (.thr p g.pass (.mach s₀))))), StG.enterThread (Tid.root.child 1).enc s) :=
  barArrive_run o s rfl rfl hb hn

/-- **`launch_no_diverge`, stated for kernel `0` of any module over `Regioned Mem`**: if every
configuration a launch of kernel `0` reaches has arrivals uniform under some `κ` (each thread about
to arrive carries its phase's key), no reachable configuration diverges, under any schedule. It
checks that the theorem applies to the launch's program from `launchInit` (whose `KeysOk` is
discharged inside it, `KeysOk.of_nil`); the uniformity `hu` stays a hypothesis here, discharged for
`swap` in `Launch/Uniform.lean`, and per phase for `swap` and the loop kernel `loop` in
`Launch/Frame.lean` (`swap_no_diverge`, `loop_no_diverge`). -/
example (cfg : SemCfg) (po : POrc) (args : MG (Regioned Mem) (List Val)) (s : StG (Regioned Mem))
    (m : IR.Module) (κ : Tid → Nat → BKey)
    (hu : ∀ l k', Reach (launchProg cfg m 0) po (launchInit args s) l k' → ArrUniform κ k')
    {l l' : List (Ev Event (LShared.Ev (Regioned Mem)))} {k₁ k₂ : Cfg _ _ _ _ _} {i b : Tid}
    (hr : Reach (launchProg cfg m 0) po (launchInit args s) l k₁) :
    ¬ MoveFault (launchProg cfg m 0) po k₁ i l' (.bar b .diverge) k₂ :=
  fun he => launch_no_diverge cfg m 0 po args s κ hu hr he

-- The launch's start records no key, under any `κ`.
example (args : MG (Regioned Mem) (List Val)) (s : StG (Regioned Mem)) (κ : Tid → Nat → BKey) :
    KeysOk κ (launchInit args s) :=
  KeysOk.of_nil rfl

/-- **The launch's start has uniform arrivals**, under any `κ`: it has no barrier yet, so no
arrival to check, and its one thread, the host, runs. The first configuration of every run satisfies `launch_no_diverge`'s `hu`; the
later ones are covered for `swap` in `Launch/Uniform.lean` (`swap_arrUniform`), and for `swap` and
`loop` per phase in `Launch/Frame.lean` (`swap_no_diverge`, `loop_no_diverge`). -/
example (args : MG (Regioned Mem) (List Val)) (s : StG (Regioned Mem)) (κ : Tid → Nat → BKey) :
    ArrUniform κ (launchInit args s) := by
  refine ⟨fun _ _ b _ _ _ _ _ o ho => ?_, ?_⟩
  · have h : (launchInit args s).bars = [] := rfl
    simp [Cfg.bar?, h] at ho
  · exact And.right (arrUniform_of_noBar (κ := κ) (k := launchInit args s)
      (GoodCfg.init (G := fun _ => True) (c₀ := LCtl.start args) trivial))

/-- Two groups of four whose barriers the host has made: `root.child 0` and `root.child 1`. -/
def c24b : LaunchCfg :=
  { c14 with grid := { x := 2, y := 1, z := 1 }, bars := [Tid.root.child 0, Tid.root.child 1] }

/-- **`LaunchCfg.book_bar`**: thread `5` of that launch waits at group `1`'s barrier. -/
example : (c24b.book 5).bars.head? = some (Tid.root.child 1) :=
  LaunchCfg.book_bar _ 5

/-- **`lstep_thr_noBarrier` on the empty module**, which calls no barrier: it
steps its launched threads as `tstepT`. -/
example (k : FnId) (t : Tid) (p : GpuCtx) (g : BarBook) (c : TCtlG (Regioned Mem)) :
    lstep {} ({} : IR.Module) k t (.thr p g c) =
      Next.mapCtl (LCtl.thr p g) <$> (haveI : Who := Who.launched t p; tstepT {} {} t c) :=
  lstep_thr_noBarrier {} rfl k t p g c

end LLVM2Lean.Tests.IR.Concurrency.Launch.Barrier
