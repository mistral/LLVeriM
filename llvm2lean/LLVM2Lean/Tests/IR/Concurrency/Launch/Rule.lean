import LLVM2Lean.Tests.IR.Concurrency.Launch.Barrier
import LLVM2Lean.IR.Concurrency.Bind.RuleLaunch

/-!
# Tests of GPU launches under the race rule (`LLVM2Lean/IR/Concurrency/Bind/RuleLaunch.lean`)

A launch over the poisoning heap (`pLaunchWith`, `launchProg` over `Regioned PMem`) logs every
access; with no read poisoned it is the launch over the logging heap, whose data races `rulePairs`
lists, and under the rule (`ruleLaunchWith`) its racing reads read poison. Each test is one
schedule's run: a sample, not a proof.

* `k07_local_const`: every thread stores `1` to `g_counter`, non-atomically, so one group of two
  threads already has a write–write race on it, found over the poisoning heap and over the logging
  heap (`scRaces`); with two groups also on `out[t]`. No read races, so the run under the rule is
  the run over `Mem`, with the same buffers. The kernel runs without its `contract` flags
  (`k07O0nc`, `k07O2nc`): as compiled, a thread ends `unsupported` at a contraction through memory
  or a call before it writes `g_counter` (`Launch.lean`).
* a message from a writer to a reader: within one group across a barrier, no race and the value
  passes; without the barrier, or across two groups (a barrier orders only its own group), the
  read races, reads poison, and the value copied is poison, a branch on it UB. Over `Mem` (no rule)
  the value passes in every case.
* the race-free barrier kernels `k03_reduce` and `k06_dynshared`, and `swap` (a message through
  shared memory across the barrier): no race, and under the rule the results of
  `LLVM2Lean/Tests/IR/Concurrency/Launch/Barrier.lean`, under the same schedules; `swap` over two groups races
  on `out` (both groups write it), not on the groups' own `s`.
* the racy corpus kernel `k08_generic`: its threads run `axpy` on the same `g[64..67]` and shared
  `s[0..3]` between two barriers, non-atomically. With one thread nothing races; with four, the
  reads of `axpy` race and read poison under the rule, at a fixpoint, and the launch still ends
  with `kinds` (written by each thread at its own place) as over `Mem`.

And the launch's guard (`launchGuard`, `IR/Gpu/Region.lean`), over the whole memory and over the
poisoning heap: a launched thread's `free` is `unsupported` (its `malloc` alone runs), and so is
its `pthread_exit` when the stack it frees holds a block (with none it ends the thread); under
`SemCfg.noaliasExact`, so is an activation with a `noalias` parameter, the kernel's or a device
function's, while with the exact check off the same kernels run.

Lake does not track the `.ll` files (`include_str`): touch this file after editing one.
-/

namespace LLVM2Lean.Tests.IR.Concurrency.Launch.Rule

open LLVM2Lean FVM LLVM2Lean.IR FVM.Concurrency FVM.Memory.Binding FVM.Memory.WeakModels FVM.Memory.Races
open LLVM2Lean.Tests.IR.Concurrency.Launch
open LLVM2Lean.Tests.IR.Concurrency.Launch.Barrier

/-! ## Helpers -/

/-- The module of `src`, if it elaborates and checks, and its first kernel. -/
def kernelOf (src : String) : Option (IR.Module × FnId) :=
  match LLVM2Lean.Tests.Frontend.Elab.AddrSpace.elabGpu src with
  | .error _ => none
  | .ok m => if !m.check then none else (m.kernels.head?.map (·.fn)).map (m, ·)

/-- The kernel's arguments over the launch heap `H`: the buffers `bufs`, then `scalars`. -/
def argsOf {H : Type} [LHeap H] [HeapMem H] (bufs : List (List Nat)) (scalars : List Val) : MG H (List Val) :=
  do return (← bufs.mapM launchBuffer) ++ scalars

/-- **A launch over the logging heap**: `src`'s first kernel at configuration `c`, as `launch`
over `Mem`, over the poisoning heap with no read poisoned (`pLaunchWith`). -/
def logLaunch (src : String) (c : LaunchCfg) (rest : List Nat) (bufs : List (List Nat))
    (scalars : List Val := []) (sched : Nat → Nat := fun _ => 0) : Option (PHaltC PLCtl) :=
  (kernelOf src).map fun (m, k) =>
    pLaunchWith {} m k (argsOf bufs scalars) (launchPOrc c rest sched) 200000 []

/-- **A launch under the rule**: `src`'s first kernel at configuration `c` (`ruleLaunchWith`). -/
def ruleLaunch (src : String) (c : LaunchCfg) (rest : List Nat) (bufs : List (List Nat))
    (scalars : List Val := []) (sched : Nat → Nat := fun _ => 0) : Option (RuleResC PLCtl) :=
  (kernelOf src).map fun (m, k) =>
    ruleLaunchWith {} m k (argsOf bufs scalars) (launchPOrc c rest sched)

/-- The end of a halted run (none when its fuel ran out or a step diverged). -/
def endOf : Option (PHaltC PLCtl) → Option (PPOutC PLCtl)
  | some (.done _ o) => some o
  | _ => none

/-- The data races of a halted run (`rulePairs`), each as the two threads and the block. -/
def racesOf (h : Option (PHaltC PLCtl)) : List (Tid × Tid × Nat) :=
  match h with
  | some h =>
    (rulePairs (ruleAccs [] h.evs.toList)).filterMap fun (a, b) =>
      b.lab.acc?.map fun (x, _, _) => (a.tid, b.tid, x.blk)
  | none => []

/-- The last run under the rule's end. -/
def ruleEnd (r : Option (RuleResC PLCtl)) : Option (PPOutC PLCtl) :=
  endOf (r.bind fun r => r.last.map (·.1))

/-- The final heap of a halted run's end. -/
def heapP : Option (PPOutC PLCtl) → Heap
  | some (_, k) => k.mem.1
  | none => { blocks := #[], contents := {} }

/-- The final heap of a run under the rule. -/
def ruleHeap (r : Option (RuleResC PLCtl)) : Heap := heapP (ruleEnd r)

/-- The poisoned reads of a run under the rule, and whether it is a fixpoint. -/
def poisoned (r : Option (RuleResC PLCtl)) : Option (List Nat × Bool) :=
  r.map fun r => (r.out.poison, r.out.fixed)

/-- A launched thread's id: `root.child i` (no barrier made) or after the `G` barriers. -/
abbrev th (i : Nat) : Tid := Tid.root.child i

/-! ## `k07_local_const`: a write–write race on `g_counter` -/

/-- `localconst`'s inputs (`Launch.lean`'s `localconst`): `coef`'s bytes then `g_counter`'s. -/
def k07Rest : List Nat := floats [1, 2, 3, 4, 5, 6, 7, 8] ++ ints [0]

/-- `localconst`'s buffers: `in` all `1.0`, `out` zero, `idx = 0, 1`. -/
def k07Bufs : List (List Nat) := [floats (List.replicate 64 1), floats [0, 0], ints [0, 1]]

/-- The block of `g_counter` (the module's first global of global memory) in a heap. -/
def counterBlk (h : Heap) : Option Nat := (space1 h).head?

-- One group of two threads: the one race, the two threads' stores to `g_counter`.
#guard
  let h := logLaunch k07O2nc c12 k07Rest k07Bufs
  let blk := counterBlk (heapP (endOf h))
  racesOf h == [(th 0, th 1, blk.getD 0)] && blk.isSome
#guard (racesOf (logLaunch k07O0nc c12 k07Rest k07Bufs)).length == 1
-- Two groups: `g_counter` by each two threads (six pairs), and `out[0]`, `out[1]` by the two groups.
#guard
  let rs := racesOf (logLaunch k07O2nc c22 k07Rest k07Bufs)
  rs.length == 8 && (rs.map (·.2.2)).eraseDups.length == 2

/-! The compiler specialises the thread step at `Regioned LogMem` once, and charges it to the first
definition that runs there, against that definition's heartbeats. The definitions below take
it a part each (they only stage the compilation), so that each definition here stays well
within the limit. -/

/-- Launched thread `t`'s machine step at `Regioned LogMem`, at place `p` (compilation staged). -/
def logMachThread (cfg : SemCfg) (m : Module) (t : Tid) (p : GpuCtx)
    (s : MState CallTarget CallFrame Ret) :
    MG (Regioned LogMem) (MState CallTarget CallFrame Ret ⊕ Ret) :=
  haveI : Who := Who.launched t p; machStep cfg m t s

/-- Launched thread `t`'s step at `Regioned LogMem`, at place `p` (compilation staged). -/
def logThreadStep (cfg : SemCfg) (m : Module) (t : Tid) (p : GpuCtx) (c : TCtlG (Regioned LogMem)) :
    MG (Regioned LogMem)
      (Next (StG (Regioned LogMem)) (LShared.Sh (Regioned LogMem)) (TCtlG (Regioned LogMem)) Ret) :=
  haveI : Who := Who.launched t p; tstepT cfg m t c

/-- **The same launch over the logging heap** (`LogMem`, `IR/Concurrency/LogHeap.lean`): its data
races by `scRaces`, as (block, offset, size). -/
def logMemRaces (src : String) (c : LaunchCfg) : List (Nat × Nat × Nat) :=
  match kernelOf src with
  | none => []
  | some (m, k) =>
    match Concurrency.run (launchProg (H := LogMem) {} m k) (launchPOrc c k07Rest)
        (launchInit (argsOf k07Bufs []) { mem := { mem := Mem.empty } }) with
    | .ret l _ => (scRaces l).filterMap fun (_, b) => b.lab.acc?.map fun (x, _, _) => (x.blk, x.off, x.size)
    | .div _ => []

-- The logging heap's own judgement finds the same race, on the same block.
#guard logMemRaces k07O2nc c12 ==
  (racesOf (logLaunch k07O2nc c12 k07Rest k07Bufs)).map fun (_, _, b) => (b, 0, 4)

/-- Under the rule: no read races, so no read is poisoned, the run is a fixpoint, and its result
is the run's over `Mem` (`localconstOk`): `out = 181, 182` and `g_counter = 1`. -/
def k07RuleOk (src : String) (c : LaunchCfg) (threads : Nat) (sched : Nat → Nat := fun _ => 0) :
    Bool :=
  let r := ruleLaunch src c k07Rest k07Bufs (sched := sched)
  let h := ruleHeap r
  poisoned r == some ([], true) && describe (ruleEnd r) == s!"ok {threads + 1}" &&
    ((buffers h 3)[1]?).any (holds h · (floats [181, 182])) &&
    ((space1 h).head?).any (holds h · (ints [1]))

#guard k07RuleOk k07O2nc c12 2
#guard k07RuleOk k07O0nc c12 2
#guard k07RuleOk k07O2nc c22 4 (fun n => n)

/-! ## A message, across a barrier or not, in a group or across groups -/

/-- Thread `(0, 0)` (group, thread) stores `7` to `out[0]`; every thread then waits at the
barrier (`bar`), or not; the thread of group plus thread index `1` loads `out[0]`, copies it to
`out[1]`, and with `branch` branches on it. -/
def msgSrc (bar branch : Bool) : String := LLVM2Lean.Tests.Frontend.Elab.AddrSpace.nv ("
define ptx_kernel void @msg(ptr %out) {
entry:
  %g = call i32 @llvm.nvvm.read.ptx.sreg.ctaid.x()
  %t = call i32 @llvm.nvvm.read.ptx.sreg.tid.x()
  %s = add i32 %g, %t
  %w = icmp eq i32 %s, 0
  br i1 %w, label %write, label %mid
write:
  store i32 7, ptr %out, align 4
  br label %mid
mid:
" ++ (if bar then "  call void @llvm.nvvm.barrier.cta.sync.aligned.all(i32 0)\n" else "") ++ "
  %r = icmp eq i32 %s, 1
  br i1 %r, label %read, label %done
read:
  %v = load i32, ptr %out, align 4
  %o1 = getelementptr inbounds i8, ptr %out, i64 4
  store i32 %v, ptr %o1, align 4
" ++ (if branch then "  %c = icmp eq i32 %v, 7\n  br i1 %c, label %done, label %done\n"
      else "  br label %done\n") ++ "
done:
  ret void
}

declare void @llvm.nvvm.barrier.cta.sync.aligned.all(i32) #0
declare noundef range(i32 0, 2147483647) i32 @llvm.nvvm.read.ptx.sreg.ctaid.x()
declare noundef range(i32 0, 1024) i32 @llvm.nvvm.read.ptx.sreg.tid.x()

attributes #0 = { convergent nocallback nounwind }
")

/-- `<<<2, 1>>>`: two groups of one thread. -/
def c21 : LaunchCfg := { grid := { x := 2, y := 1, z := 1 }, block := { x := 1, y := 1, z := 1 } }

/-- The bytes of `out[0..2)` after a launch, `none` standing for a poison byte. -/
def outBytes (h : Heap) : List (Option Nat) :=
  match (buffers h 1).head? with
  | some b => ((h.toMem {}).readBytes b 0 8).map fun
    | .bits x pm => if pm = 0 then some x.toNat else none
    | .frag .. | .unspec => none
  | none => []

/-- `out = [7, 7]`. -/
def passed : List (Option Nat) := (ints [7, 7]).map some

/-- `out[0] = 7`, `out[1]` poison. -/
def poisonedOut : List (Option Nat) := (ints [7]).map some ++ List.replicate 4 none

/-- The message kernel's launch under the rule at `c`. -/
def msgRule (bar branch : Bool) (c : LaunchCfg) (sched : Nat → Nat := fun _ => 0) :
    Option (RuleResC PLCtl) :=
  ruleLaunch (msgSrc bar branch) c [] [ints [0, 0]] (sched := sched)

-- Over `Mem`, with no rule, the value passes in every case.
#guard [msgSrc true false, msgSrc false false].all fun src => [c12, c21].all fun c =>
  let o := launch src c [] [ints [0, 0]]
  outBytes (heapOf o) == passed
-- One group, across the barrier: no race; under the rule the value passes, nothing poisoned.
#guard scheds.all fun sch =>
  racesOf (logLaunch (msgSrc true false) c12 [] [ints [0, 0]] (sched := sch)) == [] &&
    poisoned (msgRule true false c12 sch) == some ([], true) &&
    outBytes (ruleHeap (msgRule true false c12 sch)) == passed
-- One group, no barrier: the read races with the write, reads poison, and `out[1]` is poison.
#guard
  let r := msgRule false false c12
  (poisoned r).any (fun (P, fx) => P.length == 1 && fx) &&
    describe (ruleEnd r) == "ok 3" && outBytes (ruleHeap r) == poisonedOut
-- Two groups, across their barriers: each group's barrier orders only its own thread, so the
-- read of group 1 races with the write of group 0 and reads poison, under every schedule.
#guard scheds.all fun sch =>
  let r := msgRule true false c21 sch
  (racesOf (logLaunch (msgSrc true false) c21 [] [ints [0, 0]] (sched := sch))).length == 1 &&
    (poisoned r).any (fun (P, fx) => P.length == 1 && fx) && outBytes (ruleHeap r) == poisonedOut
-- A branch on the racing read is UB under the rule (in the reader, the launch's thread 1 after
-- the two groups' barriers), and runs over `Mem`.
#guard describe (ruleEnd (msgRule true true c21)) == s!"ub in {(th 3).enc}: br on poison"
#guard describe (launch (msgSrc true true) c21 [] [ints [0, 0]]) == "ok 3"
#guard describe (ruleEnd (msgRule true true c12)) == "ok 3"

/-! ## Race-free barrier kernels -/

-- `swap`: one group, no race and `out = [2, 1]` under the rule, under every schedule; two groups:
-- both groups' threads `t` write `out[t]` (a write–write race on `out`, none on the groups' `s`),
-- no read races, the same `out`.
#guard scheds.all fun sch =>
  let r := ruleLaunch swapSrc c12 [] [ints [0, 0]] (sched := sch)
  racesOf (logLaunch swapSrc c12 [] [ints [0, 0]] (sched := sch)) == [] &&
    poisoned r == some ([], true) &&
    (buffers (ruleHeap r) 1).head?.any (holds (ruleHeap r) · (ints [2, 1]))
#guard
  let h := ruleHeap (ruleLaunch swapSrc c22 [] [ints [0, 0]])
  let rs := racesOf (logLaunch swapSrc c22 [] [ints [0, 0]])
  rs.length == 2 && (rs.all fun (_, _, b) => (buffers h 1).head? == some b) &&
    (buffers h 1).head?.any (holds h · (ints [2, 1]))

/-- `reduce` (`Barrier.lean`) under the rule: no race, nothing poisoned, `out` holds `total`. -/
def reduceRuleOk (src : String) (c : LaunchCfg) (n threads total : Nat)
    (sched : Nat → Nat := fun _ => 0) : Bool :=
  let bufs := [floats ((List.range n).map (· + 1)), floats [0]]
  let sc := [Val.int 32 (.val (.ofNat 32 n))]
  let r := ruleLaunch src c [] bufs sc sched
  racesOf (logLaunch src c [] bufs sc sched) == [] && poisoned r == some ([], true) &&
    describe (ruleEnd r) == s!"ok {threads + 1}" &&
    (buffers (ruleHeap r) 1).head?.any (holds (ruleHeap r) · (floats [total]))

#guard scheds.all fun sch => reduceRuleOk k03O2 c14 4 4 10 sch
#guard scheds.all fun sch => reduceRuleOk k03O0 c14 4 4 10 sch
#guard reduceRuleOk k03O2 { c14 with grid := { x := 2, y := 1, z := 1 } } 8 8 36
#guard reduceRuleOk k03O0 { c14 with grid := { x := 2, y := 1, z := 1 } } 8 8 36 (fun n => n)
#guard reduceRuleOk k03O2 c14 3 4 6 (fun n => n % 3)

/-- `scale` (`Barrier.lean`) under the rule: no race, nothing poisoned, `out = [4, 6, 8, 2]`. -/
def scaleRuleOk (src : String) (sched : Nat → Nat := fun _ => 0) : Bool :=
  let c := { c14 with dynShared := 16 }
  let bufs := [floats [1, 2, 3, 4], floats [0, 0, 0, 0]]
  let sc := [Val.int 32 (.val 4), .int 32 (.val (.ofNat 32 (f32 2)))]
  let r := ruleLaunch src c [] bufs sc sched
  racesOf (logLaunch src c [] bufs sc sched) == [] && poisoned r == some ([], true) &&
    describe (ruleEnd r) == "ok 5" &&
    (buffers (ruleHeap r) 1).head?.any (holds (ruleHeap r) · (floats [4, 6, 8, 2]))

#guard scheds.all fun sch => scaleRuleOk k06O2 sch
#guard scheds.all fun sch => scaleRuleOk k06O0 sch

/-! ## A racy corpus kernel: `k08_generic` -/

/-- `generic` (`Barrier.lean`) on a group of `n` threads under the rule: the number of data races
over the logging heap, the numbers of poisoned reads, whether the run is a fixpoint, and whether it
ended with `kinds` at `1, 2, 3` per thread. -/
def genericRule (src : String) (n : Nat) (sched : Nat → Nat := fun _ => 0) :
    Nat × Option (Nat × Bool) × Bool :=
  let c := { c11 with block := { x := n, y := 1, z := 1 } }
  let bufs := [floats (List.replicate 68 1), ints (List.replicate (3 * n) 0)]
  let r := ruleLaunch src c [] bufs [] sched
  let h := ruleHeap r
  ((racesOf (logLaunch src c [] bufs [] sched)).length,
   (poisoned r).map (fun (P, fx) => (P.length, fx)),
   describe (ruleEnd r) == s!"ok {n + 1}" &&
     (buffers h 1).head?.any (holds h · (ints ((List.replicate n [1, 2, 3]).flatten))))

-- One thread: no race, nothing poisoned.
#guard genericRule k08O2 1 == (0, some (0, true), true)
-- Four threads: `axpy`'s reads race and read poison (52 of them under these schedules), at a
-- fixpoint; `kinds` as over `Mem`.
#guard match genericRule k08O2 4 with
  | (rs, some (np, true), true) => rs > 0 && np > 0
  | _ => false
#guard match genericRule k08O0 4 (fun n => n) with
  | (rs, some (np, true), true) => rs > 0 && np > 0
  | _ => false

/-! ## `memory(...)` and a device call's `byval` copy -/

/-- The kernel, `memory(argmem: readwrite)`, passes its `alloca` by value to the device function
`@get`, which reads its copy; the kernel stores the value to `out[0]`. The copy, made during the
kernel's call by its thread, is exempt from the kernel's `memory(...)`: under the rule as over the
whole memory, the launch heaps keeping the block-count test (`pLaunchInit`), since the region
check already keeps another thread's copy and `alloca` from the thread. -/
def byvalSrc : String := LLVM2Lean.Tests.Frontend.Elab.AddrSpace.nv "
define i32 @get(ptr byval(i32) align 4 %p) {
  %v = load i32, ptr %p, align 4
  ret i32 %v
}
define ptx_kernel void @k(ptr %out) memory(argmem: readwrite) {
  %x = alloca i32, align 4
  store i32 5, ptr %x, align 4
  %v = call i32 @get(ptr byval(i32) align 4 %x)
  store i32 %v, ptr %out, align 4
  ret void
}
"

-- Over the whole memory, over the poisoning heap with no read poisoned, and under the rule: the
-- copy is read, `out[0] = 5`.
#guard describe (launch byvalSrc c11 [] [ints [0]]) == "ok 2"
#guard ((buffers (heapOf (launch byvalSrc c11 [] [ints [0]])) 1).head?).any
  (holds (heapOf (launch byvalSrc c11 [] [ints [0]])) · (ints [5]))
#guard describe (endOf (logLaunch byvalSrc c11 [] [ints [0]])) == "ok 2"
#guard
  let r := ruleLaunch byvalSrc c11 [] [ints [0]]
  poisoned r == some ([], true) && describe (ruleEnd r) == "ok 2" &&
    ((buffers (ruleHeap r) 1).head?).any (holds (ruleHeap r) · (ints [5]))

/-! ## The launch's guard (`launchGuard`, `IR/Gpu/Region.lean`) -/

/-- The run stopped with `unsupported`, its message starting with `pre`. -/
def unsupportedWith {μ σ C : Type} (pre : String) : Option (Out σ μ Outcome Event C Ret) → Bool
  | some (.error (_, .err (.unsupported msg)), _) => msg.startsWith pre
  | _ => false

/-- The guard's message for a launched thread's free. -/
def freeMsg : String := "launch: a free by a launched thread"

/-- The guard's message for an exact `noalias` activation of a launched thread. -/
def noaliasMsg : String := "launch: a noalias parameter under the exact check"

/-- Each thread allocates four bytes of the device heap (`malloc`) and frees them. -/
def freeSrc : String := LLVM2Lean.Tests.Frontend.Elab.AddrSpace.nv "
define ptx_kernel void @frees(ptr %out) {
  %p = call ptr @malloc(i64 4)
  call void @free(ptr %p)
  ret void
}

declare ptr @malloc(i64)
declare void @free(ptr)
"

/-- The same kernel without the `free`. -/
def mallocSrc : String := LLVM2Lean.Tests.Frontend.Elab.AddrSpace.nv "
define ptx_kernel void @allocs(ptr %out) {
  %p = call ptr @malloc(i64 4)
  ret void
}

declare ptr @malloc(i64)
"

-- A launched thread's free is `unsupported` (no registry judges it against the other launched
-- threads' `nofree` and `nofreeobj`), over the whole memory under every schedule, and over the
-- poisoning heap; its `malloc` alone runs.
#guard scheds.all fun sch => unsupportedWith freeMsg (launch freeSrc c12 [] [ints [0]] (sched := sch))
#guard unsupportedWith freeMsg (launch freeSrc c11 [] [ints [0]])
#guard unsupportedWith freeMsg (endOf (logLaunch freeSrc c12 [] [ints [0]]))
#guard describe (launch mallocSrc c12 [] [ints [0]]) == "ok 3"
#guard describe (endOf (logLaunch mallocSrc c12 [] [ints [0]])) == "ok 3"

/-- The guard's message for the free of a launched thread's stack at its `pthread_exit`. -/
def exitMsg : String := "launch: pthread_exit frees a launched thread's stack"

/-- Each thread stores to an `alloca` of its own, then ends with `pthread_exit`. -/
def exitAllocaSrc : String := LLVM2Lean.Tests.Frontend.Elab.AddrSpace.nv "
define ptx_kernel void @exits(ptr %out) {
  %x = alloca i32, align 4
  store i32 1, ptr %x, align 4
  call void @pthread_exit(ptr null)
  unreachable
}

declare void @pthread_exit(ptr)
"

/-- The same kernel without the `alloca`: the thread's stack holds no block when it ends. -/
def exitSrc : String := LLVM2Lean.Tests.Frontend.Elab.AddrSpace.nv "
define ptx_kernel void @exits(ptr %out) {
  call void @pthread_exit(ptr null)
  unreachable
}

declare void @pthread_exit(ptr)
"

-- A launched thread's `pthread_exit` that frees its stack's blocks is `unsupported` (no registry
-- judges the free against the other launched threads' `nofreeobj` and `nofree`), over the whole
-- memory under every schedule, and over the poisoning heap; with no block on its stack it ends the
-- thread, as a return of the kernel does.
#guard scheds.all fun sch =>
  unsupportedWith exitMsg (launch exitAllocaSrc c12 [] [ints [0]] (sched := sch))
#guard unsupportedWith exitMsg (endOf (logLaunch exitAllocaSrc c12 [] [ints [0]]))
#guard describe (launch exitSrc c12 [] [ints [0]]) == "ok 3"
#guard describe (endOf (logLaunch exitSrc c12 [] [ints [0]])) == "ok 3"

/-- **A launch over the whole memory under the configuration `cfg`** (`launch` runs under `{}`):
`src`'s first kernel at configuration `c`, its arguments the buffers `bufs`. -/
def launchWith (cfg : SemCfg) (src : String) (c : LaunchCfg) (bufs : List (List Nat))
    (sched : Nat → Nat := fun _ => 0) : Option LOut :=
  (kernelOf src).bind fun (m, k) =>
    match Concurrency.run (launchProg (H := Mem) cfg m k) (launchPOrc c [] sched)
        (launchInit (argsOf bufs []) { mem := Mem.empty }) with
    | .ret _ o => some o
    | .div _ => none

/-- **The same over the poisoning heap**, no read poisoned (`pLaunchWith`). -/
def logLaunchWith (cfg : SemCfg) (src : String) (c : LaunchCfg) (bufs : List (List Nat)) :
    Option (PHaltC PLCtl) :=
  (kernelOf src).map fun (m, k) =>
    pLaunchWith cfg m k (argsOf bufs []) (launchPOrc c []) 200000 []

/-- The exact `noalias` check (`SemCfg.noaliasExact`). -/
def exact : SemCfg := { noaliasExact := true }

/-- A kernel whose parameter is `noalias` (CUDA's `__restrict__`): each thread stores `1` to
`out[t]`. -/
def restrictSrc : String := LLVM2Lean.Tests.Frontend.Elab.AddrSpace.nv "
define ptx_kernel void @restrict(ptr noalias %out) {
  %t = call i32 @llvm.nvvm.read.ptx.sreg.tid.x()
  %ti = zext i32 %t to i64
  %op = getelementptr inbounds [4 x i8], ptr %out, i64 %ti
  store i32 1, ptr %op, align 4
  ret void
}

declare noundef range(i32 0, 1024) i32 @llvm.nvvm.read.ptx.sreg.tid.x()
"

/-- The same store, in a device function whose parameter is `noalias`, called by a kernel whose
parameter is not. -/
def restrictCallSrc : String := LLVM2Lean.Tests.Frontend.Elab.AddrSpace.nv "
define void @put(ptr noalias %p) {
  store i32 1, ptr %p, align 4
  ret void
}

define ptx_kernel void @k(ptr %out) {
  %t = call i32 @llvm.nvvm.read.ptx.sreg.tid.x()
  %ti = zext i32 %t to i64
  %op = getelementptr inbounds [4 x i8], ptr %out, i64 %ti
  call void @put(ptr %op)
  ret void
}

declare noundef range(i32 0, 1024) i32 @llvm.nvvm.read.ptx.sreg.tid.x()
"

-- Under the exact check, a launched thread's activation with a `noalias` parameter is
-- `unsupported` at its entry, the kernel's as a device function's, over both heaps.
#guard unsupportedWith noaliasMsg (launchWith exact restrictSrc c12 [ints [0, 0]])
#guard unsupportedWith noaliasMsg (launchWith exact restrictCallSrc c12 [ints [0, 0]])
#guard unsupportedWith noaliasMsg (endOf (logLaunchWith exact restrictSrc c12 [ints [0, 0]]))
#guard unsupportedWith noaliasMsg (endOf (logLaunchWith exact restrictCallSrc c12 [ints [0, 0]]))
-- With the exact check off (`SemCfg.relaxed`), `noalias` is the caller's assumption, as for every
-- thread: both kernels run, and `out = [1, 1]`.
#guard [restrictSrc, restrictCallSrc].all fun src =>
  let o := launchWith SemCfg.relaxed src c12 [ints [0, 0]]
  describe o == "ok 3" && (buffers (heapOf o) 1).head?.any (holds (heapOf o) · (ints [1, 1]))

end LLVM2Lean.Tests.IR.Concurrency.Launch.Rule
