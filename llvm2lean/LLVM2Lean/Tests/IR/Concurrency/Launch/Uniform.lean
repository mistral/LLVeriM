import LLVM2Lean.Tests.IR.Concurrency.Launch.Barrier

/-!
# Uniform arrivals, discharged for concrete kernels

Tests of `LLVM2Lean/IR/Concurrency/Launch.lean`, section "Uniform arrivals from a kernel's code".

`launch_no_diverge` takes the uniformity of the arrivals (`ArrUniform`) on every configuration a
launch reaches. Here it is discharged, and the theorem applied, for two kernels written as module
terms:

* `retMod`, a kernel with no barrier call (`launch_arrUniform_noBarrier`): the smoke instance, no
  thread ever waits at a barrier;
* `swapMod`, the `swap` kernel of `Launch/Barrier.lean`: calls of intrinsics only, one barrier call
  in a block no loop contains (`launch_arrUniform_leaf`, `barKey_of_site`), so every arrival
  carries the key of that call. `#guard` checks that it is the module the front end elaborates
  from `swapSrc`, and launches it.

The kernels' theorems hold for every launch configuration the host reads, under every interleaving
(`Reach`), over any shared heap; the instances are at `Regioned Mem`, the heap of the launches.
Among the kernels of `Launch/Barrier.lean` the criterion leaves out `split` (two barrier sites),
`iters` (its barrier call in a loop) and `calls` (a call of a defined function), and among the
corpus kernels `k03`, `k02` and `k09`; `k06` meets it (checked below).
-/

namespace LLVM2Lean.Tests.IR.Concurrency.Launch.Uniform

open LLVM2Lean FVM LLVM2Lean.IR FVM.Concurrency FVM.Memory.Binding FVM.Memory.WeakModels FVM.Memory.Races
open FVM.GpuKit
open LLVM2Lean.Tests.IR.Concurrency.Launch LLVM2Lean.Tests.IR.Concurrency.Launch.Barrier
open LLVM2Lean.Tests.Frontend.Elab.AddrSpace (elabGpu)

/-- **A launch of the kernel `0` of the module term `m`**, as `launch` does for a source: at
configuration `c`, the kernel's arguments the buffers `bufs`, under the scheduler `sched`. -/
def launchM (m : IR.Module) (c : LaunchCfg) (bufs : List (List Nat))
    (sched : Nat → Nat := fun _ => 0) : Option LOut :=
  if !m.check then none else
  let args : MG (Regioned Mem) (List Val) := bufs.mapM launchBuffer
  match Concurrency.run (launchProg (H := Mem) {} m 0) (launchPOrc c [] sched)
      (launchInit args { mem := Mem.empty }) with
  | .ret _ o => some o
  | .div _ => none

/-! ## The smoke instance: a kernel with no barrier call -/

/-- The block `ret void`. -/
def retBlk : Block := { idom := none, inherit := 0, params := [], insts := [], term := .ret none }

/-- `ptx_kernel void @k()` of that block. -/
def retFn : Func :=
  { name := "k", ty := { params := [], ret := .void }, cc := some 71, blocks := #[retBlk] }

/-- `define ptx_kernel void @k() { ret void }`. -/
def retMod : IR.Module :=
  { funcs := #[retFn], target := .nvptx, kernels := [{ fn := 0 }] }

#guard describe (launchM retMod c12 []) == "ok 3"

/-- **`launch_no_diverge` applied to `retMod`**: its hypothesis is discharged for every
configuration a launch reaches (`launch_arrUniform_noBarrier`, the module calling neither the
barrier nor the thread library, both by `decide`), under any `κ`. -/
example (cfg : SemCfg) (po : POrc) (args : MG (Regioned Mem) (List Val))
    (s : StG (Regioned Mem)) (κ : Tid → Nat → BKey)
    {l l' : List (Ev Event (LShared.Ev (Regioned Mem)))} {k₁ k₂ : Cfg _ _ _ _ _} {i b : Tid}
    (hr : Reach (launchProg cfg retMod 0) po (launchInit args s) l k₁) :
    ¬ MoveFault (launchProg cfg retMod 0) po k₁ i l' (.bar b .diverge) k₂ :=
  fun he => launch_no_diverge cfg retMod 0 po args s κ
    (fun _ _ h => launch_arrUniform_noBarrier cfg 0 po args s κ (by decide) (by decide) h) hr he

/-! ## `swap` -/

/-- `call i32 @llvm.nvvm.read.ptx.sreg.tid.x()`. -/
def tidCall : Call :=
  { callee := .intrinsic (.gpu (.sreg .tid .x)), fty := { params := [], ret := .int 32 },
    args := [] }

/-- The barrier call of `swap`, `convergent` as the declaration's attributes make it. -/
def swapBar : Call :=
  { barCall with attrs := { convergent := true } }

/-- `swap`'s entry block (`swapSrc`): `%t = tid.x`, `t + 1`, its address in `@s`, the store, the
barrier call (instruction `5`), the neighbour's index, its address, the load, the address of
`out[t]`, the store. -/
def swapInsts : List Inst :=
  [.call tidCall,
   .bin .add {} 32 (.loc 1) (.const (.int 32 1)),
   .cast .zext {} (.int 32) (.int 64) (.loc 1),
   .gep { inbounds := true } (.arr 4 (.int 8)) (.const (.global 0 3)) [(64, .loc 3)] 3,
   .store (.int 32) (.loc 2) (.loc 4) 4 false none { via := 3 },
   .call swapBar,
   .bin .and {} 32 (.loc 2) (.const (.int 32 1)),
   .cast .zext {} (.int 32) (.int 64) (.loc 7),
   .gep { inbounds := true } (.arr 4 (.int 8)) (.const (.global 0 3)) [(64, .loc 8)] 3,
   .load (.int 32) (.loc 9) 4 false {} none { via := 3 },
   .gep { inbounds := true } (.arr 4 (.int 8)) (.loc 0) [(64, .loc 3)] 0,
   .store (.int 32) (.loc 10) (.loc 11) 4 false none { via := 0 }]

/-- `@s = internal addrspace(3) global [2 x i32] undef, align 4`. -/
def swapS : Global :=
  { name := "s", ty := .arr 2 (.int 32), isConst := false, init := some (.undef (.arr 2 (.int 32))),
    align := some 4, unnamedAddr := false, odr := false, space := 3, kind := .plain }

/-- `swap`'s one block. -/
def swapBlk : Block :=
  { idom := none, inherit := 0, params := [.ptr 0], insts := swapInsts, term := .ret none }

/-- `define ptx_kernel void @swap(ptr %out)`. -/
def swapFn : Func :=
  { name := "swap", ty := { params := [.ptr 0], ret := .void }, paramAttrs := [{}], cc := some 71,
    blocks := #[swapBlk] }

/-- **The `swap` kernel as a module term**: the shared `@s`, the kernel `@swap(ptr %out)` of one
block. -/
def swapMod : IR.Module :=
  { globals := #[swapS], funcs := #[swapFn], target := .nvptx, kernels := [{ fn := 0 }],
    localGlobals := [0] }

-- It is the module the front end elaborates from `swapSrc`, and its launches are `swapSrc`'s.
#guard match elabGpu swapSrc with
  | .ok m => (repr m).pretty 100000 == (repr swapMod).pretty 100000
  | .error _ => false
#guard scheds.all fun sch =>
  let o := launchM swapMod c12 [ints [0, 0]] sch
  describe o == "ok 3" && (buffers (heapOf o) 1).head?.any (holds (heapOf o) · (ints [2, 1]))

/-- `swap` calls only intrinsics. -/
theorem swapMod_leafCalls : swapMod.leafCalls = true := by decide

/-- `swap` has one barrier call, instruction `5` of block `0` of function `0`. -/
theorem swapMod_sites : ∀ x ∈ swapMod.barrierSites, x = (0, 0, 5) := by decide

/-- No loop contains `swap`'s block. -/
theorem swapMod_noLoop : ((swapMod.funcs[0]?.map (·.loopsAround 0)).getD []) = [] := by decide

/-- **Every barrier call of `swap` has one key**, its site's, whatever the iteration counts. -/
theorem swapMod_key (f : FnFrame) (g : BarBook) (c : Call)
    (h : barrierAt? swapMod (.exec (.fn f) []) = some (f, [], c)) :
    barKey swapMod g f [] = flatKey [[0, 0, 0, 5]] :=
  barKey_of_site swapMod_sites swapMod_noLoop f g c h

/-- **Every configuration a launch of `swap` reaches has uniform arrivals**, over any shared heap:
every arrival carries the key of the one barrier call, at every phase. -/
theorem swap_arrUniform {H : Type} [LShared H] [HeapMem H] (cfg : SemCfg) (po : POrc)
    (args : MG (Regioned H) (List Val)) (s : StG (Regioned H))
    {l : List (Ev Event (LShared.Ev (Regioned H)))} {k : Cfg _ _ _ _ _}
    (hr : Reach (launchProg cfg swapMod 0) po (launchInit args s) l k) :
    ArrUniform (fun _ _ => flatKey [[0, 0, 0, 5]]) k :=
  launch_arrUniform_leaf cfg 0 po args s swapMod_leafCalls swapMod_key hr

/-- **`launch_no_diverge` applied to `swap`**: no configuration a launch of `swap` reaches
diverges, under any schedule and any launch configuration, its hypothesis discharged by
`swap_arrUniform`. -/
example (cfg : SemCfg) (po : POrc) (args : MG (Regioned Mem) (List Val))
    (s : StG (Regioned Mem))
    {l l' : List (Ev Event (LShared.Ev (Regioned Mem)))} {k₁ k₂ : Cfg _ _ _ _ _} {i b : Tid}
    (hr : Reach (launchProg cfg swapMod 0) po (launchInit args s) l k₁) :
    ¬ MoveFault (launchProg cfg swapMod 0) po k₁ i l' (.bar b .diverge) k₂ :=
  fun he => launch_no_diverge cfg swapMod 0 po args s _
    (fun _ _ h => swap_arrUniform cfg po args s h) hr he

/-! ## The criterion on the other kernels

`launch_arrUniform_leaf` needs a module term; on the elaborated sources only its conditions are
checked (`Module.leafCalls`, one barrier site, no loop around it). `k06_dynshared` meets them, so
the theorem would apply to it as to `swap`; the others do not. -/

/-- The criterion of `launch_arrUniform_leaf` with `barKey_of_site`, as a test. -/
def oneKey (m : IR.Module) : Bool :=
  m.leafCalls && match m.barrierSites with
    | [(f, b, _)] => (m.funcs[f]?.map (·.loopsAround b)).getD [] == []
    | _ => false

#guard [k06O0, k06O2].all fun src => match elabGpu src with
  | .ok m => oneKey m
  | .error _ => false
#guard [k03O0, k03O2, k02O0, k02O2, k09O0, k09O2].all fun src => match elabGpu src with
  | .ok m => !oneKey m
  | .error _ => false

-- `split`: two barrier calls, so no one key.
#guard match elabGpu splitSrc with
  | .ok m => m.leafCalls && m.barrierSites.length == 2
  | .error _ => false
-- `iters`: one barrier call, in the loop's body (block `2`, whose loop header is block `1`).
#guard match elabGpu (itersSrc false) with
  | .ok m => m.leafCalls && m.barrierSites.length == 1 &&
      m.barrierSites.all fun (f, b, _) => (m.funcs[f]?.map (·.loopsAround b)).getD [] == [1]
  | .error _ => false
-- `iters`: its key carries the loop's count (`barKey_of_site_loop`): at count `2`, the site
-- (function `0`, block `2`, instruction `0`), then header `1` with `2`.
#guard match elabGpu (itersSrc false) with
  | .ok m => barKey m { iters := [(1, 1, 2)] }
      { (default : FnFrame) with fn := 0, blk := 2, pc := 0 } [] == flatKey [[0, 0, 2, 0, 1, 2]]
  | .error _ => false
-- `calls`: a call of a defined function.
#guard match elabGpu (callsSrc false) with
  | .ok m => !m.leafCalls
  | .error _ => false

end LLVM2Lean.Tests.IR.Concurrency.Launch.Uniform
