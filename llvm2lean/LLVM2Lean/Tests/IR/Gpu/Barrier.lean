import LLVM2Lean.IR.Gpu.Barrier

/-!
# Tests for `LLVM2Lean.IR.Gpu.Barrier`: barrier calls and their keys

Which machine states are about to run a barrier call (`barrierAt?`), whether a module has one
(`Module.usesBarrier`), the natural loops of a function (`Func.backEdges`, `loopsAround`,
`reducible`), the edges a step takes (`stepEdge`) and their counts in the GPU context
(`BarBook.take`, `iter`, `enter`), the keys of arrivals (`barKey`), and the key theorems applied to
the strict barrier of a group of two: different sites diverge (`barKey_ne_of_site`,
`arrive_diverge`), so do different iterations of a loop around one site (`barKey_ne_of_iter`), and
one dynamic instance does not (`arrive_uniform`). The launches of barrier kernels are in
`LLVM2Lean/Tests/IR/Concurrency/Launch/Barrier.lean`.
-/

namespace LLVM2Lean.Tests.IR.Gpu.Barrier

open LLVM2Lean FVM LLVM2Lean.IR FVM.Concurrency FVM.Memory.WeakModels
open FVM.GpuKit

/-! ## Barrier calls -/

/-- The call of the barrier with id `0`. -/
def barCall : Call :=
  { callee := .intrinsic (.gpu .barrierSync), fty := { params := [.int 32], ret := .void },
    args := [{ ty := .int 32, val := .const (.int 32 0) }] }

/-- A block: a barrier call, then `ret void`. -/
def blkBar : Block :=
  { idom := none, inherit := 0, params := [], insts := [Inst.call barCall], term := Term.ret none }

/-- A function of that one block. -/
def fnBar : Func := { name := "f", ty := { params := [], ret := .void }, blocks := #[blkBar] }

/-- A module with that function. -/
def modBar : IR.Module := { funcs := #[fnBar] }

/-- The frame of `f` at instruction `pc`. -/
def frameAt (pc : Nat) : FnFrame := { fn := 0, blk := 0, pc, env := default }

#guard modBar.usesBarrier
#guard !({} : IR.Module).usesBarrier
-- About to run the call at `pc = 0`; not at the terminator.
#guard (barrierAt? modBar (.exec (.fn (frameAt 0)) [])).isSome
#guard (barrierAt? modBar (.exec (.fn (frameAt 1)) [])).isNone
#guard (barrierAt? modBar (.call { code := .fn 0, args := [] } [])).isNone

/-- `barrierAt?_eq_none` on the empty module. -/
example (s : MState CallTarget CallFrame Ret) : barrierAt? ({} : IR.Module) s = none :=
  barrierAt?_eq_none rfl s

/-! ## Loops and edges -/

/-- A jump to `l` with no arguments. -/
def jmp (l : Label) : Jump := { target := l, args := [] }

/-- `true`, as a branch condition. -/
def tru : Opd := .const (.int 1 1)

/-- A loop: `0` enters `1`, the header; `1` runs the barrier call and branches back to itself or
on to `2`, which returns. `1 → 1` is the back edge. -/
def fnLoop : Func :=
  { name := "loop", ty := { params := [], ret := .void }, blocks := #[
      { idom := none, inherit := 0, params := [], insts := [], term := .br (jmp 1) },
      { idom := some 0, inherit := 0, params := [], insts := [Inst.call barCall],
        term := .condBr tru (jmp 1) (jmp 2) },
      { idom := some 1, inherit := 0, params := [], insts := [], term := .ret none }] }

/-- Two nested loops: `1` heads the outer (back edge `3 → 1`), `2` the inner (back edge `2 → 2`),
whose body runs the barrier call; `4` returns. -/
def fnNest : Func :=
  { name := "nest", ty := { params := [], ret := .void }, blocks := #[
      { idom := none, inherit := 0, params := [], insts := [], term := .br (jmp 1) },
      { idom := some 0, inherit := 0, params := [], insts := [], term := .br (jmp 2) },
      { idom := some 1, inherit := 0, params := [], insts := [Inst.call barCall],
        term := .condBr tru (jmp 2) (jmp 3) },
      { idom := some 2, inherit := 0, params := [], insts := [], term := .condBr tru (jmp 1) (jmp 4) },
      { idom := some 3, inherit := 0, params := [], insts := [], term := .ret none }] }

/-- An irreducible cycle: `0` branches into `1` or `2`, which branch to each other; neither
dominates the other, so the cycle has no back edge. -/
def fnIrr : Func :=
  { name := "irr", ty := { params := [], ret := .void }, blocks := #[
      { idom := none, inherit := 0, params := [], insts := [], term := .condBr tru (jmp 1) (jmp 2) },
      { idom := some 0, inherit := 0, params := [], insts := [], term := .condBr tru (jmp 2) (jmp 3) },
      { idom := some 0, inherit := 0, params := [], insts := [], term := .br (jmp 1) },
      { idom := some 1, inherit := 0, params := [], insts := [], term := .ret none }] }

/-- A module with the loop, then the nest. -/
def modLoop : IR.Module := { funcs := #[fnLoop, fnNest] }

#guard fnLoop.backEdges == [(1, 1)]
#guard fnLoop.loopsAround 1 == [1] && fnLoop.loopsAround 0 == [] && fnLoop.loopsAround 2 == []
#guard fnNest.backEdges == [(2, 2), (3, 1)]
-- The inner body is in both loops, the outer latch in the outer one only.
#guard fnNest.loopsAround 2 == [2, 1] && fnNest.loopsAround 3 == [1] && fnNest.loopsAround 4 == []
#guard fnLoop.reducible && fnNest.reducible && fnBar.reducible && modLoop.reducible
#guard fnIrr.backEdges == [] && !fnIrr.reducible
#guard !({ funcs := #[fnLoop, fnIrr] } : IR.Module).reducible

/-- The frame of function `fn` at block `blk`, instruction `pc`. -/
def at_ (fn blk pc : Nat) : FnFrame := { fn, blk, pc, env := default }

-- The terminator of block `1` (`pc = 1`) takes the back edge `1 → 1`; the barrier call
-- (`pc = 0`) takes no edge, nor does a call.
#guard stepEdge modLoop (.exec (.fn (at_ 0 1 1)) []) (.exec (.fn (at_ 0 1 0)) []) ==
  some (1, 0, 1, 1)
#guard stepEdge modLoop (.exec (.fn (at_ 0 0 0)) []) (.exec (.fn (at_ 0 1 0)) []) ==
  some (1, 0, 0, 1)
#guard stepEdge modLoop (.exec (.fn (at_ 0 1 0)) []) (.exec (.fn (at_ 0 1 1)) []) == none
#guard stepEdge modLoop (.exec (.fn (at_ 0 1 0)) [])
  (.call { code := .fn 0, args := [] } [.fn (at_ 0 1 0)]) == none
-- One level down (a caller below): the depth is `2`.
#guard stepEdge modLoop (.exec (.fn (at_ 0 1 1)) [.fn (at_ 1 2 0)])
  (.exec (.fn (at_ 0 1 0)) [.fn (at_ 1 2 0)]) == some (2, 0, 1, 1)

/-- A thread's bookkeeping with no count yet. -/
def g₀ : BarBook := { bars := [[0]] }

/-- The bookkeeping after the entry edge then `n` back edges of `fnLoop`'s loop, at depth `1`. -/
def gIter (n : Nat) : BarBook :=
  (List.range n).foldl (fun g _ => BarBook.take modLoop g (1, 0, 1, 1)) (BarBook.take modLoop g₀ (1, 0, 0, 1))

#guard (List.range 4).all fun n => (gIter n).iter 1 1 == n
-- Entering the loop again starts from `0`; other depths and headers are untouched.
#guard (BarBook.take modLoop (gIter 3) (1, 0, 0, 1)).iter 1 1 == 0
#guard (gIter 3).iter 2 1 == 0 && (gIter 3).iter 1 0 == 0
-- A new activation at depth `1` forgets the counts; one at depth `2` keeps depth `1`'s.
#guard ((gIter 3).enter 1).iter 1 1 == 0 && ((gIter 3).enter 2).iter 1 1 == 3
-- The arrival marks the call answered; the no-op step clears it.
#guard g₀.pass.passed && !g₀.pass.unpass.passed

/-- `BarBook.iter_back`, `iter_entry`, `iter_enter`, applied. -/
example : (g₀.edge 1 1 true).iter 1 1 = 1 := by rw [BarBook.iter_back]; rfl
example (g : BarBook) : (g.edge 1 1 false).iter 1 1 = 0 := BarBook.iter_entry _ _ _
example (g : BarBook) : (g.enter 2).iter 2 5 = 0 := BarBook.iter_enter _ _ _

/-! ## Keys -/

/-- A caller suspended at its call at block `2`, instruction `5` of function `3`. -/
def caller : CallFrame := .fn { fn := 3, blk := 2, pc := 5, env := default }

-- A frame outside any loop: its site; below it, the caller's (function `3` is not in the module:
-- no loop). Each frame's place is preceded by its length.
#guard barKey modBar g₀ (frameAt 0) [caller] == [4, 0, 0, 0, 0, 4, 0, 3, 2, 5]
-- In `fnLoop`'s loop: the site, then the header `1` with the iteration count.
#guard barKey modLoop (gIter 2) (at_ 0 1 0) [] == [6, 0, 0, 1, 0, 1, 2]
-- In the nest's inner body: both headers, inner first.
#guard barKey modLoop g₀ (at_ 1 2 0) [] == [8, 0, 1, 2, 0, 2, 0, 1, 0]
-- Another call site, same callee site: another key.
#guard barKey modBar g₀ (frameAt 0) [.fn { fn := 3, blk := 2, pc := 6, env := default }] !=
  barKey modBar g₀ (frameAt 0) [caller]
-- A caller in a loop: the callee's arrivals in two iterations of the caller's loop differ, by
-- the caller's count at depth `1` (the callee runs at depth `2`).
#guard barKey modLoop (gIter 0) (frameAt 0) [.fn (at_ 0 1 0)] !=
  barKey modLoop (gIter 1) (frameAt 0) [.fn (at_ 0 1 0)]
-- A new activation of the callee does not reset the caller's count.
#guard barKey modLoop ((gIter 1).enter 2) (frameAt 0) [.fn (at_ 0 1 0)] ==
  barKey modLoop (gIter 1) (frameAt 0) [.fn (at_ 0 1 0)]

/-! ## The strict barrier of a group of two -/

/-- The arrival faults with divergence. -/
def diverges : Except BarFail Bar → Bool
  | .error .diverge => true
  | _ => false

/-- Group `0`'s barrier, thread `[1]` arrived with the key of `fnLoop`'s barrier call at the loop's
iteration `0`. -/
def bar₁ : Bar :=
  { id := [0], expected := 2, strict := true, exitOrd := true,
    arrived := [([1], { key := barKey modLoop (gIter 0) (at_ 0 1 0) [] })] }

/-- **Two threads at different barrier calls diverge** (`barKey_ne_of_site`, `arrive_diverge`):
thread `[2]` arriving from the call at block `2` of the nest faults. -/
example : bar₁.arrive [2] { key := barKey modLoop g₀ (at_ 1 2 0) [] } = .error .diverge :=
  arrive_diverge rfl rfl (List.mem_singleton_self _)
    (barKey_ne_of_site (by decide))

#guard diverges (bar₁.arrive [2] { key := barKey modLoop g₀ (at_ 1 2 0) [] })

/-- **Two threads at one call in one iteration do not** (`arrive_uniform`): the phase completes. -/
example : bar₁.arrive [2] { key := barKey modLoop (gIter 0) (at_ 0 1 0) [] } =
    .ok { bar₁ with arrived := bar₁.arrived ++
      [([2], ({ key := barKey modLoop (gIter 0) (at_ 0 1 0) [] } : BarArr))] }.settle :=
  arrive_uniform rfl (by simp [bar₁])

#guard (bar₁.arrive [2] { key := barKey modLoop (gIter 0) (at_ 0 1 0) [] }).toOption.map (·.phase) == some 1

/-- **Two threads at one call in different iterations diverge** (`barKey_ne_of_iter`): thread
`[1]` reaches the call at iterations `0` and `2`, thread `[2]` at `1` and `2`; at their first
arrivals, the one phase holds iterations `0` and `1`. A count of the activation's visits to the
site would give both `0`. -/
example : bar₁.arrive [2] { key := barKey modLoop (gIter 1) (at_ 0 1 0) [] } = .error .diverge :=
  arrive_diverge rfl rfl (List.mem_singleton_self _)
    (barKey_ne_of_iter (fn := fnLoop) (h := 1) rfl (by decide) (by decide))

#guard diverges (bar₁.arrive [2] { key := barKey modLoop (gIter 1) (at_ 0 1 0) [] })

end LLVM2Lean.Tests.IR.Gpu.Barrier
