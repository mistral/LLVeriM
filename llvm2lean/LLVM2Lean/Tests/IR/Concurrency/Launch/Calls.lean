import LLVM2Lean.Tests.IR.Concurrency.Launch.Frame
import LLVM2Lean.IR.Concurrency.GpuCalls

/-!
# No divergence below calls

Tests of `LLVM2Lean/IR/Concurrency/GpuCalls.lean`.

`bcall`: a kernel whose only barrier call sits in a device function `@sync`, which it calls once
before a loop and once per iteration of it (`bcallSrc`), written as a module term (`bcallMod`) that
`#guard` ties to the source. A thread's arrival `0` is in `@sync` called from the entry block, its
arrival `n + 1` in `@sync` called from the loop at iteration `n`: the keys name the callee's site,
then the call site with the caller's loop count (`bcallK`), so the key below the call reads the
count of the activation one level down the stack.

The frame invariant `bcallL` gives each activation's local count from its place and its loop
count; its steps keep it (`bcall_frOk`), and the kernel's arrivals have one key per count
(`bcall_arr`). `launch_no_diverge_calls` then gives `bcall_no_diverge`: no launch of `bcall`
diverges, under any schedule, launch configuration and arguments, over any heap; and the race
rule never finds it diverging (`bcall_no_diverge_rule`).

`krec`: a kernel that calls a recursive function `@rec`, which arrives at the barrier and then
calls itself while its argument is positive (`recSrc`, `recMod`). A thread's arrival `n` is at
recursion depth `n` (`recK`), whatever the argument: `rec_no_diverge`, the same theorem with the
frame invariant `recL`, so recursion asks nothing more of the stack invariant.

Not covered by a control invariant: `callsSrc false` (`Launch/Barrier.lean`), whose third arrival
follows a loop of two iterations. Its count after the loop is the loop's trip count, a value the
control does not see, so over the control alone the kernel's arrivals at that count could be at
the loop's call or at the call after it (`ArrAt` is not a function of the count).
-/

namespace LLVM2Lean.Tests.IR.Concurrency.Launch.Calls

open LLVM2Lean FVM LLVM2Lean.IR FVM.Concurrency FVM.Memory.Binding FVM.Memory.WeakModels FVM.Memory.Races
open FVM.GpuKit
open LLVM2Lean.Tests.IR.Concurrency.Launch LLVM2Lean.Tests.IR.Concurrency.Launch.Barrier
open LLVM2Lean.Tests.IR.Concurrency.Launch.Uniform LLVM2Lean.Tests.IR.Concurrency.Launch.Frame
open LLVM2Lean.Tests.Frontend.Elab.AddrSpace (elabGpu)

/-! ## The module -/

/-- The source of `bcall`: `@sync` is defined after the kernel, so that the kernel is function
`0`. -/
def bcallSrc : String := LLVM2Lean.Tests.Frontend.Elab.AddrSpace.nv "
define ptx_kernel void @bcall(ptr %out) #1 {
entry:
  %t = call i32 @llvm.nvvm.read.ptx.sreg.tid.x()
  call void @sync() #1
  br label %loop
loop:
  %i = phi i32 [ 0, %entry ], [ %i1, %loop ]
  call void @sync() #1
  %i1 = add i32 %i, 1
  %c = icmp ult i32 %i1, 2
  br i1 %c, label %loop, label %done
done:
  ret void
}

define void @sync() #1 {
  call void @llvm.nvvm.barrier.cta.sync.aligned.all(i32 0)
  ret void
}

declare void @llvm.nvvm.barrier.cta.sync.aligned.all(i32) #0
declare noundef range(i32 0, 1024) i32 @llvm.nvvm.read.ptx.sreg.tid.x()

attributes #0 = { convergent nocallback nounwind }
attributes #1 = { convergent }
"

/-- `call void @sync() #1`: a call of function `1`, `convergent`. -/
def syncCall : Call :=
  { callee := .defined 1, fty := { params := [], ret := .void }, args := [],
    attrs := { convergent := true } }

/-- `bcall`'s entry block: `%t = tid.x`, the first call of `@sync` (instruction `1`), the jump to
the loop with `%i = 0`. -/
def bB0 : Block :=
  { idom := none, inherit := 0, params := [.ptr 0], insts := [.call tidCall, .call syncCall],
    term := .br { target := 1, args := [.const (.int 32 0)] } }

/-- `bcall`'s loop, header and latch: the call of `@sync` (instruction `0`), `%i1 = %i + 1`,
`%i1 < 2`, the back edge with `%i1` or the exit. -/
def bB1 : Block :=
  { idom := some 0, inherit := 3, params := [.int 32],
    insts := [.call syncCall, .bin .add {} 32 (.loc 3) (.const (.int 32 1)),
      .icmp .ult false (.int 32) (.loc 5) (.const (.int 32 2))],
    term := .condBr (.loc 6) { target := 1, args := [.loc 5] } { target := 2, args := [] } }

/-- `bcall`'s exit block. -/
def bB2 : Block := { idom := some 1, inherit := 7, params := [], insts := [], term := .ret none }

/-- `define ptx_kernel void @bcall(ptr %out) #1`. -/
def bcallFn : Func :=
  { name := "bcall", ty := { params := [.ptr 0], ret := .void }, paramAttrs := [{}],
    attrs := { convergent := true }, cc := some 71, blocks := #[bB0, bB1, bB2] }

/-- `@sync`'s one block: the barrier call, then `ret void`. -/
def syncBlk : Block :=
  { idom := none, inherit := 0, params := [], insts := [.call swapBar], term := .ret none }

/-- `define void @sync() #1`. -/
def syncFn : Func :=
  { name := "sync", ty := { params := [], ret := .void }, attrs := { convergent := true },
    blocks := #[syncBlk] }

/-- **The `bcall` kernel as a module term**: the kernel, then `@sync`. -/
def bcallMod : IR.Module :=
  { funcs := #[bcallFn, syncFn], target := .nvptx, kernels := [{ fn := 0 }] }

-- It is the module the front end elaborates from `bcallSrc`.
#guard match elabGpu bcallSrc with
  | .ok m => (repr m).pretty 100000 == (repr bcallMod).pretty 100000
  | .error _ => false
#guard bcallMod.check

-- `bcall`'s launches finish, through three phases of arrivals and the one the exits complete.
#guard scheds.all fun sch =>
  let o := launchM bcallMod c12 [ints [0, 0]] sch
  describe o == "ok 3" && phasesOf o == some [4]

theorem bcallMod_sites : ∀ x ∈ bcallMod.barrierSites, x = (1, 0, 0) := by decide

theorem bcallMod_calls : ∀ x ∈ bcallMod.callSites, x = (0, 0, 1, 1) ∨ x = (0, 1, 0, 1) := by
  decide

theorem bcallMod_loops : ((bcallMod.funcs[0]?.map (·.loopsAround 0)).getD []) = [] ∧
    ((bcallMod.funcs[0]?.map (·.loopsAround 1)).getD []) = [1] ∧
    ((bcallMod.funcs[1]?.map (·.loopsAround 0)).getD []) = [] := by decide

theorem bcallFn_dom : bcallFn.dom 1 0 = false ∧ bcallFn.dom 1 1 = true := by decide

/-! ## The keys -/

/-- **The key of a thread's `n`-th arrival**: `@sync`'s barrier call, below the entry block's call
for arrival `0`, below the loop's call at loop count `n` for arrival `n + 1`. -/
def bcallK : Tid → Nat → BKey
  | _, 0 => flatKey [[0, 1, 0, 0], [0, 0, 0, 1]]
  | _, n + 1 => flatKey [[0, 1, 0, 0], [0, 0, 1, 0, 1, n]]

-- The keys of the elaborated module, read off a stack: `@sync` above the loop's call at count
-- `2` is arrival `3`; above the entry block's call, arrival `0`.
#guard match elabGpu bcallSrc with
  | .ok m =>
    barKey m { iters := [(1, 1, 2)] }
        { (default : FnFrame) with fn := 1, blk := 0, pc := 0 }
        [.fn { (default : FnFrame) with fn := 0, blk := 1, pc := 0 }] == bcallK default 3 &&
      barKey m { iters := [(1, 1, 2)] }
        { (default : FnFrame) with fn := 1, blk := 0, pc := 0 }
        [.fn { (default : FnFrame) with fn := 0, blk := 0, pc := 1 }] == bcallK default 0
  | .error _ => false

/-! ## The frame invariant -/

/-- **`bcall`'s and `@sync`'s frames, with their local counts**: in `bcall`'s entry block, `0` up
to the call of `@sync`, `1` after it; in the loop, one more than the loop count at the call, two
more after it; in the exit block, any count. In `@sync`, `0` before its barrier call, `1` after
it. -/
def bcallL (f : FnId) (it : Nat → Nat) (blk : Label) (pc n : Nat) : Prop :=
  match f, blk with
  | 0, 0 => (pc ≤ 1 ∧ n = 0) ∨ (pc = 2 ∧ n = 1)
  | 0, 1 => (pc = 0 ∧ n = it 1 + 1) ∨ (1 ≤ pc ∧ pc ≤ 3 ∧ n = it 1 + 2)
  | 0, 2 => pc = 0
  | 1, 0 => (pc = 0 ∧ n = 0) ∨ (pc = 1 ∧ n = 1)
  | _, _ => False

/-- The blocks of `bcallMod`. -/
theorem bcall_blk {f : FnId} {fn : Func} {blk : Label} {b : Block}
    (hf : bcallMod.funcs[f]? = some fn) (hb : fn.blocks[blk]? = some b) :
    (f = 0 ∧ fn = bcallFn ∧ blk = 0 ∧ b = bB0) ∨ (f = 0 ∧ fn = bcallFn ∧ blk = 1 ∧ b = bB1) ∨
      (f = 0 ∧ fn = bcallFn ∧ blk = 2 ∧ b = bB2) ∨
        (f = 1 ∧ fn = syncFn ∧ blk = 0 ∧ b = syncBlk) := by
  rcases f with _ | _ | f
  · obtain rfl : bcallFn = fn := Option.some.inj hf
    rcases blk with _ | _ | _ | blk
    · exact .inl ⟨rfl, rfl, rfl, (Option.some.inj hb).symm⟩
    · exact .inr (.inl ⟨rfl, rfl, rfl, (Option.some.inj hb).symm⟩)
    · exact .inr (.inr (.inl ⟨rfl, rfl, rfl, (Option.some.inj hb).symm⟩))
    · have := (Array.getElem?_eq_some_iff.mp hb).1; simp [bcallFn] at this; omega
  · obtain rfl : syncFn = fn := Option.some.inj hf
    rcases blk with _ | blk
    · exact .inr (.inr (.inr ⟨rfl, rfl, rfl, (Option.some.inj hb).symm⟩))
    · have := (Array.getElem?_eq_some_iff.mp hb).1; simp [syncFn] at this
  · have := (Array.getElem?_eq_some_iff.mp hf).1; simp [bcallMod] at this; omega

theorem bcall_next {f : FnId} {fn : Func} {blk : Label} {b : Block} {pc : Nat} {i : Inst}
    {it : Nat → Nat} {n : Nat} (hf : bcallMod.funcs[f]? = some fn) (hb : fn.blocks[blk]? = some b)
    (hi : b.insts[pc]? = some i) (hleaf : i.leafCall = true) (hnb : i.isBarrier = false)
    (hL : bcallL f it blk pc n) : bcallL f it blk (pc + 1) n := by
  rcases bcall_blk hf hb with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl⟩
  · rcases pc with _ | _ | pc
    · simp only [bcallL] at hL ⊢; omega
    · obtain rfl : Inst.call syncCall = i := Option.some.inj hi
      simp [Inst.leafCall, syncCall, Callee.isIntrinsic] at hleaf
    · have := (List.getElem?_eq_some_iff.mp hi).1; simp [bB0] at this; omega
  · rcases pc with _ | pc
    · obtain rfl : Inst.call syncCall = i := Option.some.inj hi
      simp [Inst.leafCall, syncCall, Callee.isIntrinsic] at hleaf
    · have := (List.getElem?_eq_some_iff.mp hi).1
      simp only [bB1, List.length_cons, List.length_nil] at this
      simp only [bcallL] at hL ⊢
      omega
  · have := (List.getElem?_eq_some_iff.mp hi).1; simp [bB2] at this
  · rcases pc with _ | pc
    · obtain rfl : Inst.call swapBar = i := Option.some.inj hi
      simp [Inst.isBarrier, Call.isBarrier, swapBar, barCall] at hnb
    · have := (List.getElem?_eq_some_iff.mp hi).1; simp [syncBlk] at this

theorem bcall_bar {f : FnId} {fn : Func} {blk : Label} {b : Block} {pc : Nat} {c : Call}
    {it : Nat → Nat} {n : Nat} (hf : bcallMod.funcs[f]? = some fn) (hb : fn.blocks[blk]? = some b)
    (hc : b.insts[pc]? = some (.call c)) (hbar : c.isBarrier = true) (hL : bcallL f it blk pc n) :
    bcallL f it blk (pc + 1) (n + 1) := by
  have hs := bcallMod_sites _ (Module.mem_barrierSites_of hf hb hc hbar)
  simp only [Prod.mk.injEq] at hs
  obtain ⟨rfl, rfl, rfl⟩ := hs
  simp [bcallL] at hL ⊢ <;> omega

theorem bcall_jump {f : FnId} {fn : Func} {blk : Label} {b : Block} {j : Jump} {it : Nat → Nat}
    {n : Nat} (hf : bcallMod.funcs[f]? = some fn) (hb : fn.blocks[blk]? = some b)
    (hj : j ∈ b.term.jumps) (hL : bcallL f it blk b.insts.length n) :
    bcallL f (edgeIt it j.target (fn.dom j.target blk)) j.target 0 n := by
  rcases bcall_blk hf hb with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl⟩
  · simp only [bB0, Term.jumps, List.mem_singleton] at hj
    subst hj
    simp [bcallL, bB0] at hL
    simp [bcallL, edgeIt, bcallFn_dom.1, hL]
  · simp only [bB1, Term.jumps, List.mem_cons, List.not_mem_nil, or_false] at hj
    simp [bcallL, bB1] at hL
    rcases hj with rfl | rfl
    · simp [bcallL, edgeIt, bcallFn_dom.2, hL] <;> omega
    · simp [bcallL]
  · simp [bB2, Term.jumps] at hj
  · simp [syncBlk, Term.jumps] at hj

theorem bcall_entry {f f' : FnId} {fn : Func} {blk : Label} {b : Block} {pc : Nat} {c : Call}
    {it : Nat → Nat} {n : Nat} (hf : bcallMod.funcs[f]? = some fn) (hb : fn.blocks[blk]? = some b)
    (hc : b.insts[pc]? = some (.call c)) (hcl : c.callee = .defined f') (_ : bcallL f it blk pc n) :
    bcallL f' (fun _ => 0) 0 0 0 := by
  rcases bcallMod_calls _ (Module.mem_callSites hf hb hc hcl) with hs | hs <;>
    simp only [Prod.mk.injEq] at hs <;> obtain ⟨-, -, -, rfl⟩ := hs <;> simp [bcallL]

/-- `@sync` returns with count `1`. -/
theorem bcall_retSync {n : Nat} (h : RetAt bcallMod bcallL 1 n) : n = 1 := by
  obtain ⟨fn, blk, b, o, it, hf, hb, -, hL⟩ := h
  rcases bcall_blk hf hb with ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨-, -, rfl, rfl⟩
  · simp at h1
  · simp at h1
  · simp at h1
  · simpa [bcallL, syncBlk] using hL

theorem bcall_resume {f f' : FnId} {fn : Func} {blk : Label} {b : Block} {pc : Nat} {c : Call}
    {it : Nat → Nat} {n n' : Nat} (hf : bcallMod.funcs[f]? = some fn)
    (hb : fn.blocks[blk]? = some b) (hc : b.insts[pc]? = some (.call c))
    (hcl : c.callee = .defined f') (hL : bcallL f it blk pc n) (hR : RetAt bcallMod bcallL f' n') :
    bcallL f it blk (pc + 1) (n + n') := by
  rcases bcallMod_calls _ (Module.mem_callSites hf hb hc hcl) with hs | hs <;>
    simp only [Prod.mk.injEq] at hs <;> obtain ⟨rfl, rfl, rfl, rfl⟩ := hs <;>
    rw [bcall_retSync hR] <;> simp [bcallL] at hL ⊢ <;> omega

/-- **`bcall`'s activations keep `bcallL`.** -/
theorem bcall_frOk : FrOk bcallMod bcallL where
  next := bcall_next
  bar := bcall_bar
  jump := bcall_jump
  entry := bcall_entry
  resume := bcall_resume

/-! ## One key per count -/

/-- **`@sync`'s arrivals**: one, at count `0`, at its barrier call. -/
theorem bcall_arrSync {j : Nat} {x : List (List Nat)} (h : ArrAt bcallMod bcallL 1 j x) :
    j = 0 ∧ x = [[0, 1, 0, 0]] := by
  cases h with
  | here hf hb hc hbar hL =>
    have hs := bcallMod_sites _ (Module.mem_barrierSites_of hf hb hc hbar)
    simp only [Prod.mk.injEq] at hs
    obtain ⟨-, rfl, rfl⟩ := hs
    simp only [bcallL] at hL
    refine ⟨by omega, ?_⟩
    simp [instOf, bcallMod_loops.2.2]
  | callee hf hb hc hcl =>
    have hs := bcallMod_calls _ (Module.mem_callSites hf hb hc hcl)
    simp at hs

/-- **`bcall`'s arrivals have one key per count** (`bcallK`): count `0` below the entry block's
call, count `n + 1` below the loop's call at loop count `n`. -/
theorem bcall_arr (b : Tid) {n : Nat} {x : List (List Nat)} (h : ArrAt bcallMod bcallL 0 n x) :
    flatKey x = bcallK b n := by
  cases h with
  | here hf hb hc hbar =>
    have hs := bcallMod_sites _ (Module.mem_barrierSites_of hf hb hc hbar)
    simp at hs
  | callee hf hb hc hcl hL hx =>
    have hs := bcallMod_calls _ (Module.mem_callSites hf hb hc hcl)
    rcases hs with hs | hs <;> simp only [Prod.mk.injEq] at hs <;>
      obtain ⟨-, rfl, rfl, rfl⟩ := hs <;>
      obtain ⟨rfl, rfl⟩ := bcall_arrSync hx <;> simp [bcallL] at hL <;> subst hL
    · simp [instOf, bcallMod_loops.1, bcallK]
    · simp [instOf, bcallMod_loops.2.1, bcallK]

/-! ## Recursion

`krec` calls `@rec(2)`, which arrives at the barrier, then calls itself with its argument one
less while it is positive. A thread's arrival `n` is at recursion depth `n`: its key names
`@rec`'s barrier call, then `n` times `@rec`'s recursive call, then the kernel's call (`recK`),
whatever the argument. The stack invariant needs nothing more than for `bcall`: each frame sits
at its own depth's counts. What recursion asks of the frame invariant is a count at each place:
after the recursive call the count is one at least, any count above that, and no barrier call
follows, so the kernel's arrivals stay one key per count (`rec_arr`, by induction over
`ArrAt`). Threads that recurse to different depths do not diverge either: the one that stops
first returns and drops its slot while the other waits at the next phase (`BarFail.exit`). -/

/-- The source of `krec`. -/
def recSrc : String := LLVM2Lean.Tests.Frontend.Elab.AddrSpace.nv "
define ptx_kernel void @krec(ptr %out) #1 {
  call void @rec(i32 2) #1
  ret void
}

define void @rec(i32 %d) #1 {
entry:
  call void @llvm.nvvm.barrier.cta.sync.aligned.all(i32 0)
  %c = icmp ugt i32 %d, 0
  br i1 %c, label %more, label %done
more:
  %d1 = sub i32 %d, 1
  call void @rec(i32 %d1) #1
  br label %done
done:
  ret void
}

declare void @llvm.nvvm.barrier.cta.sync.aligned.all(i32) #0

attributes #0 = { convergent nocallback nounwind }
attributes #1 = { convergent }
"

/-- `call void @rec(i32 a) #1`. -/
def recCall (a : Opd) : Call :=
  { callee := .defined 1, fty := { params := [.int 32], ret := .void },
    args := [{ ty := .int 32, val := a }], attrs := { convergent := true } }

/-- `krec`'s block: the call `@rec(2)`, then `ret void`. -/
def kR0 : Block :=
  { idom := none, inherit := 0, params := [.ptr 0], insts := [.call (recCall (.const (.int 32 2)))],
    term := .ret none }

/-- `@rec`'s entry: the barrier call (instruction `0`), `%d > 0`, to `more` or to `done`. -/
def rR0 : Block :=
  { idom := none, inherit := 0, params := [.int 32],
    insts := [.call swapBar, .icmp .ugt false (.int 32) (.loc 0) (.const (.int 32 0))],
    term := .condBr (.loc 2) { target := 1, args := [] } { target := 2, args := [] } }

/-- `@rec`'s `more`: `%d1 = %d - 1`, the recursive call (instruction `1`), to `done`. -/
def rR1 : Block :=
  { idom := some 0, inherit := 3, params := [],
    insts := [.bin .sub {} 32 (.loc 0) (.const (.int 32 1)), .call (recCall (.loc 3))],
    term := .br { target := 2, args := [] } }

/-- `@rec`'s `done`. -/
def rR2 : Block := { idom := some 0, inherit := 3, params := [], insts := [], term := .ret none }

/-- `define ptx_kernel void @krec(ptr %out) #1`. -/
def krecFn : Func :=
  { name := "krec", ty := { params := [.ptr 0], ret := .void }, paramAttrs := [{}],
    attrs := { convergent := true }, cc := some 71, blocks := #[kR0] }

/-- `define void @rec(i32 %d) #1`. -/
def recFn : Func :=
  { name := "rec", ty := { params := [.int 32], ret := .void }, paramAttrs := [{}],
    attrs := { convergent := true }, blocks := #[rR0, rR1, rR2] }

/-- **The `krec` kernel as a module term**: the kernel, then `@rec`. -/
def recMod : IR.Module :=
  { funcs := #[krecFn, recFn], target := .nvptx, kernels := [{ fn := 0 }] }

-- It is the module the front end elaborates from `recSrc`.
#guard match elabGpu recSrc with
  | .ok m => (repr m).pretty 100000 == (repr recMod).pretty 100000
  | .error _ => false
#guard recMod.check

-- `krec`'s launches finish, through three phases of arrivals (depths `0`, `1`, `2`) and the one
-- the exits complete.
#guard scheds.all fun sch =>
  let o := launchM recMod c12 [ints [0, 0]] sch
  describe o == "ok 3" && phasesOf o == some [4]

theorem recMod_sites : ∀ x ∈ recMod.barrierSites, x = (1, 0, 0) := by decide

theorem recMod_calls : ∀ x ∈ recMod.callSites, x = (0, 0, 0, 1) ∨ x = (1, 1, 1, 1) := by
  decide

theorem recMod_loops : ((recMod.funcs[0]?.map (·.loopsAround 0)).getD []) = [] ∧
    ((recMod.funcs[1]?.map (·.loopsAround 0)).getD []) = [] ∧
    ((recMod.funcs[1]?.map (·.loopsAround 1)).getD []) = [] := by decide

/-- **The key of a thread's `n`-th arrival in `krec`**: `@rec`'s barrier call, `n` recursive calls
of `@rec`, the kernel's call. -/
def recK : Tid → Nat → BKey := fun _ n =>
  flatKey ([0, 1, 0, 0] :: List.replicate n [0, 1, 1, 1] ++ [[0, 0, 0, 0]])

-- The key of the elaborated module at depth `2` (one recursive call suspended) is arrival `1`'s.
#guard match elabGpu recSrc with
  | .ok m =>
    barKey m default { (default : FnFrame) with fn := 1, blk := 0, pc := 0 }
        [.fn { (default : FnFrame) with fn := 1, blk := 1, pc := 1 },
         .fn { (default : FnFrame) with fn := 0, blk := 0, pc := 0 }] == recK default 1
  | .error _ => false

/-- **`krec`'s and `@rec`'s frames, with their local counts**: in `krec`, `0` before the call, one
at least after it; in `@rec`, `0` before the barrier call, `1` after it and up to the recursive
call, one at least after it. -/
def recL (f : FnId) (_ : Nat → Nat) (blk : Label) (pc n : Nat) : Prop :=
  match f, blk with
  | 0, 0 => (pc = 0 ∧ n = 0) ∨ (pc = 1 ∧ 1 ≤ n)
  | 1, 0 => (pc = 0 ∧ n = 0) ∨ (1 ≤ pc ∧ pc ≤ 2 ∧ n = 1)
  | 1, 1 => (pc ≤ 1 ∧ n = 1) ∨ (pc = 2 ∧ 1 ≤ n)
  | 1, 2 => pc = 0 ∧ 1 ≤ n
  | _, _ => False

/-- The blocks of `recMod`. -/
theorem rec_blk {f : FnId} {fn : Func} {blk : Label} {b : Block}
    (hf : recMod.funcs[f]? = some fn) (hb : fn.blocks[blk]? = some b) :
    (f = 0 ∧ fn = krecFn ∧ blk = 0 ∧ b = kR0) ∨ (f = 1 ∧ fn = recFn ∧ blk = 0 ∧ b = rR0) ∨
      (f = 1 ∧ fn = recFn ∧ blk = 1 ∧ b = rR1) ∨ (f = 1 ∧ fn = recFn ∧ blk = 2 ∧ b = rR2) := by
  rcases f with _ | _ | f
  · obtain rfl : krecFn = fn := Option.some.inj hf
    rcases blk with _ | blk
    · exact .inl ⟨rfl, rfl, rfl, (Option.some.inj hb).symm⟩
    · have := (Array.getElem?_eq_some_iff.mp hb).1; simp [krecFn] at this
  · obtain rfl : recFn = fn := Option.some.inj hf
    rcases blk with _ | _ | _ | blk
    · exact .inr (.inl ⟨rfl, rfl, rfl, (Option.some.inj hb).symm⟩)
    · exact .inr (.inr (.inl ⟨rfl, rfl, rfl, (Option.some.inj hb).symm⟩))
    · exact .inr (.inr (.inr ⟨rfl, rfl, rfl, (Option.some.inj hb).symm⟩))
    · have := (Array.getElem?_eq_some_iff.mp hb).1; simp [recFn] at this <;> omega
  · have := (Array.getElem?_eq_some_iff.mp hf).1; simp [recMod] at this <;> omega

theorem rec_next {f : FnId} {fn : Func} {blk : Label} {b : Block} {pc : Nat} {i : Inst}
    {it : Nat → Nat} {n : Nat} (hf : recMod.funcs[f]? = some fn) (hb : fn.blocks[blk]? = some b)
    (hi : b.insts[pc]? = some i) (hleaf : i.leafCall = true) (hnb : i.isBarrier = false)
    (hL : recL f it blk pc n) : recL f it blk (pc + 1) n := by
  rcases rec_blk hf hb with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl⟩
  · rcases pc with _ | pc
    · obtain rfl : Inst.call (recCall (.const (.int 32 2))) = i := Option.some.inj hi
      simp [Inst.leafCall, recCall, Callee.isIntrinsic] at hleaf
    · have := (List.getElem?_eq_some_iff.mp hi).1; simp [kR0] at this <;> omega
  · rcases pc with _ | pc
    · obtain rfl : Inst.call swapBar = i := Option.some.inj hi
      simp [Inst.isBarrier, Call.isBarrier, swapBar, barCall] at hnb
    · have := (List.getElem?_eq_some_iff.mp hi).1
      simp only [rR0, List.length_cons, List.length_nil] at this
      simp [recL] at hL ⊢ <;> omega
  · rcases pc with _ | _ | pc
    · simp [recL] at hL ⊢ <;> omega
    · obtain rfl : Inst.call (recCall (.loc 3)) = i := Option.some.inj hi
      simp [Inst.leafCall, recCall, Callee.isIntrinsic] at hleaf
    · have := (List.getElem?_eq_some_iff.mp hi).1; simp [rR1] at this <;> omega
  · have := (List.getElem?_eq_some_iff.mp hi).1; simp [rR2] at this <;> omega

theorem rec_bar {f : FnId} {fn : Func} {blk : Label} {b : Block} {pc : Nat} {c : Call}
    {it : Nat → Nat} {n : Nat} (hf : recMod.funcs[f]? = some fn) (hb : fn.blocks[blk]? = some b)
    (hc : b.insts[pc]? = some (.call c)) (hbar : c.isBarrier = true) (hL : recL f it blk pc n) :
    recL f it blk (pc + 1) (n + 1) := by
  have hs := recMod_sites _ (Module.mem_barrierSites_of hf hb hc hbar)
  simp only [Prod.mk.injEq] at hs
  obtain ⟨rfl, rfl, rfl⟩ := hs
  simp [recL] at hL ⊢ <;> omega

theorem rec_jump {f : FnId} {fn : Func} {blk : Label} {b : Block} {j : Jump} {it : Nat → Nat}
    {n : Nat} (hf : recMod.funcs[f]? = some fn) (hb : fn.blocks[blk]? = some b)
    (hj : j ∈ b.term.jumps) (hL : recL f it blk b.insts.length n) :
    recL f (edgeIt it j.target (fn.dom j.target blk)) j.target 0 n := by
  rcases rec_blk hf hb with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl⟩
  · simp [kR0, Term.jumps] at hj
  · simp only [rR0, Term.jumps, List.mem_cons, List.not_mem_nil, or_false] at hj
    simp [recL, rR0] at hL
    rcases hj with rfl | rfl <;> simp [recL, hL]
  · simp only [rR1, Term.jumps, List.mem_singleton] at hj
    subst hj
    simp [recL, rR1] at hL
    simp [recL, hL]
  · simp [rR2, Term.jumps] at hj

theorem rec_entry {f f' : FnId} {fn : Func} {blk : Label} {b : Block} {pc : Nat} {c : Call}
    {it : Nat → Nat} {n : Nat} (hf : recMod.funcs[f]? = some fn) (hb : fn.blocks[blk]? = some b)
    (hc : b.insts[pc]? = some (.call c)) (hcl : c.callee = .defined f') (_ : recL f it blk pc n) :
    recL f' (fun _ => 0) 0 0 0 := by
  rcases recMod_calls _ (Module.mem_callSites hf hb hc hcl) with hs | hs <;>
    simp only [Prod.mk.injEq] at hs <;> obtain ⟨-, -, -, rfl⟩ := hs <;> simp [recL]

/-- `@rec` returns with one arrival at least. -/
theorem rec_retRec {n : Nat} (h : RetAt recMod recL 1 n) : 1 ≤ n := by
  obtain ⟨fn, blk, b, o, it, hf, hb, hret, hL⟩ := h
  rcases rec_blk hf hb with ⟨h1, -⟩ | ⟨-, -, rfl, rfl⟩ | ⟨-, -, rfl, rfl⟩ | ⟨-, -, rfl, rfl⟩
  · simp at h1
  · simp [rR0] at hret
  · simp [rR1] at hret
  · simpa [recL, rR2] using hL

theorem rec_resume {f f' : FnId} {fn : Func} {blk : Label} {b : Block} {pc : Nat} {c : Call}
    {it : Nat → Nat} {n n' : Nat} (hf : recMod.funcs[f]? = some fn)
    (hb : fn.blocks[blk]? = some b) (hc : b.insts[pc]? = some (.call c))
    (hcl : c.callee = .defined f') (hL : recL f it blk pc n) (hR : RetAt recMod recL f' n') :
    recL f it blk (pc + 1) (n + n') := by
  rcases recMod_calls _ (Module.mem_callSites hf hb hc hcl) with hs | hs <;>
    simp only [Prod.mk.injEq] at hs <;> obtain ⟨rfl, rfl, rfl, rfl⟩ := hs <;>
    have := rec_retRec hR <;> simp [recL] at hL ⊢ <;> omega

/-- **`krec`'s activations keep `recL`.** -/
theorem rec_frOk : FrOk recMod recL where
  next := rec_next
  bar := rec_bar
  jump := rec_jump
  entry := rec_entry
  resume := rec_resume

/-- **`@rec`'s arrivals**: its `j`-th is `j` recursive calls down, at its barrier call. -/
theorem rec_arrRec {f j : Nat} {x : List (List Nat)} (h : ArrAt recMod recL f j x) (hf1 : f = 1) :
    x = [0, 1, 0, 0] :: List.replicate j [0, 1, 1, 1] := by
  induction h with
  | here hf hb hc hbar hL =>
    subst hf1
    have hs := recMod_sites _ (Module.mem_barrierSites_of hf hb hc hbar)
    simp only [Prod.mk.injEq] at hs
    obtain ⟨-, rfl, rfl⟩ := hs
    simp [recL] at hL
    subst hL
    simp [instOf, recMod_loops.2.1]
  | callee hf hb hc hcl hL _ ih =>
    subst hf1
    rcases recMod_calls _ (Module.mem_callSites hf hb hc hcl) with hs | hs <;>
      simp only [Prod.mk.injEq] at hs
    · simp at hs
    · obtain ⟨-, rfl, rfl, rfl⟩ := hs
      rw [ih rfl]
      simp [recL] at hL
      subst hL
      rw [Nat.add_comm 1, List.replicate_succ']
      simp [instOf, recMod_loops.2.2]

/-- **`krec`'s arrivals have one key per count** (`recK`). -/
theorem rec_arr (b : Tid) {n : Nat} {x : List (List Nat)} (h : ArrAt recMod recL 0 n x) :
    flatKey x = recK b n := by
  cases h with
  | here hf hb hc hbar =>
    have hs := recMod_sites _ (Module.mem_barrierSites_of hf hb hc hbar)
    simp at hs
  | callee hf hb hc hcl hL hx =>
    rcases recMod_calls _ (Module.mem_callSites hf hb hc hcl) with hs | hs <;>
      simp only [Prod.mk.injEq] at hs
    · obtain ⟨-, rfl, rfl, rfl⟩ := hs
      rw [rec_arrRec hx rfl]
      simp [recL] at hL
      subst hL
      simp [instOf, recMod_loops.1, recK]
    · simp at hs

/-! ## No divergence -/

variable {H : Type} [LShared H]

/-- **No launch of `bcall` diverges**: its arrival `0` is in `@sync` called from the entry block,
its arrival `n + 1` in `@sync` called from the loop at iteration `n` (`bcallL`, `bcall_arr`), so
every arrival of a phase carries the key of that phase's count; under any schedule, any launch
configuration and any arguments, over any heap. -/
theorem bcall_no_diverge [HeapMem H] (cfg : SemCfg) (po : POrc)
    (args : MG (Regioned H) (List Val)) (s : StG (Regioned H))
    {l l' : List (Ev Event (LShared.Ev (Regioned H)))} {k₁ k₂ : Cfg _ _ _ _ _} {i b : Tid}
    (hr : Reach (launchProg cfg bcallMod 0) po (launchInit args s) l k₁) :
    ¬ MoveFault (launchProg cfg bcallMod 0) po k₁ i l' (.bar b .diverge) k₂ :=
  fun he => launch_no_diverge_calls (L := bcallL) (K := bcallK) cfg 0 po args s (by decide)
    (by decide) bcall_frOk (by simp [bcallL]) (fun b _ _ h => bcall_arr b h) hr he

-- Over the whole memory, from the launch's start.
example (cfg : SemCfg) (po : POrc) (args : MG (Regioned Mem) (List Val)) (s : StG (Regioned Mem))
    {l l' : List (Ev Event (LShared.Ev (Regioned Mem)))} {k₁ k₂ : Cfg _ _ _ _ _} {i b : Tid}
    (hr : Reach (launchProg cfg bcallMod 0) po (launchInit args s) l k₁) :
    ¬ MoveFault (launchProg cfg bcallMod 0) po k₁ i l' (.bar b .diverge) k₂ :=
  bcall_no_diverge cfg po args s hr

/-- **The race rule never finds `bcall` diverging**: no silent launch of it over the poisoning
heap (`pLaunchSilWith`, what `ruleLaunchWith` runs at each round) has a divergence as its first
fault, whatever reads it poisons. -/
theorem bcall_no_diverge_rule (cfg : SemCfg) (args : MG (Regioned PMem) (List Val)) (po : POrc)
    (fuel ext : Nat) (P : List PRead) {out : Array (Ev Event LogEv)}
    {e : LetterFirst.End (StG PMem) LogSh Outcome Event PLCtl Ret}
    (h : pLaunchSilWith cfg bcallMod 0 args po fuel ext P = .done out e)
    {f : LetterFirst.FirstFault (StG PMem) LogSh Outcome Event PLCtl Ret} (hf : e.st.first = some f)
    (b : Tid) : f.fault ≠ .bar b .diverge :=
  pLaunchSilWith_first_ne_diverge h (fun hr => bcall_no_diverge cfg po args _ hr) hf b

/-- **No launch of `krec` diverges**, whatever the depth each thread recurses to: its arrival `n`
is at recursion depth `n` (`recL`, `rec_arr`); over any heap. -/
theorem rec_no_diverge [HeapMem H] (cfg : SemCfg) (po : POrc)
    (args : MG (Regioned H) (List Val)) (s : StG (Regioned H))
    {l l' : List (Ev Event (LShared.Ev (Regioned H)))} {k₁ k₂ : Cfg _ _ _ _ _} {i b : Tid}
    (hr : Reach (launchProg cfg recMod 0) po (launchInit args s) l k₁) :
    ¬ MoveFault (launchProg cfg recMod 0) po k₁ i l' (.bar b .diverge) k₂ :=
  fun he => launch_no_diverge_calls (L := recL) (K := recK) cfg 0 po args s (by decide)
    (by decide) rec_frOk (by simp [recL]) (fun b _ _ h => rec_arr b h) hr he

-- Over the poisoning heap, from the start of a launch whose reads at `P` read poison.
example (cfg : SemCfg) (po : POrc) (args : MG (Regioned PMem) (List Val)) (P : List PRead)
    {l l' : List (Ev Event LogEv)} {k₁ k₂ : Cfg _ _ _ _ _} {i b : Tid}
    (hr : Reach (launchProg (H := PMem) cfg recMod 0) po (pLaunchInit args P) l k₁) :
    ¬ MoveFault (launchProg (H := PMem) cfg recMod 0) po k₁ i l' (.bar b .diverge) k₂ :=
  rec_no_diverge cfg po args _ hr

end LLVM2Lean.Tests.IR.Concurrency.Launch.Calls
