import LLVM2Lean.Tests.IR.Concurrency.Launch.Frame

/-!
# No divergence for `k03_reduce`

Tests of `LLVM2Lean/IR/Concurrency/GpuFrame.lean` on a corpus kernel: `k03_reduce` at `-O2`
(`Launch/k03_reduce.nvptx.O2.ll`, the tree reduction of `Launch/Barrier.lean`), written as a module
term (`k03Mod`) that `#guard` ties to the source. It calls only intrinsics and has two barrier
calls: site A, instruction `3` of block `2`, which no loop contains, and site B, instruction `0` of
block `5`, in the loop of header `3` (the halving of the stride). A thread arrives once at A, then
once per iteration of the loop at B: its arrival `0` carries A's key, its arrival `n + 1` B's key at
loop count `n` (`k03K`). `k03P` says so block by block, from the loop count the launch keeps, and
`launch_no_diverge_frame` gives `k03_no_diverge`: no launch of `k03_reduce` diverges, under any
schedule, launch configuration and arguments, over any heap; and the race rule never finds it diverging (`k03_no_diverge_rule`).
-/

namespace LLVM2Lean.Tests.IR.Concurrency.Launch.K03

open LLVM2Lean FVM LLVM2Lean.IR FVM.Concurrency FVM.Memory.Binding FVM.Memory.WeakModels FVM.Memory.Races
open FVM.GpuKit
open LLVM2Lean.Tests.IR.Concurrency.Launch LLVM2Lean.Tests.IR.Concurrency.Launch.Barrier
open LLVM2Lean.Tests.IR.Concurrency.Launch.Uniform LLVM2Lean.Tests.IR.Concurrency.Launch.Frame
open LLVM2Lean.Tests.Frontend.Elab.AddrSpace (elabGpu)
variable {w : Who}

/-! ## The module

The front end orders the blocks along the dominator tree: block `0` is the entry (`%3`), `1` the
load of `in[i]` (`%10`), `2` the store to shared memory and site A (`%14`), `3` the loop header
(`%22`), `4` the addition (`%25`), `5` site B and the latch (`%32`), `6` the test of thread `0`
(`%20`), `7` the `atomicrmw fadd` (`%35`), `8` the return (`%38`). Every instruction takes a slot
of the scope, the parameters first. The `!tbaa` attachments have no field: the elaborator drops
them, so the term is the meaning of the module without them (`Frontend/Strip.lean`); the latch's
`llvm.loop.mustprogress` is recorded in the module's table (`IR.Module.mpLatches`), and the kernel
is `mustprogress` by its own attributes. -/

/-- `tail call noundef i32 @llvm.nvvm.read.ptx.sreg.<r>.x()`. -/
def sregCall (r : SReg) : Call :=
  { callee := .intrinsic (.gpu (.sreg r .x)), fty := { params := [], ret := .int 32 }, args := [],
    retAttrs := { noundef := true }, tail := .tail }

/-- `tail call void @llvm.nvvm.barrier.cta.sync.aligned.all(i32 0)`, `convergent` as the
declaration's attributes make it. -/
def k03Bar : Call := { swapBar with tail := .tail }

/-- `addrspacecast (ptr addrspace(3) @_ZZ6reducePKfPfiE1s to ptr)`, the shared array through the
generic space. -/
def sPtr : Opd := .const (.cast .addrspacecast {} (.ptr 3) (.ptr 0) (.global 0 3))

/-- `0.000000e+00` as a `float`: the front end writes it as the bits `0` cast to `float`. -/
def fzero : Opd := .const (.cast .bitcast {} (.int 32) (.fp .float) (.int 32 0))

/-- The entry: `%4 = tid.x`, `%5 = ctaid.x`, `%6 = ntid.x`, `%8 = %5 * %6 + %4`, `%9 = %8 < n`;
to block `1` or to block `2` with `0.0`. -/
def kB0 : Block :=
  { idom := none, inherit := 0, params := [.ptr 0, .ptr 0, .int 32],
    insts := [.call (sregCall .tid), .call (sregCall .ctaid), .call (sregCall .ntid),
      .bin .mul {} 32 (.loc 4) (.loc 5), .bin .add {} 32 (.loc 6) (.loc 3),
      .icmp .ult false (.int 32) (.loc 7) (.loc 2)],
    term := .condBr (.loc 8) { target := 1, args := [] } { target := 2, args := [fzero] } }

/-- `%13 = in[%8]`, to block `2` with it. -/
def kB1 : Block :=
  { idom := some 0, inherit := 9, params := [],
    insts := [.cast .zext {} (.int 32) (.int 64) (.loc 7),
      .gep { inbounds := true, nuw := true } (.arr 4 (.int 8)) (.loc 0) [(64, .loc 9)] 0,
      .load (.fp .float) (.loc 10) 4 false],
    term := .br { target := 2, args := [.loc 11] } }

/-- `%15` (the phi) stored at `%17 = &s[tid]`, site A (instruction `3`), `%18 = ntid >> 1`; to the
exit test if it is `0`, else to the loop with stride `%18`. -/
def kB2 : Block :=
  { idom := some 0, inherit := 9, params := [.fp .float],
    insts := [.cast .zext { nneg := true } (.int 32) (.int 64) (.loc 3),
      .gep { inbounds := true, nuw := true } (.arr 4 (.int 8)) sPtr [(64, .loc 10)] 0,
      .store (.fp .float) (.loc 9) (.loc 11) 4 false,
      .call k03Bar,
      .bin .lshr {} 32 (.loc 5) (.const (.int 32 1)),
      .icmp .eq false (.int 32) (.loc 14) (.const (.int 32 0))],
    term := .condBr (.loc 15) { target := 6, args := [] } { target := 3, args := [.loc 14] } }

/-- The loop header: the stride `%23` (the phi), `tid < %23`, to the addition or to the latch. -/
def kB3 : Block :=
  { idom := some 2, inherit := 16, params := [.int 32],
    insts := [.icmp .ult true (.int 32) (.loc 3) (.loc 16)],
    term := .condBr (.loc 17) { target := 4, args := [] } { target := 5, args := [] } }

/-- `s[tid] = s[tid + %23] + s[tid]`, a `fadd contract` (no contraction: it reads two loads). -/
def kB4 : Block :=
  { idom := some 3, inherit := 18, params := [],
    insts := [.bin .add { nsw := true, nuw := true } 32 (.loc 16) (.loc 3),
      .cast .zext { nneg := true } (.int 32) (.int 64) (.loc 18),
      .gep { inbounds := true, nuw := true } (.arr 4 (.int 8)) sPtr [(64, .loc 19)] 0,
      .load (.fp .float) (.loc 20) 4 false,
      .load (.fp .float) (.loc 11) 4 false,
      .fbin .fadd {} .float (.loc 21) (.loc 22) [],
      .store (.fp .float) (.loc 23) (.loc 11) 4 false],
    term := .br { target := 5, args := [] } }

/-- The latch: site B (instruction `0`), `%33 = %23 >> 1`; to the exit test if it is `0`, else
back to the header with stride `%33`. -/
def kB5 : Block :=
  { idom := some 3, inherit := 18, params := [],
    insts := [.call k03Bar, .bin .lshr {} 32 (.loc 16) (.const (.int 32 1)),
      .icmp .eq false (.int 32) (.loc 19) (.const (.int 32 0))],
    term := .condBr (.loc 20) { target := 6, args := [] } { target := 3, args := [.loc 19] } }

/-- `tid == 0`: to the `atomicrmw` or to the return. -/
def kB6 : Block :=
  { idom := some 2, inherit := 16, params := [],
    insts := [.icmp .eq false (.int 32) (.loc 3) (.const (.int 32 0))],
    term := .condBr (.loc 16) { target := 7, args := [] } { target := 8, args := [] } }

/-- `atomicrmw fadd ptr %1, float s[0] monotonic`. -/
def kB7 : Block :=
  { idom := some 6, inherit := 17, params := [],
    insts := [.load (.fp .float) sPtr 4 false,
      .atomicrmw .fadd (.fp .float) (.loc 1) (.loc 17) 4 false { ord := .monotonic }],
    term := .br { target := 8, args := [] } }

/-- `ret void`. -/
def kB8 : Block := { idom := some 6, inherit := 17, params := [], insts := [], term := .ret none }

/-- `define ptx_kernel void @_Z6reducePKfPfi(ptr %0, ptr %1, i32 %2)`, its attributes as the
front end keeps them. -/
def k03Fn : Func :=
  { name := "_Z6reducePKfPfi", ty := { params := [.ptr 0, .ptr 0, .int 32], ret := .void },
    paramAttrs := [{ noundef := true, readonly := true, nofree := true, captures := .none },
      { noundef := true, nofree := true, captures := .none }, { noundef := true }],
    attrs := { mustprogress := true, nounwind := true, norecurse := true, convergent := true },
    cc := some 71, blocks := #[kB0, kB1, kB2, kB3, kB4, kB5, kB6, kB7, kB8] }

/-- `@_ZZ6reducePKfPfiE1s = internal unnamed_addr addrspace(3) global [256 x float] undef`. -/
def k03S : Global :=
  { name := "_ZZ6reducePKfPfiE1s", ty := .arr 256 (.fp .float), isConst := false,
    init := some (.undef (.arr 256 (.fp .float))), align := some 4, unnamedAddr := true,
    space := 3 }

/-- **`k03_reduce` at `-O2` as a module term**: the shared array, the kernel of nine blocks, its
flagged latch (block `5`). -/
def k03Mod : IR.Module :=
  { globals := #[k03S], funcs := #[k03Fn], unnamedFns := [0], target := .nvptx,
    kernels := [{ fn := 0 }], mpLatches := [(0, 5)], localGlobals := [0] }

-- It is the module the front end elaborates from `k03O2`, whose launches `Launch/Barrier.lean`
-- runs.
#guard match elabGpu k03O2 with
  | .ok m => (repr m).pretty 100000 == (repr k03Mod).pretty 100000
  | .error _ => false
#guard k03Mod.check

theorem k03Mod_leafCalls : k03Mod.leafCalls = true := by decide
theorem k03Mod_usesBarrier : k03Mod.usesBarrier = true := by decide

/-- The two barrier calls: site A, instruction `3` of block `2`; site B, instruction `0` of
block `5`. -/
theorem k03Mod_sites : ∀ x ∈ k03Mod.barrierSites, x = (0, 2, 3) ∨ x = (0, 5, 0) := by decide

/-- No loop contains site A's block; the loop of header `3` contains site B's. -/
theorem k03Mod_loops : ((k03Mod.funcs[0]?.map (·.loopsAround 2)).getD []) = [] ∧
    ((k03Mod.funcs[0]?.map (·.loopsAround 5)).getD []) = [3] := by decide

theorem k03Fn_at {f : FnFrame} (h : f.fn = 0) : k03Mod.funcs[f.fn]? = some k03Fn := by
  rw [h]; rfl

theorem k03Fn_lt {blk : Nat} {b : Block} (hb : k03Fn.blocks[blk]? = some b) : blk < 9 := by
  obtain ⟨h, -⟩ := Array.getElem?_eq_some_iff.mp hb; exact h

/-! ## The keys -/

/-- **The key of a thread's `n`-th arrival**: arrival `0` at site A, arrival `n + 1` at site B
at loop count `n`. -/
def k03K : Tid → Nat → BKey
  | _, 0 => flatKey [[0, 0, 2, 3]]
  | _, n + 1 => flatKey [[0, 0, 5, 0, 3, n]]

-- The keys of the elaborated module: site B at loop count `2` is arrival `3`.
#guard match elabGpu k03O2 with
  | .ok m => barKey m { (default : BarBook) with iters := [(1, 3, 2)] }
      { (default : FnFrame) with fn := 0, blk := 5, pc := 0 } [] == k03K default 3 &&
    barKey m { (default : BarBook) with iters := [(1, 3, 2)] }
      { (default : FnFrame) with fn := 0, blk := 2, pc := 3 } [] == k03K default 0
  | .error _ => false

/-- The barrier sites: A, instruction `3` of block `2`; B, instruction `0` of block `5`. -/
def k03Site (blk pc : Nat) : Bool := (blk == 2 && pc == 3) || (blk == 5 && pc == 0)

/-- **A frame whose next instruction calls the barrier is about to run a barrier call**
(`barrierAt?`), with that frame, the stack below it and the call. -/
theorem barrierAt?_of {m : IR.Module} {f : FnFrame} {st : List CallFrame} {fn : Func} {b : Block}
    {c : Call} (hf : m.funcs[f.fn]? = some fn) (hb : fn.blocks[f.blk]? = some b)
    (hc : b.insts[f.pc]? = some (.call c)) (hbar : c.isBarrier = true) :
    barrierAt? m (.exec (.fn f) st) = some (f, st, c) := by
  simp [barrierAt?, hf, hb, hc, hbar]

theorem k03_site_bar {f : FnFrame} (h0 : f.fn = 0) (hs : k03Site f.blk f.pc = true) :
    barrierAt? k03Mod (.exec (.fn f) []) = some (f, [], k03Bar) := by
  simp only [k03Site, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hs
  rcases hs with ⟨h2, h3⟩ | ⟨h5, h0'⟩
  · exact barrierAt?_of (b := kB2) (k03Fn_at h0) (by rw [h2]; rfl) (by rw [h3]; rfl) rfl
  · exact barrierAt?_of (b := kB5) (k03Fn_at h0) (by rw [h5]; rfl) (by rw [h0']; rfl) rfl

theorem k03_bar_none {f : FnFrame} (h0 : f.fn = 0)
    (hb : barrierAt? k03Mod (.exec (.fn f) []) = none) : k03Site f.blk f.pc = false := by
  cases hs : k03Site f.blk f.pc
  · rfl
  · rw [k03_site_bar h0 hs] at hb; cases hb

theorem k03_bar_some {f₀ f : FnFrame} {st : List CallFrame} {c : Call}
    (h : barrierAt? k03Mod (.exec (.fn f₀) []) = some (f, st, c)) :
    f₀.fn = 0 ∧ k03Site f₀.blk f₀.pc = true ∧ f = f₀ ∧ st = [] := by
  have he := k03Mod_sites _ (Module.mem_barrierSites h)
  obtain ⟨hf, hst⟩ := barrierAt?_exec h
  rcases he with he | he <;> simp only [Prod.mk.injEq] at he <;> obtain ⟨h0, h1, h2⟩ := he <;>
    exact ⟨h0, by simp [k03Site, h1, h2], hf, hst⟩

/-! ## The threads' invariant -/

/-- **The arrivals a thread has made before instruction `pc` of block `blk`**, its loop at count
`i`: none in blocks `0` and `1` and up to site A, one after it; in the loop, one more than the
count, one more again after site B. `none` in the exit blocks `6`–`8`, which a thread reaches
with any count. -/
def k03Cnt (i : Nat) : Label → Nat → Option Nat
  | 0, _ => some 0
  | 1, _ => some 0
  | 2, pc => some (if pc ≤ 3 then 0 else 1)
  | 3, _ => some (i + 1)
  | 4, _ => some (i + 1)
  | 5, pc => some (if pc = 0 then i + 1 else i + 1 + 1)
  | _, _ => none

/-- **The slots `v` of a thread whose context is `g`, at count `o`** (`k03Cnt`): its group's
barrier's at that count, one more once the barrier call is answered; at some count when `o` is
`none`. -/
def k03Slots (g : BarBook) (v : Slots) : Option Nat → Prop
  | some n => v = slotAt g (if g.passed then n + 1 else n)
  | none => ∃ c, v = slotAt g c

/-- **`k03_reduce`'s frame at instruction `pc` of block `blk`**: a block of the kernel, `pc` at
most the index of its terminator; the barrier call answered only at a site; the slots at the count
`k03Cnt` reads from the loop count `g.iter 1 3` of the kernel's activation. -/
def k03At (g : BarBook) (v : Slots) (blk pc : Nat) : Prop :=
  (∃ b, k03Fn.blocks[blk]? = some b ∧ pc ≤ b.insts.length) ∧
    (g.passed = true → k03Site blk pc = true) ∧ k03Slots g v (k03Cnt (g.iter 1 3) blk pc)

/-- **`k03_reduce`'s threads**: the kernel's call, its activation alone (`k03At`), its return. -/
def k03P (g : BarBook) (v : Slots) : KSt → Prop
  | .call ct [] => ct.code = .fn 0 ∧ v = slotAt g 0 ∧ g.passed = false
  | .exec (.fn f) [] => f.fn = 0 ∧ k03At g v f.blk f.pc
  | .ret _ [] => (∃ c, v = slotAt g c) ∧ g.passed = false
  | _ => False

theorem k03Slots_some {g : BarBook} {v : Slots} {o : Option Nat} (h : k03Slots g v o) :
    ∃ c, v = slotAt g c := by
  cases o with
  | some n => exact ⟨_, h⟩
  | none => exact h

theorem k03Slots_unpassed {g : BarBook} {v : Slots} {n : Nat} (hp : g.passed = false)
    (hv : v = slotAt g n) : k03Slots g v (some n) := by
  simpa only [k03Slots, hp, Bool.false_eq_true, ↓reduceIte] using hv

theorem k03Slots_pass {g : BarBook} {b : Tid} {n : Nat} (hbar : g.bars.head? = some b) :
    k03Slots g.pass [(b, n + 1)] (some n) := by
  simp [k03Slots, slotAt, BarBook.pass, hbar]

/-- A context with the same slots and mark keeps the slots, at the same count or at none. -/
theorem k03Slots_of {g g' : BarBook} {v : Slots} {o o' : Option Nat}
    (hs : ∀ n, slotAt g' n = slotAt g n) (hp : g'.passed = g.passed) (ho : o' = o ∨ o' = none)
    (h : k03Slots g v o) : k03Slots g' v o' := by
  rcases ho with ho | ho <;> rw [ho]
  · cases o with
    | some n => show v = _; rw [hs, hp]; exact h
    | none => obtain ⟨c, hc⟩ := h; exact ⟨c, by rw [hs]; exact hc⟩
  · obtain ⟨c, hc⟩ := k03Slots_some h; exact ⟨c, by rw [hs]; exact hc⟩

/-- Away from a site, the next instruction has the same count. -/
theorem k03Cnt_next (i : Nat) {blk pc : Nat} (h : k03Site blk pc = false) :
    k03Cnt i blk (pc + 1) = k03Cnt i blk pc := by
  rcases blk with _ | _ | _ | _ | _ | _ | blk
  · rfl
  · rfl
  · have : pc ≠ 3 := by simpa [k03Site] using h
    show some (if pc + 1 ≤ 3 then 0 else 1) = some (if pc ≤ 3 then 0 else 1)
    congr 1; split <;> split <;> omega
  · rfl
  · rfl
  · have : pc ≠ 0 := by simpa [k03Site] using h
    show some (if pc + 1 = 0 then i + 1 else i + 1 + 1) = some (if pc = 0 then i + 1 else i + 1 + 1)
    rw [ite_eq_right (by omega), ite_eq_right this]
  · rfl

/-- At a site, the next instruction counts one more. -/
theorem k03Cnt_site (i : Nat) {blk pc : Nat} (h : k03Site blk pc = true) :
    ∃ n, k03Cnt i blk pc = some n ∧ k03Cnt i blk (pc + 1) = some (n + 1) := by
  simp only [k03Site, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨0, rfl, rfl⟩
  · exact ⟨i + 1, rfl, rfl⟩

theorem k03_site_lt {blk pc : Nat} {b : Block} (hb : k03Fn.blocks[blk]? = some b)
    (h : k03Site blk pc = true) : pc < b.insts.length := by
  simp only [k03Site, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · obtain rfl : kB2 = b := Option.some.inj hb
    decide
  · obtain rfl : kB5 = b := Option.some.inj hb
    decide

/-- An edge into a block other than the header `3` keeps the loop's count. -/
theorem iter_edge_3 (g : BarBook) (h : Nat) (b : Bool) (hne : h ≠ 3) :
    (g.edge 1 h b).iter 1 3 = g.iter 1 3 :=
  BarBook.iter_edge_ne g b fun e => hne (Prod.mk.inj e).2.symm

/-- **A jump of the kernel's terminators keeps the count**: the edge `2 → 3` enters the loop at
count `0` after one arrival, the back edge `5 → 3` counts one more iteration after the arrival of
the previous one, the other edges into the loop leave its count alone, and the edges into the
exit blocks reach a block of any count. -/
theorem k03_jump {blk pc : Nat} {b : Block} (hb : k03Fn.blocks[blk]? = some b)
    (hpc : b.insts.length ≤ pc) {j : Jump} (hj : j ∈ b.term.jumps) (g : BarBook) :
    (∃ b', k03Fn.blocks[j.target]? = some b') ∧
      (k03Cnt ((g.edge 1 j.target (k03Fn.dom j.target blk)).iter 1 3) j.target 0 =
          k03Cnt (g.iter 1 3) blk pc ∨
        k03Cnt ((g.edge 1 j.target (k03Fn.dom j.target blk)).iter 1 3) j.target 0 = none) := by
  rcases blk with _ | _ | _ | _ | _ | _ | _ | _ | _ | blk
  · obtain rfl : kB0 = b := Option.some.inj hb
    simp [kB0, Term.jumps] at hj
    rcases hj with rfl | rfl
    · exact ⟨⟨_, rfl⟩, .inl rfl⟩
    · exact ⟨⟨_, rfl⟩, .inl rfl⟩
  · obtain rfl : kB1 = b := Option.some.inj hb
    simp [kB1, Term.jumps] at hj
    subst hj
    exact ⟨⟨_, rfl⟩, .inl rfl⟩
  · obtain rfl : kB2 = b := Option.some.inj hb
    have h6 : 6 ≤ pc := hpc
    simp [kB2, Term.jumps] at hj
    rcases hj with rfl | rfl
    · exact ⟨⟨_, rfl⟩, .inr rfl⟩
    · refine ⟨⟨_, rfl⟩, .inl ?_⟩
      show some ((g.edge 1 3 (k03Fn.dom 3 2)).iter 1 3 + 1) = some (if pc ≤ 3 then 0 else 1)
      rw [show k03Fn.dom 3 2 = false by decide, BarBook.iter_entry, ite_eq_right (by omega)]
  · obtain rfl : kB3 = b := Option.some.inj hb
    simp [kB3, Term.jumps] at hj
    rcases hj with rfl | rfl
    · refine ⟨⟨_, rfl⟩, .inl ?_⟩
      show some ((g.edge 1 4 (k03Fn.dom 4 3)).iter 1 3 + 1) = some (g.iter 1 3 + 1)
      rw [iter_edge_3 g 4 _ (by decide)]
    · refine ⟨⟨_, rfl⟩, .inl ?_⟩
      show some (if 0 = 0 then (g.edge 1 5 (k03Fn.dom 5 3)).iter 1 3 + 1 else _) =
        some (g.iter 1 3 + 1)
      rw [iter_edge_3 g 5 _ (by decide), ite_eq_left rfl]
  · obtain rfl : kB4 = b := Option.some.inj hb
    simp [kB4, Term.jumps] at hj
    subst hj
    refine ⟨⟨_, rfl⟩, .inl ?_⟩
    show some (if 0 = 0 then (g.edge 1 5 (k03Fn.dom 5 4)).iter 1 3 + 1 else _) =
      some (g.iter 1 3 + 1)
    rw [iter_edge_3 g 5 _ (by decide), ite_eq_left rfl]
  · obtain rfl : kB5 = b := Option.some.inj hb
    have h3 : 3 ≤ pc := hpc
    simp [kB5, Term.jumps] at hj
    rcases hj with rfl | rfl
    · exact ⟨⟨_, rfl⟩, .inr rfl⟩
    · refine ⟨⟨_, rfl⟩, .inl ?_⟩
      show some ((g.edge 1 3 (k03Fn.dom 3 5)).iter 1 3 + 1) =
        some (if pc = 0 then g.iter 1 3 + 1 else g.iter 1 3 + 1 + 1)
      rw [show k03Fn.dom 3 5 = true by decide, BarBook.iter_back, ite_eq_right (by omega)]
  · obtain rfl : kB6 = b := Option.some.inj hb
    simp [kB6, Term.jumps] at hj
    rcases hj with rfl | rfl
    · exact ⟨⟨_, rfl⟩, .inr rfl⟩
    · exact ⟨⟨_, rfl⟩, .inr rfl⟩
  · obtain rfl : kB7 = b := Option.some.inj hb
    simp [kB7, Term.jumps] at hj
    subst hj
    exact ⟨⟨_, rfl⟩, .inr rfl⟩
  · obtain rfl : kB8 = b := Option.some.inj hb
    simp [kB8, Term.jumps] at hj
  · have := k03Fn_lt hb; omega

/-! ## The machine steps -/

variable {H : Type} [LShared H]

/-- A step of a frame of a kernel that calls only intrinsics, on an empty stack: the next
instruction of its block, or a jump of its terminator, or the return at its terminator. -/
theorem leaf_exec_ctl [HeapMem H] (cfg : SemCfg) {m : IR.Module} (hl : m.leafCalls = true) (t : Tid)
    {f : FnFrame} {fn : Func} {b : Block} (hf : m.funcs[f.fn]? = some fn)
    (hb : fn.blocks[f.blk]? = some b) :
    Yields (machStep (H := Regioned H) cfg m t (.exec (.fn f) [])) fun x =>
      (∃ f', x = .inl (.exec (.fn f') []) ∧ f'.fn = f.fn ∧
        ((f.pc < b.insts.length ∧ f'.blk = f.blk ∧ f'.pc = f.pc + 1) ∨
          (b.insts.length ≤ f.pc ∧ f'.pc = 0 ∧ ∃ j ∈ b.term.jumps, f'.blk = j.target))) ∨
      ∃ r, x = .inl (.ret r []) ∧ b.insts.length ≤ f.pc := by
  refine machStep_of_mstep cfg m t ((mstep_exec_ctl cfg hl hf hb).mono fun x hx => ?_)
  rcases hx with ⟨f', rfl, hfn, ⟨i, hi, hbk, hp⟩ | ⟨hn, hp, j, hj, ht⟩⟩ | ⟨r, rfl, hn⟩
  · exact .inl ⟨f', rfl, hfn, .inl ⟨(List.getElem?_eq_some_iff.mp hi).1, hbk, hp⟩⟩
  · exact .inl ⟨f', rfl, hfn, .inr ⟨List.getElem?_eq_none_iff.mp hn, hp, j, hj, ht⟩⟩
  · exact .inr ⟨r, rfl, List.getElem?_eq_none_iff.mp hn⟩

theorem k03P_ctl (g : BarBook) (v : Slots) (ms : KSt) (h : k03P g v ms) :
    threadCallAt? k03Mod ms = none := by
  rcases ms with ⟨ct, _ | _⟩ | ⟨f | e, _ | _⟩ | ⟨r, _ | _⟩
  all_goals first | exact h.elim | rfl

theorem k03P_slot (g : BarBook) (v : Slots) (ms : KSt) (h : k03P g v ms) :
    ∃ c, v = slotAt g c := by
  rcases ms with ⟨ct, _ | _⟩ | ⟨f | e, _ | _⟩ | ⟨r, _ | _⟩
  all_goals try exact h.elim
  · exact ⟨0, h.2.1⟩
  · exact k03Slots_some h.2.2.2
  · exact h.1

/-- **A step away from a barrier call keeps `k03P`**, at the context the launch then holds. -/
theorem k03_hstep [HeapMem H] (cfg : SemCfg) (t : Tid) (g : BarBook) (v : Slots) (ms : KSt)
    (hP : k03P g v ms) (hb : barrierAt? k03Mod ms = none) :
    Yields (machStep (H := Regioned H) cfg k03Mod t ms) fun x =>
      ∀ ms', x = .inl ms' → k03P (callBook ms' (edgeBook k03Mod ms ms' g)) v ms' := by
  rcases ms with ⟨ct, _ | _⟩ | ⟨f | e, _ | _⟩ | ⟨r, _ | _⟩
  all_goals try exact hP.elim
  · obtain ⟨hct, hv, hp⟩ := hP
    refine machStep_of_mstep cfg k03Mod t ((mstep_call_ctl cfg k03Mod hct).mono ?_)
    rintro _ ⟨fr, rfl, h0, h1, h2⟩ ms' hms'
    cases hms'
    refine ⟨h0, ?_⟩
    show k03At g v fr.blk fr.pc
    rw [h1, h2]
    exact ⟨⟨kB0, rfl, Nat.zero_le _⟩, fun h => absurd (h.symm.trans hp) (by decide),
      k03Slots_unpassed hp hv⟩
  · obtain ⟨h0, ⟨b, hbk, hle⟩, hps, hc⟩ := hP
    have hs := k03_bar_none h0 hb
    have hp : g.passed = false := by
      cases hq : g.passed
      · rfl
      · exact absurd (hps hq) (by simp [hs])
    have hf := k03Fn_at h0
    refine (leaf_exec_ctl cfg k03Mod_leafCalls t hf hbk).mono ?_
    rintro _ (⟨f', rfl, h0', ⟨hlt, hbl, hp'⟩ | ⟨hge, hp', j, hj, ht⟩⟩ | ⟨r, rfl, hge⟩) ms' hms' <;>
      cases hms'
    · rw [edgeBook_next hf hbk hlt]
      refine ⟨h0'.trans h0, ?_⟩
      show k03At g v f'.blk f'.pc
      rw [hbl, hp']
      refine ⟨⟨b, hbk, hlt⟩, fun h => absurd (h.symm.trans hp) (by decide), ?_⟩
      rw [k03Cnt_next _ hs]; exact hc
    · rw [edgeBook_jump hf hbk (Nat.le_antisymm hge hle) h0']
      refine ⟨h0'.trans h0, ?_⟩
      show k03At (g.edge 1 f'.blk (k03Fn.dom f'.blk f.blk)) v f'.blk f'.pc
      rw [ht, hp']
      obtain ⟨⟨b', hb'⟩, ho⟩ := k03_jump hbk hge hj g
      exact ⟨⟨b', hb', Nat.zero_le _⟩, fun h => absurd (h.symm.trans hp) (by decide),
        k03Slots_of (fun n => slotAt_edge g 1 _ _ n) (passed_edge g 1 _ _) ho hc⟩
    · exact ⟨k03Slots_some hc, hp⟩
  · exact machStep_of_mstep cfg k03Mod t (Yields.pure' fun _ h => by cases h)

/-- **The step of an answered barrier call keeps `k03P`**, the mark cleared: the frame moves past
the call, one arrival more. -/
theorem k03_hpass [HeapMem H] (cfg : SemCfg) (t : Tid) (g : BarBook) (v : Slots) (ms : KSt) (f : FnFrame)
    (st : List CallFrame) (c : Call) (hP : k03P g v ms)
    (hb : barrierAt? k03Mod ms = some (f, st, c)) (hp : g.passed = true) :
    Yields (machStep (H := Regioned H) cfg k03Mod t ms) fun x =>
      ∀ ms', x = .inl ms' → k03P (callBook ms' g.unpass) v ms' := by
  rcases ms with ⟨ct, _ | _⟩ | ⟨f₀ | e, _ | _⟩ | ⟨r, _ | _⟩
  all_goals try exact hP.elim
  all_goals try cases hb
  obtain ⟨h0, hs, -, -⟩ := k03_bar_some hb
  obtain ⟨-, ⟨b, hbk, -⟩, -, hc⟩ := hP
  obtain ⟨n, hn, hn1⟩ := k03Cnt_site (g.iter 1 3) hs
  rw [hn] at hc
  have hv : v = slotAt g (n + 1) := by simpa [k03Slots, hp] using hc
  have hlt : f₀.pc < b.insts.length := k03_site_lt hbk hs
  refine (leaf_exec_ctl cfg k03Mod_leafCalls t (k03Fn_at h0) hbk).mono ?_
  rintro _ (⟨f', rfl, h0', ⟨-, hbl, hp'⟩ | ⟨hge, -, -⟩⟩ | ⟨r, rfl, hge⟩) ms' hms' <;> cases hms'
  · refine ⟨h0'.trans h0, ?_⟩
    show k03At g.unpass v f'.blk f'.pc
    rw [hbl, hp']
    refine ⟨⟨b, hbk, hlt⟩, fun h => by simp [BarBook.unpass] at h, ?_⟩
    show k03Slots g.unpass v (k03Cnt (g.iter 1 3) f₀.blk (f₀.pc + 1))
    rw [hn1]; exact k03Slots_unpassed rfl hv
  · exact absurd hge (Nat.not_le.mpr hlt)
  · exact absurd hge (Nat.not_le.mpr hlt)

/-- **The key of a site**: A's with no count, B's with the loop's count. -/
theorem k03_key {f : FnFrame} (h0 : f.fn = 0) (g : BarBook) (b : Tid) {n : Nat}
    (hs : k03Site f.blk f.pc = true) (hn : k03Cnt (g.iter 1 3) f.blk f.pc = some n) :
    barKey k03Mod g f [] = k03K b n := by
  simp only [k03Site, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hs
  rcases hs with ⟨h2, h3⟩ | ⟨h5, h0'⟩
  · rw [h2, h3] at hn
    obtain rfl : 0 = n := Option.some.inj hn
    simp only [barKey, barInst, stackInst, frameInst, List.length_nil, Nat.zero_add, h0, h2, h3,
      k03Mod_loops.1, List.flatMap_nil, List.append_nil, k03K]
  · rw [h5, h0'] at hn
    obtain rfl : g.iter 1 3 + 1 = n := Option.some.inj hn
    simp only [barKey, barInst, stackInst, frameInst, List.length_nil, Nat.zero_add, h0, h5, h0',
      k03Mod_loops.2, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append,
      List.nil_append, k03K]

/-- **An arrival hands in the slot at the count `k03Cnt` gives**, with the key of that count, and
resumes with the call answered. -/
theorem k03_harr (g : BarBook) (v : Slots) (ms : KSt) (f : FnFrame) (st : List CallFrame)
    (c : Call) (b : Tid) (hP : k03P g v ms) (hb : barrierAt? k03Mod ms = some (f, st, c))
    (hp : g.passed = false) (hbar : g.bars.head? = some b) :
    ∃ n v', v = (b, n) :: v' ∧ barKey k03Mod g f st = k03K b n ∧
      k03P g.pass ((b, n + 1) :: v') ms := by
  rcases ms with ⟨ct, _ | _⟩ | ⟨f₀ | e, _ | _⟩ | ⟨r, _ | _⟩
  all_goals try exact hP.elim
  all_goals try cases hb
  obtain ⟨h0, hs, rfl, rfl⟩ := k03_bar_some hb
  obtain ⟨-, hbk, -, hc⟩ := hP
  obtain ⟨n, hn, -⟩ := k03Cnt_site (g.iter 1 3) hs
  rw [hn] at hc
  have hv : v = [(b, n)] := by simpa [k03Slots, hp, slotAt, hbar] using hc
  refine ⟨n, [], hv, k03_key h0 g b hs hn, h0, hbk, fun _ => hs, ?_⟩
  rw [show g.pass.iter 1 3 = g.iter 1 3 from rfl, hn]
  exact k03Slots_pass hbar

/-! ## No divergence -/

/-- **No launch of `k03_reduce` diverges**: its arrival `0` is at site A and its arrival `n + 1`
at site B in iteration `n` of the loop (`k03P`), so every arrival of a phase carries the key of
that phase's count; under any schedule, any launch configuration and any arguments, over any
heap. -/
theorem k03_no_diverge [HeapMem H] (cfg : SemCfg) (po : POrc)
    (args : MG (Regioned H) (List Val)) (s : StG (Regioned H))
    {l l' : List (Ev Event (LShared.Ev (Regioned H)))} {k₁ k₂ : Cfg _ _ _ _ _} {i b : Tid}
    (hr : Reach (launchProg cfg k03Mod 0) po (launchInit args s) l k₁) :
    ¬ MoveFault (launchProg cfg k03Mod 0) po k₁ i l' (.bar b .diverge) k₂ :=
  fun he => launch_no_diverge_frame (P := fun _ => k03P) (K := k03K) cfg 0 po args s
    k03Mod_usesBarrier (fun _ _ _ hct _ => ⟨hct, rfl, rfl⟩) (fun _ => k03P_ctl)
    (fun _ => k03P_slot) (fun t _ => k03_hstep cfg t) (fun t _ => k03_hpass cfg t)
    (fun _ => k03_harr) hr he

-- Over the whole memory, from the launch's start.
example (cfg : SemCfg) (po : POrc) (args : MG (Regioned Mem) (List Val)) (s : StG (Regioned Mem))
    {l l' : List (Ev Event (LShared.Ev (Regioned Mem)))} {k₁ k₂ : Cfg _ _ _ _ _} {i b : Tid}
    (hr : Reach (launchProg cfg k03Mod 0) po (launchInit args s) l k₁) :
    ¬ MoveFault (launchProg cfg k03Mod 0) po k₁ i l' (.bar b .diverge) k₂ :=
  k03_no_diverge cfg po args s hr

/-- **The race rule never finds `k03_reduce` diverging**: no silent launch of it over the
poisoning heap (`pLaunchSilWith`, what `ruleLaunchWith` runs at each round) has a divergence as its
first fault, whatever reads it poisons. -/
theorem k03_no_diverge_rule (cfg : SemCfg) (args : MG (Regioned PMem) (List Val)) (po : POrc)
    (fuel ext : Nat) (P : List PRead) {out : Array (Ev Event LogEv)}
    {e : LetterFirst.End (StG PMem) LogSh Outcome Event PLCtl Ret}
    (h : pLaunchSilWith cfg k03Mod 0 args po fuel ext P = .done out e)
    {f : LetterFirst.FirstFault (StG PMem) LogSh Outcome Event PLCtl Ret} (hf : e.st.first = some f)
    (b : Tid) : f.fault ≠ .bar b .diverge :=
  pLaunchSilWith_first_ne_diverge h (fun hr => k03_no_diverge cfg po args _ hr) hf b

end LLVM2Lean.Tests.IR.Concurrency.Launch.K03
