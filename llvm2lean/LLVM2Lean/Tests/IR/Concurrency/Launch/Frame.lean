import LLVM2Lean.Tests.IR.Concurrency.Launch.Uniform
import LLVM2Lean.IR.Concurrency.GpuFrame

/-!
# No divergence from the machine's steps

Tests of `LLVM2Lean/IR/Concurrency/GpuFrame.lean`.

`launch_no_diverge_frame` reduces a launch's uniform arrivals to three properties of the LLVM
machine's steps, on a predicate `P p g v ms` relating a launched thread's place `p` and
bookkeeping `g`, its slots `v` and its machine state `ms`; the place and the bookkeeping are in the
thread's control, which no machine step reaches. Here it is applied to `swap`
(`Launch/Uniform.lean`): its one barrier call is instruction `5` of its one block, so a thread's
slot count is `0` before the call, `1` once its phase has completed, and every arrival carries the
key of that call; and to `loop`, one barrier call in a loop.

Both theorems (`swap_no_diverge`, `loop_no_diverge`) hold over every heap: the whole memory, the
logging heap and the race rule's poisoning heap among them, so the race rule's launches of the two
kernels never diverge either
(`swap_no_diverge_rule`, `loop_no_diverge_rule`: no first fault of a silent launch under the rule
is a divergence).
-/

namespace LLVM2Lean.Tests.IR.Concurrency.Launch.Frame

open LLVM2Lean FVM LLVM2Lean.IR FVM.Concurrency FVM.Memory.Binding FVM.Memory.WeakModels FVM.Memory.Races
open FVM.GpuKit
open LLVM2Lean.Tests.IR.Concurrency.Launch LLVM2Lean.Tests.IR.Concurrency.Launch.Barrier
open LLVM2Lean.Tests.IR.Concurrency.Launch.Uniform
open LLVM2Lean.Tests.Frontend.Elab.AddrSpace (elabGpu)
variable {w : Who}

variable {H : Type} [LShared H]

/-! ## Bookkeeping that a predicate on slots and the answered mark does not see -/

theorem passed_edgeBook (m : IR.Module) (ms ms' : KSt) (g : BarBook) :
    (edgeBook m ms ms' g).passed = g.passed := by
  unfold edgeBook; split
  · rename_i e _; obtain ⟨d, fid, u, w⟩ := e; rfl
  · rfl

theorem passed_callBook (ms' : KSt) (g : BarBook) : (callBook ms' g).passed = g.passed := by
  unfold callBook; split <;> rfl

/-! ## `swap` -/

/-- **`swap`'s threads**: the slot count is `0` up to the barrier call (instruction `5`), `1` from
its answer on; the call is answered only at instruction `5`. -/
def swapP (g : BarBook) (v : Slots) : KSt → Prop
  | .call ct [] => ct.code = .fn 0 ∧ v = slotAt g 0 ∧ g.passed = false
  | .exec (.fn f) [] => f.fn = 0 ∧ f.blk = 0 ∧
      ((f.pc < 5 ∧ v = slotAt g 0 ∧ g.passed = false) ∨
        (f.pc = 5 ∧ v = slotAt g (if g.passed then 1 else 0)) ∨
        (5 < f.pc ∧ v = slotAt g 1 ∧ g.passed = false))
  | .ret _ [] => v = slotAt g 1 ∧ g.passed = false
  | _ => False

/-- `swapP` reads the context through its slots and its answered mark only. -/
theorem swapP_congr {g g' : BarBook} (hs : ∀ n, slotAt g' n = slotAt g n)
    (hp : g'.passed = g.passed) {v : Slots} {ms : KSt} (h : swapP g v ms) : swapP g' v ms := by
  rcases ms with ⟨ct, _ | _⟩ | ⟨f | e, _ | _⟩ | ⟨r, _ | _⟩
  all_goals simp only [swapP, hs, hp] at h ⊢
  all_goals exact h

theorem swapFn_at {f : FnFrame} (h : f.fn = 0) : swapMod.funcs[f.fn]? = some swapFn := by
  rw [h]; rfl

theorem swapBlk_at {f : FnFrame} (h : f.blk = 0) : swapFn.blocks[f.blk]? = some swapBlk := by
  rw [h]; rfl

theorem swapBlk_none {pc : Nat} : swapBlk.insts[pc]? = none ↔ 12 ≤ pc := by
  rw [List.getElem?_eq_none_iff]; rfl

theorem swap_bar_at {f : FnFrame} {st : List CallFrame} {f' : FnFrame} {st' : List CallFrame}
    {c : Call} (h : barrierAt? swapMod (.exec (.fn f) st) = some (f', st', c)) :
    f.fn = 0 ∧ f.blk = 0 ∧ f.pc = 5 ∧ f' = f ∧ st' = st := by
  have he := swapMod_sites _ (Module.mem_barrierSites h)
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := barrierAt?_exec h
  exact ⟨he.1, he.2.1, he.2.2, rfl, rfl⟩

theorem swap_bar_none {ms : KSt} (h : barrierAt? swapMod ms = none) {f : FnFrame}
    (hf : ms = .exec (.fn f) []) (h0 : f.fn = 0) (h1 : f.blk = 0) : f.pc ≠ 5 := by
  intro h5
  subst hf
  simp [barrierAt?, h0, h1, h5, swapMod, swapFn, swapBlk, swapInsts, Call.isBarrier, swapBar,
    barCall] at h

theorem swapP_ctl (g : BarBook) (v : Slots) (ms : KSt) (h : swapP g v ms) :
    threadCallAt? swapMod ms = none := by
  rcases ms with ⟨ct, _ | _⟩ | ⟨f | e, _ | _⟩ | ⟨r, _ | _⟩
  all_goals first | exact h.elim | rfl

theorem swapP_slot (g : BarBook) (v : Slots) (ms : KSt) (h : swapP g v ms) :
    ∃ c, v = slotAt g c := by
  rcases ms with ⟨ct, _ | _⟩ | ⟨f | e, _ | _⟩ | ⟨r, _ | _⟩
  all_goals try exact h.elim
  · exact ⟨0, h.2.1⟩
  · obtain ⟨-, -, ⟨-, hv, -⟩ | ⟨-, hv⟩ | ⟨-, hv, -⟩⟩ := h
    · exact ⟨_, hv⟩
    · exact ⟨_, hv⟩
    · exact ⟨_, hv⟩
  · exact ⟨1, h.1⟩

/-- A step of `swap`'s frame from instruction `pc`: instruction `pc + 1`, or the return at the
terminator (`ret void`, which jumps nowhere). -/
theorem swap_exec_ctl [HeapMem H] (cfg : SemCfg) (t : Tid) {f : FnFrame} (h0 : f.fn = 0) (h1 : f.blk = 0) :
    Yields (machStep (H := Regioned H) cfg swapMod t (.exec (.fn f) [])) fun x =>
      (∃ f', x = .inl (.exec (.fn f') []) ∧ f'.fn = 0 ∧ f'.blk = 0 ∧ f'.pc = f.pc + 1 ∧
        f.pc < 12) ∨ ∃ r, x = .inl (.ret r []) ∧ 12 ≤ f.pc := by
  refine machStep_of_mstep cfg swapMod t ((mstep_exec_ctl cfg swapMod_leafCalls (swapFn_at h0)
    (swapBlk_at h1)).mono fun x hx => ?_)
  rcases hx with ⟨f', rfl, hfn, ⟨i, hi, hb, hp⟩ | ⟨-, -, j, hj, -⟩⟩ | ⟨r, rfl, hn⟩
  · refine .inl ⟨f', rfl, hfn.trans h0, hb.trans h1, hp, ?_⟩
    rcases Nat.lt_or_ge f.pc 12 with hc | hc
    · exact hc
    · rw [swapBlk_none.mpr hc] at hi; cases hi
  · simp [swapBlk, Term.jumps] at hj
  · exact .inr ⟨r, rfl, swapBlk_none.mp hn⟩

/-- The key of `swap`'s every arrival. -/
def swapK : Tid → Nat → BKey := fun _ _ => flatKey [[0, 0, 0, 5]]

theorem swap_hstep [HeapMem H] (cfg : SemCfg) (t : Tid) (g : BarBook) (v : Slots) (ms : KSt)
    (hP : swapP g v ms) (hb : barrierAt? swapMod ms = none) :
    Yields (machStep (H := Regioned H) cfg swapMod t ms) fun x =>
      ∀ ms', x = .inl ms' → swapP (callBook ms' (edgeBook swapMod ms ms' g)) v ms' := by
  have hcong : ∀ ms' ms'' g' v', swapP g' v' ms'' →
      swapP (callBook ms'' (edgeBook swapMod ms' ms'' g')) v' ms'' := fun ms' ms'' g' v' h =>
    swapP_congr (fun n => by rw [slotAt_callBook, slotAt_edgeBook])
      (by rw [passed_callBook, passed_edgeBook]) h
  rcases ms with ⟨ct, _ | _⟩ | ⟨f | e, _ | _⟩ | ⟨r, _ | _⟩
  all_goals try exact hP.elim
  · obtain ⟨hct, hv, hp⟩ := hP
    refine machStep_of_mstep cfg swapMod t ((mstep_call_ctl cfg swapMod hct).mono ?_)
    rintro _ ⟨fr, rfl, h0, h1, h2⟩ ms' hms'
    cases hms'
    exact hcong _ _ _ _ ⟨h0, h1, .inl ⟨by omega, hv, hp⟩⟩
  · obtain ⟨h0, h1, hc⟩ := hP
    have h5 := swap_bar_none hb rfl h0 h1
    refine (swap_exec_ctl cfg t h0 h1).mono ?_
    rintro _ (⟨f', rfl, h0', h1', hpc, hlt⟩ | ⟨r, rfl, hle⟩) ms' hms' <;> cases hms'
    · refine hcong _ _ _ _ ⟨h0', h1', ?_⟩
      rcases hc with ⟨hpc5, hv, hp⟩ | ⟨hpc5, -⟩ | ⟨hpc5, hv, hp⟩
      · by_cases hq : f.pc + 1 = 5
        · exact .inr (.inl ⟨by omega, by simp [hv, hp]⟩)
        · exact .inl ⟨by omega, hv, hp⟩
      · exact absurd hpc5 h5
      · exact .inr (.inr ⟨by omega, hv, hp⟩)
    · refine hcong _ _ _ _ ?_
      rcases hc with ⟨hpc5, -, -⟩ | ⟨hpc5, -⟩ | ⟨-, hv, hp⟩
      · omega
      · omega
      · exact ⟨hv, hp⟩
  · exact machStep_of_mstep cfg swapMod t (Yields.pure' fun _ h => by cases h)

theorem swap_hpass [HeapMem H] (cfg : SemCfg) (t : Tid) (g : BarBook) (v : Slots) (ms : KSt) (f : FnFrame)
    (st : List CallFrame) (c : Call) (hP : swapP g v ms)
    (hb : barrierAt? swapMod ms = some (f, st, c)) (hp : g.passed = true) :
    Yields (machStep (H := Regioned H) cfg swapMod t ms) fun x =>
      ∀ ms', x = .inl ms' → swapP (callBook ms' g.unpass) v ms' := by
  rcases ms with ⟨ct, _ | _⟩ | ⟨f₀ | e, _ | _⟩ | ⟨r, _ | _⟩
  all_goals try exact hP.elim
  all_goals try cases hb
  obtain ⟨h0, h1, h5, -, -⟩ := swap_bar_at hb
  obtain ⟨-, -, hc⟩ := hP
  have hv : v = slotAt g 1 := by
    rcases hc with ⟨hpc5, -⟩ | ⟨-, hv⟩ | ⟨hpc5, -⟩
    · omega
    · simpa [hp] using hv
    · omega
  refine (swap_exec_ctl cfg t h0 h1).mono ?_
  rintro _ (⟨f', rfl, h0', h1', hpc, -⟩ | ⟨r, rfl, hle⟩) ms' hms' <;> cases hms'
  · exact ⟨h0', h1', .inr (.inr ⟨by omega, hv, rfl⟩)⟩
  · omega

theorem swap_harr (g : BarBook) (v : Slots) (ms : KSt) (f : FnFrame) (st : List CallFrame)
    (c : Call) (b : Tid) (hP : swapP g v ms) (hb : barrierAt? swapMod ms = some (f, st, c))
    (hp : g.passed = false) (hbar : g.bars.head? = some b) :
    ∃ n v', v = (b, n) :: v' ∧ barKey swapMod g f st = swapK b n ∧
      swapP g.pass ((b, n + 1) :: v') ms := by
  rcases ms with ⟨ct, _ | _⟩ | ⟨f₀ | e, _ | _⟩ | ⟨r, _ | _⟩
  all_goals try exact hP.elim
  all_goals try cases hb
  obtain ⟨h0, h1, h5, rfl, rfl⟩ := swap_bar_at hb
  obtain ⟨-, -, hc⟩ := hP
  have hv : v = [(b, 0)] := by
    rcases hc with ⟨hpc5, -⟩ | ⟨-, hv⟩ | ⟨hpc5, -⟩
    · omega
    · simpa [hp, slotAt, hbar] using hv
    · omega
  refine ⟨0, [], hv, swapMod_key f g c hb, h0, h1, .inr (.inl ⟨h5, ?_⟩)⟩
  simp [slotAt, BarBook.pass, hbar]

/-- **No launch of `swap` diverges**, through the reduction: `launch_no_diverge_frame` with
`swapP`, under any schedule, any launch configuration and any arguments, over any heap. -/
theorem swap_no_diverge [HeapMem H] (cfg : SemCfg) (po : POrc)
    (args : MG (Regioned H) (List Val)) (s : StG (Regioned H))
    {l l' : List (Ev Event (LShared.Ev (Regioned H)))} {k₁ k₂ : Cfg _ _ _ _ _} {i b : Tid}
    (hr : Reach (launchProg cfg swapMod 0) po (launchInit args s) l k₁) :
    ¬ MoveFault (launchProg cfg swapMod 0) po k₁ i l' (.bar b .diverge) k₂ :=
  fun he => launch_no_diverge_frame (P := fun _ => swapP) (K := swapK) cfg 0 po args s (by decide)
    (fun _ _ _ hct _ => ⟨hct, rfl, rfl⟩) (fun _ => swapP_ctl) (fun _ => swapP_slot)
    (fun t _ => swap_hstep cfg t) (fun t _ => swap_hpass cfg t) (fun _ => swap_harr) hr he

/-! ## A barrier in a loop

`loop`: one barrier call at the top of a one-block loop of header `1` (the call is instruction `0`
of block `1`), three iterations. A thread's `n`-th arrival is at iteration `n` of the loop: the
count `g.iter 1 1` the launch keeps (`countEdge`: the entry edge `0 → 1` sets it to `0`, the back
edge `1 → 1` adds one) is the slot's count at the call, one less than it after the call's answer.
So every `n`-th arrival carries the key of the call at count `n` (`barKey_of_site_loop`). -/

/-- The source of `loop`. -/
def loopSrc : String := LLVM2Lean.Tests.Frontend.Elab.AddrSpace.nv "
define ptx_kernel void @loop(ptr %out) {
entry:
  %t = call i32 @llvm.nvvm.read.ptx.sreg.tid.x()
  br label %head
head:
  %i = phi i32 [ 0, %entry ], [ %i1, %head ]
  call void @llvm.nvvm.barrier.cta.sync.aligned.all(i32 0)
  %i1 = add i32 %i, 1
  %c = icmp ult i32 %i1, 3
  br i1 %c, label %head, label %done
done:
  ret void
}

declare void @llvm.nvvm.barrier.cta.sync.aligned.all(i32) #0
declare noundef range(i32 0, 1024) i32 @llvm.nvvm.read.ptx.sreg.tid.x()

attributes #0 = { convergent nocallback nounwind }
"

/-- `loop`'s entry block: `%t = tid.x`, then the jump to the header with `%i = 0`. -/
def loopBlk0 : Block :=
  { idom := none, inherit := 0, params := [.ptr 0], insts := [.call tidCall],
    term := .br { target := 1, args := [.const (.int 32 0)] } }

/-- `loop`'s header and latch: the barrier call, `%i1 = %i + 1`, `%i1 < 3`, the back edge with
`%i1` or the exit. -/
def loopBlk1 : Block :=
  { idom := some 0, inherit := 2, params := [.int 32],
    insts := [.call swapBar, .bin .add {} 32 (.loc 2) (.const (.int 32 1)),
      .icmp .ult false (.int 32) (.loc 4) (.const (.int 32 3))],
    term := .condBr (.loc 5) { target := 1, args := [.loc 4] } { target := 2, args := [] } }

/-- `loop`'s exit block. -/
def loopBlk2 : Block := { idom := some 1, inherit := 6, params := [], insts := [], term := .ret none }

/-- `define ptx_kernel void @loop(ptr %out)`. -/
def loopFn : Func :=
  { name := "loop", ty := { params := [.ptr 0], ret := .void }, paramAttrs := [{}], cc := some 71,
    blocks := #[loopBlk0, loopBlk1, loopBlk2] }

/-- **The `loop` kernel as a module term.** -/
def loopMod : IR.Module := { funcs := #[loopFn], target := .nvptx, kernels := [{ fn := 0 }] }

-- It is the module the front end elaborates from `loopSrc`.
#guard match elabGpu loopSrc with
  | .ok m => (repr m).pretty 100000 == (repr loopMod).pretty 100000
  | .error _ => false

/-- The phase each barrier of a launch that ended has reached (`Bar.phase`), in the order the
host made them. -/
def phasesOf (o : Option LOut) : Option (List Nat) :=
  match o with
  | some (.ok (), k) => some (k.bars.map (·.phase))
  | _ => none

/-- **A launch of `m` ran `loop`'s three barrier phases**, on two threads: it ended with every
thread (`ok 3`, the host and two threads) and its group's barrier at phase `4`, three phases of
arrivals, one per iteration, and a fourth that the two threads' exits complete (`Bar.drop`). -/
def loopRan (m : IR.Module) (sch : Nat → Nat) : Bool :=
  let o := launchM m c12 [ints [0, 0]] sch
  describe o == "ok 3" && phasesOf o == some [4]

-- `loop`'s launches finish, through the barrier's phases.
#guard scheds.all (loopRan loopMod)

/-- `loop`'s header with its barrier call replaced by a `tid.x` read (same local numbering). -/
def loopNoBarBlk1 : Block :=
  { loopBlk1 with insts := [.call tidCall, .bin .add {} 32 (.loc 2) (.const (.int 32 1)),
      .icmp .ult false (.int 32) (.loc 4) (.const (.int 32 3))] }

/-- **`loop` without its barrier**: the same loop, the barrier call replaced by a `tid.x` read. -/
def loopNoBar : IR.Module :=
  { loopMod with funcs := #[{ loopFn with blocks := #[loopBlk0, loopNoBarBlk1, loopBlk2] }] }

-- The guard sees the barrier: without it the launches still end with every thread, but no
-- barrier reaches phase `4`.
#guard scheds.all fun sch => describe (launchM loopNoBar c12 [ints [0, 0]] sch) == "ok 3"
#guard scheds.all fun sch => !loopRan loopNoBar sch

theorem loopMod_leafCalls : loopMod.leafCalls = true := by decide
theorem loopMod_sites : ∀ x ∈ loopMod.barrierSites, x = (0, 1, 0) := by decide
theorem loopMod_loop : ((loopMod.funcs[0]?.map (·.loopsAround 1)).getD []) = [1] := by decide

/-! ### The launch's loop count across a step -/

/-- A step to the next instruction takes no edge. -/
theorem edgeBook_next {m : IR.Module} {f f' : FnFrame} {fn : Func} {b : Block}
    (hf : m.funcs[f.fn]? = some fn) (hb : fn.blocks[f.blk]? = some b) (hlt : f.pc < b.insts.length)
    (g : BarBook) : edgeBook m (.exec (.fn f) []) (.exec (.fn f') []) g = g := by
  have : (b.insts.length == f.pc) = false := by simp; omega
  simp [edgeBook, stepEdge, hf, hb, this]

/-- A terminator's jump inside the kernel's activation takes the edge `f.blk → f'.blk`, a back
edge when its target dominates its source. -/
theorem edgeBook_jump {m : IR.Module} {f f' : FnFrame} {fn : Func} {b : Block}
    (hf : m.funcs[f.fn]? = some fn) (hb : fn.blocks[f.blk]? = some b) (hpc : b.insts.length = f.pc)
    (hfn : f'.fn = f.fn) (g : BarBook) :
    edgeBook m (.exec (.fn f) []) (.exec (.fn f') []) g = g.edge 1 f'.blk (fn.dom f'.blk f.blk) := by
  simp [edgeBook, stepEdge, hf, hb, hpc, hfn, BarBook.take]

theorem passed_edge (g : BarBook) (d h : Nat) (b : Bool) : (g.edge d h b).passed = g.passed := rfl
theorem slotAt_edge (g : BarBook) (d h : Nat) (b : Bool) (n : Nat) :
    slotAt (g.edge d h b) n = slotAt g n := rfl

theorem loopFn_dom : loopFn.dom 1 0 = false ∧ loopFn.dom 1 1 = true ∧ loopFn.dom 2 1 = false := by
  decide

/-! ### `loop`'s threads -/

/-- **`loop`'s threads, block by block**: in the entry block, count `0`; at the header's barrier
call, the loop count `g.iter 1 1` (one more once answered); after it, one more than the count; in
the exit block, some count. -/
def loopAt (g : BarBook) (v : Slots) : Label → Nat → Prop
  | 0, pc => pc ≤ 1 ∧ v = slotAt g 0 ∧ g.passed = false
  | 1, 0 => v = slotAt g (if g.passed then g.iter 1 1 + 1 else g.iter 1 1)
  | 1, pc + 1 => pc + 1 ≤ 3 ∧ v = slotAt g (g.iter 1 1 + 1) ∧ g.passed = false
  | 2, pc => pc = 0 ∧ (∃ c, v = slotAt g c) ∧ g.passed = false
  | _, _ => False

/-- **`loop`'s threads**: the kernel's call, its activation alone (`loopAt`), its return. -/
def loopP (g : BarBook) (v : Slots) : KSt → Prop
  | .call ct [] => ct.code = .fn 0 ∧ v = slotAt g 0 ∧ g.passed = false
  | .exec (.fn f) [] => f.fn = 0 ∧ loopAt g v f.blk f.pc
  | .ret _ [] => (∃ c, v = slotAt g c) ∧ g.passed = false
  | _ => False

/-- The key of an `n`-th arrival: the call's site, then the header with count `n`. -/
def loopK : Tid → Nat → BKey := fun _ n => flatKey [[0, 0, 1, 0, 1, n]]

theorem loopP_ctl (g : BarBook) (v : Slots) (ms : KSt) (h : loopP g v ms) :
    threadCallAt? loopMod ms = none := by
  rcases ms with ⟨ct, _ | _⟩ | ⟨f | e, _ | _⟩ | ⟨r, _ | _⟩
  all_goals first | exact h.elim | rfl

theorem loopAt_slot {g : BarBook} {v : Slots} {l pc : Nat} (h : loopAt g v l pc) :
    ∃ c, v = slotAt g c := by
  match l, pc, h with
  | 0, _, h => exact ⟨0, h.2.1⟩
  | 1, 0, h => exact ⟨_, h⟩
  | 1, _ + 1, h => exact ⟨_, h.2.1⟩
  | 2, _, h => exact h.2.1

theorem loopP_slot (g : BarBook) (v : Slots) (ms : KSt) (h : loopP g v ms) :
    ∃ c, v = slotAt g c := by
  rcases ms with ⟨ct, _ | _⟩ | ⟨f | e, _ | _⟩ | ⟨r, _ | _⟩
  all_goals try exact h.elim
  · exact ⟨0, h.2.1⟩
  · exact loopAt_slot h.2
  · exact h.1

theorem loopFn_at {f : FnFrame} (h : f.fn = 0) : loopMod.funcs[f.fn]? = some loopFn := by
  rw [h]; rfl

/-- A step of `loop`'s frame: the next instruction of its block, or a jump of its terminator, or
the return. -/
theorem loop_exec_ctl [HeapMem H] (cfg : SemCfg) (t : Tid) {f : FnFrame} (h0 : f.fn = 0) {b : Block}
    (hb : loopFn.blocks[f.blk]? = some b) :
    Yields (machStep (H := Regioned H) cfg loopMod t (.exec (.fn f) [])) fun x =>
      (∃ f', x = .inl (.exec (.fn f') []) ∧ f'.fn = 0 ∧
        ((f.pc < b.insts.length ∧ f'.blk = f.blk ∧ f'.pc = f.pc + 1) ∨
          (b.insts.length ≤ f.pc ∧ f'.pc = 0 ∧ ∃ j ∈ b.term.jumps, f'.blk = j.target))) ∨
      ∃ r, x = .inl (.ret r []) := by
  refine machStep_of_mstep cfg loopMod t ((mstep_exec_ctl cfg loopMod_leafCalls (loopFn_at h0)
    hb).mono fun x hx => ?_)
  rcases hx with ⟨f', rfl, hfn, ⟨i, hi, hbk, hp⟩ | ⟨hn, hp, j, hj, ht⟩⟩ | ⟨r, rfl, -⟩
  · exact .inl ⟨f', rfl, hfn.trans h0, .inl ⟨(List.getElem?_eq_some_iff.mp hi).1, hbk, hp⟩⟩
  · exact .inl ⟨f', rfl, hfn.trans h0, .inr ⟨List.getElem?_eq_none_iff.mp hn, hp, j, hj, ht⟩⟩
  · exact .inr ⟨r, rfl⟩


theorem loop_bar_at0 {f : FnFrame} (h0 : f.fn = 0) (h1 : f.blk = 1) (h2 : f.pc = 0) :
    barrierAt? loopMod (.exec (.fn f) []) ≠ none := by
  simp [barrierAt?, h0, h1, h2, loopMod, loopFn, loopBlk1, Call.isBarrier, swapBar, barCall]

theorem loop_bar_at {f : FnFrame} {st : List CallFrame} {f' : FnFrame} {st' : List CallFrame}
    {c : Call} (h : barrierAt? loopMod (.exec (.fn f) st) = some (f', st', c)) :
    f.fn = 0 ∧ f.blk = 1 ∧ f.pc = 0 ∧ f' = f ∧ st' = st := by
  have he := loopMod_sites _ (Module.mem_barrierSites h)
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := barrierAt?_exec h
  exact ⟨he.1, he.2.1, he.2.2, rfl, rfl⟩

theorem loop_hstep [HeapMem H] (cfg : SemCfg) (t : Tid) (g : BarBook) (v : Slots) (ms : KSt)
    (hP : loopP g v ms) (hb : barrierAt? loopMod ms = none) :
    Yields (machStep (H := Regioned H) cfg loopMod t ms) fun x =>
      ∀ ms', x = .inl ms' → loopP (callBook ms' (edgeBook loopMod ms ms' g)) v ms' := by
  rcases ms with ⟨ct, _ | _⟩ | ⟨f | e, _ | _⟩ | ⟨r, _ | _⟩
  all_goals try exact hP.elim
  · obtain ⟨hct, hv, hp⟩ := hP
    refine machStep_of_mstep cfg loopMod t ((mstep_call_ctl cfg loopMod hct).mono ?_)
    rintro _ ⟨fr, rfl, h0, h1, h2⟩ ms' hms'
    cases hms'
    refine ⟨h0, ?_⟩
    show loopAt g v fr.blk fr.pc
    rw [h1, h2]; exact ⟨by omega, hv, hp⟩
  · obtain ⟨h0, hat⟩ := hP
    have hf := loopFn_at h0
    rcases hblk : f.blk with _ | _ | _ | l
    · -- the entry block
      rw [hblk] at hat
      obtain ⟨hpc, hv, hp⟩ := hat
      have hbk : loopFn.blocks[f.blk]? = some loopBlk0 := by rw [hblk]; rfl
      refine (loop_exec_ctl cfg t h0 hbk).mono ?_
      rintro _ (⟨f', rfl, h0', ⟨hlt, hbl, hp'⟩ | ⟨hle, hp', j, hj, ht⟩⟩ | ⟨r, rfl⟩) ms' hms' <;>
        cases hms'
      · rw [edgeBook_next hf hbk hlt]
        refine ⟨h0', ?_⟩
        show loopAt g v f'.blk f'.pc
        have : f.pc = 0 := by simp [loopBlk0] at hlt; omega
        rw [hbl, hblk, hp', this]; exact ⟨by omega, hv, hp⟩
      · have hpc1 : loopBlk0.insts.length = f.pc := by simp [loopBlk0] at hle ⊢; omega
        rw [edgeBook_jump hf hbk hpc1 (h0'.trans h0.symm)]
        simp only [loopBlk0, Term.jumps, List.mem_singleton] at hj
        subst hj
        refine ⟨h0', ?_⟩
        show loopAt (g.edge 1 f'.blk (loopFn.dom f'.blk f.blk)) v f'.blk f'.pc
        rw [ht, hblk, hp', loopFn_dom.1]
        show v = slotAt _ (if (g.edge 1 1 false).passed then _ else (g.edge 1 1 false).iter 1 1)
        rw [passed_edge, hp, BarBook.iter_entry, slotAt_edge]; exact hv
      · exact ⟨⟨0, hv⟩, hp⟩
    · -- the header
      rw [hblk] at hat
      have hbk : loopFn.blocks[f.blk]? = some loopBlk1 := by rw [hblk]; rfl
      rcases hpc : f.pc with _ | p
      · exact absurd hb (loop_bar_at0 h0 hblk hpc)
      rw [hpc] at hat
      obtain ⟨hp3, hv, hp⟩ := hat
      refine (loop_exec_ctl cfg t h0 hbk).mono ?_
      rintro _ (⟨f', rfl, h0', ⟨hlt, hbl, hp'⟩ | ⟨hle, hp', j, hj, ht⟩⟩ | ⟨r, rfl⟩) ms' hms' <;>
        cases hms'
      · rw [edgeBook_next hf hbk hlt]
        refine ⟨h0', ?_⟩
        show loopAt g v f'.blk f'.pc
        have : f.pc < 3 := by simpa [loopBlk1] using hlt
        rw [hbl, hblk, hp', hpc]; exact ⟨by omega, hv, hp⟩
      · have hpc3 : loopBlk1.insts.length = f.pc := by simp [loopBlk1] at hle ⊢; omega
        rw [edgeBook_jump hf hbk hpc3 (h0'.trans h0.symm)]
        simp only [loopBlk1, Term.jumps, List.mem_cons, List.not_mem_nil, or_false] at hj
        refine ⟨h0', ?_⟩
        show loopAt (g.edge 1 f'.blk (loopFn.dom f'.blk f.blk)) v f'.blk f'.pc
        rcases hj with rfl | rfl
        · rw [ht, hblk, hp', loopFn_dom.2.1]
          show v = slotAt _ (if (g.edge 1 1 true).passed then _ else (g.edge 1 1 true).iter 1 1)
          rw [passed_edge, hp, BarBook.iter_back, slotAt_edge]; exact hv
        · rw [ht, hblk, hp']
          exact ⟨rfl, ⟨_, by rw [slotAt_edge]; exact hv⟩, hp⟩
      · exact ⟨⟨_, hv⟩, hp⟩
    · -- the exit block
      rw [hblk] at hat
      obtain ⟨hpc, hv, hp⟩ := hat
      have hbk : loopFn.blocks[f.blk]? = some loopBlk2 := by rw [hblk]; rfl
      refine (loop_exec_ctl cfg t h0 hbk).mono ?_
      rintro _ (⟨f', rfl, h0', ⟨hlt, -, -⟩ | ⟨-, -, j, hj, -⟩⟩ | ⟨r, rfl⟩) ms' hms' <;>
        cases hms'
      · simp [loopBlk2] at hlt
      · simp [loopBlk2, Term.jumps] at hj
      · exact ⟨hv, hp⟩
    · rw [hblk] at hat; exact hat.elim
  · exact machStep_of_mstep cfg loopMod t (Yields.pure' fun _ h => by cases h)

theorem loop_hpass [HeapMem H] (cfg : SemCfg) (t : Tid) (g : BarBook) (v : Slots) (ms : KSt) (f : FnFrame)
    (st : List CallFrame) (c : Call) (hP : loopP g v ms)
    (hb : barrierAt? loopMod ms = some (f, st, c)) (hp : g.passed = true) :
    Yields (machStep (H := Regioned H) cfg loopMod t ms) fun x =>
      ∀ ms', x = .inl ms' → loopP (callBook ms' g.unpass) v ms' := by
  rcases ms with ⟨ct, _ | _⟩ | ⟨f₀ | e, _ | _⟩ | ⟨r, _ | _⟩
  all_goals try exact hP.elim
  all_goals try cases hb
  obtain ⟨h0, h1, h2, -, -⟩ := loop_bar_at hb
  obtain ⟨-, hat⟩ := hP
  rw [h1, h2] at hat
  have hv : v = slotAt g (g.iter 1 1 + 1) := by simpa [loopAt, hp] using hat
  have hbk : loopFn.blocks[f₀.blk]? = some loopBlk1 := by rw [h1]; rfl
  refine (loop_exec_ctl cfg t h0 hbk).mono ?_
  rintro _ (⟨f', rfl, h0', ⟨hlt, hbl, hp'⟩ | ⟨hle, -, -⟩⟩ | ⟨r, rfl⟩) ms' hms' <;> cases hms'
  · refine ⟨h0', ?_⟩
    show loopAt g.unpass v f'.blk f'.pc
    rw [hbl, h1, hp', h2]
    exact ⟨by decide, hv, rfl⟩
  · simp [loopBlk1, h2] at hle
  · exact ⟨⟨_, hv⟩, rfl⟩

theorem loop_harr (g : BarBook) (v : Slots) (ms : KSt) (f : FnFrame) (st : List CallFrame)
    (c : Call) (b : Tid) (hP : loopP g v ms) (hb : barrierAt? loopMod ms = some (f, st, c))
    (hp : g.passed = false) (hbar : g.bars.head? = some b) :
    ∃ n v', v = (b, n) :: v' ∧ barKey loopMod g f st = loopK b n ∧
      loopP g.pass ((b, n + 1) :: v') ms := by
  rcases ms with ⟨ct, _ | _⟩ | ⟨f₀ | e, _ | _⟩ | ⟨r, _ | _⟩
  all_goals try exact hP.elim
  all_goals try cases hb
  obtain ⟨h0, h1, h2, rfl, rfl⟩ := loop_bar_at hb
  obtain ⟨-, hat⟩ := hP
  rw [h1, h2] at hat
  have hv : v = [(b, g.iter 1 1)] := by simpa [loopAt, hp, slotAt, hbar] using hat
  refine ⟨g.iter 1 1, [], hv, barKey_of_site_loop loopMod_sites loopMod_loop f g c hb, h0, ?_⟩
  rw [h1, h2]
  simp [loopAt, slotAt, BarBook.pass, hbar, BarBook.iter]

/-- **No launch of `loop` diverges**: its `n`-th arrival is at iteration `n` of its loop
(`loopP`), so every arrival of a phase carries the key of the call at that count; over any
heap. -/
theorem loop_no_diverge [HeapMem H] (cfg : SemCfg) (po : POrc)
    (args : MG (Regioned H) (List Val)) (s : StG (Regioned H))
    {l l' : List (Ev Event (LShared.Ev (Regioned H)))} {k₁ k₂ : Cfg _ _ _ _ _} {i b : Tid}
    (hr : Reach (launchProg cfg loopMod 0) po (launchInit args s) l k₁) :
    ¬ MoveFault (launchProg cfg loopMod 0) po k₁ i l' (.bar b .diverge) k₂ :=
  fun he => launch_no_diverge_frame (P := fun _ => loopP) (K := loopK) cfg 0 po args s (by decide)
    (fun _ _ _ hct _ => ⟨hct, rfl, rfl⟩) (fun _ => loopP_ctl) (fun _ => loopP_slot)
    (fun t _ => loop_hstep cfg t) (fun t _ => loop_hpass cfg t) (fun _ => loop_harr) hr he

/-! ## Over the race rule's heaps

`swap_no_diverge` and `loop_no_diverge` are generic in the heap; the race rule runs a launch over
the poisoning heap (`PMem`, `pLaunchWith`, `pLaunchSilWith`, `ruleLaunchWith`), the race check
over the logging heap (`LogMem`, `Launch/Rule.lean`). -/

-- Over the whole memory, from the launch's start.
example (cfg : SemCfg) (po : POrc) (args : MG (Regioned Mem) (List Val)) (s : StG (Regioned Mem))
    {l l' : List (Ev Event (LShared.Ev (Regioned Mem)))} {k₁ k₂ : Cfg _ _ _ _ _} {i b : Tid}
    (hr : Reach (launchProg cfg loopMod 0) po (launchInit args s) l k₁) :
    ¬ MoveFault (launchProg cfg loopMod 0) po k₁ i l' (.bar b .diverge) k₂ :=
  loop_no_diverge cfg po args s hr

-- Over the logging heap.
example (cfg : SemCfg) (po : POrc) (args : MG (Regioned LogMem) (List Val))
    (s : StG (Regioned LogMem))
    {l l' : List (Ev Event (LShared.Ev (Regioned LogMem)))} {k₁ k₂ : Cfg _ _ _ _ _} {i b : Tid}
    (hr : Reach (launchProg cfg swapMod 0) po (launchInit args s) l k₁) :
    ¬ MoveFault (launchProg cfg swapMod 0) po k₁ i l' (.bar b .diverge) k₂ :=
  swap_no_diverge cfg po args s hr

-- Over the poisoning heap, from the start of a launch whose reads at `P` read poison.
example (cfg : SemCfg) (po : POrc) (args : MG (Regioned PMem) (List Val)) (P : List PRead)
    {l l' : List (Ev Event LogEv)} {k₁ k₂ : Cfg _ _ _ _ _} {i b : Tid}
    (hr : Reach (launchProg (H := PMem) cfg loopMod 0) po (pLaunchInit args P) l k₁) :
    ¬ MoveFault (launchProg (H := PMem) cfg loopMod 0) po k₁ i l' (.bar b .diverge) k₂ :=
  loop_no_diverge cfg po args _ hr

/-- **The race rule never finds `swap` diverging**: no silent launch of `swap` over the poisoning
heap (`pLaunchSilWith`, what `ruleLaunchWith` runs at each round) has a divergence as its first
fault, whatever reads it poisons. -/
theorem swap_no_diverge_rule (cfg : SemCfg) (args : MG (Regioned PMem) (List Val)) (po : POrc)
    (fuel ext : Nat) (P : List PRead) {out : Array (Ev Event LogEv)}
    {e : LetterFirst.End (StG PMem) LogSh Outcome Event PLCtl Ret}
    (h : pLaunchSilWith cfg swapMod 0 args po fuel ext P = .done out e)
    {f : LetterFirst.FirstFault (StG PMem) LogSh Outcome Event PLCtl Ret} (hf : e.st.first = some f)
    (b : Tid) : f.fault ≠ .bar b .diverge :=
  pLaunchSilWith_first_ne_diverge h (fun hr => swap_no_diverge cfg po args _ hr) hf b

/-- **The race rule never finds `loop` diverging** (as `swap_no_diverge_rule`). -/
theorem loop_no_diverge_rule (cfg : SemCfg) (args : MG (Regioned PMem) (List Val)) (po : POrc)
    (fuel ext : Nat) (P : List PRead) {out : Array (Ev Event LogEv)}
    {e : LetterFirst.End (StG PMem) LogSh Outcome Event PLCtl Ret}
    (h : pLaunchSilWith cfg loopMod 0 args po fuel ext P = .done out e)
    {f : LetterFirst.FirstFault (StG PMem) LogSh Outcome Event PLCtl Ret} (hf : e.st.first = some f)
    (b : Tid) : f.fault ≠ .bar b .diverge :=
  pLaunchSilWith_first_ne_diverge h (fun hr => loop_no_diverge cfg po args _ hr) hf b

end LLVM2Lean.Tests.IR.Concurrency.Launch.Frame
