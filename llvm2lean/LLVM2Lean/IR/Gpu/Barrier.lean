import LLVM2Lean.IR.Sem.Frame
import LLVM2Lean.IR.Syntax.Wf
import LLVM2Lean.IR.Syntax.Loop
import FVM.Libraries.Concurrency.Pool.Barrier.Basic
import FVM.Libraries.GpuKit
import FVM.Libraries.FrontendKit.Loops

/-!
# A launched thread's barrier calls (docs: threads and GPU launches, "Barriers")

A kernel synchronises the threads of its group with `llvm.nvvm.barrier.cta.sync.aligned.all(i32 0)`
(`GpuIntrinsic.barrierSync`, what Clang emits for `__syncthreads()`). The launch gives each group
one **strict** barrier object of the pool (`Bar`,
`FVM/Libraries/Concurrency/Pool/Barrier/Basic.lean`), expecting the group's size, and each call is
an arrival at it (`IR/Concurrency/Launch.lean`). This file reads, from the machine's state, what an
arrival needs:

* whether the thread is about to run a barrier call (`barrierAt?`), and whether a module has one
  at all (`Module.usesBarrier`: a launch of a module without one creates no barrier and runs as
  before);
* the arrival's **key** (`barKey`), which names the barrier's **dynamic instance** (`barInst`):
  for the running frame and each suspended frame below it, innermost first, its site (function,
  block, next instruction: for a suspended frame its pending call) and its **iteration vector**,
  the iteration count of each natural loop around its block in that frame's activation
  (`Func.loopsAround`, `BarBook.iter`). It is the dynamic instance of Collingbourne et al.,
  "Interleaving and Lock-Step Semantics for Analysis and Verification of GPU Kernels" (ESOP 2013,
  §3): the barrier site, the call-site stack and the iteration counts of the enclosing natural
  loops;
* the edge a thread's step takes inside an activation (`stepEdge`), which the launch counts
  (`BarBook.edge`): an edge back to a loop's header (one that dominates its source) completes an
  iteration, any other edge into a header enters the loop afresh.

**Why a key.** PTX's `.aligned` requires every thread of the group to execute the same barrier
instruction: "in conditionally executed code, an aligned barrier instruction should only be used if
it is known that all threads in CTA evaluate the condition identically, otherwise behavior is
undefined" (PTX ISA 9.5 §9.7.15.1; `NVPTXUsage.rst:413-419` at `llvmorg-23.1.3`). The strict
barrier faults (`BarFail.diverge`, UB) when two arrivals of one phase carry different keys, so
threads that reach different sites, the same site through different call sites, or the same site
in different iterations of a loop around it or around a call below it, are undefined behaviour
(`barKey_ne_of_site`, `barKey_ne_of_iter`); a thread that ends while another waits faults too
(`BarFail.exit`: the launch drops each thread's slot when it ends), UB by the same clause, since
that thread never executes the barrier the others do (`launchKinds`, below;
`IR/Concurrency/Launch.lean`, "Barriers"). A thread reaching a site at iterations `0` and `2` of a
loop while another reaches it at `1` and `2` diverges at its first arrival.

**Why the iteration vector suffices.** In a reducible function every cycle passes through the
header of a natural loop that contains it, along one of its back edges, so an activation reaches a
site at most once per iteration vector: the vector tells apart every visit of the activation, and
the stack of (site, vector) pairs every visit of the thread. A function whose control flow is
irreducible (`Func.reducible`) has cycles no natural loop covers: a launch of a module with one
and a barrier is `unsupported`.

**What the key does not see.** A condition around a barrier that no thread of the group reaches
in that iteration is not an arrival: threads that disagree on it, then all skip the barrier, are
not caught. The key reads PTX's clause as being about the barrier's executions.
-/

namespace LLVM2Lean.IR

open LLVM2Lean FVM FVM.Concurrency FVM.Memory.WeakModels FVM.GpuKit

/-- The callee of `llvm.nvvm.barrier.cta.sync.aligned.all`. -/
def Call.isBarrier (c : Call) : Bool := c.callee matches .intrinsic (.gpu .barrierSync)

/-- An instruction that calls the barrier. -/
def Inst.isBarrier : Inst → Bool
  | .call c => c.isBarrier
  | _ => false

/-- **The module calls the barrier** somewhere: only then does a launch give its groups barriers
(`IR/Concurrency/Launch.lean`). -/
def Module.usesBarrier (m : Module) : Bool :=
  m.funcs.toList.any fun fn => fn.blocks.toList.any fun b => b.insts.any Inst.isBarrier

/-- **The barrier call a machine state is about to run**: the running frame's next instruction is
a call of the barrier; with the frame, the suspended frames below it and the call. -/
def barrierAt? (m : Module) :
    MState CallTarget CallFrame Ret → Option (FnFrame × List CallFrame × Call)
  | .exec (.fn f) st =>
    match m.funcs[f.fn]? with
    | some fn =>
      match fn.blocks[f.blk]? with
      | some b =>
        match b.insts[f.pc]? with
        | some (.call c) => if c.isBarrier then some (f, st, c) else none
        | _ => none
      | none => none
    | none => none
  | _ => none

/-- A module that calls no barrier is never about to run one. -/
theorem barrierAt?_eq_none {m : Module} (h : m.usesBarrier = false)
    (s : MState CallTarget CallFrame Ret) : barrierAt? m s = none := by
  unfold barrierAt?
  split <;> try rfl
  split <;> try rfl
  rename_i fn hfn
  split <;> try rfl
  rename_i b hb
  split <;> try rfl
  rename_i c hc
  have hcb : (Inst.call c).isBarrier = false := by
    cases hx : (Inst.call c).isBarrier
    · rfl
    · have : m.usesBarrier = true := by
        simp only [Module.usesBarrier, List.any_eq_true]
        exact ⟨fn, Array.mem_toList_iff.mpr (Array.mem_of_getElem? hfn), b,
          Array.mem_toList_iff.mpr (Array.mem_of_getElem? hb), .call c,
          List.mem_of_getElem? hc, hx⟩
      rw [h] at this; cases this
  simp only [Inst.isBarrier] at hcb
  simp [hcb]

/-! ## Loops

The natural loops of a function, read from its claimed dominator tree (`Func.dominates`, a
certificate the module's well-formedness checks, docs: reading a module, "The dominator tree as a
certificate"). The claimed dominance (`Func.dom`) and the successors (`Func.succs`) are
`IR/Syntax/Loop.lean`'s. -/

/-- A bound on the number of labels a search of `fn`'s blocks can queue: the blocks, and every
successor. -/
def Func.fuel (fn : Func) : Nat :=
  fn.blocks.size + ((List.range fn.blocks.size).map fun l => (fn.succs l).length).sum + 1

/-- **The back edges of `fn`** (`Loops.backEdges` over its blocks, its successors and its checked
dominance `Func.dom`). -/
def Func.backEdges (fn : Func) : List (Label × Label) :=
  FVM.FrontendKit.Loops.backEdges (List.range fn.blocks.size) fn.succs fn.dom

/-- **Block `b` is in the natural loop of `h`** in `fn` (`Loops.inLoop`). -/
def Func.inLoop (fn : Func) (back : List (Label × Label)) (h b : Label) : Bool :=
  FVM.FrontendKit.Loops.inLoop fn.succs fn.fuel back h b

/-- **The loops around block `b`**: the headers of the natural loops of `fn` that contain `b`
(`Loops.loopsAround`). -/
def Func.loopsAround (fn : Func) (b : Label) : List Label :=
  FVM.FrontendKit.Loops.loopsAround fn.succs fn.fuel fn.backEdges b

/-- **`fn`'s control flow is reducible** (`Loops.reducible` from the entry, the forward edges
tabulated per block). -/
def Func.reducible (fn : Func) : Bool :=
  let fw : Array (List Label) := (List.range fn.blocks.size).toArray.map fun u =>
    (fn.succs u).filter fun v => !fn.dom v u
  FVM.FrontendKit.Loops.reducible 0 fn.succs fn.fuel (fun u => fw.getD u [])

/-- **Every defined function of the module is reducible.** -/
def Module.reducible (m : Module) : Bool := m.funcs.all Func.reducible

/-! ## Edges -/

/-- **The control-flow edge a thread's step takes inside an activation**, from machine state `s`
to `s'`: the activation's depth, its function, the edge's source and target blocks. A terminator
(`br`, `condBr`, `switch`, `indirectbr`) moves the running frame to a block; the end of an
`invoke`'s call resumes the caller at its normal or unwind target. Any other step takes none. -/
def stepEdge (m : Module) :
    MState CallTarget CallFrame Ret → MState CallTarget CallFrame Ret →
      Option (Nat × FnId × Label × Label)
  | .exec (.fn f) st, .exec (.fn f') st' =>
    if f'.fn == f.fn && st'.length == st.length &&
        ((m.funcs[f.fn]?.bind (·.blocks[f.blk]?)).map (·.insts.length)) == some f.pc then
      some (st.length + 1, f.fn, f.blk, f'.blk)
    else none
  | .ret _ (.fn f :: st), .exec (.fn f') st' =>
    if (f.k matches .invoke ..) && f'.fn == f.fn && st'.length == st.length then
      some (st.length + 1, f.fn, f.blk, f'.blk)
    else none
  | _, _ => none

/-- **Counting an edge** `u → v` of function `fid` taken by the activation at depth `d`: a back
edge (`v` dominates `u`) completes an iteration of `v`'s loop, any other edge enters it afresh
(`BarBook.edge`). -/
def BarBook.take (m : Module) (g : BarBook) : Nat × FnId × Label × Label → BarBook
  | (d, fid, u, v) => g.edge d v ((m.funcs[fid]?.map fun fn => fn.dom v u).getD false)

/-! ## The dynamic instance of a barrier call -/

/-- **A frame's place in its activation's run**, at depth `d`: for a defined function's frame, a
tag, its site (function, block, next instruction: for a suspended frame, its pending call), then
each loop around its block with its iteration count (`Func.loopsAround`, `BarBook.iter`); for an
environment frame, a tag and its declaration. -/
def frameInst (m : Module) (g : BarBook) (d : Nat) : CallFrame → List Nat
  | .fn f => [0, f.fn, f.blk, f.pc] ++
      ((m.funcs[f.fn]?.map (·.loopsAround f.blk)).getD []).flatMap fun h => [h, g.iter d h]
  | .env e => [1, e.decl]

/-- The places of a stack of frames (`frameInst`), innermost first: the head of `fr :: st` is at
depth `st.length + 1`. -/
def stackInst (m : Module) (g : BarBook) : List CallFrame → List (List Nat)
  | [] => []
  | fr :: st => frameInst m g (st.length + 1) fr :: stackInst m g st

/-- **The dynamic instance of a barrier call** of frame `f` above `st`, for a thread whose
bookkeeping is `g`: the places of the call's frame and of the suspended frames below it. -/
def barInst (m : Module) (g : BarBook) (f : FnFrame) (st : List CallFrame) : List (List Nat) :=
  stackInst m g (.fn f :: st)

/-- **The key of an arrival** at the barrier call of frame `f` above `st` by a thread whose
bookkeeping is `g`: its dynamic instance (`barInst`), as one list. -/
def barKey (m : Module) (g : BarBook) (f : FnFrame) (st : List CallFrame) : BKey :=
  flatKey (barInst m g f st)

/-! ## Keys and the strict barrier

What the key buys, stated on the barrier object (`Bar.arrive`,
`FVM/Libraries/Concurrency/Pool/Barrier/Basic.lean`): two keys are equal exactly when the dynamic
instances are (`barKey_eq_iff`), so arrivals at different sites (`barKey_ne_of_site`) or in
different iterations of a loop around the call (`barKey_ne_of_iter`) carry different keys and the
second one of a phase faults (`arrive_diverge`); arrivals at one dynamic instance carry one key, and
a phase of such arrivals with no member gone never faults (`arrive_uniform`). -/

/-- **Two keys are equal exactly when the dynamic instances are.** -/
theorem barKey_eq_iff {m m' : Module} {g g' : BarBook} {f f' : FnFrame} {st st' : List CallFrame} :
    barKey m g f st = barKey m' g' f' st' ↔ barInst m g f st = barInst m' g' f' st' :=
  ⟨flatKey_inj, fun h => by rw [barKey, barKey, h]⟩

/-- **Arrivals at different barrier calls carry different keys.** -/
theorem barKey_ne_of_site {m m' : Module} {g g' : BarBook} {f f' : FnFrame}
    {st st' : List CallFrame} (h : (f.fn, f.blk, f.pc) ≠ (f'.fn, f'.blk, f'.pc)) :
    barKey m g f st ≠ barKey m' g' f' st' := by
  intro he
  have := barKey_eq_iff.mp he
  simp only [barInst, stackInst, frameInst, List.cons.injEq, List.cons_append] at this
  obtain ⟨⟨-, h1, h2, h3, -⟩, -⟩ := this
  exact h (by rw [h1, h2, h3])

/-- Two lists of `[h, a h]` pairs over the same headers agree only when `a` and `b` do. -/
theorem pairs_eq {a b : Nat → Nat} : ∀ {l : List Nat},
    l.flatMap (fun h => [h, a h]) = l.flatMap (fun h => [h, b h]) → ∀ h ∈ l, a h = b h
  | [], _, _, hm => by cases hm
  | x :: l, he, h, hm => by
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.cons.injEq] at he
    rcases List.mem_cons.mp hm with rfl | hm
    · exact he.2.1
    · exact pairs_eq he.2.2 h hm

/-- **Arrivals at one barrier call in different iterations of a loop around it carry different
keys**: a thread reaching the call at iterations `0` and `2` of the loop of header `h`, another at
`1` and `2`, differ at their first arrivals. -/
theorem barKey_ne_of_iter {m : Module} {fn : Func} {g g' : BarBook} {f : FnFrame}
    {st : List CallFrame} {h : Label} (hf : m.funcs[f.fn]? = some fn)
    (hl : h ∈ fn.loopsAround f.blk)
    (hi : g.iter (st.length + 1) h ≠ g'.iter (st.length + 1) h) :
    barKey m g f st ≠ barKey m g' f st := by
  intro he
  have := barKey_eq_iff.mp he
  simp only [barInst, stackInst, frameInst, hf, Option.map_some, Option.getD_some,
    List.cons.injEq, List.append_cancel_left_eq] at this
  exact hi (pairs_eq (a := g.iter (st.length + 1)) (b := g'.iter (st.length + 1)) this.1 h hl)

/-- **Divergence faults**: at a strict barrier where no member has gone, an arrival whose key
differs from an earlier arrival's in the phase is `BarFail.diverge`, undefined behaviour. -/
theorem arrive_diverge {o : Bar} {i j : Concurrency.Tid} {k key : BKey} (hs : o.strict = true)
    (hx : o.exited = []) (ha : (j, ({ key := k } : BarArr)) ∈ o.arrived) (hk : k ≠ key)
    (hf : o.freed = false := by rfl) :
    o.arrive i { key } = .error .diverge := by
  have hany : o.arrived.any (·.2.key != key) = true :=
    List.any_eq_true.mpr ⟨(j, { key := k }), ha, by simpa using hk⟩
  simp [Bar.arrive, hx, hs, hany, hf]

/-- **Uniform arrivals never fault**: when no member has gone and every arrival of the phase
carries the key `key`, an arrival with `key` is recorded. -/
theorem arrive_uniform {o : Bar} {i : Concurrency.Tid} {key : BKey} (hx : o.exited = [])
    (hk : ∀ a ∈ o.arrived, a.2.key = key) (hf : o.freed = false := by rfl) :
    o.arrive i { key } =
      .ok { o with arrived := o.arrived ++ [(i, ({ key } : BarArr))] }.settle := by
  have hany : o.arrived.any (·.2.key != key) = false := by
    simp only [List.any_eq_false, bne_iff_ne, ne_eq, Decidable.not_not]
    exact hk
  simp [Bar.arrive, hx, hany, hf, Bar.record, Bar.needClash, Bar.untested, Bar.excess]

/-- **The kinds of a launch's pool faults** (`PoolKinds`, read by `Fault.kind`; docs: threads and
GPU launches, "Barrier exit-order breaches"): every barrier fault is UB, and a join fault is UB as
by FVM's default. The launch's only barrier is the group's `llvm.nvvm.barrier.cta.sync.aligned.all`,
PTX's `barrier.cta.sync.aligned` (the elaborator rejects every barrier without `.aligned`,
`gpuIntrinsicOf?`), and PTX says of `.aligned`: "it indicates that all threads in CTA will execute
the same barrier{.cta} instruction. In conditionally executed code, an aligned barrier{.cta}
instruction should only be used if it is known that all threads in CTA evaluate the condition
identically, otherwise behavior is undefined" (PTX ISA 9.5 §9.7.15.1). A breach of the barrier's
exit order (`BarFail.exit`) is a thread that ends without executing a barrier instance another
thread of its group executes: UB by that clause, where FVM's default kind is `unsupported`
(`BarFail.defaultKind`). The launch's pool (`launchProg`, `IR/Concurrency/Launch.lean`) and the byte
binding (`llvmBinding`, `IR/Concurrency/Bind/Req.lean`) both read their faults by these kinds, so a
fault judged through the binding reads as the launch does. -/
def launchKinds : PoolKinds := { bar := fun _ => .ub }

end LLVM2Lean.IR
