import LLVM2Lean.IR.Concurrency.GpuFrame

/-!
# Barriers below calls: a launched thread's whole stack (docs: threads and GPU launches, "Barriers")

`launch_no_diverge_frame` (`IR/Concurrency/GpuFrame.lean`) reduces a launch's uniform arrivals to
a predicate `P p g v ms` on a launched thread's place, bookkeeping, slots and machine state that
the LLVM machine's steps keep. For a kernel that calls only intrinsics, `P` reads one frame. Here it reads
the whole stack, for a kernel whose barrier calls sit in functions it calls.

**What changes below a call.** An arrival's key is the stack's instance (`barKey`, `barInst`):
for the running frame and each suspended one, its site and the iteration counts of the loops
around it in that frame's activation, read at the frame's depth (`BarBook.iter`). A call pushes a
frame and the launch forgets the counts at the new depth and deeper (`BarBook.enter`); an edge
counts at the depth of the activation that takes it (`stepEdge`); a return pops.

**The frame's control at any depth.** In a module whose calls are direct (`Module.directCalls`:
an intrinsic, or a defined function named directly; no `resume`, an `invoke` only of an
intrinsic), a frame step goes to the next instruction, jumps, returns a value, or suspends the
frame at its call of a defined function, the call next (`FnCtlD`, `fnStep_ctlD`); a frame
suspended at a call resumes at the next instruction (`fnResume_inst`). So no environment frame
ever runs and nothing unwinds.

**The invariant, frame by frame.** A frame invariant `L f it blk pc n` (`FrInv`) relates an
activation of `f`, its loop counts `it`, its place, and its **local count** `n`: the arrivals it
has made since it started, its ended callees' included. The steps of the activation keep it
(`FrOk`): an instruction that pushes nothing keeps the count, a barrier call adds one, a jump
moves the loop counts as the launch does (`edgeIt`), a call starts the callee at its entry with
count `0` and resumes with the count of any return of the callee added (`RetAt`). The stack
invariant `StkP` puts each frame in `L` at its depth's counts (`StkSusp` for the suspended ones),
and the thread's slot count is the sum of the local counts.

**Why the key follows from the count.** `ArrAt m L f n x`: an activation of `f` can arrive at a
barrier with local count `n` and instance `x` (innermost first), at a barrier call of its own or
inside a callee at one of its call sites. The stack invariant puts every arrival of the thread in
`ArrAt` of the kernel, at the thread's count (`arrAt_susp`). When the kernel's `ArrAt` is a
function of the count (`hK`: every instance at count `n` has key `K b n`), every `n`-th arrival
carries `K b n` and no launch diverges (`launch_no_diverge_calls`).

**Recursion.** Nothing above needs the call graph to be acyclic: `StkSusp` is a predicate on a stack
of any depth, each frame at its own depth's counts, and `ArrAt` is inductive, so a recursive
callee's arrivals are derived at every depth. What recursion takes away, as a loop does, is the
count: when the number of arrivals of a call depends on a value (how deep it recurses, how often a
loop in it runs), the frame invariant after the call can only bound it (`RetAt`), and an arrival
after the call has no one key per count. A kernel whose arrivals all come before such a count is
lost keeps one key per count at every depth.

**The fragment.** Direct calls: no call through a pointer, no external call, no unwinding.
`LLVM2Lean/Tests/IR/Concurrency/Launch/Calls.lean` applies it to a kernel that calls a function whose only
instruction is the barrier call, once before a loop and once per iteration of it
(`bcall_no_diverge`), and to a kernel that calls a recursive function arriving at the barrier
before its recursive call, whose `n`-th arrival is at recursion depth `n` (`rec_no_diverge`).
-/

namespace LLVM2Lean.IR

open FVM.GpuKit

open LLVM2Lean FVM FVM.Concurrency FVM.Memory.Binding FVM.Memory.WeakModels FVM.Memory.Races
variable {w : Who}

/-! ## Direct calls -/

/-- **A callee a frame of the fragment may call**: an intrinsic, which runs in its caller's step,
or a defined function named directly, whose activation the step pushes. -/
def Callee.isDirect : Callee → Bool
  | .intrinsic _ => true
  | .defined _ => true
  | _ => false

/-- An instruction that calls nothing, an intrinsic, or a defined function named directly. -/
def Inst.directCall : Inst → Bool
  | .call c => c.callee.isDirect
  | _ => true

/-- A terminator that unwinds nothing into a caller and calls nothing but an intrinsic: no
`resume`, an `invoke` only of an intrinsic. -/
def Term.directCall : Term → Bool
  | .invoke c _ _ => c.callee.isIntrinsic
  | .resume _ => false
  | _ => true

/-- **The module's calls are direct**: every `call` names an intrinsic or a defined function,
every `invoke` an intrinsic, and no block ends in `resume`. So a launched thread's frames are all
defined functions' (no environment frame), and none unwinds. -/
def Module.directCalls (m : Module) : Bool :=
  m.funcs.toList.all fun fn => fn.blocks.toList.all fun b =>
    b.insts.all Inst.directCall && b.term.directCall

theorem Module.directCalls_block {m : Module} (h : m.directCalls = true) {f : FnId} {fn : Func}
    {l : Label} {b : Block} (hf : m.funcs[f]? = some fn) (hb : fn.blocks[l]? = some b) :
    (∀ i ∈ b.insts, i.directCall = true) ∧ b.term.directCall = true := by
  simp only [Module.directCalls, List.all_eq_true, Bool.and_eq_true] at h
  exact h fn (Array.mem_toList_iff.mpr (Array.mem_of_getElem? hf)) b
    (Array.mem_toList_iff.mpr (Array.mem_of_getElem? hb))

/-- A `call` of a module whose calls are direct calls an intrinsic or a defined function. -/
theorem Module.directCalls_call {m : Module} (h : m.directCalls = true) {f : FnId} {fn : Func}
    {l : Label} {b : Block} {pc : Nat} {c : Call} (hf : m.funcs[f]? = some fn)
    (hb : fn.blocks[l]? = some b) (hc : b.insts[pc]? = some (.call c)) :
    (∃ x, c.callee = .intrinsic x) ∨ ∃ g, c.callee = .defined g := by
  have hd := (Module.directCalls_block h hf hb).1 _ (List.mem_of_getElem? hc)
  simp only [Inst.directCall] at hd
  cases hx : c.callee with
  | intrinsic x => exact .inl ⟨x, rfl⟩
  | defined g => exact .inr ⟨g, rfl⟩
  | external d => rw [hx] at hd; simp [Callee.isDirect] at hd
  | indirect p => rw [hx] at hd; simp [Callee.isDirect] at hd

theorem Module.directCalls_invoke {m : Module} (h : m.directCalls = true) {f : FnId} {fn : Func}
    {l : Label} {b : Block} {c : Call} {n u : Jump} (hf : m.funcs[f]? = some fn)
    (hb : fn.blocks[l]? = some b) (ht : b.term = .invoke c n u) :
    ∃ x, c.callee = .intrinsic x := by
  have := (Module.directCalls_block h hf hb).2
  rw [ht] at this
  exact Callee.isIntrinsic_eq this

theorem Module.directCalls_resume {m : Module} (h : m.directCalls = true) {f : FnId} {fn : Func}
    {l : Label} {b : Block} {e : Opd} (hf : m.funcs[f]? = some fn) (hb : fn.blocks[l]? = some b)
    (ht : b.term = .resume e) : False := by
  have := (Module.directCalls_block h hf hb).2
  rw [ht] at this
  simp [Term.directCall] at this

/-- An instruction that is not a `call` pushes nothing, nor does a call of an intrinsic. -/
theorem Inst.leafCall_of {i : Inst} (h : ∀ c, i = .call c → c.callee.isIntrinsic = true) :
    i.leafCall = true := by
  cases i with
  | call c => exact h c rfl
  | _ => rfl

/-- A barrier call calls an intrinsic. -/
theorem Call.isBarrier_intrinsic {c : Call} (h : c.isBarrier = true) :
    ∃ x, c.callee = .intrinsic x := by
  cases hc : c.callee with
  | intrinsic x => exact ⟨x, rfl⟩
  | _ => simp [Call.isBarrier, hc] at h

/-! ## Barrier calls and call sites, by place -/

/-- **A frame whose next instruction calls the barrier is about to run a barrier call**
(`barrierAt?`), with that frame, the stack below it and the call. -/
theorem barrierAt?_some {m : Module} {f : FnFrame} {st : List CallFrame} {fn : Func} {b : Block}
    {c : Call} (hf : m.funcs[f.fn]? = some fn) (hb : fn.blocks[f.blk]? = some b)
    (hc : b.insts[f.pc]? = some (.call c)) (hbar : c.isBarrier = true) :
    barrierAt? m (.exec (.fn f) st) = some (f, st, c) := by
  simp [barrierAt?, hf, hb, hc, hbar]

/-- **A barrier call's place**: the running frame's next instruction calls the barrier. -/
theorem barrierAt?_inv {m : Module} {f₀ f : FnFrame} {st₀ st : List CallFrame} {c : Call}
    (h : barrierAt? m (.exec (.fn f₀) st₀) = some (f, st, c)) :
    ∃ fn b, m.funcs[f₀.fn]? = some fn ∧ fn.blocks[f₀.blk]? = some b ∧
      b.insts[f₀.pc]? = some (.call c) ∧ c.isBarrier = true := by
  simp only [barrierAt?] at h
  revert h
  split
  · rename_i fn hf
    split
    · rename_i b hb
      split
      · rename_i c' hc
        intro h
        by_cases hx : c'.isBarrier = true
        · simp only [hx, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨-, -, rfl⟩ := h
          exact ⟨fn, b, hf, hb, hc, hx⟩
        · simp [hx] at h
      · intro h; cases h
    · intro h; cases h
  · intro h; cases h

/-- Away from a barrier call, the next instruction is not one. -/
theorem isBarrier_of_none {m : Module} {f : FnFrame} {st : List CallFrame} {fn : Func} {b : Block}
    {i : Inst} (hf : m.funcs[f.fn]? = some fn) (hb : fn.blocks[f.blk]? = some b)
    (hi : b.insts[f.pc]? = some i) (h : barrierAt? m (.exec (.fn f) st) = none) :
    i.isBarrier = false := by
  cases i with
  | call c =>
    simp only [Inst.isBarrier]
    cases hc : c.isBarrier
    · rfl
    · rw [barrierAt?_some (st := st) hf hb hi hc] at h; cases h
  | _ => rfl

/-- A barrier call's place is one of the module's barrier sites. -/
theorem Module.mem_barrierSites_of {m : Module} {f : FnId} {fn : Func} {blk : Label} {b : Block}
    {pc : Nat} {c : Call} (hf : m.funcs[f]? = some fn) (hb : fn.blocks[blk]? = some b)
    (hc : b.insts[pc]? = some (.call c)) (hbar : c.isBarrier = true) :
    (f, blk, pc) ∈ m.barrierSites :=
  Module.mem_barrierSites (f := { (default : FnFrame) with fn := f, blk := blk, pc := pc })
    (st := []) (barrierAt?_some hf hb hc hbar)

/-- The defined function a callee names directly. -/
def Callee.defined? : Callee → Option FnId
  | .defined g => some g
  | _ => none

/-- The defined function an instruction calls directly. -/
def Inst.calledFn? : Inst → Option FnId
  | .call c => c.callee.defined?
  | _ => none

/-- **The calls of defined functions of a module**: caller, block, instruction index, callee. -/
def Module.callSites (m : Module) : List (FnId × Label × Nat × FnId) :=
  (List.range m.funcs.size).flatMap fun i =>
    match m.funcs[i]? with
    | none => []
    | some fn => (List.range fn.blocks.size).flatMap fun j =>
      match fn.blocks[j]? with
      | none => []
      | some b => (List.range b.insts.length).filterMap fun p =>
        ((b.insts[p]?).bind Inst.calledFn?).map fun g => (i, j, p, g)

/-- A call of a defined function is one of the module's call sites. -/
theorem Module.mem_callSites {m : Module} {f : FnId} {fn : Func} {blk : Label} {b : Block}
    {pc : Nat} {c : Call} {g : FnId} (hf : m.funcs[f]? = some fn) (hb : fn.blocks[blk]? = some b)
    (hc : b.insts[pc]? = some (.call c)) (hg : c.callee = .defined g) :
    (f, blk, pc, g) ∈ m.callSites := by
  simp only [Module.callSites, List.mem_flatMap, List.mem_range]
  refine ⟨f, (Array.getElem?_eq_some_iff.mp hf).1, ?_⟩
  simp only [hf, List.mem_flatMap, List.mem_range]
  refine ⟨blk, (Array.getElem?_eq_some_iff.mp hb).1, ?_⟩
  simp only [hb, List.mem_filterMap, List.mem_range]
  refine ⟨pc, (List.getElem?_eq_some_iff.mp hc).1, ?_⟩
  simp [hc, hg, Inst.calledFn?, Callee.defined?]

/-! ## The control of a frame step, at any depth -/

section Ctl
variable {H : Type} [LShared H]

/-- Steps through a `do` block whose every value satisfies the goal's predicate. -/
local macro "ysteps" : tactic => `(tactic| repeat' (first
  | exact Yields.throw'
  | refine Yields.bind_any fun _ => ?_
  | refine Yields.pure' ?_
  | refine Yields.ite' (fun _ => ?_) (fun _ => ?_)
  | refine Yields.dite' (fun _ => ?_) (fun _ => ?_)
  | (dsimp only; done)
  | split))

/-- **A defined function named directly resolves to its code**, or to a refusal (a call at another
type, `unsupported`). -/
theorem resolve_defined (m : Module) (ρ : Env) (c : Call) (f : FnId) :
    Yields (Callee.resolve (H := H) m ρ c (.defined f))
      (fun r => r = Sum.inl (.fn f) ∨ ∃ why, r = Sum.inr why) := by
  unfold Callee.resolve
  dsimp only
  refine Yields.bind (Q := (· = Sum.inl (Code.fn f))) (Yields.pure' rfl) fun code hc => ?_
  subst hc
  ysteps
  all_goals first | exact Or.inl rfl | exact Or.inr ⟨_, rfl⟩

/-- **A call of a defined function named directly starts a call of that function**: `beginCall`
returns a call target of its code, never a value. -/
theorem beginCall_defined (cfg : SemCfg) (m : Module) (fn : Func) (ρ : Env) {c : Call} {f : FnId}
    (hc : c.callee = .defined f) :
    Yields (beginCall (H := H) cfg m fn ρ c) (fun r => ∃ t, r = .inl t ∧ t.code = .fn f) := by
  unfold beginCall
  simp only [hc]
  repeat' (first
    | exact Yields.throw'
    | (refine Yields.bind (resolve_defined _ _ _ _) fun _ h => ?_; rcases h with rfl | ⟨_, rfl⟩)
    | refine Yields.bind_any fun _ => ?_
    | refine Yields.pure' ?_
    | refine Yields.ite' (fun _ => ?_) (fun _ => ?_)
    | refine Yields.dite' (fun _ => ?_) (fun _ => ?_)
    | (dsimp only; done)
    | split)
  all_goals exact ⟨_, rfl, rfl⟩

/-- **A frame's end returns the result it was given.** -/
theorem leave_ret (fn : Func) (ρ : Env) (r : Ret) :
    Yields (leave (H := H) fn ρ r) (· = .inr (.inl r)) := by
  unfold leave
  ysteps
  all_goals rfl

/-- **Where a frame step of a frame `fr` in block `b` goes**, in a module whose calls are direct:
to the next instruction of the block, past an instruction that pushes nothing (`Inst.leafCall`);
at the terminator, to the entry of a block it jumps to, or out of the frame with a value at a
`ret`; or, at a `call` of a defined function `f`, the frame suspends there (`RetK.inst`, its
place kept) and the call of `f` comes next. -/
def FnCtlD (b : Block) (fr : FnFrame) : StepRes → Prop
  | .inl (.fn f') => f'.fn = fr.fn ∧
      ((∃ i, b.insts[fr.pc]? = some i ∧ i.leafCall = true ∧ f'.blk = fr.blk ∧
          f'.pc = fr.pc + 1) ∨
        (b.insts[fr.pc]? = none ∧ f'.pc = 0 ∧ ∃ j ∈ b.term.jumps, f'.blk = j.target))
  | .inr (.inl r) => b.insts[fr.pc]? = none ∧ (∃ o, b.term = .ret o) ∧ ∃ v, r = .ret v
  | .inr (.inr (t, .fn fr')) => fr'.fn = fr.fn ∧ fr'.blk = fr.blk ∧ fr'.pc = fr.pc ∧
      fr'.k = .inst ∧ ∃ c f, b.insts[fr.pc]? = some (.call c) ∧ c.callee = .defined f ∧
        t.code = .fn f
  | _ => False

/-- **A frame step of a module whose calls are direct** goes where `FnCtlD` says. -/
theorem fnStep_ctlD (cfg : SemCfg) {m : Module} (hd : m.directCalls = true) (fr : FnFrame) :
    Yields (fnStep (H := H) cfg m fr) fun r => ∃ fn b, m.funcs[fr.fn]? = some fn ∧
      fn.blocks[fr.blk]? = some b ∧ FnCtlD b fr r := by
  unfold fnStep
  refine Yields.bind (func?_yields m fr.fn) fun fn hf => ?_
  refine Yields.bind (block?_yields fn fr.blk) fun b hb => ?_
  refine Yields.mono (P := FnCtlD b fr) ?_ fun r hr => ⟨fn, b, hf, hb, hr⟩
  split
  · rename_i c hc
    rcases Module.directCalls_call hd hf hb hc with ⟨x, hx⟩ | ⟨g, hg⟩
    · refine Yields.bind (beginCall_intrinsic cfg m fn _ hx) fun r hr => ?_
      obtain ⟨v, rfl⟩ := hr
      exact Yields.pure' ⟨rfl, .inl ⟨_, hc, by simp [Inst.leafCall, hx, Callee.isIntrinsic], rfl,
        rfl⟩⟩
    · refine Yields.bind (beginCall_defined cfg m fn _ hg) fun r hr => ?_
      obtain ⟨t, rfl, ht⟩ := hr
      ysteps
      all_goals exact ⟨rfl, rfl, rfl, rfl, c, g, hc, hg, ht⟩
  · rename_i hc
    exact Yields.bind_any fun _ => Yields.pure' ⟨rfl, .inl ⟨_, hc, rfl, rfl, rfl⟩⟩
  · rename_i i hnc _ hi
    exact Yields.bind_any fun _ => Yields.bind_any fun _ => Yields.bind_any fun _ =>
      Yields.bind_any fun _ => Yields.bind_any fun _ =>
      Yields.pure' ⟨rfl, .inl ⟨i, hi, Inst.leafCall_of fun c h => (hnc c h).elim, rfl, rfl⟩⟩
  · rename_i hn
    have hj : ∀ j ∈ b.term.jumps, ∀ ρ v p,
        Yields (takeJump (H := H) fn fr ρ v p j >>= fun x => pure (.inl x)) (FnCtlD b fr) :=
      fun j hj ρ v p => Yields.bind (takeJump_ctl fn fr ρ v p j) fun _ ⟨f', h, h1, h2, h3⟩ =>
        Yields.pure' (h ▸ ⟨h1, .inr ⟨hn, h3, j, hj, h2⟩⟩)
    have hret : ∀ o ρ v, b.term = .ret o →
        Yields (leave (H := H) fn ρ (.ret v)) (FnCtlD b fr) :=
      fun o ρ v ht => (leave_ret fn ρ _).mono fun _ h => by subst h; exact ⟨hn, ⟨o, ht⟩, v, rfl⟩
    split
    · rename_i j ht; exact hj j (by simp [ht, Term.jumps]) _ _ _
    · rename_i c t e ht
      refine Yields.bind_any fun _ => Yields.bind_any fun _ => ?_
      split
      · exact hj t (by simp [ht, Term.jumps]) _ _ _
      · exact hj e (by simp [ht, Term.jumps]) _ _ _
    · rename_i w c dflt cases ht
      refine Yields.bind_any fun _ => Yields.bind_any fun cv => ?_
      refine hj _ ?_ _ _ _
      rw [ht]; simp only [Term.jumps]
      cases hfd : cases.find? (·.1 == cv) with
      | none => simp
      | some p =>
        simp only [Option.map_some, Option.getD_some]
        exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨p, List.mem_of_find?_eq_some hfd, rfl⟩)
    · rename_i ht; exact hret _ _ _ ht
    · rename_i o ht
      exact Yields.bind_any fun _ => Yields.bind_any fun _ => hret _ _ _ ht
    · exact Yields.throw'
    · rename_i e ht; exact (Module.directCalls_resume hd hf hb ht).elim
    · rename_i a targets ht
      refine Yields.bind_any fun _ => Yields.bind_any fun p => ?_
      split
      · refine Yields.bind_any fun _ => ?_
        try dsimp only
        split
        · split
          · exact Yields.throw'
          · split
            · rename_i j hfind
              exact hj j (by rw [ht]; exact List.mem_of_find?_eq_some hfind) _ _ _
            · exact Yields.throw'
        · exact Yields.throw'
      · -- A pointer without provenance: the code at its address (`StG.codePtrsAt`).
        refine Yields.bind_any fun _ => ?_
        split
        · exact Yields.throw'
        · refine Yields.bind_any fun _ => ?_
          try dsimp only
          split
          · split
            · exact Yields.throw'
            · split
              · rename_i j hfind
                exact hj j (by rw [ht]; exact List.mem_of_find?_eq_some hfind) _ _ _
              · exact Yields.throw'
          · exact Yields.throw'
        · exact Yields.throw'
        · exact Yields.throw'
      · exact Yields.throw'
    · rename_i c normal unwind ht
      obtain ⟨x, hx⟩ := Module.directCalls_invoke hd hf hb ht
      refine Yields.bind (beginCall_intrinsic cfg m fn _ hx) fun r hr => ?_
      obtain ⟨v, rfl⟩ := hr
      exact hj normal (by simp [ht, Term.jumps]) _ _ _

/-- **A frame suspended at a `call` resumes at the next instruction** when its callee returns a
value. -/
theorem fnResume_inst (m : Module) (fr : FnFrame) (x : Val) (hk : fr.k = .inst) :
    Yields (fnResume (H := H) m fr (.ret x)) fun y =>
      ∃ f', y = .inl (.fn f') ∧ f'.fn = fr.fn ∧ f'.blk = fr.blk ∧ f'.pc = fr.pc + 1 := by
  unfold fnResume
  simp only [hk]
  ysteps
  all_goals exact ⟨_, rfl, rfl, rfl, rfl⟩

/-- **A call of a defined function starts its frame at its entry**, above any stack. -/
theorem mstep_call_ctlS (cfg : SemCfg) (m : Module) {ct : CallTarget} {f : FnId}
    (st : List CallFrame) (h : ct.code = .fn f) :
    Yields (mstep (sem (H := H) cfg m) (.call ct st)) fun x =>
      ∃ fr, x = .inl (.exec (.fn fr) st) ∧ fr.fn = f ∧ fr.blk = 0 ∧ fr.pc = 0 := by
  rw [mstep_call]
  refine Yields.map (Q := fun c => ∃ fr, c = .fn fr ∧ fr.fn = f ∧ fr.blk = 0 ∧ fr.pc = 0) ?_
    fun _ ⟨fr, h, h1, h2, h3⟩ => ⟨fr, h ▸ rfl, h1, h2, h3⟩
  show Yields (init cfg m ct) _
  exact init_fn_ctl cfg m h

/-- **A machine step of a frame**, above any stack, in a module whose calls are direct:
`FnCtlD`'s step, the stack rearranged by `execK`. -/
theorem mstep_exec_ctlD (cfg : SemCfg) {m : Module} (hd : m.directCalls = true) (fr : FnFrame)
    (st : List CallFrame) :
    Yields (mstep (sem (H := H) cfg m) (.exec (.fn fr) st)) fun y =>
      ∃ fn b, m.funcs[fr.fn]? = some fn ∧ fn.blocks[fr.blk]? = some b ∧
        ∃ r, FnCtlD b fr r ∧ y = execK st r := by
  rw [mstep_exec]
  exact Yields.map (fnStep_ctlD cfg hd fr) fun r ⟨fn, b, hf, hb, hr⟩ => ⟨fn, b, hf, hb, r, hr, rfl⟩

/-- **A value returned into a frame suspended at a `call`** resumes it at the next
instruction. -/
theorem mstep_ret_ctlD (cfg : SemCfg) (m : Module) (fr : FnFrame) (st : List CallFrame) (x : Val)
    (hk : fr.k = .inst) :
    Yields (mstep (sem (H := H) cfg m) (.ret (.ret x) (.fn fr :: st))) fun y =>
      ∃ f', y = .inl (.exec (.fn f') st) ∧ f'.fn = fr.fn ∧ f'.blk = fr.blk ∧ f'.pc = fr.pc + 1 := by
  rw [mstep_ret_cons]
  exact Yields.map (fnResume_inst m fr x hk) fun _ ⟨f', h, h1, h2, h3⟩ =>
    ⟨f', by rw [h]; rfl, h1, h2, h3⟩

end Ctl

/-! ## The context across a step, at any depth -/

/-- Filtering by `q` does not change the first match of `p` when `p` implies `q`. -/
private theorem find?_filter_imp {α : Type} (p q : α → Bool) (h : ∀ a, p a = true → q a = true) :
    ∀ l : List α, (l.filter q).find? p = l.find? p
  | [] => rfl
  | a :: l => by
    rw [List.filter_cons, List.find?_cons]
    cases hp : p a
    · cases hq : q a
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact find?_filter_imp p q h l
      · simp only [↓reduceIte, List.find?_cons, hp]; exact find?_filter_imp p q h l
    · simp only [h a hp, ↓reduceIte, List.find?_cons, hp]

/-- **A new activation at depth `d` leaves the counts of the shallower ones alone.** -/
theorem BarBook.iter_enter_lt (g : BarBook) {d d' : Nat} (h : d' < d) (x : Nat) :
    (g.enter d).iter d' x = g.iter d' x := by
  simp only [BarBook.enter, BarBook.iter]
  rw [find?_filter_imp _ _ fun e he => by
    simp only [Bool.and_eq_true, beq_iff_eq] at he; simp; omega]

/-- **A new activation at depth `d` counts from `0`.** -/
theorem BarBook.iter_enter_self (g : BarBook) (d x : Nat) : (g.enter d).iter d x = 0 := by
  simp only [BarBook.enter, BarBook.iter]
  rw [List.find?_eq_none.mpr]
  · rfl
  · intro e he
    have h2 := (List.mem_filter.mp he).2
    simp only [decide_eq_true_eq] at h2
    simp only [Bool.and_eq_true, beq_iff_eq, not_and]
    intro h1; omega

/-- **The loop counts of an activation after it takes an edge into `v`** (`BarBook.edge` at its
depth): a back edge counts one more iteration of `v`'s loop, any other enters it afresh at `0`;
the other loops' counts stay. -/
def edgeIt (it : Nat → Nat) (v : Nat) (back : Bool) : Nat → Nat :=
  fun h => if h = v then (if back then it v + 1 else 0) else it h

theorem BarBook.iter_edge_eq (g : BarBook) (d v : Nat) (back : Bool) :
    (g.edge d v back).iter d = edgeIt (g.iter d) v back := by
  funext x
  unfold edgeIt
  by_cases hx : x = v
  · subst hx
    rw [ite_eq_left rfl]
    cases back
    · exact BarBook.iter_entry g d x
    · exact BarBook.iter_back g d x
  · rw [ite_eq_right hx]
    exact BarBook.iter_edge_ne g back fun e => hx (Prod.mk.inj e).2

/-- An edge at depth `d` leaves the counts at other depths alone. -/
theorem BarBook.iter_edge_depth (g : BarBook) {d d' : Nat} (v : Nat) (back : Bool) (h : d' ≠ d) :
    (g.edge d v back).iter d' = g.iter d' :=
  funext fun _ => BarBook.iter_edge_ne g back fun e => h (Prod.mk.inj e).1

/-- A step to the next instruction of a frame, above any stack, takes no edge. -/
theorem edgeBook_next_at {m : Module} {f f' : FnFrame} {st : List CallFrame} {fn : Func} {b : Block}
    (hf : m.funcs[f.fn]? = some fn) (hb : fn.blocks[f.blk]? = some b) (hlt : f.pc < b.insts.length)
    (g : BarBook) : edgeBook m (.exec (.fn f) st) (.exec (.fn f') st) g = g := by
  have : (b.insts.length == f.pc) = false := by simp; omega
  simp [edgeBook, stepEdge, hf, hb, this]

/-- A terminator's jump in a frame above `st` takes the edge `f.blk → f'.blk` at depth
`st.length + 1`, a back edge when its target dominates its source. -/
theorem edgeBook_jump_at {m : Module} {f f' : FnFrame} {st : List CallFrame} {fn : Func} {b : Block}
    (hf : m.funcs[f.fn]? = some fn) (hb : fn.blocks[f.blk]? = some b) (hpc : b.insts.length = f.pc)
    (hfn : f'.fn = f.fn) (g : BarBook) :
    edgeBook m (.exec (.fn f) st) (.exec (.fn f') st) g =
      g.edge (st.length + 1) f'.blk (fn.dom f'.blk f.blk) := by
  simp [edgeBook, stepEdge, hf, hb, hpc, hfn, BarBook.take]

/-- A resume after a `call` takes no edge. -/
theorem edgeBook_resume {m : Module} {fr f' : FnFrame} {st : List CallFrame} {r : Ret}
    (hk : fr.k = .inst) (g : BarBook) :
    edgeBook m (.ret r (.fn fr :: st)) (.exec (.fn f') st) g = g := by
  simp [edgeBook, stepEdge, hk]

/-! ## The invariant over the stack -/

/-- **A frame invariant**: for a defined function `f`, its activation's loop counts `it` (header
to count, `BarBook.iter` at the activation's depth), the frame's block and next instruction, and
its **local count**: the arrivals the activation has made since it started, its ended callees'
included. -/
abbrev FrInv := FnId → (Nat → Nat) → Label → Nat → Nat → Prop

/-- **The place of a frame of `f` at instruction `pc` of block `blk`**, its activation's loop
counts `it`: what `frameInst` gives such a frame (`frameInst_fn`). -/
def instOf (m : Module) (f blk pc : Nat) (it : Nat → Nat) : List Nat :=
  [0, f, blk, pc] ++ ((m.funcs[f]?.map (·.loopsAround blk)).getD []).flatMap fun h => [h, it h]

theorem frameInst_fn (m : Module) (g : BarBook) (d : Nat) (fr : FnFrame) :
    frameInst m g d (.fn fr) = instOf m fr.fn fr.blk fr.pc (g.iter d) := rfl

/-- **The arrivals an activation of `f` can make**, relative to its start, with the frame
invariant `L`: an arrival with local count `n` and instance `x` (the places of its frames,
innermost first), at a barrier call of `f` itself, or inside the activation of a function `f`
calls, the callee's instance followed by the call's place. -/
inductive ArrAt (m : Module) (L : FrInv) : FnId → Nat → List (List Nat) → Prop
  /-- an arrival at a barrier call of the activation itself -/
  | here {f : FnId} {fn : Func} {blk pc : Nat} {b : Block} {c : Call} {it : Nat → Nat} {n : Nat} :
      m.funcs[f]? = some fn → fn.blocks[blk]? = some b → b.insts[pc]? = some (.call c) →
      c.isBarrier = true → L f it blk pc n → ArrAt m L f n [instOf m f blk pc it]
  /-- an arrival inside the activation of a callee, at its relative count `j` -/
  | callee {f f' : FnId} {fn : Func} {blk pc : Nat} {b : Block} {c : Call} {it : Nat → Nat}
      {n j : Nat} {x : List (List Nat)} :
      m.funcs[f]? = some fn → fn.blocks[blk]? = some b → b.insts[pc]? = some (.call c) →
      c.callee = .defined f' → L f it blk pc n → ArrAt m L f' j x →
      ArrAt m L f (n + j) (x ++ [instOf m f blk pc it])

/-- **An activation of `f` can return with local count `n`**: a frame of `f` at a `ret`, in `L`. -/
def RetAt (m : Module) (L : FrInv) (f : FnId) (n : Nat) : Prop :=
  ∃ fn blk b o it, m.funcs[f]? = some fn ∧ fn.blocks[blk]? = some b ∧ b.term = .ret o ∧
    L f it blk b.insts.length n

/-- **A frame invariant the activations' steps keep**, in a module whose calls are direct. -/
structure FrOk (m : Module) (L : FrInv) : Prop where
  /-- an instruction that pushes nothing and is not a barrier call keeps the count -/
  next : ∀ {f : FnId} {fn : Func} {blk : Label} {b : Block} {pc : Nat} {i : Inst} {it : Nat → Nat}
    {n : Nat}, m.funcs[f]? = some fn → fn.blocks[blk]? = some b → b.insts[pc]? = some i →
    i.leafCall = true → i.isBarrier = false → L f it blk pc n → L f it blk (pc + 1) n
  /-- a barrier call counts one arrival -/
  bar : ∀ {f : FnId} {fn : Func} {blk : Label} {b : Block} {pc : Nat} {c : Call} {it : Nat → Nat}
    {n : Nat}, m.funcs[f]? = some fn → fn.blocks[blk]? = some b →
    b.insts[pc]? = some (.call c) → c.isBarrier = true → L f it blk pc n →
    L f it blk (pc + 1) (n + 1)
  /-- a jump of the terminator moves the loop counts as the launch counts the edge -/
  jump : ∀ {f : FnId} {fn : Func} {blk : Label} {b : Block} {j : Jump} {it : Nat → Nat} {n : Nat},
    m.funcs[f]? = some fn → fn.blocks[blk]? = some b → j ∈ b.term.jumps →
    L f it blk b.insts.length n → L f (edgeIt it j.target (fn.dom j.target blk)) j.target 0 n
  /-- a call of a defined function starts it at its entry, no loop counted, count `0` -/
  entry : ∀ {f f' : FnId} {fn : Func} {blk : Label} {b : Block} {pc : Nat} {c : Call}
    {it : Nat → Nat} {n : Nat}, m.funcs[f]? = some fn → fn.blocks[blk]? = some b →
    b.insts[pc]? = some (.call c) → c.callee = .defined f' → L f it blk pc n →
    L f' (fun _ => 0) 0 0 0
  /-- the call resumes at the next instruction with the callee's count at a return added -/
  resume : ∀ {f f' : FnId} {fn : Func} {blk : Label} {b : Block} {pc : Nat} {c : Call}
    {it : Nat → Nat} {n n' : Nat}, m.funcs[f]? = some fn → fn.blocks[blk]? = some b →
    b.insts[pc]? = some (.call c) → c.callee = .defined f' → L f it blk pc n → RetAt m L f' n' →
    L f it blk (pc + 1) (n + n')

/-- **The suspended frames `st` of a launched thread of kernel `k`** (innermost first, the head
at depth `st.length`), its loop counts `I` (depth to header to count): each a frame of a defined
function suspended at a `call` of a defined function, in `L` at its depth's counts; the head's
call calls `f`; the bottom one is `k`'s; `c` is the sum of their local counts. -/
def StkSusp (m : Module) (L : FrInv) (k : FnId) (I : Nat → Nat → Nat) :
    List CallFrame → FnId → Nat → Prop
  | [], f, c => f = k ∧ c = 0
  | .fn fr :: st, f, c => ∃ fn b cl n c', m.funcs[fr.fn]? = some fn ∧
      fn.blocks[fr.blk]? = some b ∧ b.insts[fr.pc]? = some (.call cl) ∧ cl.callee = .defined f ∧
      fr.k = .inst ∧ L fr.fn (I (st.length + 1)) fr.blk fr.pc n ∧ StkSusp m L k I st fr.fn c' ∧
      c = c' + n
  | .env _ :: _, _, _ => False

/-- `StkSusp` reads the counts at the suspended frames' depths only. -/
theorem stkSusp_congr {m : Module} {L : FrInv} {k : FnId} {I J : Nat → Nat → Nat} :
    ∀ {st : List CallFrame} {f : FnId} {c : Nat}, (∀ d, d ≤ st.length → J d = I d) →
      StkSusp m L k I st f c → StkSusp m L k J st f c
  | [], _, _, _, h => h
  | .fn _ :: st, _, _, hJ, ⟨fn, b, cl, n, c', hf, hb, hc, hcl, hk, hL, hS, hsum⟩ =>
    ⟨fn, b, cl, n, c', hf, hb, hc, hcl, hk,
      by rw [hJ _ (by simp only [List.length_cons]; omega)]; exact hL,
      stkSusp_congr (fun d hd => hJ d (by simp only [List.length_cons]; omega)) hS, hsum⟩
  | .env _ :: _, _, _, _, h => h.elim

/-- **An arrival inside the running frame, below the suspended ones, is an arrival of the
kernel** at the thread's count: the frames' local counts add up, their places follow the
callee's instance. -/
theorem arrAt_susp {m : Module} {L : FrInv} {k : FnId} {g : BarBook} :
    ∀ {st : List CallFrame} {f : FnId} {c j : Nat} {x : List (List Nat)},
      StkSusp m L k g.iter st f c → ArrAt m L f j x → ArrAt m L k (c + j) (x ++ stackInst m g st)
  | [], _, _, _, _, ⟨hf, hc⟩, hx => by
    subst hf; subst hc
    simpa [stackInst] using hx
  | .fn fr :: st, _, _, j, x, ⟨_, _, _, n, c', hf, hb, hc, hcl, _, hL, hS, hsum⟩, hx => by
    have := arrAt_susp hS (ArrAt.callee hf hb hc hcl hL hx)
    subst hsum
    have e1 : c' + n + j = c' + (n + j) := Nat.add_assoc ..
    have e2 : x ++ stackInst m g (.fn fr :: st) =
        (x ++ [instOf m fr.fn fr.blk fr.pc (g.iter (st.length + 1))]) ++ stackInst m g st := by
      rw [List.append_assoc]; rfl
    rw [e1, e2]; exact this
  | .env _ :: _, _, _, _, _, h, _ => h.elim

/-- **A launched thread of kernel `k`, frame by frame**: its context `g`, its slots `v`, its
machine state.

* about to start a call of `f`: the suspended frames in `StkSusp`, `f` at its entry in `L` at the
  new depth's counts, the slots at the frames' count;
* running a frame of `fr.fn`: the suspended frames in `StkSusp`, the frame in `L` at its depth's
  counts with local count `n`, its next instruction at most its block's terminator, the barrier
  call answered only at one, the slots at the frames' count (one more once answered);
* a frame returned a value: the suspended frames in `StkSusp`, the returned activation's count
  one it can return with (`RetAt`), the slots at the sum.

No environment frame. -/
def StkP (m : Module) (L : FrInv) (k : FnId) (g : BarBook) (v : Slots) : KSt → Prop
  | .call t st => ∃ f c, t.code = .fn f ∧ StkSusp m L k g.iter st f c ∧
      L f (g.iter (st.length + 1)) 0 0 0 ∧ v = slotAt g c ∧ g.passed = false
  | .exec (.fn fr) st => ∃ n c, StkSusp m L k g.iter st fr.fn c ∧
      L fr.fn (g.iter (st.length + 1)) fr.blk fr.pc n ∧
      (∀ fn b, m.funcs[fr.fn]? = some fn → fn.blocks[fr.blk]? = some b →
        fr.pc ≤ b.insts.length) ∧
      (g.passed = true → barrierAt? m (.exec (.fn fr) st) ≠ none) ∧
      v = slotAt g (if g.passed then c + n + 1 else c + n)
  | .exec (.env _) _ => False
  | .ret r st => (∃ x, r = .ret x) ∧ ∃ f n c, StkSusp m L k g.iter st f c ∧ RetAt m L f n ∧
      v = slotAt g (c + n) ∧ g.passed = false

section Reduction
variable {H : Type} [LShared H]

theorem stk_ctl {m : Module} {L : FrInv} {k : FnId} (g : BarBook) (v : Slots) (ms : KSt)
    (h : StkP m L k g v ms) : threadCallAt? m ms = none := by
  rcases ms with ⟨ct, st⟩ | ⟨fr | e, st⟩ | ⟨r, _ | ⟨fr | e, st⟩⟩
  · rfl
  · rfl
  · exact h.elim
  · rfl
  · rfl
  · obtain ⟨-, _, _, _, hS, -⟩ := h; exact hS.elim

theorem stk_slot {m : Module} {L : FrInv} {k : FnId} (g : BarBook) (v : Slots) (ms : KSt)
    (h : StkP m L k g v ms) : ∃ c, v = slotAt g c := by
  rcases ms with ⟨ct, st⟩ | ⟨fr | e, st⟩ | ⟨r, st⟩
  · obtain ⟨_, _, -, -, -, hv, -⟩ := h; exact ⟨_, hv⟩
  · obtain ⟨_, _, -, -, -, -, hv⟩ := h; exact ⟨_, hv⟩
  · exact h.elim
  · obtain ⟨-, _, _, _, -, -, hv, -⟩ := h; exact ⟨_, hv⟩

/-- A frame's next instruction is at most its terminator, and the frame below a `call` resumes
past it. -/
private theorem pc_le_of {m : Module} {f : FnId} {fn : Func} {blk : Label} {b : Block} {pc : Nat}
    {i : Inst} (hf : m.funcs[f]? = some fn) (hb : fn.blocks[blk]? = some b)
    (hi : b.insts[pc]? = some i) :
    ∀ fn' b', m.funcs[f]? = some fn' → fn'.blocks[blk]? = some b' → pc + 1 ≤ b'.insts.length := by
  intro fn' b' hf' hb'
  rw [hf] at hf'; cases hf'
  rw [hb] at hb'; cases hb'
  exact (List.getElem?_eq_some_iff.mp hi).1

/-- **A step away from a barrier call keeps `StkP`**, at the context the launch then holds:
`launch_no_diverge_frame`'s `hstep`. -/
theorem stk_hstep [HeapMem H] (cfg : SemCfg) {m : Module} (hd : m.directCalls = true) {L : FrInv} {k : FnId}
    (hL : FrOk m L) (t : Tid) (g : BarBook) (v : Slots) (ms : KSt) (hP : StkP m L k g v ms)
    (hb : barrierAt? m ms = none) :
    Yields (machStep (H := Regioned H) cfg m t ms) fun x =>
      ∀ ms', x = .inl ms' → StkP m L k (callBook ms' (edgeBook m ms ms' g)) v ms' := by
  rcases ms with ⟨ct, st⟩ | ⟨fr | e, st⟩ | ⟨r, _ | ⟨fr | e, st⟩⟩
  · -- the call's start
    obtain ⟨f, c, hct, hS, hL0, hv, hp⟩ := hP
    refine machStep_of_mstep cfg m t ((mstep_call_ctlS cfg m st hct).mono ?_)
    rintro _ ⟨fr, rfl, h0, h1, h2⟩ ms' hms'
    cases hms'
    show StkP m L k g v (.exec (.fn fr) st)
    refine ⟨0, c, by rw [h0]; exact hS, by rw [h0, h1, h2]; exact hL0,
      fun _ _ _ _ => by rw [h2]; exact Nat.zero_le _,
      fun h => absurd (h.symm.trans hp) (by decide), by simp [hp, hv]⟩
  · -- a frame's step
    obtain ⟨n, c, hS, hLf, hval, hps, hv⟩ := hP
    have hp : g.passed = false := by
      cases hq : g.passed
      · rfl
      · exact absurd hb (hps hq)
    refine machStep_of_mstep cfg m t ((mstep_exec_ctlD cfg hd fr st).mono ?_)
    rintro _ ⟨fn, b, hf, hbk, r, hr, rfl⟩ ms' hms'
    rcases r with (f' | e') | (r' | ⟨tgt, f' | e'⟩)
    · cases hms'
      obtain ⟨hfn, ⟨i, hi, hleaf, hbl, hpc⟩ | ⟨hnone, hpc, j, hj, hbl⟩⟩ := hr
      · -- the next instruction
        have hlt : fr.pc < b.insts.length := (List.getElem?_eq_some_iff.mp hi).1
        rw [edgeBook_next_at hf hbk hlt]
        show StkP m L k g v (.exec (.fn f') st)
        refine ⟨n, c, by rw [hfn]; exact hS, ?_, ?_,
          fun h => absurd (h.symm.trans hp) (by decide), hv⟩
        · rw [hfn, hbl, hpc]
          exact hL.next hf hbk hi hleaf (isBarrier_of_none hf hbk hi hb) hLf
        · rw [hfn, hbl, hpc]; exact pc_le_of hf hbk hi
      · -- a jump
        have hpc0 : b.insts.length = fr.pc :=
          Nat.le_antisymm (List.getElem?_eq_none_iff.mp hnone) (hval fn b hf hbk)
        rw [edgeBook_jump_at hf hbk hpc0 hfn]
        show StkP m L k (g.edge (st.length + 1) f'.blk (fn.dom f'.blk fr.blk)) v (.exec (.fn f') st)
        refine ⟨n, c, ?_, ?_, fun _ _ _ _ => by rw [hpc]; exact Nat.zero_le _,
          fun h => absurd (h.symm.trans hp) (by decide), hv⟩
        · refine stkSusp_congr (fun d hd => BarBook.iter_edge_depth g _ _ (by omega)) ?_
          rw [hfn]; exact hS
        · rw [BarBook.iter_edge_eq, hfn, hpc, hbl]
          exact hL.jump hf hbk hj (by rw [hpc0]; exact hLf)
    · exact hr.elim
    · -- a return
      cases hms'
      obtain ⟨hnone, ⟨o, ho⟩, x, rfl⟩ := hr
      have hpc0 : b.insts.length = fr.pc :=
        Nat.le_antisymm (List.getElem?_eq_none_iff.mp hnone) (hval fn b hf hbk)
      show StkP m L k g v (.ret (.ret x) st)
      exact ⟨⟨x, rfl⟩, fr.fn, n, c, hS,
        ⟨fn, fr.blk, b, o, _, hf, hbk, ho, by rw [hpc0]; exact hLf⟩, by simpa [hp] using hv, hp⟩
    · -- a call of a defined function
      cases hms'
      obtain ⟨hfn, hbl, hpc, hk, cl, f₁, hc, hcl, htgt⟩ := hr
      show StkP m L k (g.enter (st.length + 1 + 1)) v (.call tgt (.fn f' :: st))
      have hlt : ∀ d, d ≤ st.length + 1 → (g.enter (st.length + 1 + 1)).iter d = g.iter d :=
        fun d hd => funext fun x => BarBook.iter_enter_lt g (by omega) x
      refine ⟨f₁, c + n, htgt, ?_, ?_, by rw [hv, hp]; rfl, hp⟩
      · refine ⟨fn, b, cl, n, c, by rw [hfn]; exact hf, by rw [hbl]; exact hbk,
          by rw [hpc]; exact hc, hcl, hk, ?_, ?_, rfl⟩
        · rw [hlt _ (Nat.le_refl _), hfn, hbl, hpc]; exact hLf
        · refine stkSusp_congr (fun d hd => hlt d (by omega)) ?_
          rw [hfn]; exact hS
      · have h0 : (g.enter (st.length + 1 + 1)).iter ((CallFrame.fn f' :: st).length + 1) =
            fun _ => 0 := funext fun x => BarBook.iter_enter_self g _ x
        rw [h0]; exact hL.entry hf hbk hc hcl hLf
    · exact hr.elim
  · exact hP.elim
  · -- the kernel's return: the thread ends
    exact machStep_of_mstep cfg m t (Yields.pure' fun _ h => by cases h)
  · -- a value returned into the frame below
    obtain ⟨⟨x, rfl⟩, f, n', c₀, hS, hRet, hv, hp⟩ := hP
    obtain ⟨fn, b, cl, n, c', hf, hbk, hc, hcl, hk, hLf, hS', rfl⟩ := hS
    refine machStep_of_mstep cfg m t ((mstep_ret_ctlD cfg m fr st x hk).mono ?_)
    rintro _ ⟨f', rfl, hfn, hbl, hpc⟩ ms' hms'
    cases hms'
    rw [edgeBook_resume hk]
    show StkP m L k g v (.exec (.fn f') st)
    refine ⟨n + n', c', by rw [hfn]; exact hS', ?_, ?_,
      fun h => absurd (h.symm.trans hp) (by decide), ?_⟩
    · rw [hfn, hbl, hpc]; exact hL.resume hf hbk hc hcl hLf hRet
    · rw [hfn, hbl, hpc]; exact pc_le_of hf hbk hc
    · rw [hv, hp]; simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_assoc]
  · obtain ⟨-, _, _, _, hS, -⟩ := hP; exact hS.elim

/-- **The step of an answered barrier call keeps `StkP`**, the mark cleared: the frame moves past
the call, one arrival more. -/
theorem stk_hpass [HeapMem H] (cfg : SemCfg) {m : Module} (hd : m.directCalls = true) {L : FrInv} {k : FnId}
    (hL : FrOk m L) (t : Tid) (g : BarBook) (v : Slots) (ms : KSt) (f : FnFrame)
    (st : List CallFrame) (c : Call) (hP : StkP m L k g v ms)
    (hb : barrierAt? m ms = some (f, st, c)) (hp : g.passed = true) :
    Yields (machStep (H := Regioned H) cfg m t ms) fun x =>
      ∀ ms', x = .inl ms' → StkP m L k (callBook ms' g.unpass) v ms' := by
  rcases ms with ⟨ct, st₀⟩ | ⟨fr | e, st₀⟩ | ⟨r, st₀⟩
  · cases hb
  · obtain ⟨rfl, rfl⟩ := barrierAt?_exec hb
    obtain ⟨fn, b, hf, hbk, hc, hbar⟩ := barrierAt?_inv hb
    obtain ⟨n, c', hS, hLf, -, -, hv⟩ := hP
    obtain ⟨x, hx⟩ := Call.isBarrier_intrinsic hbar
    refine machStep_of_mstep cfg m t ((mstep_exec_ctlD cfg hd f st).mono ?_)
    rintro _ ⟨fn', b', hf', hb', r, hr, rfl⟩ ms' hms'
    rw [hf] at hf'; cases hf'
    rw [hbk] at hb'; cases hb'
    rcases r with (f' | e') | (r' | ⟨tgt, f' | e'⟩)
    · cases hms'
      obtain ⟨hfn, ⟨i, hi, -, hbl, hpc⟩ | ⟨hnone, -⟩⟩ := hr
      · rw [hc] at hi; cases hi
        show StkP m L k g.unpass v (.exec (.fn f') st)
        refine ⟨n + 1, c', by rw [hfn]; exact hS, ?_, ?_,
          fun h => by simp [BarBook.unpass] at h, ?_⟩
        · rw [hfn, hbl, hpc]; exact hL.bar hf hbk hc hbar hLf
        · rw [hfn, hbl, hpc]; exact pc_le_of hf hbk hc
        · rw [hv, hp]
          show slotAt g (c' + n + 1) = slotAt g (c' + (n + 1))
          rw [Nat.add_assoc]
      · rw [hc] at hnone; cases hnone
    · exact hr.elim
    · cases hms'
      obtain ⟨hnone, -⟩ := hr
      rw [hc] at hnone; cases hnone
    · cases hms'
      obtain ⟨-, -, -, -, cl, g', hcl, hg', -⟩ := hr
      rw [hc] at hcl; cases hcl
      rw [hx] at hg'; cases hg'
    · exact hr.elim
  · cases hb
  · cases hb

/-- **An arrival hands in the slot at the thread's count, with the key of that count**, when the
kernel's arrivals have one key per count (`hK`), and resumes with the call answered:
`launch_no_diverge_frame`'s `harr`. -/
theorem stk_harr {m : Module} {L : FrInv} {k : FnId} {K : Tid → Nat → BKey}
    (hK : ∀ b n x, ArrAt m L k n x → flatKey x = K b n) (g : BarBook) (v : Slots) (ms : KSt)
    (f : FnFrame) (st : List CallFrame) (c : Call) (b : Tid) (hP : StkP m L k g v ms)
    (hb : barrierAt? m ms = some (f, st, c)) (hp : g.passed = false) (hbar : g.bars.head? = some b) :
    ∃ n v', v = (b, n) :: v' ∧ barKey m g f st = K b n ∧
      StkP m L k g.pass ((b, n + 1) :: v') ms := by
  rcases ms with ⟨ct, st₀⟩ | ⟨fr | e, st₀⟩ | ⟨r, st₀⟩
  · cases hb
  · obtain ⟨rfl, rfl⟩ := barrierAt?_exec hb
    obtain ⟨fn, bk, hf, hbk, hc, hbar'⟩ := barrierAt?_inv hb
    obtain ⟨n, c', hS, hLf, hval, -, hv⟩ := hP
    refine ⟨c' + n, [], by simpa [hp, slotAt, hbar] using hv, ?_, ?_⟩
    · exact hK b _ _ (arrAt_susp hS (ArrAt.here hf hbk hc hbar' hLf))
    · exact ⟨n, c', hS, hLf, hval, fun _ h => by simp [hb] at h,
        by simp [BarBook.pass, slotAt, hbar]⟩
  · cases hb
  · cases hb

/-- **No launch of a kernel whose barrier calls sit below calls diverges**, when its activations
keep a frame invariant `L` (`FrOk`), the kernel starts in it, and the kernel's arrivals have one
key per count (`hK`): `launch_no_diverge_frame` with the stack invariant `StkP`, which reads the
thread's bookkeeping and not its place. In a module whose calls are direct
(`Module.directCalls`), over any heap. -/
theorem launch_no_diverge_calls [HeapMem H] (cfg : SemCfg) {m : Module} (k : FnId)
    (po : POrc) (args : MG (Regioned H) (List Val)) (s : StG (Regioned H))
    (hb : m.usesBarrier = true) (hd : m.directCalls = true) {L : FrInv}
    {K : Tid → Nat → BKey} (hL : FrOk m L) (hk : L k (fun _ => 0) 0 0 0)
    (hK : ∀ b n x, ArrAt m L k n x → flatKey x = K b n)
    {l l' : List (Ev Event (LShared.Ev (Regioned H)))} {k₁ k₂ : Cfg _ _ _ _ _} {i b : Tid}
    (hr : Reach (launchProg cfg m k) po (launchInit args s) l k₁)
    (he : MoveFault (launchProg cfg m k) po k₁ i l' (.bar b .diverge) k₂) : False :=
  launch_no_diverge_frame (P := fun _ => StkP m L k) (K := K) cfg k po args s hb
    (fun _ _ _ hct _ => ⟨k, 0, hct, ⟨rfl, rfl⟩, hk, rfl, rfl⟩) (fun _ => stk_ctl) (fun _ => stk_slot)
    (fun t _ => stk_hstep cfg hd hL t) (fun t _ => stk_hpass cfg hd hL t) (fun _ => stk_harr hK)
    hr he

end Reduction

end LLVM2Lean.IR
