import LLVM2Lean.IR.Concurrency.Bind.ThreadWalk.Auto
import LLVM2Lean.IR.Concurrency.GpuCalls

/-!
# Where a thread's step leaves it (the control facts)

The views of `ThreadWalk/Views.lean` say what a move appends; these say which control it leaves the
thread at, value-free where the automata need no value. A faulting move ends its thread, so only a
step that ends without a fault (`r = .ok nx`) has a next control. Each fact is a `StepCtl`: every
run of thread `i`'s step at control `c`, from its own state `st` with any shared part, that ends at
`nx` ends at one `Q` admits. `StepCtl` is quantified as `StepSigQ` (`ThreadWalk/Views.lean`), so the
two combine per run. Read by `winAuto`'s `Follows` (`ThreadWalk/Win.lean`) and Spinlock's per-point
invariant (`sl_arm_follows`).

Kinds (`tstepT`, `Thread.lean:365`):
* the set-up (`.init`): the entry call above the start frame (`initStep`, `rootStack`);
* the machine at `.call` of a definition: its frame at the entry block (`mstep_call_fn`); of a
  declaration: its environment frame, the arguments kept;
* a running function frame (`.exec (.fn fr)`): the same function at the next instruction or a
  successor block (`fnStep_ctlD`, extended to calls of declarations), or the frame suspended at a
  call whose target is the callee (`.call ct (.fn fr' :: st)`), or its return (`.ret r st`);
* `.ret r (.fn fr :: st)`: the caller resumed in its own function (`fnResume`);
* `pthread_create` at its environment frame: the answer `failed`, or a spawn whose child starts at
  the start routine's call on an empty stack (`startCode`: the code at the start pointer);
* `pthread_join`: a block whose wake answers `joined`; the answers return into the stack below
  (`answerStep`); `pthread_exit`: the end;
* a blocked join's wake-up (the pool's, `Cfg.resume`): the control the wait resumes at.
-/

open LLVM2Lean FVM LLVM2Lean.IR FVM.Concurrency FVM.Memory.Binding FVM.Memory.WeakModels

namespace LLVM2Lean.IR.ThreadWalk

/-- The ends of a thread step. -/
abbrev NxC (pick : Pick) := Next (StG (GMem pick)) (LShared.Sh (GMem pick)) (TCtlG (GMem pick)) Ret

/-- **Where thread `i`'s step at `c` goes**: every run from own state `st`, with any shared part,
that ends without a fault ends at an `nx` and a state `s₁` that `Q` admits. -/
def StepCtl (pick : Pick) (m : Module) (i : Tid) (c : TCtlG (GMem pick)) (st : StG (GMem pick))
    (Q : NxC pick → StG (GMem pick) → Prop) : Prop :=
  ∀ o (x : GSh) l nx s₁, ((Pg pick m).step i c).run o ((Pg pick m).L.set x st) = .ret l (.ok nx, s₁) →
    Q nx s₁

/-- `StepCtl` of a predicate of the end alone. -/
abbrev StepCtlN (pick : Pick) (m : Module) (i : Tid) (c : TCtlG (GMem pick)) (st : StG (GMem pick))
    (Q : NxC pick → Prop) : Prop :=
  StepCtl pick m i c st fun nx _ => Q nx

/-- **A frame's next point in its own function**: the next instruction of its block, past one that
calls nothing but an intrinsic, or the entry of a block its terminator jumps to. -/
def PcNext (m : Module) (fr fr' : FnFrame) : Prop :=
  fr'.fn = fr.fn ∧ ∃ fn bk, m.funcs[fr.fn]? = some fn ∧ fn.blocks[fr.blk]? = some bk ∧
    ((fr'.blk = fr.blk ∧ fr'.pc = fr.pc + 1 ∧ fr.pc < bk.insts.length) ∨
      (fr'.pc = 0 ∧ fr'.blk ∈ fn.succs fr.blk))

/-- **The call at a frame's point**: its `call` instruction, or its `invoke` terminator. -/
def CallAt (m : Module) (fr : FnFrame) (c : Call) : Prop :=
  InstAt m fr (.call c) ∨ ∃ n u, TermAt m fr (.invoke c n u)

/-! ## Frame kinds -/

/-! ## The bridge: a `Yields` fact about the thread step gives a `StepCtlN` -/

/-- Steps through a `do` block whose every value satisfies the goal's predicate. -/
local macro "ysteps" : tactic => `(tactic| repeat' (first
  | exact Yields.throw'
  | refine Yields.bind_any fun _ => ?_
  | refine Yields.pure' ?_
  | refine Yields.ite' (fun _ => ?_) (fun _ => ?_)
  | refine Yields.dite' (fun _ => ?_) (fun _ => ?_)
  | (dsimp only; done)
  | split))

section Bridge
variable {pick : Pick} {m : Module} {i : Tid}

/-- **Every ok end of the thread step satisfies `Q`** gives `StepCtlN`. -/
theorem stepCtlN_of_yields {c : TCtlG (GMem pick)} {st₀ : StG (GMem pick)} {Q : NxC pick → Prop}
    (h : Yields (tstep (H := GMem pick) {} m i c) Q) : StepCtlN pick m i c st₀ Q :=
  fun _ _ _ _ _ hr => h.run hr

/-- `raiseDeferred` passes its value through, or throws. -/
theorem raiseDeferred_yields [Who] {α : Type} (v : α) :
    Yields (raiseDeferred (H := GMem pick) v) (· = v) := by
  unfold raiseDeferred fnNofreeAfter
  refine Yields.bind_any fun _ => ?_
  split
  · exact Yields.throw'
  · exact Yields.pure' rfl

/-- In a module that spawns, the thread step is `tstepT`'s, its deferred refusal raised. -/
theorem tstep_yields {c : TCtlG (GMem pick)} {Q : NxC pick → Prop} (hsp : m.spawns = true)
    (h : ∀ _ : Who, Yields (tstepT (H := GMem pick) {} m i c) Q) :
    Yields (tstep (H := GMem pick) {} m i c) Q := by
  unfold tstep
  split
  · haveI : Who := Who.ofTid i
    exact Yields.bind (h _) fun nx hq => (raiseDeferred_yields nx).mono fun _ h => h ▸ hq
  · rename_i hn; exact absurd hsp hn

/-- `machStep` returns what its machine step returns. -/
theorem machStep_yields [Who] {s : MState CallTarget CallFrame Ret}
    {P : MState CallTarget CallFrame Ret ⊕ Ret → Prop}
    (hm : Yields (mstep (sem (H := GMem pick) {} m) s) P) :
    Yields (machStep (H := GMem pick) {} m i s) P := by
  unfold machStep
  refine Yields.bind_any fun _ => Yields.bind hm fun x hx => ?_
  ysteps
  all_goals exact hx

/-- **The ends of a machine step's thread step**: the machine goes on at a state its step returned,
or a thread other than the root ends with the result its machine returned. -/
def MachEnd (i : Tid) (P : MState CallTarget CallFrame Ret ⊕ Ret → Prop) : NxC pick → Prop :=
  fun nx => (∃ s', nx = .cont (.mach s') ∧ P (.inl s')) ∨
    (∃ r, nx = .done r ∧ i ≠ Tid.root ∧ P (.inr r))

/-- **A thread step at a machine state that is at no thread-library call** ends where its machine
step leaves it (`MachEnd`). -/
theorem tstepT_mach_yields [Who] {s : MState CallTarget CallFrame Ret}
    (hn : threadCallAt? m s = none) {P : MState CallTarget CallFrame Ret ⊕ Ret → Prop}
    (hm : Yields (mstep (sem (H := GMem pick) {} m) s) P) :
    Yields (tstepT (H := GMem pick) {} m i (.mach s)) (MachEnd i P) := by
  unfold tstepT
  refine Yields.bind_any fun _ => ?_
  dsimp only
  rw [hn]
  refine Yields.bind (machStep_yields hm) fun x hx => ?_
  rcases x with s' | r
  · exact Yields.pure' (.inl ⟨s', rfl, hx⟩)
  · show Yields (threadEnd (H := GMem pick) i r) _
    unfold threadEnd
    split
    · exact Yields.throw'
    · refine Yields.ite' (fun _ => ?_) (fun hne => ?_)
      · exact Yields.bind_any fun _ => Yields.throw'
      · exact Yields.bind_any fun _ => Yields.pure' (.inr ⟨_, rfl, hne, hx⟩)

/-- **The bridge for a machine state**: a `Yields` fact about its machine step, at every thread
identity, gives the thread step's `StepCtlN`. -/
theorem stepCtlN_mach {s : MState CallTarget CallFrame Ret} {st₀ : StG (GMem pick)}
    {Q : NxC pick → Prop} (hsp : m.spawns = true) (hn : threadCallAt? m s = none)
    {P : MState CallTarget CallFrame Ret ⊕ Ret → Prop}
    (hm : ∀ _ : Who, Yields (mstep (sem (H := GMem pick) {} m) s) P)
    (hq : ∀ nx, MachEnd i P nx → Q nx) : StepCtlN pick m i (.mach s) st₀ Q :=
  stepCtlN_of_yields (tstep_yields hsp fun _ => (tstepT_mach_yields hn (hm _)).mono hq)

end Bridge

/-! ## Frame-level facts -/

section Frames
variable {pick : Pick} {m : Module}

/-- **A call of a declaration** sets up its environment frame, not started, with the call's
arguments. -/
theorem init_decl_yields [Who] {ct : CallTarget} {d : DeclId} (h : ct.code = .decl d) :
    Yields (init (H := GMem pick) {} m ct) fun c => ∃ e, c = .env e ∧ e.decl = d ∧
      e.args = ct.args ∧ e.started = false ∧ e.exit = none := by
  unfold init
  simp only [h]
  exact Yields.bind_any fun _ => Yields.pure' ⟨_, rfl, rfl, rfl, rfl, rfl⟩

/-- The landing pad a frame suspended with `k` gives is its `invoke`'s unwind target. -/
theorem padFor_yields [Who] (fn : Func) (k : RetK) (e : Val) :
    Yields (padFor (H := GMem pick) m fn k e) fun p =>
      ∀ j v, p = some (j, v) → ∃ n, k = .invoke n j := by
  unfold padFor
  split
  · exact Yields.pure' fun _ _ h => by cases h
  · rename_i n u
    refine Yields.bind_any fun b => ?_
    split
    · exact Yields.throw'
    · refine Yields.bind_any fun x => Yields.pure' fun j v h => ?_
      cases x <;> simp at h
      obtain ⟨rfl, -⟩ := h
      exact ⟨n, rfl⟩

/-- **Where a callee's end resumes its caller's frame**: a value returned resumes it past its
call, or at its `invoke`'s normal target; an unwinding callee resumes it at its `invoke`'s pad, or
unwinds past it. -/
def ResumeEnd (fr : FnFrame) (r : Ret) : CallFrame ⊕ Ret → Prop := fun y =>
  (∃ fr', y = .inl (.fn fr') ∧ fr'.fn = fr.fn ∧
    ((fr.k = .inst ∧ fr'.blk = fr.blk ∧ fr'.pc = fr.pc + 1) ∨
      (∃ n u, fr.k = .invoke n u ∧ (fr'.blk = n.target ∨ fr'.blk = u.target) ∧ fr'.pc = 0)) ∧
    ((∃ v, r = .ret v) → ((fr.k = .inst ∧ fr'.blk = fr.blk ∧ fr'.pc = fr.pc + 1) ∨
      (∃ n u, fr.k = .invoke n u ∧ fr'.blk = n.target ∧ fr'.pc = 0)))) ∨
  (∃ e, r = .unwind e ∧ y = .inr (.unwind e))

theorem fnResume_yields {w : Who} (fr : FnFrame) (r : Ret) :
    Yields (fnResume (H := GMem pick) m fr r) (ResumeEnd fr r) := by
  unfold fnResume
  refine Yields.bind_any fun _ => Yields.bind_any fun fn => ?_
  dsimp only
  refine Yields.ite' (fun _ => Yields.bind_any fun _ => ?_) (fun _ => ?_)
  all_goals
    split
    · refine Yields.bind_any fun w => ?_
      split
      · rename_i hk
        exact Yields.pure' (.inl ⟨_, rfl, rfl, .inl ⟨hk, rfl, rfl⟩, fun _ => .inl ⟨hk, rfl, rfl⟩⟩)
      · rename_i n u hk
        exact Yields.bind (takeJump_ctl fn fr _ _ _ n) fun _ ⟨f', h, h1, h2, h3⟩ =>
          Yields.pure' (.inl ⟨f', h ▸ rfl, h1, .inr ⟨n, u, hk, .inl h2, h3⟩,
            fun _ => .inr ⟨n, u, hk, h2, h3⟩⟩)
    · rename_i e
      refine Yields.ite' (fun _ => Yields.bind_any fun _ => ?_) (fun _ => ?_)
      all_goals
        refine Yields.bind_any fun _ => ?_
        refine Yields.bind (padFor_yields fn fr.k e) fun pad hpad => Yields.bind_any fun _ => ?_
        split
        · rename_i j e'
          obtain ⟨n, hk⟩ := hpad j e' rfl
          exact Yields.bind (takeJump_ctl fn fr _ _ _ j) fun _ ⟨f', h, h1, h2, h3⟩ =>
            Yields.pure' (.inl ⟨f', h ▸ rfl, h1, .inr ⟨n, j, hk, .inr h2, h3⟩,
              fun ⟨_, hv⟩ => by cases hv⟩)
        · ysteps
          all_goals exact .inr ⟨e, rfl, rfl⟩

/-- **A machine step at a return into a function frame** resumes it (`ResumeEnd`). -/
theorem mstep_ret_fn_yields {w : Who} (fr : FnFrame) (r : Ret) (st : List CallFrame) :
    Yields (mstep (sem (H := GMem pick) {} m) (.ret r (.fn fr :: st))) fun x =>
      ∃ y, x = retK st y ∧ ResumeEnd fr r y := by
  rw [mstep_ret_cons]
  exact Yields.map (fnResume_yields fr r) fun y hy => ⟨y, rfl, hy⟩

end Frames

section Kinds
variable {pick : Pick} {m : Module} {i : Tid} {st₀ : StG (GMem pick)} {st : List CallFrame}

/-- **The entry of a defined function** `f`: its frame at the entry block, above `st`. -/
theorem ctl_enter_fn {ct : CallTarget} {f : FnId} (hsp : m.spawns = true) (hc : ct.code = .fn f) :
    StepCtlN pick m i (.mach (.call ct st)) st₀ fun nx =>
      ∃ fr, nx = .cont (.mach (.exec (.fn fr) st)) ∧ fr.fn = f ∧ fr.blk = 0 ∧ fr.pc = 0 :=
  stepCtlN_mach hsp rfl (fun _ => mstep_call_ctlS {} m st hc) fun nx h => by
    rcases h with ⟨s', rfl, fr, h, h1, h2, h3⟩ | ⟨r, _, _, fr, h, _⟩
    · cases h; exact ⟨fr, rfl, h1, h2, h3⟩
    · cases h

/-- **The entry of a declaration** `d`: its environment frame, not started, with the call's
arguments, above `st`. -/
theorem ctl_enter_decl {ct : CallTarget} {d : DeclId} (hsp : m.spawns = true) (hc : ct.code = .decl d) :
    StepCtlN pick m i (.mach (.call ct st)) st₀ fun nx =>
      ∃ e, nx = .cont (.mach (.exec (.env e) st)) ∧ e.decl = d ∧ e.args = ct.args ∧
        e.started = false ∧ e.exit = none := by
  refine stepCtlN_mach hsp rfl (P := fun x => ∃ e, x = .inl (.exec (.env e) st) ∧ e.decl = d ∧
    e.args = ct.args ∧ e.started = false ∧ e.exit = none) (fun _ => ?_) fun nx h => ?_
  · rw [mstep_call]
    exact Yields.map (init_decl_yields hc) fun _ ⟨e, h, h1, h2, h3, h4⟩ => ⟨e, h ▸ rfl, h1, h2, h3, h4⟩
  · rcases h with ⟨s', rfl, e, h, h1, h2, h3, h4⟩ | ⟨r, _, _, e, h, _⟩
    · cases h; exact ⟨e, rfl, h1, h2, h3, h4⟩
    · cases h

/-- **A value returned into a function frame**: the caller resumed in its own function, past its
call (`RetK.inst`) or at its `invoke`'s normal target. The returned `r` is a value, `.ret v`: with
`r = .unwind e`, a frame suspended at a `call` (`RetK.inst`, no pad) unwinds past itself to
`.ret (.unwind e) st`, and an `invoke` whose pad catches resumes at the unwind target;
`ctl_resume_any` covers every `r`. -/
theorem ctl_resume {v : Val} {fr : FnFrame} (hsp : m.spawns = true) :
    StepCtlN pick m i (.mach (.ret (.ret v) (.fn fr :: st))) st₀ fun nx =>
      ∃ fr', nx = .cont (.mach (.exec (.fn fr') st)) ∧ fr'.fn = fr.fn ∧
        ((fr.k = .inst ∧ fr'.blk = fr.blk ∧ fr'.pc = fr.pc + 1) ∨
          (∃ n u, fr.k = .invoke n u ∧ fr'.blk = n.target ∧ fr'.pc = 0)) :=
  stepCtlN_mach hsp rfl (fun _ => mstep_ret_fn_yields fr _ st) fun nx h => by
    rcases h with ⟨s', rfl, y, hx, hy⟩ | ⟨r', _, _, y, hx, hy⟩
    · rcases hy with ⟨fr', rfl, h1, -, h2⟩ | ⟨e, he, rfl⟩
      · simp only [retK, Sum.inl.injEq] at hx; subst hx; exact ⟨fr', rfl, h1, h2 ⟨v, rfl⟩⟩
      · cases he
    · rcases y with y | y <;> simp [retK] at hx

/-- **Any return into a function frame**: the caller resumed in its own function, past its call,
at its `invoke`'s normal target or its pad; or, unwinding, the return passed below. -/
theorem ctl_resume_any {r : Ret} {fr : FnFrame} (hsp : m.spawns = true) :
    StepCtlN pick m i (.mach (.ret r (.fn fr :: st))) st₀ fun nx =>
      (∃ fr', nx = .cont (.mach (.exec (.fn fr') st)) ∧ fr'.fn = fr.fn ∧
        ((fr.k = .inst ∧ fr'.blk = fr.blk ∧ fr'.pc = fr.pc + 1) ∨
          (∃ n u, fr.k = .invoke n u ∧ (fr'.blk = n.target ∨ fr'.blk = u.target) ∧ fr'.pc = 0)) ∧
        ((∃ v, r = .ret v) → ((fr.k = .inst ∧ fr'.blk = fr.blk ∧ fr'.pc = fr.pc + 1) ∨
          (∃ n u, fr.k = .invoke n u ∧ fr'.blk = n.target ∧ fr'.pc = 0)))) ∨
      (∃ e, r = .unwind e ∧ nx = .cont (.mach (.ret r st))) :=
  stepCtlN_mach hsp rfl (fun _ => mstep_ret_fn_yields fr _ st) fun nx h => by
    rcases h with ⟨s', rfl, y, hx, hy⟩ | ⟨r', _, _, y, hx, hy⟩
    · rcases hy with ⟨fr', rfl, h1, h2, h3⟩ | ⟨e, he, rfl⟩
      · simp only [retK, Sum.inl.injEq] at hx; subst hx; exact .inl ⟨fr', rfl, h1, h2, h3⟩
      · simp only [retK, Sum.inl.injEq] at hx; subst hx; subst he; exact .inr ⟨e, rfl, rfl⟩
    · rcases y with y | y <;> simp [retK] at hx

/-- **The machine's end**: a thread other than the root finishes; the root's end ends the process
(no step that goes on). -/
theorem ctl_end {r : Ret} (hsp : m.spawns = true) :
    StepCtlN pick m i (.mach (.ret r [])) st₀ fun nx => i ≠ Tid.root ∧ nx = .done r :=
  stepCtlN_mach hsp rfl (P := fun x => x = .inr r)
    (fun _ => by rw [mstep_ret_nil]; exact Yields.pure' rfl) fun nx h => by
      rcases h with ⟨s', _, h⟩ | ⟨r', rfl, hi, h⟩
      · cases h
      · cases h; exact ⟨hi, rfl⟩

end Kinds


/-! ## A function frame's step, calls of declarations included -/

section Exec
variable {pick : Pick} {m : Module}

/-- **A declaration named directly resolves to its code**, or to a refusal. -/
theorem resolve_external {w : Who} (ρ : Env) (c : Call) (d : DeclId) :
    Yields (Callee.resolve (H := GMem pick) m ρ c (.external d))
      (fun r => r = Sum.inl (.decl d) ∨ ∃ why, r = Sum.inr why) := by
  unfold Callee.resolve
  dsimp only
  refine Yields.bind (Q := (· = Sum.inl (Code.decl d))) (Yields.pure' rfl) fun code hc => ?_
  subst hc
  ysteps
  all_goals first | exact Or.inl rfl | exact Or.inr ⟨_, rfl⟩

/-- **A call of a declaration named directly starts a call of that declaration**. -/
theorem beginCall_external {w : Who} (fn : Func) (ρ : Env) {c : Call} {d : DeclId}
    (hc : c.callee = .external d) :
    Yields (beginCall (H := GMem pick) {} m fn ρ c) (fun r => ∃ t, r = .inl t ∧ t.code = .decl d) := by
  unfold beginCall
  simp only [hc]
  repeat' (first
    | exact Yields.throw'
    | (refine Yields.bind (resolve_external _ _ _) fun _ h => ?_; rcases h with rfl | ⟨_, rfl⟩)
    | refine Yields.bind_any fun _ => ?_
    | refine Yields.pure' ?_
    | refine Yields.ite' (fun _ => ?_) (fun _ => ?_)
    | refine Yields.dite' (fun _ => ?_) (fun _ => ?_)
    | (dsimp only; done)
    | split)
  all_goals exact ⟨_, rfl, rfl⟩

/-- **The call target a call starts names the call's direct callee.** -/
theorem beginCall_tgt {w : Who} (fn : Func) (ρ : Env) (c : Call) :
    Yields (beginCall (H := GMem pick) {} m fn ρ c) fun r => ∀ t, r = .inl t →
      (∀ g, c.callee = .defined g → t.code = .fn g) ∧ (∀ d, c.callee = .external d → t.code = .decl d) := by
  cases hc : c.callee with
  | intrinsic x =>
    exact (beginCall_intrinsic {} m fn ρ hc).mono fun _ ⟨v, h⟩ t ht => by subst h; cases ht
  | defined g =>
    exact (beginCall_defined {} m fn ρ hc).mono fun _ ⟨t', h, h'⟩ t ht => by
      subst h; cases ht; exact ⟨fun g' hg => (by cases hg; exact h'), fun _ hd => (by cases hd)⟩
  | external d =>
    exact (beginCall_external fn ρ hc).mono fun _ ⟨t', h, h'⟩ t ht => by
      subst h; cases ht; exact ⟨fun _ hg => (by cases hg), fun d' hd => (by cases hd; exact h')⟩
  | indirect p =>
    exact fun _ _ _ _ _ _ _ _ => ⟨fun _ hg => (by cases hg), fun _ hd => (by cases hd)⟩

/-- **Where a frame step of a frame `fr` in block `b` goes**, at any call: to the next instruction
of the block, or at the terminator to the entry of a block it jumps to; out of the frame at a `ret`
or a `resume`; or, at a call that pushes a frame (a `call` or an `invoke`), the frame suspends
there, its place kept, and the call of the callee comes next. -/
def FnCtlK (b : Block) (fr : FnFrame) : StepRes → Prop
  | .inl (.fn f') => f'.fn = fr.fn ∧
      ((∃ i, b.insts[fr.pc]? = some i ∧ f'.blk = fr.blk ∧ f'.pc = fr.pc + 1) ∨
        (b.insts[fr.pc]? = none ∧ f'.pc = 0 ∧ ∃ j ∈ b.term.jumps, f'.blk = j.target))
  | .inr (.inl _) => b.insts[fr.pc]? = none ∧ ((∃ o, b.term = .ret o) ∨ ∃ e, b.term = .resume e)
  | .inr (.inr (t, .fn fr')) => fr'.fn = fr.fn ∧ fr'.blk = fr.blk ∧ fr'.pc = fr.pc ∧
      ∃ c, (b.insts[fr.pc]? = some (.call c) ∨ (b.insts[fr.pc]? = none ∧ ∃ n u, b.term = .invoke c n u)) ∧
        (∀ g, c.callee = .defined g → t.code = .fn g) ∧ (∀ d, c.callee = .external d → t.code = .decl d)
  | _ => False

/-- **A frame step of any module** goes where `FnCtlK` says. -/
theorem fnStep_ctlK {w : Who} (fr : FnFrame) :
    Yields (fnStep (H := GMem pick) {} m fr) fun r => ∃ fn b, m.funcs[fr.fn]? = some fn ∧
      fn.blocks[fr.blk]? = some b ∧ FnCtlK b fr r := by
  unfold fnStep
  refine Yields.bind (func?_yields m fr.fn) fun fn hf => ?_
  refine Yields.bind (block?_yields fn fr.blk) fun b hb => ?_
  refine Yields.mono (P := FnCtlK b fr) ?_ fun r hr => ⟨fn, b, hf, hb, hr⟩
  split
  · rename_i c hc
    refine Yields.bind (beginCall_tgt fn _ c) fun r hr => ?_
    rcases r with tgt | v
    · obtain ⟨h1, h2⟩ := hr tgt rfl
      try dsimp only
      ysteps
      all_goals exact ⟨rfl, rfl, rfl, c, .inl hc, h1, h2⟩
    · exact Yields.pure' ⟨rfl, .inl ⟨_, hc, rfl, rfl⟩⟩
  · rename_i hc
    exact Yields.bind_any fun _ => Yields.pure' ⟨rfl, .inl ⟨_, hc, rfl, rfl⟩⟩
  · rename_i i hnc _ hi
    exact Yields.bind_any fun _ => Yields.bind_any fun _ => Yields.bind_any fun _ =>
      Yields.bind_any fun _ => Yields.bind_any fun _ =>
      Yields.pure' ⟨rfl, .inl ⟨i, hi, rfl, rfl⟩⟩
  · rename_i hn
    have hj : ∀ j ∈ b.term.jumps, ∀ ρ v p,
        Yields (takeJump (H := GMem pick) fn fr ρ v p j >>= fun x => pure (.inl x)) (FnCtlK b fr) :=
      fun j hj ρ v p => Yields.bind (takeJump_ctl fn fr ρ v p j) fun _ ⟨f', h, h1, h2, h3⟩ =>
        Yields.pure' (h ▸ ⟨h1, .inr ⟨hn, h3, j, hj, h2⟩⟩)
    have hret : ∀ ρ r, ((∃ o, b.term = .ret o) ∨ ∃ e, b.term = .resume e) →
        Yields (leave (H := GMem pick) fn ρ r) (FnCtlK b fr) :=
      fun ρ r ht => (leave_ret fn ρ r).mono fun _ h => by subst h; exact ⟨hn, ht⟩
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
    · rename_i ht; exact hret _ _ (.inl ⟨_, ht⟩)
    · rename_i o ht
      exact Yields.bind_any fun _ => Yields.bind_any fun _ => hret _ _ (.inl ⟨_, ht⟩)
    · exact Yields.throw'
    · rename_i e ht
      exact Yields.bind_any fun _ => Yields.bind_any fun _ => hret _ _ (.inr ⟨_, ht⟩)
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
      · refine Yields.bind_any fun _ => ?_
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
      refine Yields.bind (beginCall_tgt fn _ c) fun r hr => ?_
      rcases r with tgt | v
      · obtain ⟨h1, h2⟩ := hr tgt rfl
        try dsimp only
        ysteps
        all_goals exact ⟨rfl, rfl, rfl, c, .inr ⟨hn, normal, unwind, ht⟩, h1, h2⟩
      · exact hj normal (by simp [ht, Term.jumps]) _ _ _

/-- **A machine step of a function frame**, above any stack: `FnCtlK`'s step, the stack rearranged
by `execK`. -/
theorem mstep_exec_ctlK {w : Who} (fr : FnFrame) (st : List CallFrame) :
    Yields (mstep (sem (H := GMem pick) {} m) (.exec (.fn fr) st)) fun y =>
      ∃ r, (∃ fn b, m.funcs[fr.fn]? = some fn ∧ fn.blocks[fr.blk]? = some b ∧ FnCtlK b fr r) ∧
        y = execK st r := by
  rw [mstep_exec]
  exact Yields.map (fnStep_ctlK fr) fun r hr => ⟨r, hr, rfl⟩

end Exec

/-- **Where a function frame's step goes**: its next point; or suspended at its call (same function
and point) with the callee as the call's target; or its return, at a `ret` or a `resume`
terminator. -/
def FnNextC {pick : Pick} (m : Module) (fr : FnFrame) (st : List CallFrame) : NxC pick → Prop :=
  fun nx =>
  (∃ fr', nx = .cont (.mach (.exec (.fn fr') st)) ∧ PcNext m fr fr') ∨
  (∃ ct fr' c, nx = .cont (.mach (.call ct (.fn fr' :: st))) ∧ fr'.fn = fr.fn ∧ fr'.blk = fr.blk ∧
    fr'.pc = fr.pc ∧ CallAt m fr c ∧
    (∀ g, c.callee = .defined g → ct.code = .fn g) ∧
    (∀ d, c.callee = .external d → ct.code = .decl d)) ∨
  (∃ r, nx = .cont (.mach (.ret r st)) ∧ ((∃ o, TermAt m fr (.ret o)) ∨ ∃ e, TermAt m fr (.resume e)))

section Kinds2
variable {pick : Pick} {m : Module} {i : Tid} {st₀ : StG (GMem pick)} {st : List CallFrame}

/-- **A function frame's step** (`FnNextC`; no condition on the module's calls). Two points shape
the statement:
* a `resume` terminator returns `.ret (.unwind e) st` once `Eh.checkResume` finds the exception
  in the heap (a state the quantified `st₀` and shared part allow), so the return clause covers
  `TermAt m fr (.resume e)` as well as `TermAt m fr (.ret o)`;
* it says nothing of the `pthread_create` argument `ct.args[2]? = some (.ptr (.val q))`: the
  argument passes `checkArg`, whose `ValMd.applyLeaf` makes a pointer poison under a call-site
  `align N` it does not meet, or when its block's address is not fixed in the heap's view
  (`p.addrF k = none`), and a `byval` makes it a fresh copy (`makeCopies`); each run ends `.ok`
  suspended at the call. A form ("every non-poison `.ptr (.val q)` passed is `h`'s address", under
  no `byval`) needs the address table framed through `Opd.eval`/`checkArg` of the earlier
  arguments, which the package does not have. -/
theorem ctl_exec {fr : FnFrame} (hsp : m.spawns = true) :
    StepCtlN pick m i (.mach (.exec (.fn fr) st)) st₀ (FnNextC m fr st) :=
  stepCtlN_mach hsp rfl (fun _ => mstep_exec_ctlK fr st) fun nx h => by
    rcases h with ⟨s', rfl, r, ⟨fn, b, hf, hb, hr⟩, hx⟩ | ⟨r', _, _, r, -, hx⟩
    · rcases r with (f' | e) | (r' | ⟨t, f' | e⟩)
      · simp only [execK, Sum.inl.injEq] at hx; subst hx
        obtain ⟨h1, h2⟩ := hr
        refine .inl ⟨f', rfl, h1, fn, b, hf, hb, ?_⟩
        rcases h2 with ⟨i, hi, h3, h4⟩ | ⟨hn, h3, j, hj, h4⟩
        · exact .inl ⟨h3, h4, (List.getElem?_eq_some_iff.mp hi).1⟩
        · refine .inr ⟨h3, ?_⟩
          simp only [Func.succs, hb, Option.map_some, Option.getD_some, List.mem_map]
          exact ⟨j, hj, h4.symm⟩
      · exact hr.elim
      · simp only [execK, Sum.inl.injEq] at hx; subst hx
        obtain ⟨hn, ht⟩ := hr
        refine .inr (.inr ⟨r', rfl, ?_⟩)
        rcases ht with ⟨o, ht⟩ | ⟨e, ht⟩
        · exact .inl ⟨o, fn, b, hf, hb, hn, ht⟩
        · exact .inr ⟨e, fn, b, hf, hb, hn, ht⟩
      · simp only [execK, Sum.inl.injEq] at hx; subst hx
        obtain ⟨h1, h2, h3, c, hc, h4, h5⟩ := hr
        refine .inr (.inl ⟨t, f', c, rfl, h1, h2, h3, ?_, h4, h5⟩)
        rcases hc with hc | ⟨hn, n, u, ht⟩
        · exact .inl ⟨fn, b, hf, hb, hc⟩
        · exact .inr ⟨n, u, fn, b, hf, hb, hn, ht⟩
      · exact hr.elim
    · rcases r with (f' | e) | (r' | ⟨t, f' | e⟩) <;> simp [execK] at hx

end Kinds2

/-! ## Thread library, environment frames, the set-up, the wake-up -/

/-! ## The bridge: a fact about every value `tstepT` returns -/

theorem rets_mono {ε σ E α : Type} {x : SemM ε σ E α} {P Q : α → Prop} (h : Rets P x)
    (hpq : ∀ a, P a → Q a) : Rets Q x :=
  fun o s l a s₁ hr => hpq a (h o s l a s₁ hr)

/-- Steps through a `do` block whose every value satisfies the goal's predicate. -/
local macro "rets_steps" : tactic => `(tactic| repeat' (first
  | exact Rets.throw _
  | refine Rets.bind fun _ => ?_
  | refine Rets.pure ?_
  | split
  | dsimp only))

/-! ## Runs with their states: a Hoare triple on the ends without a fault -/

/-- **Every run of `x` from a state `P` admits that ends without a fault ends with a value and a
state `Q` admits.** -/
def HT {ε σ E α : Type} (P : σ → Prop) (x : SemM ε σ E α) (Q : α → σ → Prop) : Prop :=
  ∀ o s l a s₁, P s → x.run o s = .ret l (.ok a, s₁) → Q a s₁

namespace HT
variable {ε σ E α β : Type} {P : σ → Prop}

theorem bind {x : SemM ε σ E α} {f : α → SemM ε σ E β} {Q : α → σ → Prop} {R : β → σ → Prop}
    (hx : HT P x Q) (hf : ∀ a, HT (Q a) (f a) R) : HT P (x >>= f) R := by
  intro o s l b s₂ hp h
  rw [SemM.run_bind] at h
  cases hxr : x.run o s with
  | div d => rw [hxr] at h; cases h
  | ret l₁ p =>
    obtain ⟨r₁, s₁⟩ := p
    rw [hxr] at h
    cases r₁ with
    | error e => simp only [T.ret_bind] at h; cases h
    | ok a =>
      simp only [T.ret_bind] at h
      obtain ⟨l₂, h₂, -⟩ := T.prepend_eq_ret h
      exact hf a o s₁ l₂ b s₂ (hx o s l₁ a s₁ hp hxr) h₂

theorem bind_inv {x : SemM ε σ E α} {f : α → SemM ε σ E β} {R : β → σ → Prop}
    (hx : HT P x fun _ => P) (hf : ∀ a, HT P (f a) R) : HT P (x >>= f) R :=
  bind hx hf

theorem any {x : SemM ε σ E α} : HT P x fun _ _ => True := fun _ _ _ _ _ _ _ => trivial

theorem pure' {a : α} {Q : α → σ → Prop} (h : ∀ s, P s → Q a s) : HT P (pure a : SemM ε σ E α) Q :=
  fun _ s _ _ _ hp hr => by cases hr; exact h s hp

theorem throw' {e : ε} {Q : α → σ → Prop} : HT P (throw e : SemM ε σ E α) Q :=
  fun _ _ _ _ _ _ hr => by cases hr

theorem get' : HT P (get : SemM ε σ E σ) fun a s => P s ∧ s = a :=
  fun _ s _ _ _ hp hr => by cases hr; exact ⟨hp, rfl⟩

theorem get_bind {f : σ → SemM ε σ E β} {R : β → σ → Prop}
    (hf : ∀ s, P s → HT (fun s' => P s' ∧ s' = s) (f s) R) : HT P (get >>= f) R :=
  bind get' fun a o s l b s₁ hp hr => hf a (hp.2 ▸ hp.1) o s l b s₁ hp hr

theorem get_bind_inv {f : σ → SemM ε σ E β} {R : β → σ → Prop}
    (hf : ∀ s, P s → HT P (f s) R) : HT P (get >>= f) R :=
  get_bind fun s hs o s' l b s₁ hp hr => hf s hs o s' l b s₁ hp.1 hr

theorem zeta {γ : Type} {J : γ} {B : γ → SemM ε σ E α} {Q : α → σ → Prop} (h : HT P (B J) Q) :
    HT P (have jp := J; B jp) Q := h

theorem ite' {c : Prop} {_ : Decidable c} {a b : SemM ε σ E α} {Q : α → σ → Prop}
    (ha : c → HT P a Q) (hb : ¬ c → HT P b Q) : HT P (if c then a else b) Q := by
  by_cases h : c
  · simp only [h, ↓reduceIte]; exact ha h
  · simp only [h, ↓reduceIte]; exact hb h

theorem pre {P' : σ → Prop} {x : SemM ε σ E α} {Q : α → σ → Prop} (h : HT P' x Q)
    (hp : ∀ s, P s → P' s) : HT P x Q :=
  fun o s l a s₁ hs hr => h o s l a s₁ (hp s hs) hr

theorem of_rets {x : SemM ε σ E α} {Q : α → Prop} (h : Rets Q x) : HT P x fun a _ => Q a :=
  fun o s l a s₁ _ hr => h o s l a s₁ hr

theorem of_rets_pre {c : Prop} {x : SemM ε σ E α} {Q : α → Prop} (h : c → Rets Q x) :
    HT (fun _ => c) x fun a _ => Q a :=
  fun o s l a s₁ hc hr => h hc o s l a s₁ hr

theorem of_false {x : SemM ε σ E α} {Q : α → σ → Prop} : HT (fun _ => False) x Q :=
  fun _ _ _ _ _ h _ => h.elim

theorem modify' {g : σ → σ} : HT P (modify g : SemM ε σ E PUnit) fun _ s => ∃ s₀, P s₀ ∧ s = g s₀ :=
  fun _ s _ _ _ hp hr => by cases hr; exact ⟨s, hp, rfl⟩

end HT

open Lean Elab Tactic Meta in
/-- Unfold the `have` (a `do` block's join point) at the head of an `HT` goal's computation. -/
elab "ht_zeta" : tactic => do
  let g ← getMainGoal
  g.withContext do
    let t ← instantiateMVars (← g.getType)
    unless t.isAppOfArity ``HT 7 do throwError "ht_zeta: not an HT goal"
    let args := t.getAppArgs
    match args[5]! with
    | .letE _ _ v b _ =>
      let t' := mkAppN t.getAppFn (args.set! 5 (b.instantiate1 v))
      let g' ← mkFreshExprSyntheticOpaqueMVar t' (← g.getTag)
      g.assign g'
      replaceMainGoal [g'.mvarId!]
    | _ => throwError "ht_zeta: no have"

/-- Steps through a `do` block that keeps the precondition: throws, reads of the state, binds whose
first part keeps it, branches, and the final `pure`, leaving the postcondition on each value. -/
local macro "ht_inv" : tactic => `(tactic| repeat' (first
  | exact HT.throw'
  | exact HT.pure' fun _ h => h
  | refine HT.get_bind_inv fun _ _ => ?_
  | refine HT.bind_inv ?_ fun _ => ?_
  | refine HT.pure' fun _ _ => ?_
  | ht_zeta
  | refine HT.ite' (fun _ => ?_) (fun _ => ?_)
  | split
  | dsimp (config := { zeta := false }) only))

section Bridge
variable {pick : Pick} {m : Module} {i : Tid}

theorem rets_raiseDeferred [Who] {α : Type} (v : α) :
    Rets (· = v) (raiseDeferred (H := GMem pick) v) := by
  unfold raiseDeferred fnNofreeAfter
  refine Rets.bind fun s => ?_
  split
  · exact Rets.throw _
  · exact Rets.pure rfl

theorem pg_step (hsp : m.spawns = true) (c : TCtlG (GMem pick)) :
    (Pg pick m).step i c =
      (haveI : Who := Who.ofTid i; tstepT (H := GMem pick) {} m i c >>= raiseDeferred) := by
  show tstep (H := GMem pick) {} m i c = _
  rw [tstep]
  simp only [hsp, ↓reduceIte]

/-- **The bridge**: a fact about every value of `tstepT` is one about every end of the step. -/
theorem stepCtlN_of {c : TCtlG (GMem pick)} {st₀ : StG (GMem pick)} {Q : NxC pick → Prop}
    (hsp : m.spawns = true)
    (h : Rets Q (haveI : Who := Who.ofTid i; tstepT (H := GMem pick) {} m i c)) :
    StepCtlN pick m i c st₀ Q := by
  intro o x l nx s₁ hr
  rw [pg_step hsp] at hr
  letI : Who := Who.ofTid i
  exact Rets.bind_of h (fun a ha => rets_mono (rets_raiseDeferred (pick := pick) a)
    fun b (hb : b = a) => hb ▸ ha) o _ l nx s₁ hr

/-- **A machine step away from the thread library**: what `mstep` returns, read by `tstepT`. -/
theorem rets_tstepT_mach [Who] {s : MState CallTarget CallFrame Ret} {Q : NxC pick → Prop}
    {P : MState CallTarget CallFrame Ret ⊕ Ret → Prop}
    (hn : threadCallAt? m s = none) (h : Rets P (mstep (sem (H := GMem pick) {} m) s))
    (hP : ∀ s', P (.inl s') → Q (.cont (.mach s'))) (hP' : ∀ r, ¬ P (.inr r)) :
    Rets Q (tstepT (H := GMem pick) {} m i (.mach s)) := by
  unfold tstepT
  refine Rets.bind fun _ => ?_
  dsimp only
  rw [hn]
  dsimp only
  refine Rets.bind_of (Q := P) ?_ fun x hx => ?_
  · unfold machStep
    refine Rets.bind fun _ => Rets.bind_of h fun x hx => ?_
    rets_steps
    all_goals exact hx
  · cases x with
    | inl s' => exact Rets.pure (hP s' hx)
    | inr r => exact absurd hx (hP' r)

theorem ht_raiseDeferred [Who] {α : Type} (v : α) {Q : α → StG (GMem pick) → Prop} :
    HT (Q v) (raiseDeferred (H := GMem pick) v) Q := by
  unfold raiseDeferred fnNofreeAfter
  refine HT.get_bind fun s _ => ?_
  split
  · exact HT.throw'
  · exact HT.pure' fun _ h => h.1

/-- **The bridge with the end's state**: a fact about every value of `tstepT` and the state it
leaves is one about every end of the step. -/
theorem stepCtl_of {c : TCtlG (GMem pick)} {st₀ : StG (GMem pick)}
    {Q : NxC pick → StG (GMem pick) → Prop} (hsp : m.spawns = true)
    (h : HT (fun _ => True) (haveI : Who := Who.ofTid i; tstepT (H := GMem pick) {} m i c) Q) :
    StepCtl pick m i c st₀ Q := by
  intro o x l nx s₁ hr
  rw [pg_step hsp] at hr
  letI : Who := Who.ofTid i
  exact HT.bind h (fun a => ht_raiseDeferred (pick := pick) a) o _ l nx s₁ trivial hr

end Bridge

/-! ## `pthread_create`'s step, by its outcomes -/

section Create
variable {H : Type} [LShared H] [Who] {m : Module} {t : Tid} {dc : Decl} {e : EnvFrame}
  {st : List CallFrame}

/-- **`pthread_create`'s look at the single-thread flag, without the flag** (`hns`): it finds none
and leaves the state as it was. -/
theorem ht_singleFirst {P : StG H → Prop} (hns : m.noSingleFlag = true) :
    HT P (singleFirst? (H := H) m) fun r s => r = none ∧ P s := by
  rw [← bind_pure (singleFirst? (H := H) m), Module.singleFirst_bind hns]
  exact HT.pure' fun _ h => ⟨rfl, h⟩

/-- **`pthread_create`'s step as a triple**, from triples of its parts: the arguments' checks
(`hpre`), the look at the single-thread flag (`hsf`) and, where it found one, its clearing, after
which the step runs again from its frame (`hsc`), the oracle's choice (`hch`), a failure's checks,
after which the call answers `failed` (`hfail`), and a success's checks on the four arguments
(`hok`), whose code the child calls with the fourth argument, in the child of the state they end
in with `spawned` set: on an empty stack, or after a set-up of its own where the state has an
`errno` object (`.init`). Arguments of another number end in a fault, which a triple does not
see. -/
theorem ht_threadCall_create {P : StG H → Prop} {R C : List Val → StG H → Prop}
    {S : List Val → Option Ptr → StG H → Prop}
    {Q : Next (StG H) (LShared.Sh H) (TCtlG H) Ret → StG H → Prop}
    (hpre : HT P (threadPrelude (H := H) .create e dc) R)
    (hsf : ∀ args, HT (R args) (singleFirst? (H := H) m) (S args))
    (hsc : ∀ args p, HT (S args (some p))
      (singleClear (H := H) { e with args, started := true } dc p)
        fun _ => Q (.cont (.mach (.exec (.env e) st))))
    (hch : ∀ args, HT (S args none) (chooseInt : MG H Nat) fun _ => C args)
    (hfail : ∀ args an,
      HT (C args) (createFailChecks (H := H) { e with args, started := true } dc args an)
        fun _ => Q (.cont (.answer .failed { e with args, started := true } st)))
    (hok : ∀ a0 a1 a2 a3 an, HT (C [a0, a1, a2, a3])
      (createChecks (H := H) m { e with args := [a0, a1, a2, a3], started := true } dc
        [a0, a1, a2, a3] an a2)
      fun code s => Q (.spawn (if s.addrs.errno.isSome
            then .init (pure { code, args := [a3], argTys := [.ptr] })
            else .mach (.call { code, args := [a3], argTys := [.ptr] } []))
          (StG.child { s with spawned := true })
          fun n => .answer (.created n) { e with args := [a0, a1, a2, a3], started := true } st)
        { s with spawned := true }) :
    HT P (threadCall (H := H) m t .create dc e st) Q := by
  rw [threadCall_create]
  refine HT.bind hpre fun args => ?_
  rcases args with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, rest⟩⟩⟩⟩⟩ <;> dsimp only
  all_goals try exact HT.throw'
  refine HT.bind (hsf _) fun r => ?_
  rcases r with _ | p <;> dsimp only
  · refine HT.bind (hch _) fun c => ?_
    split
    · exact HT.bind (hfail _ _) fun _ => HT.pure' fun _ h => h
    · refine HT.bind (hok a0 a1 a2 a3 _) fun code => ?_
      refine HT.bind HT.modify' fun _ => ?_
      refine HT.get_bind fun s _ => HT.pure' fun s' hs' => ?_
      obtain ⟨⟨s0, h, rfl⟩, rfl⟩ := hs'
      exact h
  · exact HT.bind (hsc _ _) fun _ => HT.pure' fun _ h => h

/-- **`pthread_create`'s step keeps what its parts keep**: the arguments' checks, the look at the
single-thread flag and its clearing, the oracle's choice, both checks, and the mark that the
process spawned. -/
theorem fixes_threadCall_create {β : Type} {F : StG H → β}
    (hpre : Fixes F (threadPrelude (H := H) .create e dc))
    (hsf : Fixes F (singleFirst? (H := H) m)) (hsc : ∀ e' p, Fixes F (singleClear (H := H) e' dc p))
    (hch : Fixes F (chooseInt : MG H Nat))
    (hfail : ∀ e' args an, Fixes F (createFailChecks (H := H) e' dc args an))
    (hok : ∀ e' args an start, Fixes F (createChecks (H := H) m e' dc args an start))
    (hsp : ∀ s : StG H, F { s with spawned := true } = F s) :
    Fixes F (threadCall (H := H) m t .create dc e st) := by
  rw [threadCall_create]
  refine Fixes.bind hpre fun args => ?_
  rcases args with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, rest⟩⟩⟩⟩⟩ <;> dsimp only
  all_goals try exact Fixes.throw' _
  refine Fixes.bind hsf fun r => ?_
  rcases r with _ | p <;> dsimp only
  · refine Fixes.bind hch fun c => ?_
    split
    · exact Fixes.bind (hfail _ _ _) fun _ => Fixes.pure' _
    · exact Fixes.bind (hok _ _ _ _) fun _ => Fixes.bind (Fixes.modify' hsp) fun _ =>
        Fixes.bind Fixes.get' fun _ => Fixes.pure' _
  · exact Fixes.bind (hsc _ _) fun _ => Fixes.pure' _

/-- **`pthread_create`'s step keeps what its parts keep, in a module without the single-thread
flag** (`Module.noSingleFlag`): the look at the flag finds none (`Module.singleFirst_bind`), so
the clearing, whose activation stays open when its store faults, never runs. -/
theorem fixes_threadCall_createN {β : Type} {F : StG H → β} (hns : m.noSingleFlag = true)
    (hpre : Fixes F (threadPrelude (H := H) .create e dc))
    (hch : Fixes F (chooseInt : MG H Nat))
    (hfail : ∀ e' args an, Fixes F (createFailChecks (H := H) e' dc args an))
    (hok : ∀ e' args an start, Fixes F (createChecks (H := H) m e' dc args an start))
    (hsp : ∀ s : StG H, F { s with spawned := true } = F s) :
    Fixes F (threadCall (H := H) m t .create dc e st) := by
  rw [threadCall_create]
  refine Fixes.bind hpre fun args => ?_
  rcases args with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, rest⟩⟩⟩⟩⟩ <;> dsimp only
  all_goals try exact Fixes.throw' _
  rw [Module.singleFirst_bind hns]
  refine Fixes.bind hch fun c => ?_
  split
  · exact Fixes.bind (hfail _ _ _) fun _ => Fixes.pure' _
  · exact Fixes.bind (hok _ _ _ _) fun _ => Fixes.bind (Fixes.modify' hsp) fun _ =>
      Fixes.bind Fixes.get' fun _ => Fixes.pure' _

end Create

section Kinds
variable {pick : Pick} {m : Module} {i : Tid} {st₀ : StG (GMem pick)} {st : List CallFrame}

/-- **The set-up** goes to the entry call above the start frame, in the main thread; in another
thread (`initStep`'s other branch, which no thread of a module without the link's `errno` object
reaches), to the entry call on an empty stack. -/
theorem ctl_init {f : FnId} {args : List Val} (hsp : m.spawns = true) :
    StepCtlN pick m i (.init (entrySetup m f args)) st₀ fun nx =>
      nx = .cont (.mach (.call { code := .fn f, args } (if i = .root then rootStack else []))) := by
  refine stepCtlN_of hsp ?_
  letI : Who := Who.ofTid i
  unfold tstepT
  refine Rets.bind fun _ => ?_
  dsimp only
  rw [map_eq_pure_bind]
  refine Rets.bind_of (Q := fun c => c = .mach (.call { code := .fn f, args }
    (if i = .root then rootStack else []))) ?_ fun a ha => Rets.pure (by rw [ha])
  by_cases hi : i = .root
  · rw [initStep_eq _ hi]; unfold entrySetup
    refine Rets.bind_of (Q := fun ct => ct = { code := .fn f, args }) ?_
      fun a ha => Rets.pure (by simp only [ha, hi, ↓reduceIte])
    exact Rets.bind fun _ => Rets.pure rfl
  · rw [initStep_eq_child _ hi]; unfold entrySetup
    refine Rets.bind fun _ => Rets.bind_of (Q := fun ct => ct = { code := .fn f, args }) ?_
      fun a ha => Rets.bind fun _ => Rets.pure (by simp only [ha, hi, ↓reduceIte])
    exact Rets.bind fun _ => Rets.pure rfl

/-- **A thread-library answer** returns into the stack below the call. -/
theorem ctl_answer {a : ThreadAnswer} {e : EnvFrame} (hsp : m.spawns = true) :
    StepCtlN pick m i (.answer a e st) st₀ fun nx => ∃ v, nx = .cont (.mach (.ret (.ret v) st)) := by
  refine stepCtlN_of hsp ?_
  unfold tstepT
  refine Rets.bind fun _ => ?_
  dsimp only
  unfold answerStep
  rets_steps
  all_goals exact ⟨_, rfl⟩

/-- **`pthread_exit`**: the end. -/
theorem ctl_exit {e : EnvFrame} {dc : Decl} (hsp : m.spawns = true)
    (hf : threadCallAt? m (.exec (.env e) st) = some (.exit, dc, e, st)) :
    StepCtlN pick m i (.mach (.exec (.env e) st)) st₀ fun nx => ∃ r, nx = .done r := by
  refine stepCtlN_of hsp ?_
  unfold tstepT
  refine Rets.bind fun _ => ?_
  dsimp only
  rw [hf]
  dsimp only
  unfold threadCall
  refine Rets.bind fun args => ?_
  rcases args with _ | ⟨v, _ | ⟨v2, rest⟩⟩ <;> dsimp only
  all_goals rets_steps
  all_goals exact ⟨_, rfl⟩

/-- **`pthread_join`** at its environment frame: a block whose wake answers `joined`, from the
frame the call started (`threadCall`: its arguments checked, `started` set). -/
theorem ctl_join {e : EnvFrame} {dc : Decl} (hsp : m.spawns = true)
    (hf : threadCallAt? m (.exec (.env e) st) = some (.join, dc, e, st)) :
    StepCtlN pick m i (.mach (.exec (.env e) st)) st₀ fun nx =>
      ∃ u args, nx = .block (.join u fun r => .answer (.joined r) { e with args, started := true } st) := by
  refine stepCtlN_of hsp ?_
  unfold tstepT
  refine Rets.bind fun _ => ?_
  dsimp only
  rw [hf]
  dsimp only
  unfold threadCall
  refine Rets.bind fun args => ?_
  rcases args with _ | ⟨v, _ | ⟨v2, _ | ⟨v3, rest⟩⟩⟩ <;> dsimp only
  all_goals rets_steps
  all_goals exact ⟨_, _, rfl⟩

theorem threadFn?_of_printf {dc : Decl} (hb : dc.builtin? = some .printf) : dc.threadFn? = none := by
  have hall : ∀ tf ∈ ThreadFn.all, Libc.Fn.ofName? tf.name ≠ some .printf := by decide
  unfold Decl.threadFn? ThreadFn.ofName?
  cases h : ThreadFn.all.find? (·.name == dc.name) with
  | none => rfl
  | some tf =>
    exfalso
    have h1 : tf.name = dc.name := by simpa using List.find?_some h
    have h2 := List.mem_of_find?_eq_some h
    unfold Decl.builtin? at hb
    rw [← h1] at hb
    cases h3 : Libc.Fn.ofName? tf.name with
    | none => rw [h3] at hb; cases hb
    | some g =>
      rw [h3] at hb
      have : g = .printf := by
        simp only [Option.filter] at hb
        split at hb <;> cases hb; rfl
      subst this
      exact hall tf h2 h3

/-- **`printf`** never goes on over the guessing heap (`unsupported`), at its call (not started, not
in exit processing). -/
theorem ctl_printf {e : EnvFrame} {dc : Decl} (hsp : m.spawns = true)
    (hd : m.decls[e.decl]? = some dc) (hb : dc.builtin? = some .printf)
    (hs : e.started = false) (hx : e.exit = none) :
    StepCtlN pick m i (.mach (.exec (.env e) st)) st₀ fun _ => False := by
  refine stepCtlN_of hsp ?_
  have hn : threadCallAt? m (.exec (.env e) st) = none := by
    simp [threadCallAt?, hx, hs, hd, threadFn?_of_printf hb]
  letI : Who := Who.ofTid i
  refine rets_tstepT_mach (P := fun _ => False) hn ?_ (fun _ h => h) (fun _ h => h)
  show Rets _ (execK st <$> envStep (H := GMem pick) {} m e)
  rw [map_eq_pure_bind]
  refine Rets.bind_of (Q := fun _ => False) ?_ fun _ h => h.elim
  unfold envStep
  simp only [hx]
  refine Rets.bind_of (Q := fun d => d = dc) ?_ fun d hd' => ?_
  · unfold Module.decl?; rw [hd]; exact Rets.pure rfl
  subst hd'
  simp only [hb, hs]
  refine Rets.bind fun args => ?_
  split
  · rets_steps
  · refine Rets.bind fun s => ?_
    refine Rets.bind_of (Q := fun _ => False) ?_ fun _ h => h.elim
    unfold withLimits
    refine Rets.bind fun _ => Rets.bind fun _ => Rets.bind_of (Q := fun _ => False) ?_ fun _ h => h.elim
    unfold Libc.exec
    dsimp only
    unfold Libc.execStdio
    rcases args with _ | ⟨fmt, rest⟩ <;> dsimp only
    · exact Rets.throw _
    · simp only [wholeMem_gmem]
      exact Rets.throw _

/-- **A return into an environment frame** resumes it with its exit processing kept, except the
start frame (`exit = some .main`): a return turns it into the processing of the result's exit.
An unwinding into any environment frame is `trap` (`EnvFrame.resume`), so the second alternative is
never taken. -/
theorem ctl_resume_env {r : Ret} {e : EnvFrame} (hsp : m.spawns = true) :
    StepCtlN pick m i (.mach (.ret r (.env e :: st))) st₀ fun nx =>
      (∃ e', nx = .cont (.mach (.exec (.env e') st)) ∧ e'.decl = e.decl ∧
        (e'.exit = e.exit ∨ e.exit = some .main ∧ ∃ v, r = .ret v ∧ e'.exit = some (.ret v))) ∨
      (e.exit = some .main ∧ (∃ p, r = .unwind p) ∧ nx = .cont (.mach (.ret r st))) := by
  refine stepCtlN_of hsp ?_
  letI : Who := Who.ofTid i
  refine rets_tstepT_mach (P := fun x =>
      (∃ e', x = .inl (.exec (.env e') st) ∧ e'.decl = e.decl ∧
        (e'.exit = e.exit ∨ e.exit = some .main ∧ ∃ v, r = .ret v ∧ e'.exit = some (.ret v))) ∨
      (e.exit = some .main ∧ (∃ p, r = .unwind p) ∧ x = .inl (.ret r st))) rfl ?_ ?_ ?_
  · show Rets _ (retK st <$> EnvFrame.resume (H := GMem pick) e r)
    rw [map_eq_pure_bind]
    refine Rets.bind_of ?_ fun y hy => Rets.pure hy
    unfold EnvFrame.resume
    cases r with
    | ret v =>
      dsimp only
      split
      next h => rets_steps; exact Or.inl ⟨_, rfl, rfl, Or.inr ⟨h, v, rfl, rfl⟩⟩
      next => rets_steps; exact Or.inl ⟨e, rfl, rfl, Or.inl rfl⟩
      next => simp only [wholeMem_gmem]; rets_steps
    | unwind _ =>
      dsimp only
      split
      next => rets_steps
      next => rets_steps
  · rintro s' (⟨e', h, h1, h2⟩ | ⟨h0, h1, h⟩) <;> cases h
    · exact Or.inl ⟨e', rfl, h1, h2⟩
    · exact Or.inr ⟨h0, h1, rfl⟩
  · rintro r' (⟨e', h, -⟩ | ⟨-, -, h⟩) <;> cases h

/-- **The start frame's exit processing** (`exit = some .main`) never steps (`exitStep` refuses it:
the start frame runs only after the entry function returns, `EnvFrame.resume`), so every claim on
its ends holds. -/
theorem ctl_exitMain {e : EnvFrame} (hsp : m.spawns = true) (he : e.exit = some .main)
    (_hat : st₀.atexit.handlers = []) :
    StepCtlN pick m i (.mach (.exec (.env e) st)) st₀ fun nx =>
      ∃ e', nx = .cont (.mach (.exec (.env e') st)) ∧ e'.exit = e.exit := by
  refine stepCtlN_of hsp ?_
  have hn : threadCallAt? m (.exec (.env e) st) = none := by simp [threadCallAt?, he]
  letI : Who := Who.ofTid i
  refine rets_mono (P := fun _ => False) ?_ fun _ h => h.elim
  refine rets_tstepT_mach (P := fun _ => False) hn ?_ (fun _ h => h) (fun _ h => h)
  show Rets _ (execK st <$> envStep (H := GMem pick) {} m e)
  rw [map_eq_pure_bind]
  refine Rets.bind_of (Q := fun _ => False) ?_ fun _ h => h.elim
  unfold envStep
  simp only [he]
  unfold exitStep
  rets_steps

/-- **The code a start routine names** is the address table's at the start pointer, in the state
the read leaves. -/
theorem startCode_ht [Who] (m : Module) (start : Val) :
    HT (fun _ => True) (startCode (H := GMem pick) m start)
      (fun r s => ∀ c, r = .inl c → ∃ q, start = .ptr (.val q) ∧ s.addrs.codeAt q = some c) := by
  unfold startCode
  cases start with
  | ptr p =>
    rw [Val.asPtr_ptr, pure_bind]
    cases p with
    | val q =>
      dsimp only
      unfold getAddrs
      rw [bind_assoc]
      refine HT.get_bind fun s _ => ?_
      rw [pure_bind]
      split
      · exact HT.throw'
      · exact HT.throw'
      · next c _ hc =>
        refine HT.pure' fun s' hs' c' hc' => ?_
        cases hc'
        exact ⟨q, rfl, hs'.2 ▸ hc⟩
    | noprov a r sl ts => dsimp only; ht_inv; all_goals (intro c hc; cases hc)
    | poison => dsimp only; ht_inv; all_goals (intro c hc; cases hc)
  | _ => exact HT.bind (Q := fun _ _ => False) (fun _ _ _ _ _ _ hr => by cases hr) fun _ => HT.of_false

/-- **A successful `pthread_create`'s checks** answer the code the start pointer names in the
address table of the state they leave. -/
theorem createChecks_ht [Who] (m : Module) (e : EnvFrame) (dc : Decl) (args : List Val)
    (attrNull : Bool) (start : Val) :
    HT (fun _ => True) (createChecks (H := GMem pick) m e dc args attrNull start)
      (fun c s => ∃ q, start = .ptr (.val q) ∧ s.addrs.codeAt q = some c) := by
  unfold createChecks startPending Module.func?
  refine HT.get_bind_inv fun _ _ => ?_
  ht_zeta
  refine HT.ite' (fun _ => ?_) (fun _ => ?_)
  · exact HT.bind (Q := fun _ _ => False) HT.throw' fun _ => HT.of_false
  dsimp (config := { zeta := false }) only
  refine HT.bind (startCode_ht m start) fun r => ?_
  cases r with
  | inr why => dsimp only; ht_inv
  | inl c =>
    dsimp only
    ht_inv
    all_goals (rename_i h; exact h c rfl)

/-- **The end of exit processing with no exit handler left** (`exitStep`, a frame whose exit is a
return of `v`, the root's end after its entry function returned): the machine returns `v` below. -/
theorem ctl_exitRet {e : EnvFrame} {v : Val} (hsp : m.spawns = true) (he : e.exit = some (.ret v))
    (hat : st₀.atexit.handlers = []) :
    StepCtlN pick m i (.mach (.exec (.env e) st)) st₀ fun nx =>
      nx = .cont (.mach (.ret (.ret v) st)) := by
  intro o x l nx s₁ hr
  rw [pg_step hsp] at hr
  letI : Who := Who.ofTid i
  have hn : threadCallAt? m (.exec (.env e) st) = none := by simp [threadCallAt?, he]
  refine HT.bind (P := fun s => s.atexit.handlers = [])
    (Q := fun nx _ => nx = .cont (.mach (.ret (.ret v) st))) ?_
    (fun a => ht_raiseDeferred (pick := pick)
      (Q := fun nx _ => nx = .cont (.mach (.ret (.ret v) st))) a) o _ l nx s₁ hat hr
  unfold tstepT
  refine HT.bind HT.modify' fun _ => ?_
  refine HT.pre (P' := fun s => s.atexit.handlers = []) ?_ fun s ⟨s0, h, hs⟩ => hs ▸ h
  dsimp only
  rw [hn]
  dsimp only
  refine HT.bind (Q := fun x _ => x = .inl (.ret (.ret v) st)) ?_ fun x => ?_
  · unfold machStep
    refine HT.get_bind fun s0 _ => ?_
    refine HT.bind (Q := fun x _ => x = .inl (.ret (.ret v) st)) ?_ fun x => ?_
    · show HT _ (execK st <$> envStep (H := GMem pick) {} m e) _
      rw [map_eq_pure_bind]
      refine HT.bind (Q := fun (y : StepRes) _ => y = .inr (.inl (.ret v))) ?_ fun y => HT.pure' fun s h => by
        rw [h]; rfl
      unfold envStep
      simp only [he]
      unfold exitStep
      refine HT.get_bind fun s hs => ?_
      have h0 : s.atexit.handlers = [] := hs.1
      dsimp only
      rw [h0]
      exact HT.pure' fun _ _ => rfl
    · refine HT.of_rets_pre fun hx => ?_
      rets_steps
      all_goals exact hx
  · intro o s l a s₁ hx hr
    subst hx
    cases hr
    rfl

end Kinds

/-- **A blocked join's wake-up** (the pool's move of a blocked thread): the thread runs at the
control the wait resumes at. -/
theorem ctl_wake {pick : Pick} {m : Module} {i u : Tid} {th : ThrG pick}
    {kr : Ret → TCtlG (GMem pick)} {po : POrc} {k k' : Cfg (StG (GMem pick)) GSh Event (TCtlG (GMem pick)) Ret}
    {l : List (Ev Event BAcc)} (hk : k.get i = some th) (hat : th.status = .blocked (.join u kr))
    (hmv : MoveOk (Pg pick m) po k i l k') :
    ∃ r th', k'.get i = some th' ∧ th'.status = .run (kr r) ∧ th'.st = th.st := by
  unfold MoveOk move at hmv
  rw [hk] at hmv
  simp only [hat] at hmv
  dsimp only [Cfg.resume] at hmv
  split at hmv
  next uu hu =>
    split at hmv
    next r hr =>
      split at hmv
      · simp at hmv
      · split at hmv
        · simp at hmv
        · simp only [Option.some.injEq, T.ret.injEq, Prod.mk.injEq, true_and] at hmv
          obtain ⟨-, rfl⟩ := hmv
          refine ⟨r, { th with status := .run (kr r) }, ?_, rfl, rfl⟩
          have hid : th.id = i := Cfg.get_id hk
          have hu' : uu.id = u := Cfg.get_id hu
          unfold Cfg.wake
          rw [Cfg.get_upd _ (show ({ th with status := .run (kr r) } : ThrG pick).id = i from hid)]
          simp only [↓reduceIte]
          by_cases hiu : i = u
          · subst hiu
            rw [Cfg.get_upd_self hu (show ({ uu with joined := true } : ThrG pick).id = i from hu')]
            rfl
          · rw [Cfg.get_upd_ne _ (show ({ uu with joined := true } : ThrG pick).id = u from hu') hiu, hk]
            rfl
    next => split at hmv <;> simp at hmv
  next => simp at hmv


/-! ## Predicates on ends and on the state: `NxAll`, `StateKeep`, `AddrsOk` -/

section Pending
variable {pick : Pick} {m : Module} {i : Tid} {st₀ : StG (GMem pick)} {st : List CallFrame}

/-- **Every control an end resumes at satisfies `P`**: the next control, a spawned child's start
and the parent's resumption for every child id, every control a wait resumes at. -/
def NxAll (P : TCtlG (GMem pick) → Prop) : NxC pick → Prop
  | .cont c => P c
  | .done _ => True
  | .spawn c₀ _ k _ => P c₀ ∧ ∀ n, P (k n)
  | .block (.join _ k) => ∀ r, P (k r)
  | .block (.cond _ k) => P k
  | .block (.detach _ k) => P k
  | .block (.bar _) => False

/-- **The tables and counters a move keeps**: the address table, the windows of defined functions
(`nwin`, `fwins`); the group counter only grows. -/
def StateKeep (s s₁ : StG (GMem pick)) : Prop :=
  s₁.addrs = s.addrs ∧ s₁.mem.mem.nwin = s.mem.mem.nwin ∧ s₁.mem.mem.fwins = s.mem.mem.fwins ∧
    s.mem.mem.grp ≤ s₁.mem.mem.grp

/-- **The address table resolves each function's address to it.** The thread's `errno` object
(`Addrs.errno`) is `ErrnoObjOk`'s (`Bind/ThreadWalk/CtlChild.lean`). -/
def AddrsOk (a : Addrs) : Prop :=
  ∀ h q, a.funcs[h]? = some q → a.codeAt q = some (.fn h)

end Pending

end LLVM2Lean.IR.ThreadWalk
