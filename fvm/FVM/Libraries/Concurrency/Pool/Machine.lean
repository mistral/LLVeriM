import FVM.Core.Machine.Frame
import FVM.Libraries.Concurrency.Pool.Single

/-!
# A frame semantics as a pool program

A language whose activations are a frame semantics `F` (`FrameSem`, `FVM.Core.Machine.Frame`) runs a
thread on the explicit-stack machine `mstep F` (docs: machine layer, "The machine"). A **thread
semantics** (`ThreadSem`) makes that machine a pool program (`Prog`,
`FVM.Libraries.Concurrency.Pool.Basic`; docs: pool, "A frame semantics as a pool program"):
one pool step of a thread is one machine step, except at a machine state the language intercepts,
such as a call of a function the pool implements. There the step is the language's own, and may end
as any step does: a spawn, a wait (a join, a condition on the shared memory, a barrier request),
going on, or finishing. How the machine's end ends the step is the language's choice too; in a plain
thread semantics, the thread finishes with the machine's result.

**What a language supplies** (`ThreadSem`):
- its frame semantics `F`, the machine every thread runs;
- its thread controls `Ctl`, among which the machine states (`mach`, with its left inverse `view`),
  and its step at every other control (`other`), such as a setup before the machine starts, a
  request the pool has answered, or a blocking primitive between two of its steps;
- the interception `req`, the request a machine state makes, and the step `call` at a request;
- how the machine's end ends the step (`fin`; `Next.done` in a plain thread semantics);
- optional bookkeeping of its own: as each step begins (`enter`), and around a machine step
  (`around`), both nothing by default.

A language whose controls are the machine states takes `ThreadSem.ofFrame`: it gives only `F`,
`req` and `call`, and a thread goes on only at machine states, such as a call that returns into its
suspended frame once the pool has answered it (`MState.ret`).

**What the library gives.**
- The step (`ThreadSem.step`) and the program (`ThreadSem.prog`).
- **A step is the machine step** where no request is made, in a plain thread semantics
  (`ThreadSem.Plain`): the step is `mstep F` with its value read as the pool's (`step_mach_plain`),
  so its run has the machine step's events, state and error (`run_step_mach_plain`,
  `events_step_mach_plain`). With bookkeeping, the step is the machine step inside `enter` and
  `around`, its end read as the pool's: going on at the next machine state, or `fin`
  (`step_mach_none`).
- **Conservative extension** (docs: pool, "A pool of one thread"): a program that makes no
  request (`ThreadSem.NoReq`), in a plain thread semantics whose pool adds no memory event (`ext`
  empty), runs in the pool as its machine runs alone (`run_machine`), and from a call on the empty
  stack as its big-step call (`run_call`, through `runM_call_nil`; docs: machine layer, "Why the
  machine equals the big step"), event for event, each tagged with the start's thread, to the same
  end. Both come from `run_embed`: a pool program that adds no memory event, and whose step at the
  start's thread, on controls that embed the states of a sequential loop, is the loop's step, runs
  as the loop. Its case of the identity embedding, for `Prog.ofSeq`, is `run_single`'s statement.
-/

namespace FVM.Concurrency

open FVM FVM.Memory Lean.Order

variable {σ μ ε E C Fr R Ctl Q Rt M S : Type}

/-! ## Conservative extension through an embedding of controls -/

private theorem events_map {α β : Type} (f : α → β) (x : T E α) : (f <$> x).events = x.events := by
  cases x with
  | ret l a => rw [T.map_ret]; rfl
  | div d => rfl

/-- **A pool of one thread whose controls embed a sequential loop runs as the loop**: if the start's
thread's step at the control `j c` is the loop's step at `c`, its controls mapped by `j`, and the
program adds no memory event, then the pool run from `j c₀`, read as its one thread's
(`Out.single`), is the loop's run at the thread's oracle `po.thr .root`, event for event, each
tagged with the start's thread: the same trace, finite or infinite, the same result or error, the
same final state. Its case `j = id`, for `Prog.ofSeq`, is `run_single`'s statement. -/
theorem run_embed (p : Prog σ μ ε E C R M) (j : S → C) (st : S → SemM ε σ E (S ⊕ R))
    (hext : ∀ m m', p.ext m m' = [])
    (hstep : ∀ c, p.step .root (j c) = (fun x => Next.ofSum (Sum.map j id x)) <$> st c)
    (po : POrc) (s : σ) (c₀ : S) :
    Out.single p <$> run p po (Cfg.init (p.L.get s) s (j c₀))
      = some <$> T.mapEv (tag0 (M := M)) ((iter st c₀).run (po.thr .root) s) := by
  rw [SemM.run_iter, (T.mapEv_iterMorph tag0).map_iter, run, map_eq_pure_bind, map_eq_pure_bind,
    congrFun (iter_natural _ _) (0, _), congrFun (iter_natural _ _) (c₀, s)]
  refine iter_sim (fun (x : Nat × Cfg σ μ E C R) (y : S × σ) => ∃ h, x.2 = oneCfg p.L h (j y.1) y.2)
    _ _ ?_ (0, Cfg.init (p.L.get s) s (j c₀)) (c₀, s) ⟨[], rfl⟩
  rintro ⟨n, k⟩ ⟨c, s₁⟩ ⟨h, hk⟩
  simp only at hk
  subst hk
  have pool : ∀ {β : Type} (y : (Nat × Cfg σ μ E C R) ⊕ Out σ μ ε E C R → T (Ev E M) β),
      (poolStep p po (n, oneCfg p.L h (j c) s₁) >>= y) =
      ((onMove n .root <$> (Cfg.answerT p (oneCfg p.L h (j c) s₁) .root
        { id := .root, st := s₁, status := .run (j c), hist := h }
        ((fun q => (q.1.map (fun x => Next.ofSum (Sum.map j id x)), q.2)) <$>
          (st c).run (po.thr .root) s₁) : T (Ev E M) _)) >>= y) := by
    intro β y
    rw [oneCfg, poolStep_one _ po n _ _ rfl rfl]
    simp only [p.L.set_get, hstep, SemM.run_map]
  cases hr : (st c).run (po.thr .root) s₁ with
  | div t =>
    refine ⟨.div (t.map tag0), ?_, ?_⟩
    · rw [pool, hr]; rfl
    · simp only [SemM.cstep, hr]; rfl
  | ret l q =>
    obtain ⟨r, s'⟩ := q
    cases r with
    | error e =>
      refine ⟨.ret (l.map tag0) (.inr (some (.error e, s'))), ?_, ?_⟩
      · rw [pool, hr]
        simp [T.map_ret, Except.map, Cfg.answerT, Cfg.answer, onMove, Out.single, Cfg.save,
          Cfg.stateOf, p.L.set_get, tagEv, tagMem, tagAccs, tag0, hext, oneCfg, Cfg.upd]
      · simp only [SemM.cstep, hr]
        simp [T.map_ret, route, T.mapEv]
    | ok x =>
      cases x with
      | inr v =>
        refine ⟨.ret (l.map tag0) (.inr (some (.ok v, s'))), ?_, ?_⟩
        · rw [pool, hr]
          simp [T.map_ret, Except.map, Cfg.answerT, Cfg.answer, onMove, Out.single, Cfg.after,
            Cfg.save, Cfg.stateOf, p.L.set_get, tagEv, tagMem, tagAccs, tag0, hext, Next.ofSum,
            Next.fault, Next.evs, Next.child, Next.status, Cfg.readyList, Cfg.ready, oneCfg,
            Cfg.upd, Cfg.get, Next.kids]
        · simp only [SemM.cstep, hr]
          simp [T.map_ret, route, T.mapEv]
      | inl c' =>
        refine ⟨.ret (l.map tag0) (.inl ⟨((n + 1, oneCfg p.L (h ++ l) (j c') s'), (c', s')),
          ⟨h ++ l, rfl⟩⟩), ?_, ?_⟩
        · rw [pool, hr]
          simp [T.map_ret, Except.map, Cfg.answerT, Cfg.answer, onMove, oneCfg, Cfg.after, Cfg.save,
            tagEv, tagMem, tagAccs, tag0, hext, Next.ofSum, Next.fault, Next.evs, Next.child,
            Next.status, Cfg.readyList, Cfg.ready, Cfg.upd, Cfg.get, Next.kids]
        · simp only [SemM.cstep, hr]
          simp [T.map_ret, route, T.mapEv]

/-! ## Thread semantics -/

/-- **A thread semantics**: a language's threads as a pool program over its frame semantics `F`.
A thread's control (`Ctl`) is a machine state (`mach`) or one of the language's own; one step of a
thread at a machine state is one machine step (`mstep F`) inside the language's bookkeeping
(`enter`, `around`), unless the language intercepts the state (`req`), and the language says how
the machine's end ends the step (`fin`). The results of threads are `Rt`, requests `Q`. -/
structure ThreadSem (σ μ ε E C Fr R Ctl Q Rt : Type) where
  /-- the frame semantics every thread's machine runs -/
  F : FrameSem (SemM ε σ E) C Fr R
  /-- a machine state as a thread's control -/
  mach : MState C Fr R → Ctl
  /-- the machine state at which the step runs the machine from a control, if any; a left inverse
  of `mach` (`view_mach`) -/
  view : Ctl → Option (MState C Fr R)
  /-- a machine state's control is read back as that machine state -/
  view_mach : ∀ s, view (mach s) = some s
  /-- the interception: the request a machine state makes, if any, such as a call of a function
  the pool implements -/
  req : MState C Fr R → Option Q
  /-- thread `t`'s step at the request `q`, which may end as any step does: a pool request (a
  spawn, or a wait: a join, a condition on the shared memory, a barrier request), going on, or
  finishing -/
  call : Tid → Q → SemM ε σ E (Next σ μ Ctl Rt)
  /-- how the machine of thread `t` ending with `r` ends the step: in a plain thread semantics, the
  thread finishes with `r` (`Next.done`) -/
  fin : Tid → R → SemM ε σ E (Next σ μ Ctl Rt)
  /-- thread `t`'s step at a control that is not a machine state (`view` gives `none`) -/
  other : Tid → Ctl → SemM ε σ E (Next σ μ Ctl Rt)
  /-- what thread `t` does as each of its steps begins; nothing by default -/
  enter : Tid → SemM ε σ E Unit := fun _ => pure ()
  /-- thread `t`'s checks and bookkeeping around a machine step `x`; none by default -/
  around : Tid → SemM ε σ E (MState C Fr R ⊕ R) → SemM ε σ E (MState C Fr R ⊕ R) :=
    fun _ x => x

namespace ThreadSem

/-- **The thread semantics whose controls are the machine states**: the language gives its frame
semantics, its interception and the step at a request, whose controls are machine states (an
answered call may return into its suspended frame, `MState.ret`). No other control (`other` never
runs: every control is a machine state), no bookkeeping, and the machine's end is the thread's. -/
def ofFrame (F : FrameSem (SemM ε σ E) C Fr R) (req : MState C Fr R → Option Q)
    (call : Tid → Q → SemM ε σ E (Next σ μ (MState C Fr R) R)) :
    ThreadSem σ μ ε E C Fr R (MState C Fr R) Q R where
  F := F
  mach := id
  view := some
  view_mach _ := rfl
  req := req
  call := call
  fin _ r := pure (.done r)
  other _ c := pure (.cont c)

variable (ts : ThreadSem σ μ ε E C Fr R Ctl Q Rt)

/-- The end of thread `t`'s machine step as the pool's: going on at the next machine state, or the
machine's end (`fin`). -/
def machK (t : Tid) : MState C Fr R ⊕ R → SemM ε σ E (Next σ μ Ctl Rt)
  | .inl s => pure (.cont (ts.mach s))
  | .inr r => ts.fin t r

@[simp] theorem machK_inl (t : Tid) (s : MState C Fr R) :
    ts.machK t (.inl s) = pure (.cont (ts.mach s)) := rfl
@[simp] theorem machK_inr (t : Tid) (r : R) : ts.machK t (.inr r) = ts.fin t r := rfl

/-- **Thread `t`'s step at the machine state `s`**: at a request, the language's step (`call`);
otherwise one machine step (`mstep F`), inside the thread's bookkeeping (`around`), its end read as
the pool's (`machK`). -/
def machNext (t : Tid) (s : MState C Fr R) : SemM ε σ E (Next σ μ Ctl Rt) :=
  match ts.req s with
  | some q => ts.call t q
  | none => ts.around t (mstep ts.F s) >>= ts.machK t

/-- **Thread `t`'s step** at control `c`: the thread's entry bookkeeping (`enter`), then the step at
a machine state (`machNext`) or at another control (`other`). -/
def step (t : Tid) (c : Ctl) : SemM ε σ E (Next σ μ Ctl Rt) :=
  ts.enter t >>= fun _ =>
    match ts.view c with
    | some s => ts.machNext t s
    | none => ts.other t c

/-- **The pool program of a thread semantics**: the shared memory through `L`, one thread step per
pool step (`step`), the memory events `ext` (none by default), the error classifier `κ` (every
error of error kind `ub` by default, `Prog.defaultKind`, as for `Prog.kind`) and the kinds `π` of
the pool's own faults (`PoolKinds.default` by default, as for `Prog.poolKinds`). -/
def prog (L : Lens σ μ) (ext : μ → μ → List M := fun _ _ => [])
    (κ : ε → ErrKind := Prog.defaultKind) (π : PoolKinds := .default) :
    Prog σ μ ε E Ctl Rt M :=
  { L, step := ts.step, ext, kind := κ, poolKinds := π }

@[simp] theorem prog_L (L : Lens σ μ) (ext : μ → μ → List M) (κ : ε → ErrKind)
    (π : PoolKinds) : (ts.prog L ext κ π).L = L := rfl
@[simp] theorem prog_step (L : Lens σ μ) (ext : μ → μ → List M) (κ : ε → ErrKind)
    (π : PoolKinds) : (ts.prog L ext κ π).step = ts.step := rfl
@[simp] theorem prog_ext (L : Lens σ μ) (ext : μ → μ → List M) (κ : ε → ErrKind)
    (π : PoolKinds) : (ts.prog L ext κ π).ext = ext := rfl
@[simp] theorem prog_kind (L : Lens σ μ) (ext : μ → μ → List M) (κ : ε → ErrKind)
    (π : PoolKinds) : (ts.prog L ext κ π).kind = κ := rfl
@[simp] theorem prog_poolKinds (L : Lens σ μ) (ext : μ → μ → List M) (κ : ε → ErrKind)
    (π : PoolKinds) : (ts.prog L ext κ π).poolKinds = π := rfl

/-! ## The step at a machine state -/

/-- At a machine state's control, the step is the entry bookkeeping, then the machine state's. -/
theorem step_mach (t : Tid) (s : MState C Fr R) :
    ts.step t (ts.mach s) = (ts.enter t >>= fun _ => ts.machNext t s) := by
  simp only [step, ts.view_mach]

/-- At another control, the step is the entry bookkeeping, then the language's. -/
theorem step_other {t : Tid} {c : Ctl} (h : ts.view c = none) :
    ts.step t c = (ts.enter t >>= fun _ => ts.other t c) := by
  simp only [step, h]

/-- At a request, the step at a machine state is the language's. -/
theorem machNext_req {t : Tid} {s : MState C Fr R} {q : Q} (h : ts.req s = some q) :
    ts.machNext t s = ts.call t q := by
  simp only [machNext, h]

/-- Where no request is made, the step at a machine state is one machine step inside the
bookkeeping, its end read as the pool's. -/
theorem machNext_none {t : Tid} {s : MState C Fr R} (h : ts.req s = none) :
    ts.machNext t s = (ts.around t (mstep ts.F s) >>= ts.machK t) := by
  simp only [machNext, h]

/-- **A step at a machine state that makes no request**: the entry bookkeeping, one machine step
inside the bookkeeping around it, then the machine's end read as the pool's. -/
theorem step_mach_none (t : Tid) {s : MState C Fr R} (h : ts.req s = none) :
    ts.step t (ts.mach s) =
      (ts.enter t >>= fun _ => ts.around t (mstep ts.F s) >>= ts.machK t) := by
  rw [step_mach, machNext_none ts h]

/-! ## Plain thread semantics -/

/-- **A plain thread semantics**: nothing as a step begins, nothing around a machine step, and the
machine's end is the thread's (`Next.done`). -/
structure Plain (ts : ThreadSem σ μ ε E C Fr R Ctl Q R) : Prop where
  /-- nothing as a step begins -/
  enter : ∀ t, ts.enter t = pure ()
  /-- nothing around a machine step -/
  around : ∀ t x, ts.around t x = x
  /-- the machine's end is the thread's -/
  fin : ∀ t r, ts.fin t r = pure (.done r)

/-- The thread semantics of `ofFrame` is plain. -/
theorem ofFrame_plain (F : FrameSem (SemM ε σ E) C Fr R) (req : MState C Fr R → Option Q)
    (call : Tid → Q → SemM ε σ E (Next σ μ (MState C Fr R) R)) : (ofFrame F req call).Plain :=
  ⟨fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

/-- **A program that makes no request**: no machine state is intercepted. -/
def NoReq (ts : ThreadSem σ μ ε E C Fr R Ctl Q Rt) : Prop := ∀ s, ts.req s = none

/-- **A step that makes no request is the machine step**, in a plain thread semantics: one
`mstep F`, its value read as the pool's (going on at the next machine state's control, or finishing
with the machine's result). So it has the machine step's events, state and error. -/
theorem step_mach_plain {ts : ThreadSem σ μ ε E C Fr R Ctl Q R} (hT : ts.Plain) (t : Tid)
    {s : MState C Fr R} (h : ts.req s = none) :
    ts.step t (ts.mach s) = (fun x => Next.ofSum (Sum.map ts.mach id x)) <$> mstep ts.F s := by
  rw [step_mach_none ts t h, hT.enter, pure_bind, hT.around, map_eq_pure_bind]
  congr 1
  funext x
  cases x with
  | inl s' => rfl
  | inr r => simp only [machK_inr, hT.fin]; rfl

/-- **The run of a step that makes no request is the machine step's**, in a plain thread semantics:
the same trace, the same state, the same error, the value read as the pool's. -/
theorem run_step_mach_plain {ts : ThreadSem σ μ ε E C Fr R Ctl Q R} (hT : ts.Plain) (t : Tid)
    {s : MState C Fr R} (h : ts.req s = none) (o : Orc) (s₀ : σ) :
    (ts.step t (ts.mach s)).run o s₀ =
      (fun q => (q.1.map (fun x => Next.ofSum (Sum.map ts.mach id x)), q.2)) <$>
        (mstep ts.F s).run o s₀ := by
  rw [step_mach_plain hT t h]
  exact SemM.run_map _ _ _ _

/-- **A step's events are the machine step's**, where it makes no request, in a plain thread
semantics, whether the step ends, fails or diverges. -/
theorem events_step_mach_plain {ts : ThreadSem σ μ ε E C Fr R Ctl Q R} (hT : ts.Plain) (t : Tid)
    {s : MState C Fr R} (h : ts.req s = none) (o : Orc) (s₀ : σ) :
    ((ts.step t (ts.mach s)).run o s₀).events = ((mstep ts.F s).run o s₀).events := by
  rw [run_step_mach_plain hT t h]
  exact events_map _ _

/-! ## Conservative extension -/

/-- **A program that makes no request runs in the pool as its machine runs alone**, in a plain
thread semantics with no memory event: the pool run from the start's thread at the machine state
`ms`, read as its one thread's (`Out.single`), is the machine's run `runM F ms` at the thread's
oracle `po.thr .root`, event for event, each tagged with the start's thread: the same trace, finite
or infinite, the same result or error, the same final state, whatever the kinds `κ` and
`π`. -/
theorem run_machine {ts : ThreadSem σ μ ε E C Fr R Ctl Q R} (hT : ts.Plain) (hreq : ts.NoReq)
    (L : Lens σ μ) (ext : μ → μ → List M) (hext : ∀ m m', ext m m' = []) (κ : ε → ErrKind)
    {π : PoolKinds} (po : POrc) (s : σ) (ms : MState C Fr R) :
    Out.single (ts.prog L ext κ π) <$>
        run (ts.prog L ext κ π) po (Cfg.init (L.get s) s (ts.mach ms))
      = some <$> T.mapEv (tag0 (M := M)) ((runM ts.F ms).run (po.thr .root) s) :=
  run_embed (ts.prog L ext κ π) ts.mach (mstep ts.F) hext
    (fun _ => step_mach_plain hT .root (hreq _)) po s ms

/-- **A program that makes no request runs in the pool as its big-step call**, in a plain thread
semantics with no memory event: from the start's thread about to call `c` on the empty stack, the
pool run, read as its one thread's (`Out.single`), is the big-step call `callBig F c`
(`runM_call_nil`), event for event. -/
theorem run_call {ts : ThreadSem σ μ ε E C Fr R Ctl Q R} (hT : ts.Plain) (hreq : ts.NoReq)
    (L : Lens σ μ) (ext : μ → μ → List M) (hext : ∀ m m', ext m m' = []) (κ : ε → ErrKind)
    {π : PoolKinds} (po : POrc) (s : σ) (c : C) :
    Out.single (ts.prog L ext κ π) <$>
        run (ts.prog L ext κ π) po (Cfg.init (L.get s) s (ts.mach (.call c [])))
      = some <$> T.mapEv (tag0 (M := M)) ((callBig ts.F c).run (po.thr .root) s) := by
  rw [run_machine hT hreq L ext hext κ (π := π) po s, runM_call_nil]

end ThreadSem

end FVM.Concurrency
