import LLVM2Lean.IR.Concurrency.Thread
import LLVM2Lean.IR.Concurrency.WithReg

/-!
# LLVM threads over the registry of live rooted activations

(docs: threads and GPU launches, "Activations across threads")

**The thread program over the registry of live rooted activations** (`tprogR`) is the one the
interpreter runs a module that spawns with (its happens-before clocks: `Reg.hb`, `StG.regEnter`,
`StG.regLeave`; a spawned thread copies its parent's clock, `WithReg.hbl`). Its heap is
`WithReg Tid H`, whose shared part holds the registry (`IR/Concurrency/Registry.lean`) and the
environment's held pointers, and each step of thread `t` (`tstepR`) is `tstepT`
(`IR/Concurrency/Thread.lean`) between `StG.regEnter` (the thread is `t`, its activations take back
the `noalias` shadows the other threads updated, `Reg.pull`) and `StG.regLeave` (its rooted
activations published, `Reg.publish`, or dropped when the step ended the thread, its start
routine's return or `pthread_exit`, `Reg.dropThread`). The heap's hooks then judge the running
thread's accesses by the other threads' `noalias` parameters, its frees by their `nofreeobj` and
`nofree` parameters, and a root's liveness by every thread's live activations (`WithReg`). A
spawned child copies its parent's `self` and gets its own at its first step. A step that roots
nothing on an empty registry runs as `tstepT` (`tstepR_inert`); a module that does not spawn runs
`sstep`, which publishes nothing (`runThreadsR_seq`, `runThreadsR_single`,
`IR/Concurrency/ThreadSingle.lean`).

The losses of the step over the registry are listed with the others in
`IR/Concurrency/Thread.lean`.
-/

namespace LLVM2Lean.IR

open LLVM2Lean FVM FVM.Concurrency FVM.Memory.Binding FVM.Memory.WeakModels FVM.Memory.Races LLVM2Lean.IR.MemInst

section Reg

variable {H : Type} [LShared H] [HeapMem H]

section
variable [Who]

/-- **Thread `t`'s state as a step over the registry begins**: it is the running thread
(`WithReg.self`, which a spawned child copies from its parent until its first step), its
activations take back the `noalias` shadows the other threads' accesses updated (`Reg.pull`), and
the pointers the environment holds and those it may have kept in its own memory are the
process's (`Reg.held`, `Reg.kept`). Its frames of first accesses to globals' bytes follow its
active functions (`LocFrame.sync`): the previous step's call or return is taken in, before any
access of this one. Under the clocks (`Reg.hb`) its count grows, and it has seen the end of the
thread it joined (`HbLocal.enter`). -/
def StG.regEnter (t : Tid) (s : StG (WithReg Tid H)) : StG (WithReg Tid H) :=
  let locFrames := LocFrame.sync s.active s.mem.locFrames
  if s.mem.reg.hb then
    let (hbl, reg) := s.mem.hbl.enter s.mem.reg t (s.mem.self != t)
    { s with mem := { s.mem with self := t, hbl, reg, locFrames }, acts := s.mem.reg.pull t s.acts,
             envHeld := s.mem.reg.held, envKept := s.mem.reg.kept }
  else
    { s with mem := { s.mem with self := t, locFrames }, acts := s.mem.reg.pull t s.acts,
             envHeld := s.mem.reg.held, envKept := s.mem.reg.kept }

/-- The clock of the thread a step spawned: its parent's at the spawn (`HbLocal`, copied by
`LShared.child`). -/
def nextKid? {C : Type} : Next (StG (WithReg Tid H)) (LShared.Sh (WithReg Tid H)) C Ret →
    Option (FVM.Memory.Races.VClock Tid)
  | .spawn _ s₀ _ => some s₀.mem.hbl.clock
  | _ => none

/-- The thread a step blocked joining. -/
def nextJoins? {σ μ C : Type} : Next σ μ C Ret → Option Tid
  | .block (.join u _) => some u
  | _ => none

/-- **Thread `t`'s state as a step over the registry ends**, the step answering `n`: its rooted
activations are published for the other threads (`Reg.publish`), or dropped when the step finished
the thread (its start routine returned, or it called `pthread_exit`, `Reg.dropThread`), and the
pointers the environment holds are written back for the other threads (simultaneous joins are the
thread step's own verdict, `joinNote`). The run's first spawn starts the clocks (`Reg.hb`, keeping accesses for later entries when `track`,
the exact `noalias` check; the heap's block count then, `Reg.hbBlocks`). Under the clocks the
activations it entered and left are judged (`Reg.leaveHb`: the other threads' accesses and frees
unordered with an entry, and the frees a `nofree` exit sees): the violated rule or a verdict the
registry cannot give (`RegErr`), or the state. -/
def StG.regLeave (t : Tid) (n : Next (StG (WithReg Tid H)) (LShared.Sh (WithReg Tid H))
    (TCtlG (WithReg Tid H)) Ret) (track : Bool) (s : StG (WithReg Tid H)) :
    Except RegErr (StG (WithReg Tid H)) := do
  let fin := n matches .done _
  let olds := s.mem.reg.entries.filter (·.thread == t)
  let reg := if fin then s.mem.reg.dropThread t else s.mem.reg.publish t s.acts
  let reg := if (nextKid? n).isSome && !reg.hb then
      { reg with hb := true, trackAcc := track,
                 hbBlocks := (HeapMem.memL.get s.mem.base).blocks.size }
    else reg
  if reg.hb then
    let reg ← reg.leaveHb t s.mem.hbl olds s.acts (nextKid? n) fin
    let hbl := match (nextJoins? n) with
      | some u => { s.mem.hbl with joinOf := some u }
      | none => s.mem.hbl
    return { s with mem := { s.mem with
      reg := { reg with held := s.envHeld, kept := s.envKept }, hbl } }
  else return { s with mem := { s.mem with
    reg := { reg with held := s.envHeld, kept := s.envKept } } }

end

section
variable [Who]

omit [HeapMem H] in
/-- **Thread `t`'s step with its last refusal carried out** (`tstepT`, whose value it returns with
the reason): a `pthread_exit` call (`threadCall`'s exit arm, from the same entry, `StG.enterThread`
and `threadPrelude`) returns its end and the reason it is `unsupported` (`threadExitWhy`: a live `nofree`
function its stack's end breaks, the main thread, `nosync`, a frame in an `invoke`, the call's own),
which `tstepT` raises at the end of the step; every other step is `tstepT`'s, with no reason. The
step over the registry raises the reason after the registry's own verdicts (`tstepR`). `tstepT` is
this step followed by the reason (`tstepT_eq_tstepTD`). -/
def tstepTD (cfg : SemCfg) (m : Module) (t : Tid) (c : TCtlG H) :
    MG H (Next (StG H) (LShared.Sh H) (TCtlG H) Ret × Option String) :=
  match c with
  | .mach s =>
    match threadCallAt? m s with
    | some (.exit, dc, e, st) => do
      modify (StG.enterThread t.enc)
      let args ← threadPrelude .exit e dc
      let e := { e with args, started := true }
      match args with
      | [v] => do
        let s ← get
        let ns := threadNosync e s
        let pend := threadPending .exit e args s.acts
        let nf ← freeThreadStack
        return (.done (.ret v), threadExitWhy t dc st ns pend nf)
      | _ => throwIllFormed "thread call: arguments do not match the prototype"
    | _ => (·, none) <$> tstepT cfg m t c
  | _ => (·, none) <$> tstepT cfg m t c

omit [HeapMem H] in
/-- **The thread step is `tstepTD` with its reason raised at the end** (`fnNofreeAfter`): on a heap
without the registry, a `pthread_exit` is `unsupported` only after every UB of its step. -/
theorem tstepT_eq_tstepTD (cfg : SemCfg) (m : Module) (t : Tid) (c : TCtlG H) :
    tstepT cfg m t c = (tstepTD cfg m t c >>= fun p => fnNofreeAfter p.2 p.1) := by
  have hnone : ∀ x : MG H (Next (StG H) (LShared.Sh H) (TCtlG H) Ret),
      x = ((fun n => (n, (none : Option String))) <$> x >>= fun p => fnNofreeAfter p.2 p.1) := by
    intro x
    simp only [map_eq_pure_bind, bind_assoc, pure_bind, fnNofreeAfter, bind_pure]
  unfold tstepTD
  split
  · rename_i s
    split
    · rename_i dc e st h
      simp only [tstepT, h, threadCall, bind_assoc]
      refine bind_congr fun _ => bind_congr fun args => ?_
      have hthrow : ∀ x : Outcome, (throwThe Outcome x : MG H (Next (StG H) (LShared.Sh H)
          (TCtlG H) Ret × Option String)) >>= (fun p => fnNofreeAfter p.2 p.1) = throwThe Outcome x :=
        fun x => SemM.ext fun o s => by
          rw [SemM.run_bind]; exact pure_bind _ _
      rcases args with _ | ⟨v, _ | ⟨_, _⟩⟩
      · exact (hthrow _).symm
      · simp only [bind_assoc, pure_bind, fnNofreeAfter]; rfl
      · exact (hthrow _).symm
    · exact hnone _
  · exact hnone _

omit [HeapMem H] in
/-- A reason `tstepTD` returns comes with a step that finished the thread (`pthread_exit`'s end):
it spawned nothing. -/
theorem tstepTD_rets (cfg : SemCfg) (m : Module) (t : Tid) (c : TCtlG H) :
    Rets (fun p => p.2.isSome = true → ∃ r, p.1 = .done r) (tstepTD cfg m t c) := by
  unfold tstepTD
  repeat (first
    | exact Rets.throw _
    | (refine Rets.pure ?_; intro _; exact ⟨_, rfl⟩)
    | (refine Rets.map ?_; intro _ h; first | exact ⟨_, rfl⟩ | simp at h)
    | (refine Rets.bind fun _ => ?_)
    | split
    | (dsimp only))

/-- **Thread `t`'s step over the registry** (docs: threads and GPU launches, "Activations across
threads"): `tstepT` between `StG.regEnter` and `StG.regLeave`, its last refusal raised after the
latter (`tstepTD`: a `pthread_exit`'s `unsupported` answers come after the registry's verdicts on
the activations it ends, an exact parameter `nofree` broken by another thread's free first). The
other threads' later steps see its live rooted activations, which judge their accesses and frees
(`WithReg`'s hooks: `noalias`, `nofreeobj`, parameter `nofree`, and the liveness of a `captures`
root); its own are judged by theirs as last published; the environment's held pointers are one set
for the process. A step that fails leaves the registry as the failure left it: the run ends there,
or goes on under arbitrary continuation, where a stale entry can only add UB; a step refused after
the registry settled leaves it settled. -/
def tstepR (cfg : SemCfg) (m : Module) (t : Tid) (c : TCtlG (WithReg Tid H)) :
    MG (WithReg Tid H)
      (Next (StG (WithReg Tid H)) (LShared.Sh (WithReg Tid H)) (TCtlG (WithReg Tid H)) Ret) := do
  modify (StG.regEnter t)
  let (n, why) ← tstepTD cfg m t c
  match (← get).regLeave t n cfg.noaliasExact with
  | .ok s => set s
  | .error (.ub why) => ub why
  | .error (.unsupported why) => unsupported why
  fnNofreeAfter why n

end

omit [LShared H] [HeapMem H] in
/-- On an empty registry, thread `t`'s entry changes nothing of a state whose thread is `t`, whose
environment holds and keeps nothing, and whose frames follow its active functions. -/
theorem StG.regEnter_empty {t : Tid} {s : StG (WithReg Tid H)} (hr : s.mem.reg = ∅)
    (hs : s.mem.self = t) (he : s.envHeld = []) (hk : s.envKept = [])
    (hf : LocFrame.sync s.active s.mem.locFrames = s.mem.locFrames) : s.regEnter t = s := by
  rcases s with ⟨⟨b, r, sf⟩⟩
  simp only at hr hs he hk hf
  subst hr hs he hk
  simp [StG.regEnter, hf]

/-- On an empty registry, the end of a step that spawned nothing changes nothing of a state without a
rooted activation whose environment holds and keeps nothing. -/
theorem StG.regLeave_empty {t : Tid} {n : Next (StG (WithReg Tid H)) (LShared.Sh (WithReg Tid H))
    (TCtlG (WithReg Tid H)) Ret} {tr : Bool} {s : StG (WithReg Tid H)} (hr : s.mem.reg = ∅)
    (he : s.envHeld = []) (hk : s.envKept = []) (ha : ∀ a ∈ s.acts, a.id = 0)
    (hn : (nextKid? n) = none) :
    s.regLeave t n tr = .ok s := by
  rcases s with ⟨⟨b, r, sf, l⟩⟩
  simp only at hr he hk ha
  subst hr he hk
  have hp : (∅ : Reg Tid).publish t _ = ∅ := Reg.publish_empty_unrooted t ha
  unfold StG.regLeave
  simp only [hn, Option.isSome_none, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  split <;> simp_all [Reg.dropThread] <;> rfl

/-- **The registry's bookkeeping is inert on a step that roots and spawns nothing**: a step of
`tstepT` from the state as the step over the registry enters it (`StG.regEnter`: the thread's
id set, the shadows and the environment's held pointers taken from the registry) that leaves the
registry empty, the environment holding and keeping nothing, no rooted
activation and spawns nothing (the first spawn starts the clocks, `Reg.hb`) runs as `tstepR`,
events, result and state.
On a thread's own state, the environment holding nothing, the entry changes nothing
(`StG.regEnter_empty`), so the step is `tstepT`'s from that state; on a child's first step it sets
the child's id, which its state holds as its parent's until then (`StG.child`). The hypotheses on
the step's end are assumed, not derived: that a module none of whose functions makes roots (no
`noalias`, `nofree`, `nofreeobj`, `captures`, ... parameter, `bindRoots`) and that does not spawn
has only such steps is not proved, nor that the step is the one over `Mem`. -/
theorem tstepR_inert {w : Who} {cfg : SemCfg} {m : Module} {t : Tid} {c : TCtlG (WithReg Tid H)} {o : Orc}
    {s s' : StG (WithReg Tid H)} {l : List Event}
    {x : Except Outcome (Next (StG (WithReg Tid H)) (LShared.Sh (WithReg Tid H))
      (TCtlG (WithReg Tid H)) Ret)}
    (h : (tstepT cfg m t c).run o (s.regEnter t) = .ret l (x, s'))
    (hr' : s'.mem.reg = ∅) (he' : s'.envHeld = []) (hk' : s'.envKept = [])
    (ha : ∀ a ∈ s'.acts, a.id = 0)
    (hn : ∀ n, x = .ok n → (nextKid? n) = none) :
    (tstepR cfg m t c).run o s = .ret l (x, s') := by
  have hm : ∀ (f : StG (WithReg Tid H) → StG (WithReg Tid H)) s,
      (modify f : MG (WithReg Tid H) Unit).run o s = .ret [] (.ok (), f s) := fun _ _ => rfl
  rw [tstepT_eq_tstepTD] at h
  unfold tstepR
  rw [SemM.run_bind_ok (hm _ s)]
  simp only [T.prepend_nil]
  rcases hr : (tstepTD cfg m t c).run o (s.regEnter t) with ⟨l₁, ⟨r₁, s₁⟩⟩ | d
  · cases r₁ with
    | error e =>
      rw [SemM.run_bind_error hr] at h
      rw [SemM.run_bind_error hr]; exact h
    | ok p =>
      obtain ⟨n, why⟩ := p
      rw [SemM.run_bind_ok hr] at h
      rw [SemM.run_bind_ok hr]
      have hw : (fnNofreeAfter why n : MG (WithReg Tid H) _).run o s₁ =
          .ret [] (match why with
            | some u => .error (.unsupported u)
            | none => .ok n, s₁) := by
        cases why <;> rfl
      rw [hw] at h
      simp only [T.prepend, List.append_nil, T.ret.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, hx, rfl⟩ := h
      have hk : nextKid? n = none := by
        cases why with
        | none => exact hn n hx.symm
        | some u =>
          obtain ⟨r, hr'⟩ := tstepTD_rets cfg m t c o _ _ _ _ hr rfl
          simp only at hr'; subst hr'; rfl
      have hl := StG.regLeave_empty (t := t) (tr := cfg.noaliasExact) hr' he' hk' ha hk
      rw [SemM.run_bind]
      show T.prepend l₁ (T.ret [] (Except.ok s₁, s₁) >>= _) = _
      simp only [T.ret_bind, T.prepend_nil, hl]
      show T.prepend l₁ ((set s₁ >>= fun _ => fnNofreeAfter why n : MG (WithReg Tid H) _).run o s₁) = _
      rw [SemM.run_bind_ok (rfl : (set s₁ : MG (WithReg Tid H) Unit).run o s₁ = .ret [] (.ok (), s₁)),
        hw]
      simp [T.prepend, hx]
  · rw [SemM.run_bind_div hr] at h; cases h

section
variable [Who]

/-- **The thread step over the registry**: `tstepR` in a module that spawns, the sequential step
otherwise (one thread: no other thread to publish to, the registry stays as it is), as `tstep`. In
a module that spawns, the step's deferred refusal is raised at its end (`raiseDeferred`), after the
registry's verdicts and the refusal `tstepR` raises. -/
def rstep (cfg : SemCfg) (m : Module) (t : Tid) (c : TCtlG (WithReg Tid H)) :
    MG (WithReg Tid H)
      (Next (StG (WithReg Tid H)) (LShared.Sh (WithReg Tid H)) (TCtlG (WithReg Tid H)) Ret) :=
  if m.spawns then haveI : Who := Who.ofTid t; tstepR cfg m t c >>= raiseDeferred
  else haveI : Who := Who.main; Next.ofSum <$> sstep cfg m c

/-- **The LLVM machine as a pool program over the registry** (docs: threads and GPU launches,
"Activations across threads"): `tprogG` over `WithReg Tid H`, whose shared part holds the registry
and the environment's held pointers, each thread step publishing and taking back its live rooted
activations (`rstep`), so that an activation's `noalias`, `nofreeobj` and parameter `nofree` limits,
and the liveness of its `captures` roots, bind every thread. -/
def tprogR (cfg : SemCfg) (m : Module) :
    Prog (StG (WithReg Tid H)) (LShared.Sh (WithReg Tid H)) Outcome Event (TCtlG (WithReg Tid H))
      Ret (LShared.Ev (WithReg Tid H)) :=
  { L := shLens, step := rstep cfg m, ext := LShared.ext, kind := MemInst.kind }

end

/-- In a module that spawns, the step over the registry is `tstepR`, then the step's deferred
refusal. -/
theorem rstep_spawns {cfg : SemCfg} {m : Module} (hm : m.spawns = true) (t : Tid)
    (c : TCtlG (WithReg Tid H)) :
    rstep cfg m t c = (haveI : Who := Who.ofTid t; tstepR cfg m t c >>= raiseDeferred) := by
  simp [rstep, hm]

end Reg

/-- The whole memory with the registry of the threads' live rooted activations. -/
abbrev RMem := WithReg Tid Mem

/-- The pool's start over the registry: the main thread alone, about to run `setup`, from the
empty memory and the empty registry; `spawns` as `WithReg.ownFrames` (pass `Module.spawns`). -/
def threadsInitR (setup : MG RMem CallTarget) (spawns : Bool := true) :
    Cfg (StG RMem) (Heap × Reg Tid) Event (TCtlG RMem) Ret :=
  let s : StG RMem := { mem := { base := Mem.empty, self := .root, ownFrames := spawns } }
  Cfg.init (shLens.get s) s (.init setup)

/-! ### Compiling the semantics at `RMem` in stages

The compiler specialises the thread step at each heap it runs on, and charges the whole of it to
the first declaration that runs there, against that declaration's heartbeats; it then reuses the
specialisation. The three definitions below run the step's parts at `RMem`, a part each, so that
`runThreadsR` and each of them stay well within the limit. They only stage the compilation. -/

/-- The machine step at `RMem`, as the main thread (`sstep`'s). -/
def rMachMain (cfg : SemCfg) (m : Module) (s : MState CallTarget CallFrame Ret) :
    MG RMem (MState CallTarget CallFrame Ret ⊕ Ret) :=
  haveI : Who := Who.main; mstep (sem cfg m) s

/-- The sequential step at `RMem` (`rstep` in a module that does not spawn). -/
def rSeqStep (cfg : SemCfg) (m : Module) (c : TCtlG RMem) : MG RMem (TCtlG RMem ⊕ Ret) :=
  haveI : Who := Who.main; sstep cfg m c

/-- Thread `t`'s machine step at `RMem` (`tstepR`'s). -/
def rMachThread (cfg : SemCfg) (m : Module) (t : Tid) (s : MState CallTarget CallFrame Ret) :
    MG RMem (MState CallTarget CallFrame Ret ⊕ Ret) :=
  haveI : Who := Who.ofTid t; machStep cfg m t s

/-- **A threaded run over the registry** of `f` with `args` (`tprogR`): the pool from
`threadsInitR`, scheduled and answered by `po`. -/
def runThreadsR (cfg : SemCfg) (m : Module) (f : FnId) (args : List Val) (po : POrc) :
    T (Ev Event Empty) (Out (StG RMem) (Heap × Reg Tid) Outcome Event (TCtlG RMem) Ret) :=
  Concurrency.run (tprogR cfg m) po (threadsInitR (entrySetup m f args) m.spawns)

end LLVM2Lean.IR
