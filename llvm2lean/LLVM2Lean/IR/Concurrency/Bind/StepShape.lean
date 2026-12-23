import Lean
import LLVM2Lean.IR.Concurrency.Bind.Guess
import FVM.Core.Effects.TickRead
import FVM.Core.Effects.Rets
import FVM.Libraries.Concurrency.Pool.Shape
import FVM.Libraries.Concurrency.Pool.Shape.Barrier
import FVM.Libraries.Concurrency.Pool.Reinterleave
import FVM.Core.Trace.Step
import FVM.Core.Choice.Partial
import FVM.Libraries.Concurrency.Pool.Replay

/-!
# What LLVM's thread steps end in

(docs: threads and GPU launches, "The machine as a pool program"; memory model and atomic orderings,
"From whole runs to in-order runs")

**No thread step requests a barrier** (`tstep_noBar`, `tprogG_noBarReq`), for every module,
configuration and heap: the thread program's step ends in a machine step's continuation, a
thread-library call's request (a spawn, a join, a blocking primitive's condition) or the thread's
end, never in `Wait.bar`. Barriers are requests of the launch's kernel program
(`IR/Concurrency/Launch.lean`), which this program does not run. So the bridge's hypothesis
`Prog.NoBarReq` holds of `tprogG` at every heap (`IR/Concurrency/Bind/Whole.lean`). Nor does a step
request a detach (`tprogG_noDetachReq`: LLVM2Lean models no `pthread_detach`) or spawn a thread of
kind `unsync` (`tprogG_syncSpawns`: `pthread_create` orders the spawn), at every heap, by the same
proof.

The proof follows the step's tail: a value a step's run returns is the value of a `pure` at the end
of one of its branches, or what a definition at the end returns (`Rets`,
`FVM/Core/Effects/Rets.lean`). One lemma per definition of the thread library that ends a step
(`syncRet_noBar`, `syncCall_noBar`, `threadCall_noBar`, `answerStep_noBar`, …), each by unfolding
it and closing the goal with `rets_tail`; what a step runs before its tail is not looked at. The
blocking primitives' steps are the library's, whose ends are its own lemmas (`FVM.SyncObjects`,
`SyncStep.run_rets`, …; `sync_rets`).

**What the mutex's steps return** (`RetsSame`: a value, and the state left as it was): around
its one access, `pthread_mutex_lock` and `_unlock` read no memory and change no state: the owner
word (`ownerWord?_same`), the success flag of the compare-exchange's result, `cmpxchgOk`'s
(`syncCasRes_same`), the decision after it, going on exactly when the flag is set
(`lockThen_same`, of `FVM.SyncObjects.Mutex.lockThen`), the owner check (`unlockCheck_same`). With a
run of a bind split at its parts
(`run_bind_ok_inv`), they give the accesses of the steps of a client of the mutex
(`LLVM2Lean/Tests/IR/Concurrency/MutexN.lean`, `accs_lock`).
-/

namespace LLVM2Lean.IR

open LLVM2Lean FVM FVM.Concurrency FVM.Memory.Binding FVM.Memory.WeakModels FVM.Memory.Races

variable {w : Who}

/-- **A step's end is not the constructor a predicate excludes**: the predicate's binders (one to
three, a request's fields) and the equation, which `cases` refutes. -/
macro "nx_absurd" : tactic => `(tactic| first
  | (intro _ _ _ _ h; cases h)
  | (intro _ _ _ h; cases h)
  | (intro _ _ h; cases h)
  | (intro _ h; cases h))

open Lean Elab Tactic Meta in
/-- **One step towards `Rets P x`**, chosen by the head of the computation `x`: a bind asks it of
the continuation only; a `pure` or a map at a tail is closed when its value is a constructor
other than the ones `P` excludes (`cases`); an error returns nothing; a branch is split; a `let`
is inlined; a local computation is closed by a hypothesis. -/
elab "rets_step" : tactic => do
  let g ← getMainGoal
  let t := (← instantiateMVars (← g.getType)).consumeMData.headBeta
  unless t.isAppOfArity ``FVM.Rets 6 do throwError "rets_step: not a Rets goal"
  let x := (t.getArg! 5).consumeMData.headBeta
  let run (stx : TSyntax `tactic) : TacticM Unit := evalTactic stx
  if x.isLet then run (← `(tactic| dsimp only)); return
  match x.getAppFn with
  | .const c _ =>
    if c == ``Bind.bind then run (← `(tactic| refine Rets.bind fun _ => ?_))
    else if c == ``Pure.pure then run (← `(tactic| exact Rets.pure (by nx_absurd)))
    else if c == ``Functor.map then run (← `(tactic| exact Rets.map (by nx_absurd)))
    else if c == ``MonadExcept.throw || c == ``MonadExceptOf.throw || c == ``throwThe ||
        c == ``LLVM2Lean.IR.ub || c == ``LLVM2Lean.IR.unsupported ||
        c == ``LLVM2Lean.IR.throwIllFormed then
      run (← `(tactic| exact Rets.throw _))
    else if c == ``ite || c == ``dite || (← isMatcher c) then
      run (← `(tactic| first | split | dsimp only))
    else throwError "rets_step: no rule for {c}"
  | .fvar _ => run (← `(tactic| assumption))
  | _ => run (← `(tactic| dsimp only))

/-- Close what `rets_step` can of a `Rets` goal; the goals left are definitions at a tail. -/
macro "rets_tail" : tactic => `(tactic| repeat' rets_step)

/-! The late answers and the registry's note of a mutex, condition or guard call (`syncLate`,
`syncNoted`) return what the step they wrap returns. -/

section SyncRets
variable {H : Type} [LShared H] {α : Type} {Q : α → Prop}

theorem syncLate_rets {m : Module} {f : ThreadFn} {e : EnvFrame} {args : List Val}
    {attr : Option Val} {x : MG H α} (hx : Rets Q x) : Rets Q (syncLate m f e args attr x) := by
  unfold syncLate
  exact Rets.bind_of hx fun _ hr => Rets.bind fun _ => Rets.bind fun _ => Rets.pure hr

theorem syncNoted_rets {e : EnvFrame} {f : ThreadFn} {n : FVM.SyncObjects.Note}
    {k : FVM.SyncObjects.ObjKind} {q : Ptr} {x : MG H α} (hx : Rets Q x) :
    Rets Q (syncNoted e f n k q x) :=
  FVM.SyncObjects.noted_rets hx

end SyncRets

/-- **Close the `Rets` goal of a blocking primitive's call or step** (`FVM.SyncObjects`, at LLVM's
accesses) by the library's lemma for it, and each of the goals it leaves (a step's control, a block
on a wake-up condition, the call's return) by `t`; through the call's late answers and its note
(`syncLate_rets`, `syncNoted_rets`) and a step's binds first. -/
syntax "sync_rets " tactic : tactic
macro_rules
  | `(tactic| sync_rets $t) => `(tactic| first
      | ((with_reducible apply syncLate_rets) <;> sync_rets $t)
      | ((with_reducible apply syncNoted_rets) <;> sync_rets $t)
      | exact Rets.throw _
      | ((first
          | with_reducible apply FVM.SyncObjects.Mutex.init_rets
          | with_reducible apply FVM.SyncObjects.Mutex.destroy_rets
          | with_reducible apply FVM.SyncObjects.Mutex.lock_rets
          | with_reducible apply FVM.SyncObjects.Mutex.lockByKind_rets
          | with_reducible apply FVM.SyncObjects.Mutex.trylock_rets
          | with_reducible apply FVM.SyncObjects.Mutex.unlockStatus_rets
          | with_reducible apply FVM.SyncObjects.Cond.init_rets
          | with_reducible apply FVM.SyncObjects.Cond.destroy_rets
          | with_reducible apply FVM.SyncObjects.Cond.signal_rets
          | with_reducible apply FVM.SyncObjects.Cond.waitStatus_rets
          | with_reducible apply FVM.SyncObjects.Cond.wait_rets
          | with_reducible apply FVM.SyncObjects.Guard.check_rets
          | with_reducible apply FVM.SyncObjects.Guard.release_rets
          | with_reducible apply FVM.SyncObjects.Guard.abort_rets) <;> intros <;> $t)
      | ((with_reducible refine Rets.bind fun _ => ?_) <;> sync_rets $t)
      | (skip <;> $t))

/-! ## No barrier request -/

section NoBar
variable {H : Type} [LShared H]

/-- **A step's end that is no barrier request.** -/
abbrev NoBarNx {σ μ C R : Type} (nx : Next σ μ C R) : Prop := ∀ q, nx ≠ .block (.bar q)

theorem syncRet_noBar (m : Module) (e : EnvFrame) (st : List CallFrame) (v : Val) :
    Rets NoBarNx (syncRet (H := H) m e st v) := by
  unfold syncRet; rets_tail

theorem syncStep_noBar (m : Module) (t : Tid) (e : EnvFrame) (st : List CallFrame)
    (x : SyncStep) : Rets NoBarNx (syncStep (H := H) m t e st x) :=
  FVM.SyncObjects.SyncStep.run_rets (fun _ _ h => by cases h) (fun _ _ _ _ h => by cases h)
    (fun _ _ _ _ h => by cases h)
    (fun _ => syncRet_noBar _ _ _ _) x

theorem syncCall_noBar (m : Module) (t : Tid) (f : ThreadFn) (args : List Val) (e : EnvFrame)
    (st : List CallFrame) : Rets NoBarNx (syncCall (H := H) m t f args e st) := by
  unfold syncCall; rets_tail
  all_goals first
    | sync_rets (first
        | exact syncRet_noBar _ _ _ _
        | exact Rets.pure (by intro _ h; cases h)
        | (intro _ h; cases h))
    | exact syncRet_noBar _ _ _ _

theorem threadCall_noBar (m : Module) (t : Tid) (f : ThreadFn) (dc : Decl) (e : EnvFrame)
    (st : List CallFrame) : Rets NoBarNx (threadCall (H := H) m t f dc e st) := by
  unfold threadCall; rets_tail
  all_goals first
    | exact syncRet_noBar _ _ _ _
    | exact syncCall_noBar _ _ _ _ _ _

theorem answerStep_noBar (m : Module) (a : ThreadAnswer) (e : EnvFrame) (st : List CallFrame) :
    Rets NoBarNx (answerStep (H := H) m a e st) := by
  unfold answerStep; rets_tail

theorem threadEnd_noBar (t : Tid) (r : Ret) : Rets NoBarNx (threadEnd (H := H) t r) := by
  unfold threadEnd; rets_tail

/-- **The thread step of a module that spawns ends in no barrier request.** -/
theorem tstepT_noBar (cfg : SemCfg) (m : Module) (t : Tid) (c : TCtlG H) :
    Rets NoBarNx (tstepT cfg m t c) := by
  unfold tstepT
  refine Rets.bind fun _ => ?_
  cases c with
  | init setup => exact Rets.map (by intro _ _ h; cases h)
  | mach s =>
    dsimp only
    split
    · exact threadCall_noBar _ _ _ _ _ _
    · refine Rets.bind fun x => ?_
      cases x with
      | inl s' => exact Rets.pure (by intro _ h; cases h)
      | inr r => exact threadEnd_noBar _ _
  | answer a e st => exact answerStep_noBar _ _ _ _
  | sync x e st => exact syncStep_noBar _ _ _ _ _
  | wait p k => exact Rets.pure (by intro _ h; cases h)

/-- **The step's deferred refusal, run**: `unsupported` with the noted reason, else the value it is
given, the state unchanged and nothing logged. -/
theorem raiseDeferred_run {α : Type} (v : α) (o : Orc) (s : StG H) :
    (raiseDeferred v : MG H α).run o s =
      .ret [] ((match s.deferWhy with
        | some w => .error (.unsupported w)
        | none => .ok v), s) := by
  show ((get : MG H (StG H)) >>= fun t => fnNofreeAfter t.deferWhy v).run o s = _
  rw [SemM.run_bind]
  show (T.ret [] (Except.ok s, s) >>= _) = _
  simp only [T.ret_bind, T.prepend_nil]
  cases h : s.deferWhy <;> rfl

/-- **The step's deferred refusal returns the value it is given**, or throws (`raiseDeferred`). -/
theorem raiseDeferred_rets {α : Type} {P : α → Prop} {v : α} (h : P v) :
    Rets P (raiseDeferred (H := H) v) := by
  unfold raiseDeferred fnNofreeAfter
  refine Rets.bind fun s => ?_
  split
  · exact Rets.throw _
  · exact Rets.pure h

/-- **The thread step ends in no barrier request**: in a module that spawns, `tstepT`'s, then the
step's deferred refusal; in one that does not, the sequential step's continuation or end
(`Next.ofSum`). -/
theorem tstep_noBar (cfg : SemCfg) (m : Module) (t : Tid) (c : TCtlG H) :
    Rets NoBarNx (tstep cfg m t c) := by
  unfold tstep
  split
  · exact Rets.bind_of (tstepT_noBar cfg m t c) fun _ h => raiseDeferred_rets h
  · refine Rets.map fun x => ?_
    cases x <;> intro _ h <;> cases h

/-- **LLVM's thread program never requests a barrier** (`Prog.NoBarReq`), over every heap, for
every module and configuration: the hypothesis the bridge between the whole-run and the in-order
judgements asks of a module (`IR/Concurrency/Bind/Whole.lean`). -/
theorem tprogG_noBarReq (cfg : SemCfg) (m : Module) : (tprogG (H := H) cfg m).NoBarReq :=
  fun i c o s _ nx s' h => tstep_noBar cfg m i c o s _ nx s' h

end NoBar

/-- **Over the whole memory too** (`tprog`, `tprogG` at `Mem`). -/
theorem tprog_noBarReq (cfg : SemCfg) (m : Module) :
    (tprog cfg m).NoBarReq :=
  fun i c o s _ nx s' h => tstep_noBar (H := Mem) cfg m i c o s _ nx s' h

/-! ## No detach request, no unordered spawn -/

section noDetach
variable {H : Type} [LShared H]

theorem syncRet_noDetach (m : Module) (e : EnvFrame) (st : List CallFrame) (v : Val) :
    Rets Next.NoDetachReq (syncRet (H := H) m e st v) := by
  unfold syncRet; rets_tail

theorem syncStep_noDetach (m : Module) (t : Tid) (e : EnvFrame) (st : List CallFrame)
    (x : SyncStep) : Rets Next.NoDetachReq (syncStep (H := H) m t e st x) :=
  FVM.SyncObjects.SyncStep.run_rets (fun _ => by nx_absurd) (fun _ _ _ => by nx_absurd)
    (fun _ _ _ => by nx_absurd)
    (fun _ => syncRet_noDetach _ _ _ _) x

theorem syncCall_noDetach (m : Module) (t : Tid) (f : ThreadFn) (args : List Val) (e : EnvFrame)
    (st : List CallFrame) : Rets Next.NoDetachReq (syncCall (H := H) m t f args e st) := by
  unfold syncCall; rets_tail
  all_goals first
    | sync_rets (first
        | exact syncRet_noDetach _ _ _ _
        | exact Rets.pure (by nx_absurd)
        | nx_absurd)
    | exact syncRet_noDetach _ _ _ _

theorem threadCall_noDetach (m : Module) (t : Tid) (f : ThreadFn) (dc : Decl) (e : EnvFrame)
    (st : List CallFrame) : Rets Next.NoDetachReq (threadCall (H := H) m t f dc e st) := by
  unfold threadCall; rets_tail
  all_goals first
    | exact syncRet_noDetach _ _ _ _
    | exact syncCall_noDetach _ _ _ _ _ _

theorem answerStep_noDetach (m : Module) (a : ThreadAnswer) (e : EnvFrame) (st : List CallFrame) :
    Rets Next.NoDetachReq (answerStep (H := H) m a e st) := by
  unfold answerStep; rets_tail

theorem threadEnd_noDetach (t : Tid) (r : Ret) : Rets Next.NoDetachReq (threadEnd (H := H) t r) := by
  unfold threadEnd; rets_tail

theorem tstepT_noDetach (cfg : SemCfg) (m : Module) (t : Tid) (c : TCtlG H) :
    Rets Next.NoDetachReq (tstepT cfg m t c) := by
  unfold tstepT
  refine Rets.bind fun _ => ?_
  cases c with
  | init setup => exact Rets.map (by nx_absurd)
  | mach s =>
    dsimp only
    split
    · exact threadCall_noDetach _ _ _ _ _ _
    · refine Rets.bind fun x => ?_
      cases x with
      | inl s' => exact Rets.pure (by nx_absurd)
      | inr r => exact threadEnd_noDetach _ _
  | answer a e st => exact answerStep_noDetach _ _ _ _
  | sync x e st => exact syncStep_noDetach _ _ _ _ _
  | wait p k => exact Rets.pure (by nx_absurd)

/-- **The thread step ends in no detach request (`Next.NoDetachReq`): LLVM2Lean models no `pthread_detach`**: in a module that spawns, `tstepT`'s, then the step's
deferred refusal; in one that does not, the sequential step's continuation or end (`Next.ofSum`). -/
theorem tstep_noDetach (cfg : SemCfg) (m : Module) (t : Tid) (c : TCtlG H) :
    Rets Next.NoDetachReq (tstep cfg m t c) := by
  unfold tstep
  split
  · exact Rets.bind_of (tstepT_noDetach cfg m t c) fun _ h => raiseDeferred_rets h
  · refine Rets.map fun x => ?_
    cases x <;> nx_absurd

end noDetach

section syncSpawns
variable {H : Type} [LShared H]

theorem syncRet_syncSpawns (m : Module) (e : EnvFrame) (st : List CallFrame) (v : Val) :
    Rets Next.NoUnsyncSpawn (syncRet (H := H) m e st v) := by
  unfold syncRet; rets_tail

theorem syncStep_syncSpawns (m : Module) (t : Tid) (e : EnvFrame) (st : List CallFrame)
    (x : SyncStep) : Rets Next.NoUnsyncSpawn (syncStep (H := H) m t e st x) :=
  FVM.SyncObjects.SyncStep.run_rets (fun _ => by nx_absurd) (fun _ _ _ => by nx_absurd)
    (fun _ _ _ => by nx_absurd)
    (fun _ => syncRet_syncSpawns _ _ _ _) x

theorem syncCall_syncSpawns (m : Module) (t : Tid) (f : ThreadFn) (args : List Val) (e : EnvFrame)
    (st : List CallFrame) : Rets Next.NoUnsyncSpawn (syncCall (H := H) m t f args e st) := by
  unfold syncCall; rets_tail
  all_goals first
    | sync_rets (first
        | exact syncRet_syncSpawns _ _ _ _
        | exact Rets.pure (by nx_absurd)
        | nx_absurd)
    | exact syncRet_syncSpawns _ _ _ _

theorem threadCall_syncSpawns (m : Module) (t : Tid) (f : ThreadFn) (dc : Decl) (e : EnvFrame)
    (st : List CallFrame) : Rets Next.NoUnsyncSpawn (threadCall (H := H) m t f dc e st) := by
  unfold threadCall; rets_tail
  all_goals first
    | exact syncRet_syncSpawns _ _ _ _
    | exact syncCall_syncSpawns _ _ _ _ _ _

theorem answerStep_syncSpawns (m : Module) (a : ThreadAnswer) (e : EnvFrame) (st : List CallFrame) :
    Rets Next.NoUnsyncSpawn (answerStep (H := H) m a e st) := by
  unfold answerStep; rets_tail

theorem threadEnd_syncSpawns (t : Tid) (r : Ret) : Rets Next.NoUnsyncSpawn (threadEnd (H := H) t r) := by
  unfold threadEnd; rets_tail

theorem tstepT_syncSpawns (cfg : SemCfg) (m : Module) (t : Tid) (c : TCtlG H) :
    Rets Next.NoUnsyncSpawn (tstepT cfg m t c) := by
  unfold tstepT
  refine Rets.bind fun _ => ?_
  cases c with
  | init setup => exact Rets.map (by nx_absurd)
  | mach s =>
    dsimp only
    split
    · exact threadCall_syncSpawns _ _ _ _ _ _
    · refine Rets.bind fun x => ?_
      cases x with
      | inl s' => exact Rets.pure (by nx_absurd)
      | inr r => exact threadEnd_syncSpawns _ _
  | answer a e st => exact answerStep_syncSpawns _ _ _ _
  | sync x e st => exact syncStep_syncSpawns _ _ _ _ _
  | wait p k => exact Rets.pure (by nx_absurd)

/-- **The thread step ends in no spawn of kind `unsync` (`Next.NoUnsyncSpawn`): `pthread_create` orders the spawn**: in a module that spawns, `tstepT`'s, then the step's
deferred refusal; in one that does not, the sequential step's continuation or end (`Next.ofSum`). -/
theorem tstep_syncSpawns (cfg : SemCfg) (m : Module) (t : Tid) (c : TCtlG H) :
    Rets Next.NoUnsyncSpawn (tstep cfg m t c) := by
  unfold tstep
  split
  · exact Rets.bind_of (tstepT_syncSpawns cfg m t c) fun _ h => raiseDeferred_rets h
  · refine Rets.map fun x => ?_
    cases x <;> nx_absurd

end syncSpawns

/-- **LLVM's thread program never requests a detach** (`Prog.NoDetachReq`), over every heap. -/
theorem tprogG_noDetachReq {H : Type} [LShared H] (cfg : SemCfg) (m : Module) :
    (tprogG (H := H) cfg m).NoDetachReq :=
  Prog.NoDetachReq.of_rets fun i c => tstep_noDetach cfg m i c

/-- **LLVM's thread program orders every spawn** (`Prog.SyncSpawns`), over every heap. -/
theorem tprogG_syncSpawns {H : Type} [LShared H] (cfg : SemCfg) (m : Module) :
    (tprogG (H := H) cfg m).SyncSpawns :=
  Prog.SyncSpawns.of_rets fun i c => tstep_syncSpawns cfg m i c

/-! ## Runs that return, part by part -/

section Runs
variable {ε σ E α β : Type}

/-- **A run of a bind that returns**: its first part returned, then its continuation did. -/
theorem run_bind_ok_inv {x : SemM ε σ E α} {f : α → SemM ε σ E β} {o : Orc} {s s' : σ}
    {l : List E} {b : β} (h : (x >>= f).run o s = .ret l (.ok b, s')) :
    ∃ l₁ a s₁ l₂, x.run o s = .ret l₁ (.ok a, s₁) ∧ (f a).run o s₁ = .ret l₂ (.ok b, s') := by
  rw [SemM.run_bind] at h
  cases hr : x.run o s with
  | div d => rw [hr] at h; cases h
  | ret l₁ p =>
    obtain ⟨r₁, s₁⟩ := p
    rw [hr] at h
    cases r₁ with
    | error e => simp [T.ret_bind] at h
    | ok a =>
      simp only [T.ret_bind] at h
      obtain ⟨l₂, h₂, -⟩ := T.prepend_eq_ret h
      exact ⟨l₁, a, s₁, l₂, rfl, h₂⟩

/-- **What a computation returns, leaving the state as it found it**: every finished run that
returns returns a value satisfying `P` and ends in the state it started in. -/
def RetsSame (P : α → Prop) (x : SemM ε σ E α) : Prop :=
  ∀ o s l a s₁, x.run o s = .ret l (.ok a, s₁) → P a ∧ s₁ = s

theorem RetsSame.pure {P : α → Prop} {a : α} (h : P a) : RetsSame P (pure a : SemM ε σ E α) :=
  fun _ _ _ _ _ hr => by cases hr; exact ⟨h, rfl⟩

theorem RetsSame.throw {P : α → Prop} (e : ε) : RetsSame P (throw e : SemM ε σ E α) :=
  fun _ _ _ _ _ hr => by cases hr

theorem RetsSame.bind {P : β → Prop} {Q : α → Prop} {x : SemM ε σ E α} {f : α → SemM ε σ E β}
    (hx : RetsSame Q x) (hf : ∀ a, Q a → RetsSame P (f a)) : RetsSame P (x >>= f) := by
  intro o s l b s₂ h
  obtain ⟨l₁, a, s₁, l₂, h1, h2⟩ := run_bind_ok_inv h
  obtain ⟨hq, hs⟩ := hx o s l₁ a s₁ h1
  obtain ⟨hp, hs'⟩ := hf a hq o s₁ l₂ b s₂ h2
  exact ⟨hp, hs'.trans hs⟩

theorem RetsSame.mono {P Q : α → Prop} {x : SemM ε σ E α} (hx : RetsSame P x)
    (h : ∀ a, P a → Q a) : RetsSame Q x :=
  fun o s l a s₁ hr => let ⟨hp, hs⟩ := hx o s l a s₁ hr; ⟨h a hp, hs⟩

end Runs

/-! ## What the mutex's steps return

The decisions of `pthread_mutex_lock` and `_unlock` around their one access read no memory and
leave the state alone: the owner word (`ownerWord?`), the value and success flag the
compare-exchange returned (`syncCasRes`: the flag is `cmpxchgOk` of the result), the decision
after it (`FVM.SyncObjects.Mutex.lockThen`: going on exactly when the flag is set), the owner check
(`FVM.SyncObjects.Mutex.unlockCheck`). -/

section Mutex
variable {H : Type} [LShared H]

omit [LShared H] in
theorem ownerWord?_same (i : Nat) :
    RetsSame (· = ownerWord i) (ownerWord? i : MG H (BitVec 32)) := by
  unfold ownerWord?
  dsimp only
  split
  · exact RetsSame.pure rfl
  · exact RetsSame.bind (Q := fun _ => True) (RetsSame.throw _) fun _ _ => RetsSame.pure rfl

/-- An integer operand of width `w` read from `v` is `v`'s payload. -/
theorem asInt_same (w : Nat) (v : Val) :
    RetsSame (fun x => v = .int w x) (Val.asInt (m := MG H) w v) := by
  unfold Val.asInt
  split
  · split
    · next h => subst h; exact RetsSame.pure rfl
    · exact RetsSame.throw _
  · exact RetsSame.throw _

theorem syncInt_same (w : Nat) (v : Val) : RetsSame (fun _ => True) (syncInt (H := H) w v) := by
  unfold syncInt
  refine RetsSame.bind (asInt_same w v) fun x _ => ?_
  split
  · exact RetsSame.pure trivial
  · exact RetsSame.throw _

/-- **The success flag `syncCasRes` reads off a compare-exchange's result is `cmpxchgOk`'s.** -/
theorem syncCasRes_same (v : Val) :
    RetsSame (fun p => p.2 = cmpxchgOk v) (syncCasRes (H := H) 32 v) := by
  unfold syncCasRes
  split
  · refine RetsSame.bind (syncInt_same 32 _) fun x _ => ?_
    refine RetsSame.bind (asInt_same 1 _) fun pv hpv => ?_
    cases pv with
    | val b => subst hpv; exact RetsSame.pure rfl
    | poison => exact RetsSame.throw _
  · exact RetsSame.throw _

omit [LShared H] in
/-- **A lock goes on exactly when its compare-exchange took the mutex**
(`FVM.SyncObjects.Mutex.lockThen` with a return that goes on), whatever the accesses `A` whose mutex at
`q` is of POSIX's default kind (`FVM.SyncObjects.Mutex.lockThen_posixDefault`): under another kind a
relock returns an error or blocks. -/
theorem lockThen_same {C R σ' μ V : Type} {A : FVM.SyncObjects.SyncOps Outcome (StG H) Event μ Ptr V}
    (w : BitVec 32) (q : Ptr) (old : BitVec 32) (ok : Bool) (next retry : C)
    (hA : A.mutexKind q = pure .posixDefault) :
    RetsSame (fun nx => (∃ c, nx = .cont c) ↔ ok = true)
      (FVM.SyncObjects.Mutex.lockThen (σ' := σ') (R := R) A w q old ok (fun _ => pure (.cont next))
        retry) := by
  rw [FVM.SyncObjects.Mutex.lockThen_posixDefault hA]
  split
  · next h => exact RetsSame.pure ⟨fun _ => h, fun _ => ⟨_, rfl⟩⟩
  · next h =>
    split
    · exact RetsSame.throw _
    · split
      · exact RetsSame.throw _
      · exact RetsSame.pure ⟨fun ⟨_, hc⟩ => (by cases hc), fun h' => absurd h' h⟩

omit [LShared H] in
theorem unlockCheck_same (w old : BitVec 32) :
    RetsSame (fun _ => True) (FVM.SyncObjects.Mutex.unlockCheck w old : MG H Unit) := by
  unfold FVM.SyncObjects.Mutex.unlockCheck
  split
  · exact RetsSame.pure trivial
  · exact RetsSame.throw _

end Mutex

end LLVM2Lean.IR
