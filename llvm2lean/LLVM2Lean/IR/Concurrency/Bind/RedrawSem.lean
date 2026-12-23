import LLVM2Lean.IR.Sem.Sys.Ops
import LLVM2Lean.IR.Concurrency.Bind.Redraw

/-!
# The semantics draws its choices again from another log

Over the guessing heap (`GMem pk`, `IR/Concurrency/Bind/Guess.lean`) with a redrawable choice
function `pk` (`Pick.Redraw`), LLVM's thread step draws its choices again from any other log
(`Redraws`, `IR/Concurrency/Bind/Redraw.lean`) when the frame semantics' three entries and the
thread library's three steps do (`ThreadRedraw`). This module proves it, **for every module and
configuration**, by an induction over the semantics, in the pattern of the counters'
(`IR/Concurrency/Bind/TicksSem.lean`):

* **one lemma per definition** that runs in the monad, `X_redraws : Redraws pk _ (X ..)`, in the
  order of the semantics' modules, each proved by unfolding `X` and closing the goal with
  `redraws`, the walker (`semwalk`) on `Redraws` goals with the registered lemmas;
* **the state**: the semantics reads the state (`get`) and goes on with a computation that does not
  depend on the log (`LogIndep`: the guessing heap's views, stack, records and hooks read the thread
  part, never the log), and changes it (`modify`) by functions that keep the log and the counters
  and commute with replacing the log (`LogComm`); both side conditions hold by definition, and the
  walker's discharger closes them by `rfl`;
* **the oracles**: a choice (`choose`, `decode`, `either`) reads its oracle at its counter and never
  the log, so it is drawn again at the same oracle;
* **the thread step's one whole-state `set`** (`machStep`, which writes back the state it read after
  the machine step with the activation ids moved): a rule for a write of a function of the state
  just read, after a check that reads and writes no state (`Redraws.get_check_set`, `Inert`);
* **the branches on the whole memory** (`LHeap.wholeMem`), which the guessing heap does not offer,
  are closed by their contradictory equation (`redraws_absurd`);
* **a spawn**: `pthread_create` hands its child a copy of the state it read, so a thread-library
  call draws again with the child's state up to its log (`StepRedraws`, `NextLogEqv`);
* **the thread step** (`ThreadRedraw`, `threadRedraw`, `tstep_stepRedraws`) from the controls
  `CtlCond S` admits, when the setups `S` admits draw again; so a step is drawn again from a shared
  part with another log (`tprogG_redrawLog`); with nothing shared beside the log, that
  is `Prog.RedrawOn` with no keys, for every module (`tprogG_redrawOn`), and the relabelling bridge
  needs no draw hypothesis (`llvm_reports_relabel_entry_redraw`).

**Kept in step with the semantics**: a definition added to the semantics that runs in the monad
needs its registered lemma here, after the counters' one (`TicksSem.lean`), and before the
definitions that call it.
-/

open Lean Elab Tactic Meta

namespace LLVM2Lean.IR

open LLVM2Lean FVM FVM.Concurrency FVM.Memory.Binding FVM.Memory.WeakModels FVM.Memory.Races

section
variable {pk : Pick}

/-! ## The walker's kit -/

/-- **A continuation of the state read that does not depend on the log**: the same computation
from the state with its log replaced. -/
def LogIndep {β : Type} (k : StG (GMem pk) → β) : Prop :=
  ∀ (t : StG (GMem pk)) (lg : GLog), k (t.withLog lg) = k t

/-- **A change of the state that keeps the log and the counters and commutes with replacing the
log.** -/
def LogComm (f : StG (GMem pk) → StG (GMem pk)) : Prop :=
  (∀ (t : StG (GMem pk)) (lg : GLog), f (t.withLog lg) = (f t).withLog lg) ∧
    (∀ t, (f t).mem.log = t.mem.log) ∧ ∀ t, HasTicks.ticks (f t) = HasTicks.ticks t

@[semwalk]
theorem Redraws.decode {α : Type} (k : ChoiceKind) (dec : Nat → α) :
    Redraws pk α (FVM.decode k dec) := by
  rw [decode_eq_map]; exact Redraws.map _ (Redraws.choose k)

@[semwalk]
theorem Redraws.chooseBool (k : ChoiceKind) : Redraws pk Bool (FVM.chooseBool k) :=
  Redraws.decode k _

@[semwalk]
theorem Redraws.chooseEnv : Redraws pk Nat FVM.chooseEnv := Redraws.choose .env

@[semwalk]
theorem Redraws.either {α : Type} (k : ChoiceKind) {x y : MG (GMem pk) α}
    (hx : Redraws pk α x) (hy : Redraws pk α y) : Redraws pk α (FVM.either k x y) := by
  unfold FVM.either
  refine Redraws.bind (Redraws.chooseBool k) fun b => ?_
  cases b
  · exact hy
  · exact hx

@[semwalk]
theorem Redraws.throwThe {α : Type} (e : Outcome) :
    Redraws pk α (throwThe Outcome e : MG (GMem pk) α) :=
  Redraws.throw e

@[semwalk]
theorem Redraws.emit (e : Event) : Redraws pk Unit (SemM.emit e : MG (GMem pk) Unit) :=
  ⟨SemM.emit_tickRead e, LogBlind.shRedraw fun _ _ _ _ _ h => by
    cases h; exact ⟨rfl, fun _ => rfl⟩⟩

@[semwalk]
theorem Redraws.liftExceptCore {α : Type} (x : Except Outcome α) :
    Redraws pk α (_root_.liftExcept x : MG (GMem pk) α) := by
  cases x
  · exact Redraws.throw _
  · exact Redraws.pure _

/-- **Reading the state, then going on with a computation that does not depend on the log.** -/
@[semwalk]
theorem Redraws.get_bind {β : Type} {k : StG (GMem pk) → MG (GMem pk) β}
    (hk : LogIndep k) (hk' : ∀ t, Redraws pk β (k t)) :
    Redraws pk β (MonadState.get >>= k) := by
  refine ⟨fun s => TickReadAt.get_bind ((hk' s).1 s), ?_⟩
  intro o s l r s₁ h
  rw [SemM.run_bind, SemM.run_get] at h
  simp only [T.ret_bind, T_prepend_nil] at h
  obtain ⟨d, hd, hx⟩ := (hk' s).2 o s l r s₁ h
  refine ⟨d, hd, fun lg => ?_⟩
  obtain ⟨o', ho', hr'⟩ := hx lg
  refine ⟨o', ho', ?_⟩
  rw [SemM.run_bind, SemM.run_get]
  simp only [T.ret_bind, T_prepend_nil]
  rw [hk]; exact hr'

/-- **A change of the state that commutes with replacing the log.** -/
@[semwalk]
theorem Redraws.modify {f : StG (GMem pk) → StG (GMem pk)} (hf : LogComm f) :
    Redraws pk PUnit (modify f) :=
  (LogFree.modify hf.1 hf.2.1 hf.2.2).redraws

@[semwalk]
theorem Redraws.modifyThe {f : StG (GMem pk) → StG (GMem pk)} (hf : LogComm f) :
    Redraws pk PUnit (modifyThe (StG (GMem pk)) f) :=
  Redraws.modify hf

@[semwalk]
theorem Redraws.discard {α : Type} {x : MG (GMem pk) α} (hx : Redraws pk α x) :
    Redraws pk PUnit (Functor.discard x) :=
  SemM.Closed.discard hx

@[semwalk]
theorem Redraws.mapRev {α β : Type} {x : MG (GMem pk) α} {f : α → β}
    (hx : Redraws pk α x) : Redraws pk β (x <&> f) :=
  Redraws.map f hx

@[semwalk]
theorem Redraws.mapM {α β : Type} {f : α → MG (GMem pk) β} (hf : ∀ a, Redraws pk β (f a))
    (l : List α) : Redraws pk (List β) (l.mapM f) :=
  SemM.Closed.mapM hf l

@[semwalk]
theorem Redraws.foldlM {α γ : Type} {f : γ → α → MG (GMem pk) γ}
    (hf : ∀ b a, Redraws pk γ (f b a)) (l : List α) (b : γ) :
    Redraws pk γ (l.foldlM f b) :=
  SemM.Closed.foldlM hf l b

@[semwalk]
theorem Redraws.forIn_range {γ : Type} {r : Std.Legacy.Range}
    {f : Nat → γ → MG (GMem pk) (ForInStep γ)}
    (hf : ∀ a b, Redraws pk (ForInStep γ) (f a b))
    (b : γ) : Redraws pk γ (ForIn.forIn r b f) := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']; exact Redraws.forIn hf _ b

end

/-! ## The tactic -/

/-- Close the goal by a hypothesis of the form `∀ .., Redraws _ _ _` (an induction hypothesis, a
computation's assumption), if one applies. -/
def applyRedrawsHyp (g : MVarId) : TacticM Bool := do
  let found ← g.withContext do
    for d in (← getLCtx) do
      if d.isImplementationDetail then continue
      let concl ← forallTelescope (← instantiateMVars d.type) fun _ b => pure b.getAppFn
      unless concl.isConstOf ``LLVM2Lean.IR.Redraws do continue
      if let some gs ← observing? (g.apply d.toExpr) then return some gs
    return none
  match found with
  | some gs => replaceMainGoal gs; return true
  | none => return false

/-- Apply a hypothesis of the form `∀ .., Redraws _ _ _` to the goal. -/
elab "redraws_hyp" : tactic => do
  unless ← applyRedrawsHyp (← getMainGoal) do throwError "redraws_hyp: no hypothesis applies"

/-- Close the goal by a hypothesis `a = b` whose sides reduce to different constructors: an
unreachable branch (a match on the whole memory, which the guessing heap does not offer). -/
elab "redraws_absurd" : tactic => do
  let g ← getMainGoal
  let closed ← g.withContext do
    for d in (← getLCtx) do
      if d.isImplementationDetail then continue
      unless (← instantiateMVars d.type).isAppOfArity ``Eq 3 do continue
      let s ← saveState
      try
        let gs ← g.cases d.fvarId
        if gs.isEmpty then return true
        s.restore
      catch _ => s.restore
    return false
  if closed then replaceMainGoal [] else throwError "redraws_absurd: no contradictory equation"

/-- Close a `Redraws` goal with the walker (`semwalk`) and the registered lemmas `X_redraws`. The
discharger closes the side goals of a `get` (`LogIndep`) and a `modify` (`LogComm`), which hold by
definition over the guessing heap, and applies a hypothesis (an induction hypothesis, a
computation's assumption). -/
macro "redraws" : tactic =>
  `(tactic| semwalk (disch := first
    | exact fun _ _ => rfl
    | exact ⟨fun _ _ => rfl, fun _ => rfl, fun _ => rfl⟩
    | redraws_hyp
    | redraws_absurd))

/-- Prove `Redraws pk _ (c ..)` by unfolding `c`. -/
macro "redraws_def " c:ident : tactic => `(tactic| (unfold $c:ident; redraws))

/-- **A guessing heap whose requests draw again** (`HeapRedraw`): the walker's hypothesis on the
choice function, met by every redrawable choice function (`heapRedraws_of_pick`). -/
class HeapRedraws (pk : Pick) : Prop where
  /-- its requests, run and refused if `unordered`, draw again from any log -/
  access : HeapRedraw pk

theorem heapRedraws_of_pick {pk : Pick} (hp : Pick.Redraw pk) : HeapRedraws pk :=
  ⟨heapRedraw_of_pick hp⟩

instance : HeapRedraws pickO := ⟨heapRedraw_pickO⟩
instance : HeapRedraws pickSCO := ⟨heapRedraw_pickSCO⟩

/- The semantics' lemmas are stated over one choice function whose heap draws again (the section
variable `[HeapRedraws pk]`), whether or not the definition issues a request. -/
set_option linter.unusedSectionVars false

/-! ## The state and the values -/

section
variable {pk : Pick} {w : Who}

@[semwalk]
theorem getAddrs_redraws : Redraws pk _ (getAddrs (H := GMem pk)) := by redraws_def getAddrs
@[semwalk]
theorem memRead_redraws {α : Type} (f : Mem → Except Outcome α) :
    Redraws pk α (memRead (H := GMem pk) f) := by redraws_def memRead
@[semwalk]
theorem memWrite_redraws (f) : Redraws pk _ (memWrite (H := GMem pk) f) := by
  redraws_def memWrite
@[semwalk]
theorem stackWrite_redraws (f) : Redraws pk _ (stackWrite (H := GMem pk) f) := by
  redraws_def stackWrite
@[semwalk]
theorem liftMem_redraws {α : Type} (f : Mem → Except Outcome (α × Mem)) :
    Redraws pk α (liftMem (H := GMem pk) f) := by redraws_def liftMem
@[semwalk]
theorem raiseDeferred_redraws {α : Type} (v : α) :
    Redraws pk _ (raiseDeferred (H := GMem pk) v) := by
  unfold raiseDeferred fnNofreeAfter; redraws
@[semwalk]
theorem checkForeign_redraws (s b x c n w d) :
    Redraws pk _ (checkForeign (H := GMem pk) s b x c n w d) := by
  redraws_def checkForeign
@[semwalk]
theorem callbacksForbidden_redraws :
    Redraws pk _ (callbacksForbidden (H := GMem pk)) := by
  redraws_def callbacksForbidden


@[semwalk]
theorem throwIllFormed_redraws {α : Type} (w) :
    Redraws pk _ (throwIllFormed (m := MG (GMem pk)) (α := α) w) :=
  Redraws.throw _
@[semwalk]
theorem Val.asInt_redraws (w v) : Redraws pk _ (Val.asInt (m := MG (GMem pk)) w v) := by
  redraws_def Val.asInt
@[semwalk]
theorem Val.asIntLanes_redraws (w v) :
    Redraws pk _ (Val.asIntLanes (m := MG (GMem pk)) w v) := by
  redraws_def Val.asIntLanes
@[semwalk]
theorem Val.asPtr_redraws (v) :
    Redraws pk _ (Val.asPtr (m := MG (GMem pk)) v) := by redraws_def Val.asPtr
@[semwalk]
theorem Val.asVec_redraws (v) :
    Redraws pk _ (Val.asVec (m := MG (GMem pk)) v) := by redraws_def Val.asVec
@[semwalk]
theorem IBinOp.run_redraws (op fl w) (x y : PVal w) :
    Redraws pk _ (IBinOp.run (m := MG (GMem pk)) op fl x y) := by redraws_def IBinOp.run
@[semwalk]
theorem IBinOp.runLanes_redraws (op fl w) (xs ys : List (PVal w)) :
    Redraws pk _ (IBinOp.runLanes (m := MG (GMem pk)) op fl xs ys) := by
  redraws_def IBinOp.runLanes
@[semwalk]
theorem PVal.getDefined_redraws (why w) (x : PVal w) :
    Redraws pk _ (PVal.getDefined (m := MG (GMem pk)) why x) := by redraws_def PVal.getDefined
@[semwalk]
theorem Val.binOp_redraws (op fl w a b) :
    Redraws pk _ (Val.binOp (m := MG (GMem pk)) op fl w a b) := by
  redraws_def Val.binOp
@[semwalk]
theorem Val.icmp_redraws (p sg w a b) :
    Redraws pk _ (Val.icmp (m := MG (GMem pk)) p sg w a b) := by
  redraws_def Val.icmp
@[semwalk]
theorem Val.cast_redraws (op fl w v a) :
    Redraws pk _ (Val.cast (m := MG (GMem pk)) op fl w v a) := by
  redraws_def Val.cast
@[semwalk]
theorem Val.select1_redraws (t c a b) :
    Redraws pk _ (Val.select1 (m := MG (GMem pk)) t c a b) := by
  redraws_def Val.select1
@[semwalk]
theorem Val.select_redraws (t c a b) :
    Redraws pk _ (Val.select (m := MG (GMem pk)) t c a b) := by
  redraws_def Val.select
@[semwalk]
theorem Val.asCond_redraws (w why c) :
    Redraws pk _ (Val.asCond (m := MG (GMem pk)) w why c) := by
  redraws_def Val.asCond


end

/-! ## A step's end up to the logs of a spawned child's state -/

section
variable {pk : Pick}

/-- **Two ends of a step equal but for the log of a spawned child's starting state.** -/
inductive NextLogEqv {μ C R : Type} :
    Next (StG (GMem pk)) μ C R → Next (StG (GMem pk)) μ C R → Prop where
  /-- the same end -/
  | refl (nx : Next (StG (GMem pk)) μ C R) : NextLogEqv nx nx
  /-- the same child and continuation, the child's starting state with another log -/
  | spawn (c₀ : C) (s₀ : StG (GMem pk)) (k : Tid → C) (lg : GLog) :
      NextLogEqv (.spawn c₀ s₀ k) (.spawn c₀ (s₀.withLog lg) k)

/-- **Two results of a step equal but for the log of a spawned child's starting state.** -/
inductive ResLogEqv {μ C R : Type} :
    Except Outcome (Next (StG (GMem pk)) μ C R) →
      Except Outcome (Next (StG (GMem pk)) μ C R) →
      Prop where
  /-- the same error -/
  | error (e : Outcome) : ResLogEqv (.error e) (.error e)
  /-- ends equal but for a child's log -/
  | ok {nx nx' : Next (StG (GMem pk)) μ C R} : NextLogEqv nx nx' → ResLogEqv (.ok nx) (.ok nx')

theorem ResLogEqv.refl {μ C R : Type} :
    ∀ r : Except Outcome (Next (StG (GMem pk)) μ C R), ResLogEqv r r
  | .error e => .error e
  | .ok nx => .ok (.refl nx)

/-- **A step that draws again, its end up to the log of a spawned child's state** (`Redraws` with
the ends related by `ResLogEqv`): `pthread_create` hands the child the state it read. -/
def StepRedraws {μ C R : Type} (x : MG (GMem pk) (Next (StG (GMem pk)) μ C R)) : Prop :=
  TickRead x ∧
  ∀ (o : Orc) (s : StG (GMem pk)) (l : List Event)
    (r : Except Outcome (Next (StG (GMem pk)) μ C R))
    (s₁ : StG (GMem pk)), x.run o s = .ret l (r, s₁) →
    ∃ d : GLog, s₁.mem.log = s.mem.log ++ d ∧
      ∀ lg : GLog, ∃ (o' : Orc) (r' : Except Outcome _),
      Orc.AgreeOutside o o' (HasTicks.ticks s) (HasTicks.ticks s₁) ∧
      x.run o' (s.withLog lg) = .ret l (r', s₁.withLog (lg ++ d)) ∧ ResLogEqv r r'

variable {μ C R : Type}

theorem StepRedraws.of_redraws {x : MG (GMem pk) (Next (StG (GMem pk)) μ C R)}
    (h : Redraws pk _ x) : StepRedraws x := by
  refine ⟨h.1, fun o s l r s₁ hr => ?_⟩
  obtain ⟨d, hd, hx⟩ := h.2 o s l r s₁ hr
  refine ⟨d, hd, fun lg => ?_⟩
  obtain ⟨o', ho', hr'⟩ := hx lg
  exact ⟨o', r, ho', hr', ResLogEqv.refl r⟩

/-- **The step's deferred refusal keeps a step's redraw**: it reads only `StG.deferWhy`, which a
redraw of the log leaves as it is, and logs nothing (`raiseDeferred_run`). -/
theorem StepRedraws.raise {x : MG (GMem pk) (Next (StG (GMem pk)) μ C R)} (h : StepRedraws x) :
    StepRedraws (x >>= raiseDeferred) := by
  refine ⟨TickRead.bind h.1 fun a => (raiseDeferred_redraws a).1, ?_⟩
  intro o s l r s₂ hr
  rw [SemM.run_bind] at hr
  cases hxr : x.run o s with
  | div d => rw [hxr] at hr; cases hr
  | ret l₁ p =>
    obtain ⟨r₁, s₁⟩ := p
    rw [hxr] at hr
    obtain ⟨d, hd, hx'⟩ := h.2 o s l₁ r₁ s₁ hxr
    cases r₁ with
    | error e =>
      simp only [T.ret_bind] at hr
      cases hr
      refine ⟨d, hd, fun lg => ?_⟩
      obtain ⟨o', r', ho', hr', hrr⟩ := hx' lg
      cases hrr
      exact ⟨o', _, ho', by rw [SemM.run_bind, hr']; rfl, .error e⟩
    | ok n =>
      simp only [T.ret_bind] at hr
      rw [raiseDeferred_run] at hr
      obtain ⟨l₂, h₂, rfl⟩ := T.prepend_eq_ret hr
      simp only [T.ret.injEq, Prod.mk.injEq] at h₂
      obtain ⟨rfl, rfl, rfl⟩ := h₂
      refine ⟨d, hd, fun lg => ?_⟩
      obtain ⟨o', r', ho', hr', hrr⟩ := hx' lg
      have hw : (s₁.withLog (lg ++ d)).deferWhy = s₁.deferWhy := rfl
      cases hrr with
      | ok hn =>
        refine ⟨o', _, ho', by
          rw [SemM.run_bind, hr']; simp only [T.ret_bind]; rw [raiseDeferred_run, hw]; rfl, ?_⟩
        cases s₁.deferWhy with
        | some w => exact .error _
        | none => exact .ok hn

theorem StepRedraws.bind {α : Type} {x : MG (GMem pk) α}
    {f : α → MG (GMem pk) (Next (StG (GMem pk)) μ C R)} (hx : Redraws pk α x)
    (hf : ∀ a, StepRedraws (f a)) : StepRedraws (x >>= f) := by
  refine ⟨TickRead.bind hx.1 fun a => (hf a).1, ?_⟩
  intro o s l r s₂ h
  rw [SemM.run_bind] at h
  cases hxr : x.run o s with
  | div d => rw [hxr] at h; cases h
  | ret l₁ p =>
    obtain ⟨r₁, s₁⟩ := p
    rw [hxr] at h
    obtain ⟨hm₁, -⟩ := hx.1 s o l₁ r₁ s₁ hxr
    obtain ⟨d₁, hd₁, hx'⟩ := hx.2 o s l₁ r₁ s₁ hxr
    cases r₁ with
    | error e =>
      simp only [T.ret_bind] at h
      cases h
      refine ⟨d₁, hd₁, fun lg => ?_⟩
      obtain ⟨o', ho', hr'⟩ := hx' lg
      exact ⟨o', _, ho', by rw [SemM.run_bind, hr']; rfl, .error e⟩
    | ok a =>
      simp only [T.ret_bind] at h
      obtain ⟨l₂, h₂, rfl⟩ := T.prepend_eq_ret h
      obtain ⟨hm₂, -⟩ := (hf a).1 s₁ o l₂ r s₂ h₂
      obtain ⟨d₂, hd₂, hf'⟩ := (hf a).2 o s₁ l₂ r s₂ h₂
      refine ⟨d₁ ++ d₂, by rw [hd₂, hd₁, List.append_assoc], fun lg => ?_⟩
      obtain ⟨o₁, ho₁, hr₁⟩ := hx' lg
      obtain ⟨o₂, r', ho₂, hr₂, hrr⟩ := hf' (lg ++ d₁)
      refine ⟨Orc.splice (HasTicks.ticks s₁) o₁ o₂, r',
        Orc.AgreeOutside.splice ho₁ ho₂ hm₁ hm₂, ?_, hrr⟩
      rw [← List.append_assoc, SemM.run_bind]
      obtain ⟨-, hw₁⟩ :=
        hx.1 (s.withLog lg) o₁ l₁ (.ok a) (s₁.withLog (lg ++ d₁)) hr₁
      rw [hw₁ (Orc.splice (HasTicks.ticks s₁) o₁ o₂)
        (fun kd n _ h2 => (Orc.splice_lt (t := HasTicks.ticks s₁) h2).symm)]
      simp only [T.ret_bind]
      obtain ⟨-, hw₂⟩ :=
        (hf a).1 (s₁.withLog (lg ++ d₁)) o₂ l₂ r' (s₂.withLog (lg ++ d₁ ++ d₂)) hr₂
      rw [hw₂ (Orc.splice (HasTicks.ticks s₁) o₁ o₂)
        (fun kd n h1 _ => (Orc.splice_ge (t := HasTicks.ticks s₁) h1).symm)]
      rfl

theorem StepRedraws.map {x : MG (GMem pk) (Next (StG (GMem pk)) μ C R)} (h : StepRedraws x) :
    StepRedraws (id <$> x) := by
  rw [id_map]; exact h

/-- **A spawn of a child whose state is a copy of the state read**: drawn again with the child's
log the other one. -/
theorem StepRedraws.get_spawn (c₀ : C) (k : Tid → C) (g : StG (GMem pk) → StG (GMem pk))
    (hg : ∀ t lg, g (t.withLog lg) = (g t).withLog lg) :
    StepRedraws (MonadState.get >>= fun t =>
      (pure (Next.spawn c₀ (g t) k) : MG (GMem pk) (Next (StG (GMem pk)) μ C R))) := by
  refine ⟨fun s => TickReadAt.get_bind (TickReadAt.pure _ _), ?_⟩
  intro o s l r s₁ h
  cases h
  refine ⟨[], (List.append_nil _).symm, fun lg => ?_⟩
  refine ⟨o, .ok (Next.spawn c₀ (g (s.withLog lg)) k), Orc.AgreeOutside.refl _ _ _, ?_, ?_⟩
  · simp only [List.append_nil]; rfl
  · rw [hg]; exact .ok (.spawn _ _ _ _)

/-- **The same with a child's control read off the state**, where the log does not change it
(`threadCall`: the child's first step allocates its `errno` object where the parent has one). -/
theorem StepRedraws.get_spawnC (c₀ : StG (GMem pk) → C) (k : Tid → C)
    (g : StG (GMem pk) → StG (GMem pk)) (hc : ∀ t lg, c₀ (t.withLog lg) = c₀ t)
    (hg : ∀ t lg, g (t.withLog lg) = (g t).withLog lg) :
    StepRedraws (MonadState.get >>= fun t =>
      (pure (Next.spawn (c₀ t) (g t) k) : MG (GMem pk) (Next (StG (GMem pk)) μ C R))) := by
  refine ⟨fun s => TickReadAt.get_bind (TickReadAt.pure _ _), ?_⟩
  intro o s l r s₁ h
  cases h
  refine ⟨[], (List.append_nil _).symm, fun lg => ?_⟩
  refine ⟨o, .ok (Next.spawn (c₀ (s.withLog lg)) (g (s.withLog lg)) k), Orc.AgreeOutside.refl _ _ _,
    ?_, ?_⟩
  · simp only [List.append_nil]; rfl
  · rw [hg, hc]; exact .ok (.spawn _ _ _ _)

/-- **A step whose continuation does not see a spawned child's log** draws again exactly. -/
theorem Redraws.of_stepRedraws_bind {β : Type} {x : MG (GMem pk) (Next (StG (GMem pk)) μ C R)}
    {f : Next (StG (GMem pk)) μ C R → MG (GMem pk) β} (hx : StepRedraws x)
    (hf : ∀ a, Redraws pk β (f a))
    (hk : ∀ c₀ s₀ k lg, f (.spawn c₀ (s₀.withLog lg) k) = f (.spawn c₀ s₀ k)) :
    Redraws pk β (x >>= f) := by
  refine ⟨TickRead.bind hx.1 fun a => (hf a).1, ?_⟩
  intro o s l r s₂ h
  rw [SemM.run_bind] at h
  cases hxr : x.run o s with
  | div d => rw [hxr] at h; cases h
  | ret l₁ p =>
    obtain ⟨r₁, s₁⟩ := p
    rw [hxr] at h
    obtain ⟨hm₁, -⟩ := hx.1 s o l₁ r₁ s₁ hxr
    obtain ⟨d₁, hd₁, hx'⟩ := hx.2 o s l₁ r₁ s₁ hxr
    cases r₁ with
    | error e =>
      simp only [T.ret_bind] at h
      cases h
      refine ⟨d₁, hd₁, fun lg => ?_⟩
      obtain ⟨o', r', ho', hr', hrr⟩ := hx' lg
      cases hrr
      exact ⟨o', ho', by rw [SemM.run_bind, hr']; rfl⟩
    | ok a =>
      simp only [T.ret_bind] at h
      obtain ⟨l₂, h₂, rfl⟩ := T.prepend_eq_ret h
      obtain ⟨hm₂, -⟩ := (hf a).1 s₁ o l₂ r s₂ h₂
      obtain ⟨d₂, hd₂, hf'⟩ := (hf a).2 o s₁ l₂ r s₂ h₂
      refine ⟨d₁ ++ d₂, by rw [hd₂, hd₁, List.append_assoc], fun lg => ?_⟩
      obtain ⟨o₁, r₁', ho₁, hr₁, hrr⟩ := hx' lg
      have hfa : ∃ a', r₁' = .ok a' ∧ f a' = f a := by
        cases hrr with
        | ok hn =>
          cases hn with
          | refl => exact ⟨_, rfl, rfl⟩
          | spawn c₀ s₀ k lg' => exact ⟨_, rfl, hk c₀ s₀ k lg'⟩
      obtain ⟨a', rfl, hfa⟩ := hfa
      obtain ⟨o₂, ho₂, hr₂⟩ := hf' (lg ++ d₁)
      refine ⟨Orc.splice (HasTicks.ticks s₁) o₁ o₂,
        Orc.AgreeOutside.splice ho₁ ho₂ hm₁ hm₂, ?_⟩
      rw [← List.append_assoc, SemM.run_bind]
      obtain ⟨-, hw₁⟩ :=
        hx.1 (s.withLog lg) o₁ l₁ (.ok a') (s₁.withLog (lg ++ d₁)) hr₁
      rw [hw₁ (Orc.splice (HasTicks.ticks s₁) o₁ o₂)
        (fun kd n _ h2 => (Orc.splice_lt (t := HasTicks.ticks s₁) h2).symm)]
      simp only [T.ret_bind]
      rw [hfa]
      obtain ⟨-, hw₂⟩ :=
        (hf a).1 (s₁.withLog (lg ++ d₁)) o₂ l₂ r (s₂.withLog (lg ++ d₁ ++ d₂)) hr₂
      rw [hw₂ (Orc.splice (HasTicks.ticks s₁) o₁ o₂)
        (fun kd n h1 _ => (Orc.splice_ge (t := HasTicks.ticks s₁) h1).symm)]
      rfl

end

/-- Close a `StepRedraws` goal: binds of computations that draw again, branches, the spawn of a
copy of the state read, and computations that draw again exactly. -/
macro "step_redraws" : tactic => `(tactic| repeat' (first
  | (refine StepRedraws.get_spawn _ _ _ ?_; intro _ _; rfl)
  | (refine StepRedraws.get_spawnC _ _ _ (fun _ _ => rfl) ?_; intro _ _; rfl)
  | (refine StepRedraws.bind ?_ fun _ => ?_; focus (redraws; done))
  | (refine StepRedraws.of_redraws ?_; focus (redraws; done))
  | split
  | (dsimp only)))

/-! ## The semantics (over a guessing heap whose requests draw again) -/

section
variable {pk : Pick} [HeapRedraws pk] {w : Who}

@[semwalk]
theorem LHeap.access_redraws {β : Type} (w : Who) (r : CReq β) :
    Redraws pk β (LHeap.access (H := GMem pk) w r) :=
  HeapRedraws.access w r
@[semwalk]
theorem HeapReg.freeNote_redraws (fs) : Redraws pk _ (HeapReg.freeNote (H := GMem pk) fs) :=
  Redraws.pure ()
@[semwalk]
theorem HeapReg.envNote_redraws (sy b a) :
    Redraws pk _ (HeapReg.envNote (H := GMem pk) sy b a) :=
  Redraws.pure ()
/-- The guessing heap's OS requests are the plain ones (`osReqPlain`): they read and replace the
thread's OS state, never the shared log. -/
@[semwalk]
theorem LHeap.osReq_redraws {β : Type} (w : Who) (r : OSReq β) :
    Redraws pk β (LHeap.osReq (H := GMem pk) w r) := by
  show Redraws pk β (osReqPlain r)
  cases r <;> (simp only [osReqPlain]; redraws)
/-- The main-thread gate (`Sys.onMain`) runs the entry or is `unsupported`. -/
@[semwalk]
theorem onMain_redraws [Who] {α : Type} {x : MG (GMem pk) α} (hx : Redraws pk α x) :
    Redraws pk α (Sys.onMain x) := by
  unfold Sys.onMain; split
  · exact hx
  · redraws
@[semwalk]
theorem fnNofreeAfter_redraws {α : Type} (why : Option String) (v : α) :
    Redraws pk _ (fnNofreeAfter (H := GMem pk) why v) := by
  redraws_def fnNofreeAfter
@[semwalk]
theorem checkFree_redraws (b via fam) : Redraws pk _ (checkFree (H := GMem pk) b via fam) := by
  redraws_def checkFree
@[semwalk]
theorem checkStackFree_redraws (bs note) :
    Redraws pk _ (checkStackFree (H := GMem pk) bs note) := by
  redraws_def checkStackFree

@[semwalk]
theorem checkEffect_redraws (p n w d) : Redraws pk _ (checkEffect (H := GMem pk) p n w d) := by
  redraws_def checkEffect
@[semwalk]
theorem checkRead_redraws (p n) : Redraws pk _ (checkRead (H := GMem pk) p n) := by
  redraws_def checkRead
@[semwalk]
theorem checkWrite_redraws (p n) : Redraws pk _ (checkWrite (H := GMem pk) p n) := by
  redraws_def checkWrite
@[semwalk]
theorem poisonInits_redraws (z) : Redraws pk _ (poisonInits (H := GMem pk) z) := by
  redraws_def poisonInits
@[semwalk]
theorem checkRmw_redraws (p n) : Redraws pk _ (checkRmw (H := GMem pk) p n) := by
  redraws_def checkRmw
@[semwalk]
theorem checkAtomicRmw_redraws (p n) : Redraws pk _ (checkAtomicRmw (H := GMem pk) p n) := by
  redraws_def checkAtomicRmw
@[semwalk]
theorem checkAtomicWrite_redraws (p n) :
    Redraws pk _ (checkAtomicWrite (H := GMem pk) p n) := by
  redraws_def checkAtomicWrite
@[semwalk]
theorem checkEnvAccess_redraws (b runs c w f) :
    Redraws pk _ (checkEnvAccess (H := GMem pk) b runs c w f) := by
  redraws_def checkEnvAccess

/-! ### `IR/Value/Aggregate.lean` -/

@[semwalk]
theorem Val.asAgg_redraws (x) :
    Redraws pk _ (Val.asAgg (m := MG (GMem pk)) x) := by redraws_def Val.asAgg
@[semwalk]
theorem Val.asBytes_redraws (x) :
    Redraws pk _ (Val.asBytes (m := MG (GMem pk)) x) := by redraws_def Val.asBytes
@[semwalk]
theorem Val.extractElement_redraws (vt w v idx) :
    Redraws pk _ (Val.extractElement (m := MG (GMem pk)) vt w v idx) := by
  redraws_def Val.extractElement
@[semwalk]
theorem Val.insertElement_redraws (vt w v e idx) :
    Redraws pk _ (Val.insertElement (m := MG (GMem pk)) vt w v e idx) := by
  redraws_def Val.insertElement
@[semwalk]
theorem Val.shuffle_redraws (t v₁ v₂ mask) :
    Redraws pk _ (Val.shuffle (m := MG (GMem pk)) t v₁ v₂ mask) := by redraws_def Val.shuffle
@[semwalk]
theorem Val.extractValue_redraws (a0 a1) :
    Redraws pk _ (Val.extractValue (m := MG (GMem pk)) a0 a1) := by
  induction a1 generalizing a0 with
  | nil => redraws_def Val.extractValue
  | cons i is ih => redraws_def Val.extractValue
@[semwalk]
theorem Val.insertValue_redraws (a0 a1 a2) :
    Redraws pk _ (Val.insertValue (m := MG (GMem pk)) a0 a1 a2) := by
  induction a2 generalizing a0 with
  | nil => redraws_def Val.insertValue
  | cons i is ih => redraws_def Val.insertValue

/-! ### `IR/Sem/Gep.lean` -/

@[semwalk]
theorem gepWalk_redraws (a0 a1) : Redraws pk _ (gepWalk (H := GMem pk) a0 a1) := by
  induction a1 generalizing a0 with
  | nil => redraws_def gepWalk
  | cons i is ih => cases a0 <;> redraws_def gepWalk
@[semwalk]
theorem gepTerms_redraws (srcTy x) :
    Redraws pk _ (gepTerms (H := GMem pk) srcTy x) := by redraws_def gepTerms
@[semwalk]
theorem blockSize?_redraws (b) :
    Redraws pk _ (blockSize? (H := GMem pk) b) := by redraws_def blockSize?
@[semwalk]
theorem blockAddr?_redraws (b) :
    Redraws pk _ (blockAddr? (H := GMem pk) b) := by redraws_def blockAddr?
@[semwalk]
theorem gep_redraws (fl srcTy base idxs as) :
    Redraws pk _ (gep (H := GMem pk) fl srcTy base idxs as) := by redraws_def gep

/-! ### `IR/Sem/Operand.lean` -/

@[semwalk]
theorem Val.bitLanes_redraws (w x) :
    Redraws pk _ (Val.bitLanes (H := GMem pk) w x) := by redraws_def Val.bitLanes
@[semwalk]
theorem Byte.resolveR_redraws (b) :
    Redraws pk _ (Byte.resolveR (H := GMem pk) b) := by redraws_def Byte.resolveR
@[semwalk]
theorem Bytes.resolveR_redraws (bs) :
    Redraws pk _ (Bytes.resolveR (H := GMem pk) bs) := by redraws_def Bytes.resolveR
@[semwalk]
theorem Bytes.castR_redraws (t bs) :
    Redraws pk _ (Bytes.castR (H := GMem pk) t bs) := by redraws_def Bytes.castR
@[semwalk]
theorem bitcastLanesVal_redraws (src dst v) :
    Redraws pk _ (bitcastLanesVal (H := GMem pk) src dst v) := by redraws_def bitcastLanesVal
@[semwalk]
theorem bitcastVal_redraws (src dst v) :
    Redraws pk _ (bitcastVal (H := GMem pk) src dst v) := by redraws_def bitcastVal
@[semwalk]
theorem checkR_redraws (p n a acc) :
    Redraws pk _ (checkR (H := GMem pk) p n a acc) := by redraws_def checkR
@[semwalk]
theorem exposeR_redraws (q) :
    Redraws pk _ (exposeR (H := GMem pk) q) := by redraws_def exposeR
@[semwalk]
theorem PPtr.fixedR_redraws (p) :
    Redraws pk _ (PPtr.fixedR (H := GMem pk) p) := by redraws_def PPtr.fixedR
@[semwalk]
theorem PPtr.castR_redraws (d p) :
    Redraws pk _ (PPtr.castR (H := GMem pk) d p) := by redraws_def PPtr.castR
@[semwalk]
theorem PPtr.addrR_redraws (p) :
    Redraws pk _ (PPtr.addrR (H := GMem pk) p) := by redraws_def PPtr.addrR
@[semwalk]
theorem PPtr.toIntR_redraws (b p) :
    Redraws pk _ (PPtr.toIntR (H := GMem pk) b p) := by redraws_def PPtr.toIntR
@[semwalk]
theorem PPtr.stampR_redraws (p) :
    Redraws pk _ (PPtr.stampR (H := GMem pk) p) := by redraws_def PPtr.stampR
@[semwalk]
theorem castVal_redraws (op fl src dst v) :
    Redraws pk _ (castVal (H := GMem pk) op fl src dst v) := by redraws_def castVal
@[semwalk]
theorem Val.asIdx_redraws (x) :
    Redraws pk _ (Val.asIdx (H := GMem pk) x) := by redraws_def Val.asIdx
@[semwalk]
theorem addrOf_redraws (what x) :
    Redraws pk _ (addrOf (H := GMem pk) what x) := by redraws_def addrOf
@[semwalk]
theorem provRes_redraws (ρ sl v) :
    Redraws pk _ (provRes (H := GMem pk) ρ sl v) := by redraws_def provRes
mutual
@[semwalk]
theorem Const.eval_redraws : (c : Const) → Redraws pk _ (Const.eval (H := GMem pk) c)
  | .vec _ cs => by have := Const.evalList_redraws cs; redraws_def Const.eval
  | .arr _ cs => by have := Const.evalList_redraws cs; redraws_def Const.eval
  | .struct _ cs => by have := Const.evalList_redraws cs; redraws_def Const.eval
  | .bin _ _ _ a b => by
    have := Const.eval_redraws a; have := Const.eval_redraws b; redraws_def Const.eval
  | .cast _ _ _ _ c => by have := Const.eval_redraws c; redraws_def Const.eval
  | .gep _ _ b cs => by
    have := Const.eval_redraws b; have := Const.evalList_redraws cs; redraws_def Const.eval
  | .int .. | .poison _ | .undef _ | .null _ | .zero _ | .global .. | .func _ | .extern _
  | .blockaddr .. => by redraws_def Const.eval
@[semwalk]
theorem Const.evalList_redraws :
    (cs : List Const) → Redraws pk _ (Const.evalList (H := GMem pk) cs)
  | [] => by redraws_def Const.evalList
  | c :: cs => by
    have := Const.eval_redraws c; have := Const.evalList_redraws cs; redraws_def Const.evalList
end
@[semwalk]
theorem Opd.eval_redraws (ρ x) :
    Redraws pk _ (Opd.eval (H := GMem pk) ρ x) := by redraws_def Opd.eval
@[semwalk]
theorem Opd.evalList_redraws (ρ os) :
    Redraws pk _ (Opd.evalList (H := GMem pk) ρ os) := by redraws_def Opd.evalList
@[semwalk]
theorem PPtr.resolveR_redraws (p n al c) :
    Redraws pk _ (PPtr.resolveR (H := GMem pk) p n al c) := by redraws_def PPtr.resolveR
@[semwalk]
theorem PPtr.resolveP_redraws (p n c) :
    Redraws pk _ (PPtr.resolveP (H := GMem pk) p n c) := by redraws_def PPtr.resolveP

/-! ### `IR/Sem/Float.lean` -/

@[semwalk]
theorem pick_redraws {w : Nat} (fp cs) :
    Redraws pk _ (pick (H := GMem pk) (w := w) fp cs) := by redraws_def pick
@[semwalk]
theorem fbinVal_redraws (fp op fl f a b) :
    Redraws pk _ (fbinVal (H := GMem pk) fp op fl f a b) := by redraws_def fbinVal
@[semwalk]
theorem fnegVal_redraws (fp fl f a) :
    Redraws pk _ (fnegVal (H := GMem pk) fp fl f a) := by redraws_def fnegVal
@[semwalk]
theorem fcmpVal_redraws (p fl f a b) :
    Redraws pk _ (fcmpVal (H := GMem pk) p fl f a b) := by redraws_def fcmpVal
@[semwalk]
theorem fcastVal_redraws (fp op fl nneg src dst v) :
    Redraws pk _ (fcastVal (H := GMem pk) fp op fl nneg src dst v) := by redraws_def fcastVal
@[semwalk]
theorem fmaVal_redraws (fp t a b c) :
    Redraws pk _ (fmaVal (H := GMem pk) fp t a b c) := by redraws_def fmaVal
@[semwalk]
theorem fmuladdVal_redraws (fp t a b c) :
    Redraws pk _ (fmuladdVal (H := GMem pk) fp t a b c) := by redraws_def fmuladdVal
@[semwalk]
theorem FmaOpd.read_redraws (nd f ρ o) :
    Redraws pk _ (FmaOpd.read (H := GMem pk) nd f ρ o) := by redraws_def FmaOpd.read
@[semwalk]
theorem Contraction.holds_redraws (ρ c) :
    Redraws pk _ (Contraction.holds (H := GMem pk) ρ c) := by redraws_def Contraction.holds
@[semwalk]
theorem Contraction.cands_redraws (nd f ρ own c) :
    Redraws pk _ (Contraction.cands (H := GMem pk) nd f ρ own c) := by
  redraws_def Contraction.cands
@[semwalk]
theorem pickAlt_redraws {w : Nat} (alts) :
    Redraws pk _ (pickAlt (H := GMem pk) (w := w) alts) := by redraws_def pickAlt
@[semwalk]
theorem fbinCVal_redraws (fp op fl f cs ρ a b) :
    Redraws pk _ (fbinCVal (H := GMem pk) fp op fl f cs ρ a b) := by redraws_def fbinCVal

/-! ### `IR/Sem/Inst.lean` -/

@[semwalk]
theorem ptrIcmp_redraws (p samesign a b) :
    Redraws pk _ (ptrIcmp (H := GMem pk) p samesign a b) := by redraws_def ptrIcmp
@[semwalk]
theorem cmpxchgCapture_redraws (t c r) :
    Redraws pk _ (cmpxchgCapture (H := GMem pk) t c r) := by redraws_def cmpxchgCapture
@[semwalk]
theorem icmpVal_redraws (p samesign t a b) :
    Redraws pk _ (icmpVal (H := GMem pk) p samesign t a b) := by redraws_def icmpVal
@[semwalk]
theorem chooseInts_redraws (n : Nat) : Redraws pk _ (chooseInts (H := GMem pk) n) := by
  induction n with
  | zero => redraws_def chooseInts
  | succ n ih => redraws_def chooseInts
@[semwalk]
theorem freezeVal_redraws (v) :
    Redraws pk _ (freezeVal (H := GMem pk) v) := by redraws_def freezeVal
@[semwalk]
theorem ValMd.applyLeaf_redraws (md x) :
    Redraws pk _ (ValMd.applyLeaf (H := GMem pk) md x) := by redraws_def ValMd.applyLeaf
@[semwalk]
theorem ValMd.apply_redraws (md v) :
    Redraws pk _ (ValMd.apply (H := GMem pk) md v) := by redraws_def ValMd.apply
@[semwalk]
theorem ValMd.applyPoison_redraws (md v) :
    Redraws pk _ (ValMd.applyPoison (H := GMem pk) md v) := by redraws_def ValMd.applyPoison
@[semwalk]
theorem bitextractVal_redraws (t src off) :
    Redraws pk _ (bitextractVal (H := GMem pk) t src off) := by redraws_def bitextractVal
@[semwalk]
theorem bitinsertVal_redraws (bt t base v off) :
    Redraws pk _ (bitinsertVal (H := GMem pk) bt t base v off) := by redraws_def bitinsertVal
@[semwalk]
theorem volatilePre_redraws (okTy what p n a acc) :
    Redraws pk _ (volatilePre (H := GMem pk) okTy what p n a acc) := by redraws_def volatilePre
@[semwalk]
theorem Inst.exec_redraws (ρ i ur fp sl tgt) :
    Redraws pk _ (Inst.exec (H := GMem pk) ρ i ur fp sl tgt) := by redraws_def Inst.exec

/-! ### `IR/Sem/Eh.lean` -/

@[semwalk]
theorem Eh.excBlock_redraws (what v) :
    Redraws pk _ (Eh.excBlock (H := GMem pk) what v) := by redraws_def Eh.excBlock
@[semwalk]
theorem Eh.getField_redraws (p o t) :
    Redraws pk _ (Eh.getField (H := GMem pk) p o t) := by redraws_def Eh.getField
@[semwalk]
theorem Eh.setField_redraws (p o t v) :
    Redraws pk _ (Eh.setField (H := GMem pk) p o t v) := by redraws_def Eh.setField
@[semwalk]
theorem Eh.getPtrField_redraws (what p o) :
    Redraws pk _ (Eh.getPtrField (H := GMem pk) what p o) := by redraws_def Eh.getPtrField
@[semwalk]
theorem Eh.thrownType_redraws (what p) :
    Redraws pk _ (Eh.thrownType (H := GMem pk) what p) := by redraws_def Eh.thrownType
@[semwalk]
theorem Eh.caught_redraws :
    Redraws pk _ (Eh.caught (H := GMem pk)) := by redraws_def Eh.caught
@[semwalk]
theorem Eh.setCaught_redraws (e) :
    Redraws pk _ (Eh.setCaught (H := GMem pk) e) := by redraws_def Eh.setCaught
@[semwalk]
theorem Eh.allocate_redraws (n) :
    Redraws pk _ (Eh.allocate (H := GMem pk) n) := by redraws_def Eh.allocate
@[semwalk]
theorem Eh.release_redraws (p) :
    Redraws pk _ (Eh.release (H := GMem pk) p) := by redraws_def Eh.release
@[semwalk]
theorem Eh.free_redraws (obj) :
    Redraws pk _ (Eh.free (H := GMem pk) obj) := by redraws_def Eh.free
@[semwalk]
theorem Eh.throw__redraws (obj tinfo dtor) :
    Redraws pk _ (Eh.throw_ (H := GMem pk) obj tinfo dtor) := by redraws_def Eh.throw_
@[semwalk]
theorem Eh.getExceptionPtr_redraws (exn) :
    Redraws pk _ (Eh.getExceptionPtr (H := GMem pk) exn) := by redraws_def Eh.getExceptionPtr
@[semwalk]
theorem Eh.beginCatch_redraws (exn) :
    Redraws pk _ (Eh.beginCatch (H := GMem pk) exn) := by redraws_def Eh.beginCatch
@[semwalk]
theorem Eh.endCatch_redraws :
    Redraws pk _ (Eh.endCatch (H := GMem pk)) := by redraws_def Eh.endCatch
@[semwalk]
theorem Eh.checkResume_redraws (e) :
    Redraws pk _ (Eh.checkResume (H := GMem pk) e) := by redraws_def Eh.checkResume
@[semwalk]
theorem Eh.atexit_redraws (dtor obj) :
    Redraws pk _ (Eh.atexit (H := GMem pk) dtor obj) := by redraws_def Eh.atexit
@[semwalk]
theorem Eh.typeidFor_redraws (tinfo) :
    Redraws pk _ (Eh.typeidFor (H := GMem pk) tinfo) := by redraws_def Eh.typeidFor
@[semwalk]
theorem Eh.catches_redraws (m h t) :
    Redraws pk _ (Eh.catches (H := GMem pk) m h t) := by redraws_def Eh.catches
@[semwalk]
theorem Eh.firstCatch_redraws (a0 a1 a2) :
    Redraws pk _ (Eh.firstCatch (H := GMem pk) a0 a1 a2) := by
  induction a2 with
  | nil => redraws_def Eh.firstCatch
  | cons c cs ih => cases c <;> redraws_def Eh.firstCatch
@[semwalk]
theorem Eh.adjustedFor_redraws (m p x) :
    Redraws pk _ (Eh.adjustedFor (H := GMem pk) m p x) := by redraws_def Eh.adjustedFor
@[semwalk]
theorem Eh.landing?_redraws (m lp e) :
    Redraws pk _ (Eh.landing? (H := GMem pk) m lp e) := by redraws_def Eh.landing?
@[semwalk]
theorem Eh.exec_redraws (f args) :
    Redraws pk _ (Eh.exec (H := GMem pk) f args) := by redraws_def Eh.exec

/-! ### `IR/Sem/Havoc.lean` and `IR/Sem/Sys/Base.lean`: the draws and the start, which the raw
entry reads below the intrinsics -/

@[semwalk]
theorem chooseEnvs_redraws (n : Nat) : Redraws pk _ (chooseEnvs (H := GMem pk) n) := by
  induction n with
  | zero => redraws_def chooseEnvs
  | succ n ih => redraws_def chooseEnvs
/-- A list's effects, in order (`List.forM`), draw again when each does. -/
@[semwalk]
theorem Redraws.forM {γ : Type} {f : γ → MG (GMem pk) PUnit}
    (hf : ∀ a, Redraws pk PUnit (f a)) :
    ∀ l : List γ, Redraws pk PUnit (l.forM f)
  | [] => SemM.Closed.pure _
  | a :: l => SemM.Closed.bind (hf a) fun _ => Redraws.forM hf l
/-- The environment's answer to a question (`Sys.draw`) draws again. -/
@[semwalk]
theorem Sys.draw_redraws (q : OS.Ask) : Redraws pk _ (Sys.draw (H := GMem pk) q) := by
  unfold Sys.draw; split <;> redraws
/-- The start at the first OS entry (`Sys.ensureStarted`) draws again. -/
@[semwalk]
theorem Sys.ensureStarted_redraws (cfg : SemCfg) :
    Redraws pk _ (Sys.ensureStarted (H := GMem pk) cfg) := by
  unfold Sys.ensureStarted Sys.startAnswers; redraws
/-- The source's word at a point of a call (`Sys.src`) draws again. -/
@[semwalk]
theorem Sys.src_redraws (cfg : SemCfg) (p : Sys.Point) :
    Redraws pk _ (Sys.src (H := GMem pk) cfg p) := by
  unfold Sys.src; split <;> redraws
/-- The answer to a question (`Sys.answer`) draws again. -/
@[semwalk]
theorem Sys.answer_redraws (cfg : SemCfg) (q : OS.Ask) :
    Redraws pk _ (Sys.answer (H := GMem pk) cfg q) := by
  unfold Sys.answer; split <;> redraws

/-! ### IR/Sem/Sys/Raw.lean: the raw entry -/

/-- The registers' words (`Sys.rawWords`) draw again: recursion on the list. -/
@[semwalk]
theorem Sys.rawWords_redraws (vs : List Val) : Redraws pk _ (Sys.rawWords (H := GMem pk) vs) := by
  induction vs with
  | nil => redraws_def Sys.rawWords
  | cons v vs ih => redraws_def Sys.rawWords
/-- A call decoded through the kernel's table (`Sys.rawDecode`) draws again. -/
@[semwalk]
theorem Sys.rawDecode_redraws (mem : Bool) (num : Val) (args : List Val) :
    Redraws pk _ (Sys.rawDecode (H := GMem pk) mem num args) := by redraws_def Sys.rawDecode
/-- The caller's bytes read at the raw entry (`Sys.rawCopyIn`) draw again. -/
@[semwalk]
theorem Sys.rawCopyIn_redraws (bulk : Option Nat) (p : Val) (n : Nat) :
    Redraws pk _ (Sys.rawCopyIn (H := GMem pk) bulk p n) := by redraws_def Sys.rawCopyIn
/-- The bytes stored for the caller at the raw entry (`Sys.rawCopyOut`) draw again. -/
@[semwalk]
theorem Sys.rawCopyOut_redraws (bulk : Option Nat) (p : Val) (bs : List UInt8) :
    Redraws pk _ (Sys.rawCopyOut (H := GMem pk) bulk p bs) := by redraws_def Sys.rawCopyOut
/-- A kernel critical section run through the raw entry's instance (`OSOps.run` over
`Sys.rawOps`) draws again. -/
@[semwalk]
theorem Sys.rawRun_redraws (cfg : SemCfg) {A R : Type} (sp : OS.Spec PosixExt A Val R) (a : A) :
    Redraws pk _ ((Sys.rawOps (H := GMem pk) cfg).run sp a) := by
  unfold OS.OSOps.run OS.OSOps.lockAll OS.OSOps.unlockAll OS.OSOps.peekAll OS.OSOps.putAll
    OS.OSOps.emitAll Sys.rawOps
  redraws
/-- A section that copies nothing (`OSOps.run` over `Sys.quietOps`) draws again. -/
@[semwalk]
theorem Sys.quietRun_redraws (cfg : SemCfg) {A R : Type} (sp : OS.Spec PosixExt A Val R)
    (a : A) : Redraws pk _ ((Sys.quietOps (H := GMem pk) cfg).run sp a) := by
  unfold OS.OSOps.run OS.OSOps.lockAll OS.OSOps.unlockAll OS.OSOps.peekAll OS.OSOps.putAll
    OS.OSOps.emitAll Sys.quietOps Sys.rawOps
  redraws
/-- A section that only copies in (`OSOps.run` over `Sys.inOps`) draws again. -/
@[semwalk]
theorem Sys.inRun_redraws (cfg : SemCfg) {A R : Type} (sp : OS.Spec PosixExt A Val R) (a : A) :
    Redraws pk _ ((Sys.inOps (H := GMem pk) cfg).run sp a) := by
  unfold OS.OSOps.run OS.OSOps.lockAll OS.OSOps.unlockAll OS.OSOps.peekAll OS.OSOps.putAll
    OS.OSOps.emitAll Sys.inOps Sys.rawOps
  redraws
/-- What a section's run gives (`Sys.retOf`) draws again. -/
@[semwalk]
theorem Sys.retOf_redraws (r : Option (OS.Linux.Next (OS.Linux.Call Val))) :
    Redraws pk _ (Sys.retOf (H := GMem pk) r) := by redraws_def Sys.retOf
/-- The section of a phase at the raw entry (`Sys.rawSection`) draws again. -/
@[semwalk]
theorem Sys.rawSection_redraws (cfg : SemCfg) (c : OS.Linux.Call Val) :
    Redraws pk _ (Sys.rawSection (H := GMem pk) cfg c) := by redraws_def Sys.rawSection
/-- The section of a phase, copying nothing (`Sys.quietSection`), draws again. -/
@[semwalk]
theorem Sys.quietSection_redraws (cfg : SemCfg) (c : OS.Linux.Call Val) :
    Redraws pk _ (Sys.quietSection (H := GMem pk) cfg c) := by redraws_def Sys.quietSection
/-- The section of a phase, copying in only (`Sys.inSection`), draws again. -/
@[semwalk]
theorem Sys.inSection_redraws (cfg : SemCfg) (c : OS.Linux.Call Val) :
    Redraws pk _ (Sys.inSection (H := GMem pk) cfg c) := by redraws_def Sys.inSection
/-- The sections that copy nothing (`Sys.rawQuiet`) draw again: recursion on the fuel. -/
@[semwalk]
theorem Sys.rawQuiet_redraws (cfg : SemCfg) (k : Nat) (c : OS.Linux.Call Val) :
    Redraws pk _ (Sys.rawQuiet (H := GMem pk) cfg k c) := by
  induction k generalizing c with
  | zero => redraws_def Sys.rawQuiet
  | succ k ih => redraws_def Sys.rawQuiet
/-- A call's sections after its first copying phase (`Sys.rawCopying`) draw again. -/
@[semwalk]
theorem Sys.rawCopying_redraws (cfg : SemCfg) (c : OS.Linux.Call Val) :
    Redraws pk _ (Sys.rawCopying (H := GMem pk) cfg c) := by redraws_def Sys.rawCopying
/-- The whole call in one step (`Sys.rawWhole`) draws again. -/
@[semwalk]
theorem Sys.rawWhole_redraws (cfg : SemCfg) (c : OS.Linux.Call Val) :
    Redraws pk _ (Sys.rawWhole (H := GMem pk) cfg c) := by redraws_def Sys.rawWhole
/-- **A system call through the raw entry, whole in this step** (`Sys.raw`), draws again. -/
@[semwalk]
theorem Sys.raw_redraws (cfg : SemCfg) (mem : Bool) (num : Val) (args : List Val) :
    Redraws pk _ (Sys.raw (H := GMem pk) cfg mem num args) := by redraws_def Sys.raw
/-- **A raw call that goes on in a later step** (`Sys.rawResume`). -/
@[semwalk]
theorem Sys.rawResume_redraws (cfg : SemCfg) (c : OS.Linux.Call Val) :
    Redraws pk _ (Sys.rawResume (H := GMem pk) cfg c) := by redraws_def Sys.rawResume

/-! ### `IR/Sem/Intrinsic.lean` -/

@[semwalk]
theorem intLanes_redraws (t v) :
    Redraws pk _ (intLanes (H := GMem pk) t v) := by redraws_def intLanes
@[semwalk]
theorem ofLanes_redraws (w isVec xs) :
    Redraws pk _ (ofLanes (H := GMem pk) w isVec xs) := by redraws_def ofLanes
@[semwalk]
theorem lanes1_redraws (t f a) :
    Redraws pk _ (lanes1 (H := GMem pk) t f a) := by redraws_def lanes1
@[semwalk]
theorem lanes2_redraws (t f a b) :
    Redraws pk _ (lanes2 (H := GMem pk) t f a b) := by redraws_def lanes2
@[semwalk]
theorem lanes3_redraws (t f a b c) :
    Redraws pk _ (lanes3 (H := GMem pk) t f a b c) := by redraws_def lanes3
@[semwalk]
theorem immBool_redraws (v) :
    Redraws pk _ (immBool (H := GMem pk) v) := by redraws_def immBool
@[semwalk]
theorem memLen_redraws (w v) :
    Redraws pk _ (memLen (H := GMem pk) w v) := by redraws_def memLen
@[semwalk]
theorem assumeAlignExec_redraws (aw ow p a o) :
    Redraws pk _ (assumeAlignExec (H := GMem pk) aw ow p a o) := by redraws_def assumeAlignExec
@[semwalk]
theorem checkInlineRanges_redraws (i d s len) :
    Redraws pk _ (checkInlineRanges (H := GMem pk) i d s len) := by
  redraws_def checkInlineRanges
@[semwalk]
theorem vaBuild_redraws (pr) : Redraws pk _ (vaBuild (H := GMem pk) pr) := by redraws_def vaBuild
@[semwalk]
theorem vaFill_redraws (p bs) : Redraws pk _ (vaFill (H := GMem pk) p bs) := by redraws_def vaFill
@[semwalk]
theorem vaAreas_redraws : Redraws pk _ (vaAreas (H := GMem pk)) := by redraws_def vaAreas
@[semwalk]
theorem vaStartExec_redraws (p) :
    Redraws pk _ (vaStartExec (H := GMem pk) p) := by redraws_def vaStartExec
@[semwalk]
theorem vaEndExec_redraws (p) :
    Redraws pk _ (vaEndExec (H := GMem pk) p) := by redraws_def vaEndExec
@[semwalk]
theorem vaCopyBytes_redraws (d s) :
    Redraws pk _ (vaCopyBytes (H := GMem pk) d s) := by redraws_def vaCopyBytes
@[semwalk]
theorem vaCopyExec_redraws (d s) :
    Redraws pk _ (vaCopyExec (H := GMem pk) d s) := by redraws_def vaCopyExec
@[semwalk]
theorem copyOverlapUB_redraws (d s n) :
    Redraws pk _ (copyOverlapUB (H := GMem pk) d s n) := by
  redraws_def copyOverlapUB
/-- Both branches of an `if` draw again, whatever its condition: for a proof that walks the leading
`if`s of a body without splitting the matches inside their conditions. -/
theorem Redraws.ite_of {α : Type} {c : Prop} [Decidable c] {a b : MG (GMem pk) α}
    (ha : Redraws pk α a) (hb : Redraws pk α b) : Redraws pk α (if c then a else b) := by
  split <;> assumption
@[semwalk]
theorem volatileAfter_redraws (vol) :
    Redraws pk _ (volatileAfter (H := GMem pk) vol) := by redraws_def volatileAfter
@[semwalk]
theorem volatileBulk_redraws (vol i d s n) :
    Redraws pk _ (volatileBulk (H := GMem pk) vol i d s n) := by
  -- The leading `if`s and the state read first, its `LogIndep` once: `redraws` would split the
  -- matches on `d` and `s` inside them and prove the read's side goal once per case.
  unfold volatileBulk
  repeat' (first
    | (refine Redraws.get_bind (fun _ _ => rfl) fun _ => ?_)
    | (refine Redraws.ite_of ?_ ?_))
  all_goals redraws
/-- `Intrinsic.exec_redraws` at one shape of the argument list, a case per intrinsic: the call
unfolded, its `match` reduced on the constructors (`simp only`), then the walk. No `split` of that
`match`: its splitter, which Lean builds anew in each module that splits it, costs about half the
default heartbeats, for the overlap of its last arm with the others. -/
macro "redraws_intr" : tactic => `(tactic| (
  intro i; cases i <;> (delta Intrinsic.exec; simp only; redraws)))

section IntrShapes
variable {fty : FnTy} {cfg : SemCfg} {a b c d e : Val} {rest : List Val}

theorem Intrinsic.exec_redraws_0 : ∀ i : Intrinsic,
    Redraws pk _ (Intrinsic.exec (H := GMem pk) i [] fty cfg) := by redraws_intr
theorem Intrinsic.exec_redraws_1 : ∀ i : Intrinsic,
    Redraws pk _ (Intrinsic.exec (H := GMem pk) i [a] fty cfg) := by redraws_intr
theorem Intrinsic.exec_redraws_2 : ∀ i : Intrinsic,
    Redraws pk _ (Intrinsic.exec (H := GMem pk) i [a, b] fty cfg) := by redraws_intr
theorem Intrinsic.exec_redraws_3 : ∀ i : Intrinsic,
    Redraws pk _ (Intrinsic.exec (H := GMem pk) i [a, b, c] fty cfg) := by redraws_intr
theorem Intrinsic.exec_redraws_4 : ∀ i : Intrinsic,
    Redraws pk _ (Intrinsic.exec (H := GMem pk) i [a, b, c, d] fty cfg) := by redraws_intr
theorem Intrinsic.exec_redraws_5 : ∀ i : Intrinsic,
    Redraws pk _
      (Intrinsic.exec (H := GMem pk) i (a :: b :: c :: d :: e :: rest) fty cfg) := by
  redraws_intr

end IntrShapes

@[semwalk]
theorem Intrinsic.exec_redraws (a0 a1 a2 a3) :
    Redraws pk _ (Intrinsic.exec (H := GMem pk) a0 a1 a2 a3) := by
  rcases a1 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩⟩
  · exact Intrinsic.exec_redraws_0 a0
  · exact Intrinsic.exec_redraws_1 a0
  · exact Intrinsic.exec_redraws_2 a0
  · exact Intrinsic.exec_redraws_3 a0
  · exact Intrinsic.exec_redraws_4 a0
  · exact Intrinsic.exec_redraws_5 a0

/-! ### `IR/Sem/Frame.lean` -/

@[semwalk]
theorem Module.func?_redraws (m f) :
    Redraws pk _ (Module.func? (H := GMem pk) m f) := by redraws_def Module.func?
@[semwalk]
theorem Module.decl?_redraws (m d) :
    Redraws pk _ (Module.decl? (H := GMem pk) m d) := by redraws_def Module.decl?
@[semwalk]
theorem Func.block?_redraws (fn l) :
    Redraws pk _ (Func.block? (H := GMem pk) fn l) := by redraws_def Func.block?
@[semwalk]
theorem pushAct_redraws (a) :
    Redraws pk _ (pushAct (H := GMem pk) a) := by redraws_def pushAct
@[semwalk]
theorem bindRoots_redraws (cfg eff ps args) :
    Redraws pk _ (bindRoots (H := GMem pk) cfg eff ps args) := by redraws_def bindRoots
@[semwalk]
theorem checkDerefBytes_redraws (what attr p n) :
    Redraws pk _ (checkDerefBytes (H := GMem pk) what attr p n) := by
  redraws_def checkDerefBytes
@[semwalk]
theorem checkAttrs_redraws (what a v) :
    Redraws pk _ (checkAttrs (H := GMem pk) what a v) := by redraws_def checkAttrs
@[semwalk]
theorem storeBackRead_redraws (p n) :
    Redraws pk _ (storeBackRead (H := GMem pk) p n) := by redraws_def storeBackRead
@[semwalk]
theorem byvalForbidden_redraws (p n al) :
    Redraws pk _ (byvalForbidden (H := GMem pk) p n al) := by redraws_def byvalForbidden
@[semwalk]
theorem abiCheck_redraws (what as need p) :
    Redraws pk _ (abiCheck (H := GMem pk) what as need p) := by redraws_def abiCheck
@[semwalk]
theorem checkDeref_redraws (what deref orNull v as pend) :
    Redraws pk _ (checkDeref (H := GMem pk) what deref orNull v as pend) := by
  redraws_def checkDeref
@[semwalk]
theorem checkAttrsAll_redraws (what as md v pend) :
    Redraws pk _ (checkAttrsAll (H := GMem pk) what as md v pend) := by redraws_def checkAttrsAll
@[semwalk]
theorem checkAbi_redraws (what as v) :
    Redraws pk _ (checkAbi (H := GMem pk) what as v) := by redraws_def checkAbi
@[semwalk]
theorem checkArg_redraws (what as v) :
    Redraws pk _ (checkArg (H := GMem pk) what as v) := by redraws_def checkArg
@[semwalk]
theorem checkFinalize_redraws (pr x) :
    Redraws pk _ (checkFinalize (H := GMem pk) pr x) := by redraws_def checkFinalize
@[semwalk]
theorem finalizeInit_redraws (i x) :
    Redraws pk _ (finalizeInit (H := GMem pk) i x) := by redraws_def finalizeInit
@[semwalk]
theorem poisonInitializes_redraws (pr) :
    Redraws pk _ (poisonInitializes (H := GMem pk) pr) := by redraws_def poisonInitializes
@[semwalk]
theorem poisonArg_redraws (n v) :
    Redraws pk _ (poisonArg (H := GMem pk) n v) := by redraws_def poisonArg
@[semwalk]
theorem poisonParam_redraws (a unwind x) :
    Redraws pk _ (poisonParam (H := GMem pk) a unwind x) := by redraws_def poisonParam
@[semwalk]
theorem poisonRecorded_redraws (i a unwind x) :
    Redraws pk _ (poisonRecorded (H := GMem pk) i a unwind x) := by redraws_def poisonRecorded
@[semwalk]
theorem exitParams_redraws (a0 a1 a2 a3 a4) :
    Redraws pk _ (exitParams (H := GMem pk) a0 a1 a2 a3 a4) := by
  induction a3 generalizing a4 with
  | nil => redraws_def exitParams
  | cons a as ih => redraws_def exitParams
@[semwalk]
theorem freeCopy_redraws (v) :
    Redraws pk _ (freeCopy (H := GMem pk) v) := by redraws_def freeCopy
@[semwalk]
theorem poisonDead_redraws (a unwind x) :
    Redraws pk _ (poisonDead (H := GMem pk) a unwind x) := by redraws_def poisonDead
@[semwalk]
theorem argAtExit_redraws (a unwind x) :
    Redraws pk _ (argAtExit (H := GMem pk) a unwind x) := by redraws_def argAtExit
@[semwalk]
theorem enterActive_redraws (m f) :
    Redraws pk _ (enterActive (H := GMem pk) m f) := by redraws_def enterActive
@[semwalk]
theorem initFn_redraws (cfg m f args site) :
    Redraws pk _ (initFn (H := GMem pk) cfg m f args site) := by redraws_def initFn
@[semwalk]
theorem vaTakeCall_redraws : Redraws pk _ (vaTakeCall (H := GMem pk)) := by redraws_def vaTakeCall
@[semwalk]
theorem vaPrep_redraws (fn args ins) :
    Redraws pk _ (vaPrep (H := GMem pk) fn args ins) := by redraws_def vaPrep
@[semwalk]
theorem vaInit_redraws (cfg m f args site) :
    Redraws pk _ (vaInit (H := GMem pk) cfg m f args site) := by redraws_def vaInit
@[semwalk]
theorem init_redraws (cfg m c) :
    Redraws pk _ (init (H := GMem pk) cfg m c) := by redraws_def init

/-! ### `IR/Sem/Step.lean` -/

@[semwalk]
theorem popFrame_redraws :
    Redraws pk _ (popFrame (H := GMem pk)) := by redraws_def popFrame
@[semwalk]
theorem takeJump_redraws (fn fr ρ visible pushed j) :
    Redraws pk _ (takeJump (H := GMem pk) fn fr ρ visible pushed j) := by redraws_def takeJump
@[semwalk]
theorem codeTy_redraws (m x) :
    Redraws pk _ (codeTy (H := GMem pk) m x) := by redraws_def codeTy
@[semwalk]
theorem Callee.resolve_redraws (m ρ fty callee) :
    Redraws pk _ (Callee.resolve (H := GMem pk) m ρ fty callee) := by redraws_def Callee.resolve
@[semwalk]
theorem Code.paramAttrs_redraws (m x) :
    Redraws pk _ (Code.paramAttrs (H := GMem pk) m x) := by redraws_def Code.paramAttrs
@[semwalk]
theorem Code.retAttrs_redraws (m x) :
    Redraws pk _ (Code.retAttrs (H := GMem pk) m x) := by redraws_def Code.retAttrs
@[semwalk]
theorem CallTarget.retAttrs_redraws (m t) :
    Redraws pk _ (CallTarget.retAttrs (H := GMem pk) m t) := by redraws_def CallTarget.retAttrs
@[semwalk]
theorem checkCallArgs_redraws (a0 a1 a2 a3) :
    Redraws pk _ (checkCallArgs (H := GMem pk) a0 a1 a2 a3) := by
  induction a3 generalizing a2 with
  | nil => redraws_def checkCallArgs
  | cons a as ih => redraws_def checkCallArgs
@[semwalk]
theorem checkStoreBacks_redraws (xs) : Redraws pk _ (checkStoreBacks (H := GMem pk) xs) := by
  induction xs with
  | nil => redraws_def checkStoreBacks
  | cons x xs ih => cases x <;> redraws_def checkStoreBacks
@[semwalk]
theorem raiseRefused_redraws (pend xs) : Redraws pk _ (raiseRefused (H := GMem pk) pend xs) := by
  induction xs with
  | nil => redraws_def raiseRefused
  | cons x xs ih => cases x <;> redraws_def raiseRefused
@[semwalk]
theorem makeCopies_redraws (pre xs) : Redraws pk _ (makeCopies (H := GMem pk) pre xs) := by
  induction xs with
  | nil => redraws_def makeCopies
  | cons x xs ih => cases x <;> redraws_def makeCopies
@[semwalk]
theorem chargeCopies_redraws (cfg n) : Redraws pk _ (chargeCopies (H := GMem pk) cfg n) := by
  redraws_def chargeCopies
@[semwalk]
theorem releaseCopies_redraws (n) : Redraws pk _ (releaseCopies (H := GMem pk) n) := by
  redraws_def releaseCopies
@[semwalk]
theorem evalCallArgs_redraws (cfg n a0 a1 a2 a3 pend) :
    Redraws pk _ (evalCallArgs (H := GMem pk) cfg n a0 a1 a2 a3 pend) := by
  redraws_def evalCallArgs
@[semwalk]
theorem checkReturnedArgs_redraws (a0 a1 a2 a3) :
    Redraws pk _ (checkReturnedArgs (H := GMem pk) a0 a1 a2 a3) := by
  induction a2 generalizing a3 with
  | nil => redraws_def checkReturnedArgs
  | cons a as ih => cases a3 <;> redraws_def checkReturnedArgs
@[semwalk]
theorem unwindArgs_redraws (a0 a1) : Redraws pk _ (unwindArgs (H := GMem pk) a0 a1) := by
  induction a0 generalizing a1 with
  | nil => redraws_def unwindArgs
  | cons a as ih => cases a1 <;> redraws_def unwindArgs
@[semwalk]
theorem unwindCopies_redraws (a0 a1) : Redraws pk _ (unwindCopies (H := GMem pk) a0 a1) := by
  induction a0 generalizing a1 with
  | nil => redraws_def unwindCopies
  | cons a as ih => cases a1 <;> redraws_def unwindCopies
@[semwalk]
theorem callResult_redraws (c callee args v late) :
    Redraws pk _ (callResult (H := GMem pk) c callee args v late) := by redraws_def callResult
@[semwalk]
theorem hideByval_redraws (fn ρ h) :
    Redraws pk _ (hideByval (H := GMem pk) fn ρ h) := by redraws_def hideByval
@[semwalk]
theorem markNoModRef_redraws (h) :
    Redraws pk _ (markNoModRef (H := GMem pk) h) := by redraws_def markNoModRef
@[semwalk]
theorem hideFrame_redraws (fn ρ h) :
    Redraws pk _ (hideFrame (H := GMem pk) fn ρ h) := by redraws_def hideFrame
@[semwalk]
theorem vaTailTag_redraws (fn ρ tl i args) :
    Redraws pk _ (vaTailTag (H := GMem pk) fn ρ tl i args) := by redraws_def vaTailTag
@[semwalk]
theorem vaNoteCall_redraws (fty code args) :
    Redraws pk _ (vaNoteCall (H := GMem pk) fty code args) := by redraws_def vaNoteCall
@[semwalk]
theorem vaExit_redraws (fn) : Redraws pk _ (vaExit (H := GMem pk) fn) := by redraws_def vaExit
@[semwalk]
theorem beginCall_redraws (cfg m fn ρ c) :
    Redraws pk _ (beginCall (H := GMem pk) cfg m fn ρ c) := by redraws_def beginCall
@[semwalk]
theorem allocaStep_redraws (cfg ρ static startsDead t cw count align) :
    Redraws pk _ (allocaStep (H := GMem pk) cfg ρ static startsDead t cw count align) := by
      redraws_def allocaStep
@[semwalk]
theorem syncCheck_redraws (a) :
    Redraws pk _ (syncCheck (H := GMem pk) a) := by redraws_def syncCheck
@[semwalk]
theorem nosyncLate_redraws (m i) :
    Redraws pk _ (nosyncLate (H := GMem pk) m i) := by redraws_def nosyncLate
@[semwalk]
theorem checkInstEffect_redraws (ρ x) :
    Redraws pk _ (checkInstEffect (H := GMem pk) ρ x) := by redraws_def checkInstEffect
@[semwalk]
theorem checkCasWrite_redraws (ρ x v) :
    Redraws pk _ (checkCasWrite (H := GMem pk) ρ x v) := by redraws_def checkCasWrite
@[semwalk]
theorem leave_redraws (fn ρ r) :
    Redraws pk _ (leave (H := GMem pk) fn ρ r) := by redraws_def leave
@[semwalk]
theorem fnStep_redraws (cfg m fr) :
    Redraws pk _ (fnStep (H := GMem pk) cfg m fr) := by redraws_def fnStep
@[semwalk]
theorem padFor_redraws (m fn k e) :
    Redraws pk _ (padFor (H := GMem pk) m fn k e) := by redraws_def padFor
@[semwalk]
theorem fnResume_redraws (m fr r) :
    Redraws pk _ (fnResume (H := GMem pk) m fr r) := by redraws_def fnResume

/-! ### `IR/Sem/Libc.lean` -/

@[semwalk]
theorem Libc.natArg_redraws (w v) :
    Redraws pk _ (Libc.natArg (H := GMem pk) w v) := by redraws_def Libc.natArg
@[semwalk]
theorem Libc.allocSucceeds_redraws :
    Redraws pk _ (Libc.allocSucceeds (H := GMem pk)) := by redraws_def Libc.allocSucceeds
@[semwalk]
theorem Libc.heapFits_redraws (cfg size freed) :
    Redraws pk _ (Libc.heapFits (H := GMem pk) cfg size freed) := by redraws_def Libc.heapFits
@[semwalk]
theorem Libc.bulkGuard_redraws (cfg what n) :
    Redraws pk _ (Libc.bulkGuard (H := GMem pk) cfg what n) := by redraws_def Libc.bulkGuard
@[semwalk]
theorem Libc.allocOk_redraws (cfg size freed) :
    Redraws pk _ (Libc.allocOk (H := GMem pk) cfg size freed) := by redraws_def Libc.allocOk
@[semwalk]
theorem Libc.heapAlloc_redraws (cfg fam size) :
    Redraws pk _ (Libc.heapAlloc (H := GMem pk) cfg fam size) := by redraws_def Libc.heapAlloc
@[semwalk]
theorem Libc.newAlloc_redraws (cfg fam size) :
    Redraws pk _ (Libc.newAlloc (H := GMem pk) cfg fam size) := by redraws_def Libc.newAlloc
@[semwalk]
theorem Libc.cArea_redraws (p n acc) :
    Redraws pk _ (Libc.cArea (H := GMem pk) p n acc) := by redraws_def Libc.cArea
@[semwalk]
theorem Libc.cStr_redraws (p max defer) :
    Redraws pk _ (Libc.cStr (H := GMem pk) p max defer) := by redraws_def Libc.cStr
/-! #### S36: the POSIX entry, output through descriptors 1 and 2 -/

/-- Where output on a descriptor goes (`Libc.outTarget`): the OS state, on the main thread. -/
@[semwalk]
theorem Libc.outTarget_redraws (fd) :
    Redraws pk _ (Libc.outTarget (H := GMem pk) fd) := by redraws_def Libc.outTarget
/-- Output to its target (`Libc.emitTo`): an event at most. -/
@[semwalk]
theorem Libc.emitTo_redraws (to out) :
    Redraws pk _ (Libc.emitTo (H := GMem pk) to out) := by redraws_def Libc.emitTo

/-! #### End of S36's output block -/

@[semwalk]
theorem Libc.write_redraws (out to) :
    Redraws pk _ (Libc.write (H := GMem pk) out to) := by redraws_def Libc.write
@[semwalk]
theorem Libc.writeOrFail_redraws (out fd) :
    Redraws pk _ (Libc.writeOrFail (H := GMem pk) out fd) := by redraws_def Libc.writeOrFail
@[semwalk]
theorem Libc.outEnd?_redraws (e) :
    Redraws pk _ (Libc.outEnd? (H := GMem pk) e) := by redraws_def Libc.outEnd?
@[semwalk]
theorem checkArgs_redraws (what f params args) :
    Redraws pk _ (checkArgs (H := GMem pk) what f params args) := by redraws_def checkArgs
@[semwalk]
theorem Libc.prelude_redraws (f e dc) :
    Redraws pk _ (Libc.prelude (H := GMem pk) f e dc) := by redraws_def Libc.prelude
@[semwalk]
theorem Libc.freeGuard_redraws (dc pa p fam size frees noreturn) :
    Redraws pk _ (Libc.freeGuard (H := GMem pk) dc pa p fam size frees noreturn) := by
  redraws_def Libc.freeGuard
@[semwalk]
theorem Libc.freeChecked_redraws (dc fam p noreturn) :
    Redraws pk _ (Libc.freeChecked (H := GMem pk) dc fam p noreturn) := by redraws_def Libc.freeChecked
@[semwalk]
theorem Libc.deleteChecked_redraws (dc fam p size noreturn) :
    Redraws pk _ (Libc.deleteChecked (H := GMem pk) dc fam p size noreturn) := by
  redraws_def Libc.deleteChecked
@[semwalk]
theorem Libc.errnoStore_redraws (code) :
    Redraws pk _ (Libc.errnoStore (H := GMem pk) code) := by redraws_def Libc.errnoStore
@[semwalk]
theorem Libc.errnoSet_redraws (e dc failed code) :
    Redraws pk _ (Libc.errnoSet (H := GMem pk) e dc failed code) := by redraws_def Libc.errnoSet
@[semwalk]
theorem Libc.execErrno_redraws (args) :
    Redraws pk _ (Libc.execErrno (H := GMem pk) args) := by redraws_def Libc.execErrno
set_option maxHeartbeats 400000 in
@[semwalk]
theorem Libc.execAlloc_redraws (cfg f e dc args) :
    Redraws pk _ (Libc.execAlloc (H := GMem pk) cfg f e dc args) := by redraws_def Libc.execAlloc
@[semwalk]
theorem Libc.execEnd_redraws (f args) :
    Redraws pk _ (Libc.execEnd (H := GMem pk) f args) := by redraws_def Libc.execEnd
@[semwalk]
theorem Libc.execStdio_redraws (cfg f e dc args) :
    Redraws pk _ (Libc.execStdio (H := GMem pk) cfg f e dc args) := by
  -- No whole memory here (`wholeMem_gmem`): `printf` refuses at once.
  unfold Libc.execStdio; simp only [wholeMem_gmem]; redraws
@[semwalk]
theorem Libc.barCheck_redraws (p n) :
    Redraws pk _ (Libc.barCheck (H := GMem pk) p n) := by redraws_def Libc.barCheck
@[semwalk]
theorem Libc.scan_redraws (stop q q₂ fuel i) :
    Redraws pk _ (Libc.scan (H := GMem pk) stop q q₂ fuel i) := by
  induction fuel generalizing i with
  | zero => redraws_def Libc.scan
  | succ n ih => redraws_def Libc.scan
@[semwalk]
theorem Libc.areaBytes_redraws (q n ur pz) :
    Redraws pk _ (Libc.areaBytes (H := GMem pk) q n ur pz) := by redraws_def Libc.areaBytes
@[semwalk]
theorem Libc.readArea_redraws (cfg what p n) :
    Redraws pk _ (Libc.readArea (H := GMem pk) cfg what p n) := by redraws_def Libc.readArea
@[semwalk]
theorem Libc.derefFirst_redraws (a b na nb) :
    Redraws pk _ (Libc.derefFirst (H := GMem pk) a b na nb) := by redraws_def Libc.derefFirst
@[semwalk]
theorem Libc.readPair_redraws (cfg what a b n) :
    Redraws pk _ (Libc.readPair (H := GMem pk) cfg what a b n) := by redraws_def Libc.readPair
@[semwalk]
theorem Libc.readStr_redraws (p) :
    Redraws pk _ (Libc.readStr (H := GMem pk) p) := by redraws_def Libc.readStr
@[semwalk]
theorem Libc.readStrPair_redraws (a b) :
    Redraws pk _ (Libc.readStrPair (H := GMem pk) a b) := by redraws_def Libc.readStrPair
@[semwalk]
theorem Libc.execStrRead_redraws (cfg op args) :
    Redraws pk _ (Libc.execStrRead (H := GMem pk) cfg op args) := by redraws_def Libc.execStrRead
@[semwalk]
theorem Libc.loadPtr_redraws (q) :
    Redraws pk _ (Libc.loadPtr (H := GMem pk) q) := by redraws_def Libc.loadPtr
@[semwalk]
theorem Libc.envFind_redraws (name a fuel i) :
    Redraws pk _ (Libc.envFind (H := GMem pk) name a fuel i) := by
  induction fuel generalizing i with
  | zero => redraws_def Libc.envFind
  | succ n ih => redraws_def Libc.envFind
@[semwalk]
theorem Libc.execEnv_redraws (m op args) :
    Redraws pk _ (Libc.execEnv (H := GMem pk) m op args) := by redraws_def Libc.execEnv
@[semwalk]
theorem Libc.overlapUB_redraws (what d nd s ns) :
    Redraws pk _ (Libc.overlapUB (H := GMem pk) what d nd s ns) := by redraws_def Libc.overlapUB
@[semwalk]
theorem Libc.readStrN_redraws (p n) :
    Redraws pk _ (Libc.readStrN (H := GMem pk) p n) := by redraws_def Libc.readStrN
@[semwalk]
theorem Libc.copyArea_redraws (cfg what dst src n) :
    Redraws pk _ (Libc.copyArea (H := GMem pk) cfg what dst src n) := by redraws_def Libc.copyArea
@[semwalk]
theorem Libc.copyNew_redraws (cfg what dst src n) :
    Redraws pk _ (Libc.copyNew (H := GMem pk) cfg what dst src n) := by redraws_def Libc.copyNew
@[semwalk]
theorem Libc.storeBytes_redraws (d bs) :
    Redraws pk _ (Libc.storeBytes (H := GMem pk) d bs) := by redraws_def Libc.storeBytes
@[semwalk]
theorem Libc.putStr_redraws (cfg what dst src bs m rd) :
    Redraws pk _ (Libc.putStr (H := GMem pk) cfg what dst src bs m rd) := by redraws_def Libc.putStr
@[semwalk]
theorem Libc.dupOut_redraws (cfg e dc what src sq bs m rd) :
    Redraws pk _ (Libc.dupOut (H := GMem pk) cfg e dc what src sq bs m rd) := by redraws_def Libc.dupOut
@[semwalk]
theorem Libc.execStrWrite_redraws (cfg op e dc args) :
    Redraws pk _ (Libc.execStrWrite (H := GMem pk) cfg op e dc args) := by redraws_def Libc.execStrWrite
@[semwalk]
theorem Libc.execString_redraws (cfg f args) :
    Redraws pk _ (Libc.execString (H := GMem pk) cfg f args) := by redraws_def Libc.execString
@[semwalk]
theorem Libc.execMath_redraws (cfg op t args) :
    Redraws pk _ (Libc.execMath (H := GMem pk) cfg op t args) := by redraws_def Libc.execMath

/-! ### `IR/Sem/Sys/Ops.lean`: the OS library's instance and one system call -/

/-- The caller's bytes read (`Sys.copyIn`) draw again. -/
@[semwalk]
theorem Sys.copyIn_redraws (cfg : SemCfg) (p : Val) (n : Nat) :
    Redraws pk _ (Sys.copyIn (H := GMem pk) cfg p n) := by redraws_def Sys.copyIn
/-- The bytes stored for the caller (`Sys.copyOut`) draw again. -/
@[semwalk]
theorem Sys.copyOut_redraws (cfg : SemCfg) (p : Val) (bs : List UInt8) :
    Redraws pk _ (Sys.copyOut (H := GMem pk) cfg p bs) := by redraws_def Sys.copyOut
/-- A kernel critical section run through the instance (`OSOps.run` over `Sys.osOps`) draws
again. -/
@[semwalk]
theorem Sys.osRun_redraws (cfg : SemCfg) {A R : Type} (sp : OS.Spec PosixExt A Val R) (a : A) :
    Redraws pk _ ((Sys.osOps (H := GMem pk) cfg).run sp a) := by
  unfold OS.OSOps.run OS.OSOps.lockAll OS.OSOps.unlockAll OS.OSOps.peekAll OS.OSOps.putAll
    OS.OSOps.emitAll Sys.osOps
  redraws
/-- One section of a call (`Sys.runSection`). -/
@[semwalk]
theorem Sys.runSection_redraws (cfg : SemCfg) (c : OS.Linux.Call Val) :
    Redraws pk _ (Sys.runSection (H := GMem pk) cfg c) := by redraws_def Sys.runSection
/-- **A call that goes on in a later step** (`Sys.resume`): the gate, then one section. -/
@[semwalk]
theorem Sys.resume_redraws (cfg : SemCfg) (c : OS.Linux.Call Val) :
    Redraws pk _ (Sys.resume (H := GMem pk) cfg c) := by redraws_def Sys.resume
/-- **A system call through the kernel's table** (`Sys.exec`) draws again. -/
@[semwalk]
theorem Sys.exec_redraws (cfg : SemCfg) (pointer : Nat → Val) (n : Nat) (args : List Nat) :
    Redraws pk _ (Sys.exec (H := GMem pk) cfg pointer n args) := by redraws_def Sys.exec

/-! #### S36: the POSIX entry (`IR/Sem/Sys/Posix.lean`) -/

/-- An argument as a number (`Sys.posixNat`). -/
@[semwalk]
theorem Sys.posixNat_redraws (args w i) :
    Redraws pk _ (Sys.posixNat (H := GMem pk) args w i) := by redraws_def Sys.posixNat
/-- The argument words of a POSIX entry (`Sys.posixWords`). -/
@[semwalk]
theorem Sys.posixWords_redraws (op args) :
    Redraws pk _ (Sys.posixWords (H := GMem pk) op args) := by redraws_def Sys.posixWords
/-- R2, a buffer valid for its declared length (`Sys.checkBuffer`): checks only. -/
@[semwalk]
theorem Sys.checkBuffer_redraws (op dc args) :
    Redraws pk _ (Sys.checkBuffer (H := GMem pk) op dc args) := by redraws_def Sys.checkBuffer
/-- What a POSIX entry does after a section (`Sys.posixFinish`): `errno` at most. -/
@[semwalk]
theorem Sys.posixFinish_redraws (op e dc r) :
    Redraws pk _ (Sys.posixFinish (H := GMem pk) op e dc r) := by redraws_def Sys.posixFinish
/-- **A POSIX entry** (`Sys.execPosix`): R2, one section, then `errno`. -/
@[semwalk]
theorem Sys.execPosix_redraws (cfg op e dc args) :
    Redraws pk _ (Sys.execPosix (H := GMem pk) cfg op e dc args) := by redraws_def Sys.execPosix

/-! #### End of S36's POSIX block -/

/-! #### `syscall()` (`IR/Sem/Sys/Posix.lean`) -/

/-- `syscall()`'s first step (`Sys.syscallStart`): its checks, then the raw entry's section. -/
@[semwalk]
theorem Sys.syscallStart_redraws (cfg tys args) :
    Redraws pk _ (Sys.syscallStart (H := GMem pk) cfg tys args) := by redraws_def Sys.syscallStart
/-- What `syscall()` does after a section (`Sys.syscallFinish`): `errno` at most. -/
@[semwalk]
theorem Sys.syscallFinish_redraws (e dc r) :
    Redraws pk _ (Sys.syscallFinish (H := GMem pk) e dc r) := by redraws_def Sys.syscallFinish
/-- **`syscall()`** (`Sys.execSyscall`): one section, then `errno`. -/
@[semwalk]
theorem Sys.execSyscall_redraws (cfg e dc args) :
    Redraws pk _ (Sys.execSyscall (H := GMem pk) cfg e dc args) := by redraws_def Sys.execSyscall

/-! ### `IR/Sem/Libc/Start.lean`, then the dispatch (after `chooseEnvs`, which a start vector reads)
-/

@[semwalk]
theorem Libc.startVec_redraws (n ro) :
    Redraws pk _ (Libc.startVec (H := GMem pk) n ro) := by redraws_def Libc.startVec
@[semwalk]
theorem Libc.execStart_redraws (op args) :
    Redraws pk _ (Libc.execStart (H := GMem pk) op args) := by redraws_def Libc.execStart
@[semwalk]
theorem Libc.execCtype_redraws (cfg m op args) :
    Redraws pk _ (Libc.execCtype (H := GMem pk) cfg m op args) := by redraws_def Libc.execCtype
@[semwalk]
theorem Libc.convEnd_redraws (e dc q len k ep code) :
    Redraws pk _ (Libc.convEnd (H := GMem pk) e dc q len k ep code) := by
  redraws_def Libc.convEnd
@[semwalk]
theorem Libc.execConv_redraws (e dc op args) :
    Redraws pk _ (Libc.execConv (H := GMem pk) e dc op args) := by redraws_def Libc.execConv
@[semwalk]
theorem Libc.chkReach_redraws (op args) :
    Redraws pk _ (Libc.chkReach (H := GMem pk) op args) := by redraws_def Libc.chkReach
@[semwalk]
theorem Libc.chkBound_redraws (op args) :
    Redraws pk _ (Libc.chkBound (H := GMem pk) op args) := by redraws_def Libc.chkBound
@[semwalk]
theorem Libc.execChkBase_redraws (cfg op e dc args) :
    Redraws pk _ (Libc.execChkBase (H := GMem pk) cfg op e dc args) := by
  redraws_def Libc.execChkBase
@[semwalk]
theorem Libc.execChk_redraws (cfg op e dc args) :
    Redraws pk _ (Libc.execChk (H := GMem pk) cfg op e dc args) := by redraws_def Libc.execChk
@[semwalk]
theorem Libc.loadSaved_redraws (sp) :
    Redraws pk _ (Libc.loadSaved (H := GMem pk) sp) := by redraws_def Libc.loadSaved
@[semwalk]
theorem Libc.tokStep_redraws (s d cell sp) :
    Redraws pk _ (Libc.tokStep (H := GMem pk) s d cell sp) := by redraws_def Libc.tokStep
@[semwalk]
theorem Libc.execLibState_redraws (cfg m op args) :
    Redraws pk _ (Libc.execLibState (H := GMem pk) cfg m op args) := by
  redraws_def Libc.execLibState
@[semwalk]
theorem Libc.exec_redraws (cfg m f e dc args) :
    Redraws pk _ (Libc.exec (H := GMem pk) cfg m f e dc args) := by redraws_def Libc.exec

/-! ### `IR/Sem/Havoc.lean`, continued -/

@[semwalk]
theorem envGuard_redraws (lim n) :
    Redraws pk _ (envGuard (H := GMem pk) lim n) := by redraws_def envGuard
@[semwalk]
theorem envEffects_redraws (a args held frags roots scan frames lim) :
    Redraws pk _ (envEffects (H := GMem pk) a args held frags roots scan frames lim) := by
  redraws_def envEffects
@[semwalk]
theorem envHold_redraws (first inits ps args) :
    Redraws pk _ (envHold (H := GMem pk) first inits ps args) := by redraws_def envHold
@[semwalk]
theorem envRelease_redraws (ps args mem) :
    Redraws pk _ (envRelease (H := GMem pk) ps args mem) := by redraws_def envRelease
@[semwalk]
theorem envTargets_redraws :
    Redraws pk _ (envTargets (H := GMem pk)) := by redraws_def envTargets

/-! ### `IR/Sem/Callback.lean` -/

@[semwalk]
theorem freshEnvBlock_redraws (kind size c align esc z fill) :
    Redraws pk _ (freshEnvBlock (H := GMem pk) kind size c align esc z fill) := by
  redraws_def freshEnvBlock
@[semwalk]
theorem envPtr_redraws :
    Redraws pk _ (envPtr (H := GMem pk)) := by redraws_def envPtr
@[semwalk]
theorem envVal_redraws (ptrOk a x) :
    Redraws pk _ (envVal (H := GMem pk) ptrOk a x) := by redraws_def envVal
@[semwalk]
theorem envResult_redraws (fa args ra x) :
    Redraws pk _ (envResult (H := GMem pk) fa args ra x) := by redraws_def envResult
@[semwalk]
theorem envExcEffects_redraws (a args frags lim) :
    Redraws pk _ (envExcEffects (H := GMem pk) a args frags lim) := by redraws_def envExcEffects
@[semwalk]
theorem envErrnoEffect_redraws (a) :
    Redraws pk _ (envErrnoEffect (H := GMem pk) a) := by redraws_def envErrnoEffect
@[semwalk]
theorem beginExit_redraws (e how) :
    Redraws pk _ (beginExit (H := GMem pk) e how) := by redraws_def beginExit
@[semwalk]
theorem exitStep_redraws (m e how) :
    Redraws pk _ (exitStep (H := GMem pk) m e how) := by redraws_def exitStep
@[semwalk]
theorem EnvFrame.firstChecks_redraws (dc e) :
    Redraws pk _ (EnvFrame.firstChecks (H := GMem pk) dc e) := by redraws_def EnvFrame.firstChecks
@[semwalk]
theorem EnvFrame.step_redraws (cfg m dc e) :
    Redraws pk _ (EnvFrame.step (H := GMem pk) cfg m dc e) := by redraws_def EnvFrame.step
@[semwalk]
theorem EnvFrame.resume_redraws (e x) :
    Redraws pk _ (EnvFrame.resume (H := GMem pk) e x) := by redraws_def EnvFrame.resume

/-! ### `IR/Sem/Env.lean` -/

@[semwalk]
theorem builtinResult_redraws (e dc args v) :
    Redraws pk _ (builtinResult (H := GMem pk) e dc args v) := by redraws_def builtinResult
@[semwalk]
theorem exitLimits_redraws (b : Bool) :
    Redraws pk _ (exitLimits (H := GMem pk) b) := by redraws_def exitLimits
@[semwalk]
theorem withLimits_redraws {α : Type} (e : EnvFrame) {x : MG (GMem pk) α} {stays : α → Bool}
    (hx : Redraws pk _ x) : Redraws pk _ (withLimits e x stays) := by redraws_def withLimits
@[semwalk]
theorem envStep_redraws (cfg m e) :
    Redraws pk _ (envStep (H := GMem pk) cfg m e) := by redraws_def envStep

/-! ### `IR/Sem/Run.lean` -/

@[semwalk]
theorem allocCode_redraws (n unnamed) :
    Redraws pk _ (allocCode (H := GMem pk) n unnamed) := by redraws_def allocCode
@[semwalk]
theorem initModule_redraws (m) :
    Redraws pk _ (initModule (H := GMem pk) m) := by redraws_def initModule

/-! ### `IR/Concurrency/ThreadLib.lean` -/

@[semwalk]
theorem threadId?_redraws (t) :
    Redraws pk _ (threadId? (H := GMem pk) t) := by redraws_def threadId?
@[semwalk]
theorem threadPrelude_redraws (f e dc) :
    Redraws pk _ (threadPrelude (H := GMem pk) f e dc) := by redraws_def threadPrelude
@[semwalk]
theorem storeArg_redraws (p t v align) :
    Redraws pk _ (storeArg (H := GMem pk) p t v align) := by redraws_def storeArg
@[semwalk]
theorem startCode_redraws (m start) :
    Redraws pk _ (startCode (H := GMem pk) m start) := by redraws_def startCode
@[semwalk]
theorem startPending_redraws (m code) :
    Redraws pk _ (startPending (H := GMem pk) m code) := by redraws_def startPending
@[semwalk]
theorem freeThreadStack_redraws :
    Redraws pk _ (freeThreadStack (H := GMem pk)) := by redraws_def freeThreadStack
@[semwalk]
theorem errnoNew_redraws : Redraws pk _ (errnoNew (H := GMem pk)) := by redraws_def errnoNew
@[semwalk]
theorem errnoInit_redraws (p) : Redraws pk _ (errnoInit (H := GMem pk) p) := by
  redraws_def errnoInit
@[semwalk]
theorem errnoEnd_redraws : Redraws pk _ (errnoEnd (H := GMem pk)) := by redraws_def errnoEnd
@[semwalk]
theorem mutexTag_redraws (q) :
    Redraws pk _ (mutexTag (H := GMem pk) q) := by redraws_def mutexTag
@[semwalk]
theorem syncAcc_redraws (e ρ i) :
    Redraws pk _ (syncAcc (H := GMem pk) e ρ i) := by redraws_def syncAcc
@[semwalk]
theorem syncInt_redraws (w v) :
    Redraws pk _ (syncInt (H := GMem pk) w v) := by redraws_def syncInt
@[semwalk]
theorem syncCasRes_redraws (w x) :
    Redraws pk _ (syncCasRes (H := GMem pk) w x) := by redraws_def syncCasRes
@[semwalk]
theorem syncRet_redraws (m e st v) :
    Redraws pk _ (syncRet (H := GMem pk) m e st v) := by redraws_def syncRet

/-! ### The thread library (`SyncObjects/{Owner,Ops,Mutex,Cond,Guard,Step}.lean`) at LLVM's
accesses -/

section
variable {e : EnvFrame} {ks : List CondKey} {L : FVM.SyncObjects.Layout Ptr} {σ' C R : Type}
  {ret : BitVec 32 → MG (GMem pk) (Next σ' (LShared.Sh (GMem pk)) C R)}
  {k : FVM.SyncObjects.SyncStep Ptr → C}

@[semwalk]
theorem syncOps_acc_redraws (a) : Redraws pk _ ((syncOps (H := GMem pk) e).acc a) :=
  syncAcc_redraws _ _ _
@[semwalk]
theorem syncOps_int_redraws (w v) : Redraws pk _ ((syncOps (H := GMem pk) e).int w v) :=
  syncInt_redraws _ _
@[semwalk]
theorem syncOps_casRes_redraws (w v) :
    Redraws pk _ ((syncOps (H := GMem pk) e).casRes w v) :=
  syncCasRes_redraws _ _
@[semwalk]
theorem syncOps_tag_redraws (q) : Redraws pk _ ((syncOps (H := GMem pk) e).tag q) :=
  mutexTag_redraws _
@[semwalk]
theorem syncZero_redraws (k q) :
    Redraws pk _ (syncZero (H := GMem pk) k q) := by redraws_def syncZero
@[semwalk]
theorem syncKindWord_redraws (q) :
    Redraws pk _ (syncKindWord (H := GMem pk) q) := by redraws_def syncKindWord
@[semwalk]
theorem syncMutexKind_redraws (q) :
    Redraws pk _ (syncMutexKind (H := GMem pk) q) := by redraws_def syncMutexKind
@[semwalk]
theorem syncChecksNoOwner_redraws (q) :
    Redraws pk _ (syncChecksNoOwner (H := GMem pk) q) := by redraws_def syncChecksNoOwner
@[semwalk]
theorem syncOps_checksNoOwner_redraws (q) :
    Redraws pk _ ((syncOps (H := GMem pk) e).checksNoOwner q) := syncChecksNoOwner_redraws q
@[semwalk]
theorem syncKindWhy_redraws (name n k q) :
    Redraws pk _ (syncKindWhy (H := GMem pk) name n k q) := by redraws_def syncKindWhy
@[semwalk]
theorem syncKindLate_redraws (k n kind seen) :
    Redraws pk _ (syncKindLate (H := GMem pk) k n kind seen) := by redraws_def syncKindLate
/-- **A note at the guessing heap** reads the object's words and answers `unknown`, the heap
unchanged (`instHeapRegGThread`). -/
@[semwalk]
theorem syncNote_redraws (name n k q) :
    Redraws pk _ (syncNote (H := GMem pk) name n k q) := by
  obtain ⟨why, hw⟩ : ∃ why, ∀ (g : GMem pk) z,
      HeapReg.syncNote g name n k q z = some (.ok (.unknown why, none)) := ⟨_, fun _ _ => rfl⟩
  unfold syncNote; simp only [hw]; redraws
@[semwalk]
theorem syncOps_note_redraws (name n k q) :
    Redraws pk _ ((syncOps (H := GMem pk) e).note name n k q) := syncNote_redraws name n k q
@[semwalk]
theorem ownerWord?_redraws (i : Nat) :
    Redraws pk _ (FVM.SyncObjects.ownerWord? (ε := Outcome) (σ := StG (GMem pk)) (E := Event) i) :=
  by redraws_def FVM.SyncObjects.ownerWord?
@[semwalk]
theorem Mutex.unlockCheck_redraws (w old : BitVec 32) :
    Redraws pk _ (FVM.SyncObjects.Mutex.unlockCheck (ε := Outcome) (σ := StG (GMem pk))
      (E := Event) w old) := by
  redraws_def FVM.SyncObjects.Mutex.unlockCheck
@[semwalk]
theorem syncOps_mutexKind_redraws (q) :
    Redraws pk _ ((syncOps (H := GMem pk) e).mutexKind q) :=
  syncMutexKind_redraws q
@[semwalk]
theorem Mutex.init_redraws (q) (hr : ∀ v, Redraws pk _ (ret v)) :
    Redraws pk _ (FVM.SyncObjects.Mutex.init (syncOps (H := GMem pk) e) q k ret) := by
  redraws_def FVM.SyncObjects.Mutex.init
@[semwalk]
theorem Mutex.initFields_redraws (q) (hr : ∀ v, Redraws pk _ (ret v)) :
    Redraws pk _ (FVM.SyncObjects.Mutex.initFields (syncOps (H := GMem pk) e) L q ret) := by
  redraws_def FVM.SyncObjects.Mutex.initFields
@[semwalk]
theorem Mutex.mark_redraws (name q) :
    Redraws pk (Next σ' _ C R) (FVM.SyncObjects.Mutex.mark (syncOps (H := GMem pk) e) name q k) := by
  redraws_def FVM.SyncObjects.Mutex.mark
@[semwalk]
theorem Mutex.destroy_redraws (name q) (hr : ∀ v, Redraws pk _ (ret v)) :
    Redraws pk _ (FVM.SyncObjects.Mutex.destroy (syncOps (H := GMem pk) e) L name q k ret) := by
  redraws_def FVM.SyncObjects.Mutex.destroy
@[semwalk]
theorem Mutex.markUnchecked_redraws (q) (hr : ∀ v, Redraws pk _ (ret v)) :
    Redraws pk _ (FVM.SyncObjects.Mutex.markUnchecked (syncOps (H := GMem pk) e) q ret) := by
  redraws_def FVM.SyncObjects.Mutex.markUnchecked
@[semwalk]
theorem Mutex.checkUsers_redraws (q) (hr : ∀ v, Redraws pk _ (ret v)) :
    Redraws pk _ (FVM.SyncObjects.Mutex.checkUsers (syncOps (H := GMem pk) e) L q ret) := by
  redraws_def FVM.SyncObjects.Mutex.checkUsers
@[semwalk]
theorem Mutex.relock_redraws (q w) (retry : C) (hr : ∀ v, Redraws pk _ (ret v)) :
    Redraws pk _ (FVM.SyncObjects.Mutex.relock (syncOps (H := GMem pk) e) q w ret retry) := by
  redraws_def FVM.SyncObjects.Mutex.relock
@[semwalk]
theorem Mutex.lockThen_redraws (w q old ok) (retry : C) (hr : ∀ v, Redraws pk _ (ret v)) :
    Redraws pk _ (FVM.SyncObjects.Mutex.lockThen (syncOps (H := GMem pk) e) w q old ok ret
      retry) := by
  redraws_def FVM.SyncObjects.Mutex.lockThen
@[semwalk]
theorem Mutex.lock_redraws (i q) (retry : C) (hr : ∀ v, Redraws pk _ (ret v)) :
    Redraws pk _ (FVM.SyncObjects.Mutex.lock (syncOps (H := GMem pk) e) i q ret retry) := by
  redraws_def FVM.SyncObjects.Mutex.lock
@[semwalk]
theorem Mutex.lockByKind_redraws (i q) (retry taken : C) (hr : ∀ v, Redraws pk _ (ret v)) :
    Redraws pk _ (FVM.SyncObjects.Mutex.lockByKind (syncOps (H := GMem pk) e) i q ret retry taken) := by
  redraws_def FVM.SyncObjects.Mutex.lockByKind
@[semwalk]
theorem Mutex.ownerCheck_redraws (q m) :
    Redraws pk (Next σ' _ C R) (FVM.SyncObjects.Mutex.ownerCheck (syncOps (H := GMem pk) e) L q m k) := by
  redraws_def FVM.SyncObjects.Mutex.ownerCheck
@[semwalk]
theorem Mutex.ownerSet_redraws (i q m) (hr : ∀ v, Redraws pk _ (ret v)) :
    Redraws pk _ (FVM.SyncObjects.Mutex.ownerSet (syncOps (H := GMem pk) e) L i q m k ret) := by
  redraws_def FVM.SyncObjects.Mutex.ownerSet
@[semwalk]
theorem Mutex.holdersRead_redraws (q m) :
    Redraws pk (Next σ' _ C R) (FVM.SyncObjects.Mutex.holdersRead (syncOps (H := GMem pk) e) L q m k) := by
  redraws_def FVM.SyncObjects.Mutex.holdersRead
@[semwalk]
theorem Mutex.holdersWrite_redraws (q n m) (hr : ∀ v, Redraws pk _ (ret v)) :
    Redraws pk _ (FVM.SyncObjects.Mutex.holdersWrite (syncOps (H := GMem pk) e) L q n m k ret) := by
  redraws_def FVM.SyncObjects.Mutex.holdersWrite
@[semwalk]
theorem Mutex.ownerClear_redraws (q) :
    Redraws pk (Next σ' _ C R) (FVM.SyncObjects.Mutex.ownerClear (syncOps (H := GMem pk) e) L q k) := by
  redraws_def FVM.SyncObjects.Mutex.ownerClear
@[semwalk]
theorem Mutex.trylock_redraws (i q) (hr : ∀ v, Redraws pk _ (ret v)) :
    Redraws pk _ (FVM.SyncObjects.Mutex.trylock (syncOps (H := GMem pk) e) L i q k ret) := by
  redraws_def FVM.SyncObjects.Mutex.trylock
@[semwalk]
theorem Mutex.unlock_redraws (i q) :
    Redraws pk _ (FVM.SyncObjects.Mutex.unlock (syncOps (H := GMem pk) e) i q) := by
  redraws_def FVM.SyncObjects.Mutex.unlock
@[semwalk]
theorem Mutex.releaseWord_redraws (q) :
    Redraws pk _ (FVM.SyncObjects.Mutex.releaseWord (syncOps (H := GMem pk) e) q) := by
  redraws_def FVM.SyncObjects.Mutex.releaseWord
@[semwalk]
theorem Mutex.unlockRelease_redraws (q) (hr : ∀ v, Redraws pk _ (ret v)) :
    Redraws pk _ (FVM.SyncObjects.Mutex.unlockRelease (syncOps (H := GMem pk) e) q ret) := by
  redraws_def FVM.SyncObjects.Mutex.unlockRelease
@[semwalk]
theorem Mutex.unlockStatus_redraws (i q) (hr : ∀ v, Redraws pk _ (ret v)) :
    Redraws pk _ (FVM.SyncObjects.Mutex.unlockStatus (syncOps (H := GMem pk) e) L i q k ret) := by
  redraws_def FVM.SyncObjects.Mutex.unlockStatus
/-- **The wait queues at the guessing heap** are read and replaced through the state, which the
walker's side conditions close by definition (`syncQueues`). -/
@[semwalk]
theorem syncQueues_get_redraws : Redraws pk _ (syncQueues (H := GMem pk) e ks).get := by
  dsimp only [syncQueues]; redraws
@[semwalk]
theorem syncQueues_set_redraws (qs) : Redraws pk _ ((syncQueues (H := GMem pk) e ks).set qs) := by
  dsimp only [syncQueues]; redraws
@[semwalk]
theorem syncQueues_ghost_redraws (k) :
    Redraws pk _ ((syncQueues (H := GMem pk) e ks).ghost k) := by
  dsimp only [syncQueues]; redraws
@[semwalk]
theorem Cond.init_redraws (c) :
    Redraws pk (Next σ' _ C R) (FVM.SyncObjects.Cond.init (syncOps (H := GMem pk) e) c k) := by
  redraws_def FVM.SyncObjects.Cond.init
@[semwalk]
theorem Cond.initRecord_redraws (c) (hr : ∀ v, Redraws pk _ (ret v)) :
    Redraws pk _ (FVM.SyncObjects.Cond.initRecord (syncOps (H := GMem pk) e) L c ret) := by
  redraws_def FVM.SyncObjects.Cond.initRecord
@[semwalk]
theorem Cond.destroy_redraws (name c) :
    Redraws pk (Next σ' _ C R) (FVM.SyncObjects.Cond.destroy (syncOps (H := GMem pk) e) L name c k) := by
  redraws_def FVM.SyncObjects.Cond.destroy
@[semwalk]
theorem Cond.destroyBusy_redraws (c) :
    Redraws pk (Next σ' _ C R) (FVM.SyncObjects.Cond.destroyBusy (syncOps (H := GMem pk) e) c k) := by
  redraws_def FVM.SyncObjects.Cond.destroyBusy
@[semwalk]
theorem Cond.blocked_redraws (c old) :
    Redraws pk (Next σ' _ C R)
      (FVM.SyncObjects.Cond.blocked (syncOps (H := GMem pk) e) (syncQueues e ks) L c old) := by
  redraws_def FVM.SyncObjects.Cond.blocked
@[semwalk]
theorem Cond.mark_redraws (c q v) :
    Redraws pk (Next σ' _ C R) (FVM.SyncObjects.Cond.mark (syncOps (H := GMem pk) e) L c q v k) := by
  redraws_def FVM.SyncObjects.Cond.mark
@[semwalk]
theorem Cond.clash_redraws (c v) :
    Redraws pk (Next σ' _ C R) (FVM.SyncObjects.Cond.clash (syncOps (H := GMem pk) e) L c v k) := by
  redraws_def FVM.SyncObjects.Cond.clash
@[semwalk]
theorem Cond.clashCounter_redraws (c v r) :
    Redraws pk (Next σ' _ C R)
      (FVM.SyncObjects.Cond.clashCounter (syncOps (H := GMem pk) e) (syncQueues e ks) c v r) := by
  redraws_def FVM.SyncObjects.Cond.clashCounter
@[semwalk]
theorem Cond.spur_redraws (c q v) :
    Redraws pk (Next σ' _ C R) (FVM.SyncObjects.Cond.spur (syncOps (H := GMem pk) e) L c q v k) := by
  redraws_def FVM.SyncObjects.Cond.spur
@[semwalk]
theorem Cond.destroyCounter_redraws (c) (hr : ∀ v, Redraws pk _ (ret v)) :
    Redraws pk _ (FVM.SyncObjects.Cond.destroyCounter (syncOps (H := GMem pk) e) c ret) := by
  redraws_def FVM.SyncObjects.Cond.destroyCounter
@[semwalk]
theorem WaitQueue.pick_redraws : ∀ (c : Nat) (l : List Tid),
    Redraws pk _ (FVM.SyncObjects.WaitQueue.pick (ε := Outcome) (σ := StG (GMem pk)) (E := Event) c l)
  | 0, _ => by rw [FVM.SyncObjects.WaitQueue.pick]; redraws
  | _ + 1, [] => by rw [FVM.SyncObjects.WaitQueue.pick]; redraws
  | c + 1, _ :: _ => by
    have ih := WaitQueue.pick_redraws c
    rw [FVM.SyncObjects.WaitQueue.pick]; redraws
@[semwalk]
theorem WaitQueue.notify_redraws (pr q c?) :
    Redraws pk _ (FVM.SyncObjects.WaitQueue.notify (syncQueues (H := GMem pk) e ks) pr q c?) := by
  unfold FVM.SyncObjects.WaitQueue.notify FVM.SyncObjects.QueueOps.ghostIf FVM.SyncObjects.WaitQueue.order
  redraws
@[semwalk]
theorem WaitQueue.resume_redraws (pr i q timed) (retry : C)
    {ret' : FVM.SyncObjects.WaitEnd → MG (GMem pk) (Next σ' (LShared.Sh (GMem pk)) C R)}
    (hr : ∀ w, Redraws pk _ (ret' w)) :
    Redraws pk _
      (FVM.SyncObjects.WaitQueue.resume (syncQueues (H := GMem pk) e ks) pr i q timed retry ret') := by
  unfold FVM.SyncObjects.WaitQueue.resume FVM.SyncObjects.QueueOps.ghostIf; redraws
@[semwalk]
theorem Cond.signal_redraws (name c n?) (hr : ∀ v, Redraws pk _ (ret v)) :
    Redraws pk _
      (FVM.SyncObjects.Cond.signal (syncOps (H := GMem pk) e) (syncQueues e ks) name c n? ret) := by
  redraws_def FVM.SyncObjects.Cond.signal
@[semwalk]
theorem Cond.wait_redraws (c q) :
    Redraws pk (Next σ' _ C R) (FVM.SyncObjects.Cond.wait (syncOps (H := GMem pk) e) L c q k) := by
  redraws_def FVM.SyncObjects.Cond.wait
@[semwalk]
theorem Cond.waitStatus_redraws (i c q) (hr : ∀ v, Redraws pk _ (ret v)) :
    Redraws pk _ (FVM.SyncObjects.Cond.waitStatus (syncOps (H := GMem pk) e) L i c q k ret) := by
  redraws_def FVM.SyncObjects.Cond.waitStatus
@[semwalk]
theorem Cond.read_redraws (c q first) :
    Redraws pk (Next σ' _ C R)
      (FVM.SyncObjects.Cond.read (syncOps (H := GMem pk) e) c q first k) := by
  redraws_def FVM.SyncObjects.Cond.read
@[semwalk]
theorem Cond.bind_redraws (c q v first) :
    Redraws pk (Next σ' _ C R)
      (FVM.SyncObjects.Cond.bind (syncOps (H := GMem pk) e) L c q v first k) := by
  redraws_def FVM.SyncObjects.Cond.bind
@[semwalk]
theorem Cond.use_redraws (c q v) :
    Redraws pk (Next σ' _ C R)
      (FVM.SyncObjects.Cond.use (syncOps (H := GMem pk) e) L c q v k) := by
  redraws_def FVM.SyncObjects.Cond.use
@[semwalk]
theorem Cond.clear_redraws (c q v) :
    Redraws pk (Next σ' _ C R) (FVM.SyncObjects.Cond.clear (syncOps (H := GMem pk) e) L c q v k) := by
  redraws_def FVM.SyncObjects.Cond.clear
@[semwalk]
theorem Cond.unuse_redraws (c q) :
    Redraws pk (Next σ' _ C R)
      (FVM.SyncObjects.Cond.unuse (syncOps (H := GMem pk) e) L c q k) := by
  redraws_def FVM.SyncObjects.Cond.unuse
@[semwalk]
theorem Cond.release_redraws (i c q v) :
    Redraws pk (Next σ' _ C R)
      (FVM.SyncObjects.Cond.release (syncOps (H := GMem pk) e) (syncQueues e ks) i c q v k) := by
  redraws_def FVM.SyncObjects.Cond.release
@[semwalk]
theorem Cond.wake_redraws (i c q) :
    Redraws pk (Next σ' _ C R)
      (FVM.SyncObjects.Cond.wake (syncOps (H := GMem pk) e) (syncQueues e ks) i c q k) := by
  redraws_def FVM.SyncObjects.Cond.wake
@[semwalk]
theorem Cond.leave_redraws (c) (hr : ∀ v, Redraws pk _ (ret v)) :
    Redraws pk _ (FVM.SyncObjects.Cond.leave (syncOps (H := GMem pk) e) L c ret) := by
  redraws_def FVM.SyncObjects.Cond.leave
@[semwalk]
theorem Guard.check_redraws (g) (hr : ∀ v, Redraws pk _ (ret v)) :
    Redraws pk _ (FVM.SyncObjects.Guard.check (syncOps (H := GMem pk) e) g k ret) := by
  redraws_def FVM.SyncObjects.Guard.check
@[semwalk]
theorem Guard.claim_redraws (i g) (hr : ∀ v, Redraws pk _ (ret v)) :
    Redraws pk _ (FVM.SyncObjects.Guard.claim (syncOps (H := GMem pk) e) L i g k ret) := by
  redraws_def FVM.SyncObjects.Guard.claim
@[semwalk]
theorem Guard.release_redraws (g) {fin : MG (GMem pk) (Next σ' _ C R)}
    (hf : Redraws pk _ fin) :
    Redraws pk _ (FVM.SyncObjects.Guard.release (syncOps (H := GMem pk) e) g fin) := by
  redraws_def FVM.SyncObjects.Guard.release
@[semwalk]
theorem Guard.abort_redraws (g) {fin : MG (GMem pk) (Next σ' _ C R)}
    (hf : Redraws pk _ fin) :
    Redraws pk _ (FVM.SyncObjects.Guard.abort (syncOps (H := GMem pk) e) L g fin) := by
  redraws_def FVM.SyncObjects.Guard.abort
@[semwalk]
theorem SyncStep.run_redraws (i) (hr : ∀ v, Redraws pk _ (ret v)) (s) :
    Redraws pk _
      (FVM.SyncObjects.SyncStep.run (syncOps (H := GMem pk) e) (syncQueues e ks) L i k ret s) := by
  cases s <;> redraws_def FVM.SyncObjects.SyncStep.run

end

@[semwalk]
theorem syncStep_redraws (m i e st x) :
    Redraws pk _ (syncStep (H := GMem pk) m i e st x) :=
  SyncStep.run_redraws _ (fun _ => syncRet_redraws _ _ _ _) x
@[semwalk]
theorem syncPending_redraws (m f e args) :
    Redraws pk _ (syncPending (H := GMem pk) m f e args) := by redraws_def syncPending
@[semwalk]
theorem syncNoAttr_redraws (what attr) :
    Redraws pk _ (syncNoAttr (H := GMem pk) what attr) := by redraws_def syncNoAttr
@[semwalk]
theorem syncObj_redraws (what v) :
    Redraws pk _ (syncObj (H := GMem pk) what v) := by redraws_def syncObj
@[semwalk]
theorem syncLate_redraws {α : Type} (m f e args attr) {x : MG (GMem pk) α} (hx : Redraws pk _ x) :
    Redraws pk _ (syncLate m f e args attr x) := by redraws_def syncLate
@[semwalk]
theorem syncNoted_redraws {α : Type} (e f n k q) {x : MG (GMem pk) α} (hx : Redraws pk _ x) :
    Redraws pk _ (syncNoted e f n k q x) := by
  unfold syncNoted FVM.SyncObjects.noted; redraws
@[semwalk]
theorem syncCall_redraws (m i f args e st) :
    Redraws pk _ (syncCall (H := GMem pk) m i f args e st) := by redraws_def syncCall
@[semwalk]
theorem createFailChecks_redraws (e dc args attrNull) :
    Redraws pk _ (createFailChecks (H := GMem pk) e dc args attrNull) := by redraws_def createFailChecks
@[semwalk]
theorem createChecks_redraws (m e dc args attrNull start) :
    Redraws pk _ (createChecks (H := GMem pk) m e dc args attrNull start) := by redraws_def createChecks
@[semwalk]
theorem joinNote_redraws (t u) : Redraws pk _ (joinNote (H := GMem pk) t u) := by
  redraws_def joinNote
@[semwalk]
theorem joinDone_redraws (t) : Redraws pk _ (joinDone (H := GMem pk) t) := by redraws_def joinDone
@[semwalk]
theorem joinChecks_redraws (t u e args) :
    Redraws pk _ (joinChecks (H := GMem pk) t u e args) := by redraws_def joinChecks
@[semwalk]
theorem failedStore_redraws (e dc p) :
    Redraws pk _ (failedStore (H := GMem pk) e dc p) := by redraws_def failedStore
@[semwalk]
theorem joinedChecks_redraws (e dc p) :
    Redraws pk _ (joinedChecks (H := GMem pk) e dc p) := by redraws_def joinedChecks
@[semwalk]
theorem singleFirst?_redraws (m) : Redraws pk _ (singleFirst? (H := GMem pk) m) := by
  redraws_def singleFirst?
@[semwalk]
theorem singleClear_redraws (e dc p) :
    Redraws pk _ (singleClear (H := GMem pk) e dc p) := by redraws_def singleClear
@[semwalk]
theorem answerStep_redraws (m a e st) :
    Redraws pk _ (answerStep (H := GMem pk) m a e st) := by redraws_def answerStep

/-- **A thread-library call draws again, a spawned child's state up to its log**: `pthread_create`
hands the child a copy of the state it read, whose log is the one it ran over. -/
theorem threadCall_stepRedraws (m t f dc e st) :
    StepRedraws (threadCall (H := GMem pk) m t f dc e st) := by
  unfold threadCall
  -- `step_redraws`, its spawn's and bind's steps matched up to reducible unfolding: a failed match
  -- then stays cheap, where at the default transparency it unfolds `StepRedraws` and the runs.
  repeat' (first
    | ((with_reducible refine StepRedraws.get_spawn _ _ _ ?_); intro _ _; rfl)
    | ((with_reducible refine StepRedraws.get_spawnC _ _ _ ?_ ?_) <;> (intro _ _; rfl))
    | ((with_reducible refine StepRedraws.bind ?_ fun _ => ?_); focus (redraws; done))
    | (refine StepRedraws.of_redraws ?_; focus (redraws; done))
    | split
    | (dsimp only))

/-! ### `IR/Concurrency/Thread.lean` -/

@[semwalk]
theorem entrySetup_redraws (m f args) :
    Redraws pk _ (entrySetup (H := GMem pk) m f args) := by redraws_def entrySetup


end

/-! ## LLVM's thread step -/

section
variable {pk : Pick} {cfg : SemCfg} {m : Module}

section
variable [Who]

/-- **The semantics' obligation over the guessing heap of the choice function `pk`**: the frame
semantics' three entries and the thread library's three steps draw again from any log, a spawned
child's state up to its log. It holds when the heap's requests draw again (`threadRedraw`). -/
structure ThreadRedraw (pk : Pick) (cfg : SemCfg) (m : Module) : Prop where
  /-- the frame semantics' setting up of a callee's frame -/
  init : ∀ c, Redraws pk _ ((sem (H := GMem pk) cfg m).init c)
  /-- its step of a frame -/
  fstep : ∀ fr, Redraws pk _ ((sem (H := GMem pk) cfg m).fstep fr)
  /-- its resumption of a suspended frame -/
  resume : ∀ fr r, Redraws pk _ ((sem (H := GMem pk) cfg m).resume fr r)
  /-- a thread-library call, a spawned child's state up to its log -/
  call : ∀ t f dc e st, StepRedraws (threadCall (H := GMem pk) m t f dc e st)
  /-- the end of a call the pool answered -/
  answer : ∀ a e st, Redraws pk _ (answerStep (H := GMem pk) m a e st)
  /-- a blocking primitive's next step -/
  sync : ∀ i e st s, Redraws pk _ (syncStep (H := GMem pk) m i e st s)
  /-- a spawned thread's `errno` block allocated, at its first step (`initStep`) -/
  newErrno : Redraws pk _ (errnoNew (H := GMem pk))
  /-- that block set up -/
  initErrno : ∀ p, Redraws pk _ (errnoInit (H := GMem pk) p)
  /-- that block released, at the thread's end (`threadEnd`) -/
  endErrno : Redraws pk _ (errnoEnd (H := GMem pk))

end

section
variable {w : Who}

/-- **The semantics draws again**, for every module and configuration, over a guessing heap whose
requests draw again: the six obligations, from the semantics-wide induction above. -/
theorem threadRedraw [HeapRedraws pk] : ThreadRedraw pk cfg m where
  init c := init_redraws cfg m c
  fstep
    | .fn fr => fnStep_redraws cfg m fr
    | .env e => envStep_redraws cfg m e
  resume
    | .fn fr, r => fnResume_redraws m fr r
    | .env e, r => EnvFrame.resume_redraws e r
  call t f dc e st := threadCall_stepRedraws m t f dc e st
  answer a e st := answerStep_redraws m a e st
  sync i e st s := syncStep_redraws m i e st s
  newErrno := errnoNew_redraws
  initErrno p := errnoInit_redraws p
  endErrno := errnoEnd_redraws

@[semwalk]
theorem mstep_redraws (hT : ThreadRedraw pk cfg m) (s : MState CallTarget CallFrame Ret) :
    Redraws pk _ (mstep (sem (H := GMem pk) cfg m) s) := by
  match s with
  | .call c st => exact Redraws.map _ (hT.init c)
  | .exec fr st => exact Redraws.map _ (hT.fstep fr)
  | .ret r [] => exact Redraws.pure _
  | .ret r (susp :: st) => exact Redraws.map _ (hT.resume susp r)

/-- **A computation that neither reads nor writes the state nor the oracles**: one result from
every state at every oracle, the state kept, no event. -/
def Inert {α : Type} (x : MG (GMem pk) α) : Prop :=
  ∃ r : Except Outcome α, ∀ o s, x.run o s = .ret [] (r, s)

theorem Inert.pure {α : Type} (a : α) : Inert (Pure.pure a : MG (GMem pk) α) :=
  ⟨.ok a, fun _ _ => rfl⟩

theorem Inert.throw {α : Type} (e : Outcome) : Inert (MonadExcept.throw e : MG (GMem pk) α) :=
  ⟨.error e, fun _ _ => rfl⟩

theorem Inert.bind {α β : Type} {x : MG (GMem pk) α} {f : α → MG (GMem pk) β} (hx : Inert x)
    (hf : ∀ a, Inert (f a)) : Inert (x >>= f) := by
  obtain ⟨r, hr⟩ := hx
  cases r with
  | error e => exact ⟨.error e, fun o s => by rw [SemM.run_bind, hr]; rfl⟩
  | ok a =>
    obtain ⟨r', hr'⟩ := hf a
    exact ⟨r', fun o s => by rw [SemM.run_bind, hr]; simp only [T.ret_bind]; rw [hr']; rfl⟩

/-- **Reading the state, an inert check, and writing back the state read with a change that
commutes with replacing the log**: the thread step's whole-state write (`machStep`). -/
theorem Redraws.get_check_set {β γ : Type} {k : StG (GMem pk) → MG (GMem pk) β}
    {A : StG (GMem pk) → MG (GMem pk) γ}
    {g : StG (GMem pk) → γ → StG (GMem pk)} (x : β) (hA : ∀ t, Inert (A t))
    (hAi : LogIndep A)
    (hg : ∀ t lg n, g (t.withLog lg) n = (g t n).withLog lg)
    (hgl : ∀ t n, (g t n).mem.log = t.mem.log)
    (hgt : ∀ t n, HasTicks.ticks (g t n) = HasTicks.ticks t)
    (hk : ∀ t, k t = (A t >>= fun n => (set (g t n) : MG (GMem pk) PUnit) >>= fun _ =>
      Pure.pure x)) :
    Redraws pk β (MonadState.get >>= k) := by
  obtain rfl : k = fun t => A t >>= fun n => (set (g t n) : MG (GMem pk) PUnit) >>= fun _ =>
    Pure.pure x := funext hk
  refine ⟨fun s => TickReadAt.get_bind ?_, ?_⟩
  · obtain ⟨r, hr⟩ := hA s
    refine TickReadAt.bind (TickReadAt.of_run (fun o o' => (hr o s).trans (hr o' s).symm)
      fun o l r' s₁ h => by rw [hr] at h; cases h; exact fun _ => Nat.le_refl _) ?_
    intro o l n s₁ h
    rw [hr] at h; cases h
    refine (TickReadAt.set fun kd => ?_).bind fun _ _ _ _ _ => TickReadAt.pure _ _
    rw [hgt]; exact Nat.le_refl _
  · intro o s l r s₁ h
    obtain ⟨ra, hr⟩ := hA s
    rw [SemM.run_bind, SemM.run_get] at h
    simp only [T.ret_bind, T_prepend_nil] at h
    rw [SemM.run_bind, hr] at h
    cases ra with
    | error e =>
      simp only [T.ret_bind] at h
      cases h
      refine ⟨[], (List.append_nil _).symm, fun lg => ⟨o, Orc.AgreeOutside.refl _ _ _, ?_⟩⟩
      simp only [List.append_nil]
      rw [SemM.run_bind, SemM.run_get]
      simp only [T.ret_bind, T_prepend_nil]
      rw [hAi, SemM.run_bind, hr]
      rfl
    | ok n =>
      simp only [T.ret_bind] at h
      cases h
      refine ⟨[], by rw [List.append_nil]; exact hgl s n, fun lg => ⟨o, ?_, ?_⟩⟩
      · intro kd j _; rfl
      · simp only [List.append_nil]
        rw [SemM.run_bind, SemM.run_get]
        simp only [T.ret_bind, T_prepend_nil]
        rw [hAi, SemM.run_bind, hr]
        show T.prepend [] (((set (g (s.withLog lg) n) : MG (GMem pk) PUnit) >>= fun _ =>
          Pure.pure x).run o (s.withLog lg)) = _
        rw [hg]; rfl

theorem threadActNext_inert (i n₀ n₁ : Nat) :
    Inert (threadActNext (H := GMem pk) i n₀ n₁) := by
  unfold threadActNext
  split
  · exact Inert.pure _
  · split
    · exact Inert.pure _
    · exact Inert.throw _

/-- **A thread's machine step draws again**: the machine's, the activation ids written back to the
state read after it. -/
theorem machStep_redraws (hT : ThreadRedraw pk cfg m) (t : Tid)
    (s : MState CallTarget CallFrame Ret) : Redraws pk _ (machStep (H := GMem pk) cfg m t s) := by
  unfold machStep
  refine Redraws.get_bind (fun _ _ => rfl) fun s₀ => ?_
  refine Redraws.bind (mstep_redraws hT s) fun x => ?_
  refine Redraws.get_check_set (A := fun s₁ => (if t ≠ .root then
      (unless s₁.atexit == s₀.atexit do
        unsupported "exit handlers or exit processing in a thread other than the main one" :
        MG (GMem pk) Unit) else Pure.pure PUnit.unit) >>= fun _ =>
      threadActNext t.enc s₀.nextAct s₁.nextAct)
    (g := fun s₁ n => { s₁ with nextAct := n,
                                deferWhy := tailDeclNote m (LHeap.wholeMem (GMem pk)).isNone t s₁.spawned s₁.stack x s₁.deferWhy })
    x (fun s₁ => ?_) (fun _ _ => rfl)
    (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ => by split <;> (try split) <;> (first | rfl | simp only [pure_bind]))
  refine Inert.bind ?_ fun _ => threadActNext_inert _ _ _
  split
  · split
    · exact Inert.pure _
    · exact Inert.throw _
  · exact Inert.pure _

@[semwalk]
theorem mainStatus_redraws (v : Val) : Redraws pk _ (mainStatus (H := GMem pk) v) := by
  redraws_def mainStatus

theorem threadEnd_redraws (hT : ThreadRedraw pk cfg m) (t : Tid) (r : Ret) :
    Redraws pk _ (threadEnd (H := GMem pk) t r) := by
  have := hT.endErrno
  redraws_def threadEnd

theorem initStep_redraws (hT : ThreadRedraw pk cfg m) {setup : MG (GMem pk) CallTarget}
    (h : Redraws pk _ setup) : Redraws pk _ (initStep setup) := by
  unfold initStep; split
  · exact Redraws.bind h fun _ => Redraws.pure _
  · exact Redraws.bind hT.newErrno fun _ => Redraws.bind h fun _ =>
      Redraws.bind (hT.initErrno _) fun _ => Redraws.pure _

@[semwalk]
theorem oneThreadNext_redraws (nx : Next (StG (GMem pk)) (LShared.Sh (GMem pk)) (TCtlG (GMem pk))
    Ret) : Redraws pk _ (oneThreadNext nx) := by
  redraws_def oneThreadNext

end

section
variable [Who] {S : MG (GMem pk) CallTarget → Prop}

/-- **A setup `CtlCond S` admits draws again** when those `S` admits do: a spawned child's only
gives its start routine's call (`pure`). -/
theorem CtlCond.init_redraws (hS : ∀ c, S c → Redraws pk _ c) {setup : MG (GMem pk) CallTarget}
    (hc : CtlCond S (.init setup)) : Redraws pk _ setup := by
  rcases hc with hc | ⟨_, rfl⟩
  · exact hS _ hc
  · exact Redraws.pure _

/-- **A thread step from a control `CtlCond S` admits draws again**, a spawned child's state up to
its log, when the semantics does and the setups `S` admits draw again. -/
theorem tstepT_stepRedraws (hT : ThreadRedraw pk cfg m) (hS : ∀ c, S c → Redraws pk _ c)
    (t : Tid) {c : TCtlG (GMem pk)} (hc : CtlCond S c) :
    StepRedraws (tstepT (H := GMem pk) cfg m t c) := by
  unfold tstepT
  refine StepRedraws.bind (Redraws.modify ⟨fun _ _ => rfl, fun _ => rfl, fun _ => rfl⟩)
    fun _ => ?_
  cases c with
  | init setup =>
    exact StepRedraws.of_redraws (Redraws.map _ (initStep_redraws hT (CtlCond.init_redraws hS hc)))
  | mach ms =>
    dsimp only
    split
    · exact hT.call _ _ _ _ _
    · refine StepRedraws.bind (machStep_redraws hT t ms) fun x => ?_
      cases x with
      | inl s' => exact StepRedraws.of_redraws (Redraws.pure _)
      | inr r => exact StepRedraws.of_redraws (threadEnd_redraws hT t r)
  | answer a e st => exact StepRedraws.of_redraws (hT.answer _ _ _)
  | sync ss e st => exact StepRedraws.of_redraws (hT.sync _ _ _ _)
  | wait p k => exact StepRedraws.of_redraws (Redraws.pure _)

/-- **The sequential step from a control `CtlCond S` admits draws again**: a wait's predicate is
constant, and a spawn, whose child's state differs by its log, is refused alike. -/
theorem sstep_redraws (hT : ThreadRedraw pk cfg m) (hS : ∀ c, S c → Redraws pk _ c)
    {c : TCtlG (GMem pk)} (hc : CtlCond S c) : Redraws pk _ (sstep (H := GMem pk) cfg m c) := by
  cases c with
  | init setup => exact Redraws.map _ (initStep_redraws hT (CtlCond.init_redraws hS hc))
  | mach ms =>
    simp only [sstep]
    split
    · exact Redraws.of_stepRedraws_bind (hT.call _ _ _ _ _) oneThreadNext_redraws
        fun _ _ _ _ => rfl
    · exact Redraws.map _ (mstep_redraws hT ms)
  | answer a e st => exact Redraws.bind (hT.answer _ _ _) oneThreadNext_redraws
  | sync ss e st => exact Redraws.bind (hT.sync _ _ _ _) oneThreadNext_redraws
  | wait p k =>
    obtain ⟨hp, -⟩ := hc
    simp only [sstep]
    refine Redraws.get_bind (fun t lg => ?_) fun _ => Redraws.pure _
    simp only [hp (shLens.get (t.withLog lg)) (shLens.get t)]

end

section
variable {w : Who} {S : MG (GMem pk) CallTarget → Prop}

/-- **LLVM's thread step from a control `CtlCond S` admits draws again from any log**, a spawned
child's state up to its log, when the semantics does in every thread and the setups `S` admits
draw again. -/
theorem tstep_stepRedraws (hT : ∀ _ : Who, ThreadRedraw pk cfg m)
    (hS : ∀ c, S c → Redraws pk _ c) (t : Tid) {c : TCtlG (GMem pk)}
    (hc : CtlCond S c) : StepRedraws (tstep (H := GMem pk) cfg m t c) := by
  unfold tstep
  split
  · exact StepRedraws.raise (@tstepT_stepRedraws _ _ _ (Who.ofTid t) _ (hT _) hS t _ hc)
  · exact StepRedraws.of_redraws (Redraws.map _ (@sstep_redraws _ _ _ Who.main _ (hT _) hS _ hc))

end

end

/-! ## The draws of LLVM's thread program over another log -/

section
variable {pk : Pick} {cfg : SemCfg} {m : Module} {w : Who} {S : MG (GMem pk) CallTarget → Prop}

theorem tprogG_seq_withLog (s : StG (GMem pk)) (lg : GLog) :
    (tprogG (H := GMem pk) cfg m).SEq s (s.withLog lg) := fun _ => rfl

theorem NextLogEqv.eqv {nx nx' : Next (StG (GMem pk)) GSh (TCtlG (GMem pk)) Ret}
    (h : NextLogEqv nx nx') : Next.Eqv (tprogG (H := GMem pk) cfg m) nx nx' := by
  cases h with
  | refl => exact Next.Eqv.refl _ _
  | spawn c₀ s₀ k lg => exact .spawn c₀ k (tprogG_seq_withLog s₀ lg)

theorem ResLogEqv.reqv {r r' : Except Outcome (Next (StG (GMem pk)) GSh (TCtlG (GMem pk)) Ret)}
    (h : ResLogEqv r r') : (tprogG (H := GMem pk) cfg m).REqv r r' := by
  cases h with
  | error e => exact .error e
  | ok h => exact .ok h.eqv

/-- Ends equal but for memory, twice, are. -/
theorem tprogG_reqv_trans
    {r₁ r₂ r₃ : Except Outcome (Next (StG (GMem pk)) GSh (TCtlG (GMem pk)) Ret)}
    (h₁ : (tprogG (H := GMem pk) cfg m).REqv r₁ r₂)
    (h₂ : (tprogG (H := GMem pk) cfg m).REqv r₂ r₃) :
    (tprogG (H := GMem pk) cfg m).REqv r₁ r₃ := by
  cases h₁ with
  | error e => exact h₂
  | ok h =>
    cases h₂ with
    | ok h' =>
      refine .ok ?_
      cases h with
      | spawn c₀ k hs => cases h' with | spawn _ _ hs' => exact .spawn c₀ k (hs.trans hs')
      | _ => exact h'

/-- **LLVM's thread step draws again from a shared part with the same records and another log**,
from every control `CtlCond S` admits, when the semantics does in every thread (`threadRedraw`) and
the setups `S` admits draw again: the same events, the ends equal but for memory, the states equal
but for memory, the same operations appended. -/
theorem tprogG_redrawLog (hT : ∀ _ : Who, ThreadRedraw pk cfg m)
    (hS : ∀ c, S c → Redraws pk _ c) {i : Tid} {c : TCtlG (GMem pk)} {o : Orc}
    {s : StG (GMem pk)} {sh sh' : GSh} {l : List Event}
    {r : Except Outcome (Next (StG (GMem pk)) GSh (TCtlG (GMem pk)) Ret)} {s₁ : StG (GMem pk)}
    (hc : CtlCond S c)
    (h : ((tprogG (H := GMem pk) cfg m).step i c).run o
      ((tprogG (H := GMem pk) cfg m).L.set sh s) = .ret l (r, s₁))
    (hsh : sh'.mem = sh.mem) :
    ∃ o' r' s₁', ((tprogG (H := GMem pk) cfg m).step i c).run o'
        ((tprogG (H := GMem pk) cfg m).L.set sh' s) = .ret l (r', s₁') ∧
      (tprogG (H := GMem pk) cfg m).REqv r r' ∧ (tprogG (H := GMem pk) cfg m).SEq s₁ s₁' ∧
      (tprogG (H := GMem pk) cfg m).ext sh ((tprogG (H := GMem pk) cfg m).L.get s₁) =
        (tprogG (H := GMem pk) cfg m).ext sh' ((tprogG (H := GMem pk) cfg m).L.get s₁') := by
  obtain ⟨recs, lg⟩ := sh'
  obtain ⟨recs₀, lg₀⟩ := sh
  cases hsh
  obtain ⟨-, hx⟩ := tstep_stepRedraws (cfg := cfg) (m := m) hT hS i hc
  obtain ⟨d, hd, hx'⟩ := hx o _ l r s₁ h
  obtain ⟨o', r', -, hr', hrr⟩ := hx' lg
  refine ⟨o', r', _, hr', hrr.reqv, tprogG_seq_withLog _ _, ?_⟩
  show (Logged.delta _ _).flatMap BOp.accs = (Logged.delta _ _).flatMap BOp.accs
  congr 1
  show (s₁.mem.log).drop lg₀.length = (lg ++ d).drop lg.length
  rw [hd]
  show (lg₀ ++ d).drop lg₀.length = _
  simp

/-- **The draws of LLVM's thread program** (`Prog.RedrawOn` with no keys), for every module, from
the controls `CtlCond S` admits: nothing is shared beside the log (`GSh := Logged Unit
BOp`), so a step drawn again from another shared part is one drawn from another log
(`tprogG_redrawLog`). -/
theorem tprogG_redrawOn (hT : ∀ _ : Who, ThreadRedraw pk cfg m)
    (hS : ∀ c, S c → Redraws pk _ c) {V : Type} {ekey : Event → Empty → Bool}
    {mkey : BAcc → Empty → Bool} {view : GSh → Empty → V} :
    (tprogG (H := GMem pk) cfg m).RedrawOn ekey mkey view (CtlCond S) where
  step i c o s sh sh' l nx s₁ hc h _ := by
    obtain ⟨o₂, r₂, s₃, h₂, hr₂, hs₂, he₂⟩ := tprogG_redrawLog (sh' := sh') hT hS hc h rfl
    exact ⟨o₂, r₂, s₃, h₂, hr₂, hs₂, he₂, fun κ => κ.elim⟩
  fail i c o s sh sh' l e s₁ hc h _ := by
    obtain ⟨o₂, r₂, s₃, h₂, hr₂, hs₂, he₂⟩ := tprogG_redrawLog (sh' := sh') hT hS hc h rfl
    cases hr₂
    exact ⟨o₂, s₃, h₂, hs₂, he₂⟩
  frame _ _ _ _ _ _ _ _ _ _ κ := κ.elim

end

section
variable {pk : Pick} [HeapRedraws pk] {cfg : SemCfg} {m : Module} {O : Type}
  {sm : SplitModel ByteMode ByteLoc Byte O} {race : LlvmRule O} {obs : Event → Option O}
  {w : Who}

/-- **`llvm_reports_relabel_entry` with its draws proved**: over a guessing heap whose requests draw
again, the draws from every shared part (`hD`) hold for every module (`tprogG_redrawOn`), since
nothing is shared beside the log. What is left is `hA` (`BlockAcyclicLive`). -/
theorem llvm_reports_relabel_entry_redraw (hte : sm.TruncExact) (hext : ReadsEvents sm.cons)
    (hhb : Graph.HbLocal sm.hb) {f : FnId} {args : List Val}
    {spawns : Bool} {po : POrc}
    (hA : ∀ ms mv, StopMoves (tprogG (H := GMem pk) cfg m) po
        (gThreadsInit pk (entrySetup m f args) spawns) (ms ++ [mv]) →
        (llvmBinding sm race obs).WCons (logOf (ms ++ [mv])) →
      llvmAddrOk sm race obs (.fin (logOf (ms ++ [mv]))) →
      (llvmBinding sm race obs).BlockAcyclicLive llvmLive llvmReuse ms mv)
    (h : PostUB.Reports (ε := Outcome) .stop (llvmWhole sm race obs) (tprogG (H := GMem pk) cfg m) po
      (gThreadsInit pk (entrySetup m f args) spawns)) :
    ∃ po', PostUB.Reports (ε := Outcome) .stop (llvmRun sm race obs) (tprogG (H := GMem pk) cfg m) po'
      (gThreadsInit pk (entrySetup m f args) spawns) :=
  llvm_reports_relabel_entry hte hext hhb (V := Unit) (ekey := fun _ κ => κ.elim)
    (mkey := fun _ κ => κ.elim) (view := fun _ κ => κ.elim)
    (tprogG_redrawOn (fun _ => threadRedraw) (fun _ h => h ▸ entrySetup_redraws _ _ _)) hA h


end

/-! ## What is left of `hA`: the order part (the `LogShape` audit)

`hA` (`Binding.BlockAcyclicLive llvmLive llvmReuse`) has two parts:
* **no cycle of `po ∪ rf ∪ co_L ∪ fr_L` through a liveness event** (`Graph.NoLiveCycle`). Under SC
  it holds of every log consistent as a whole (`llvmSC_noLiveCycle`: that relation lies in SC's
  `po ∪ rf ∪ co ∪ fr`). Under RC11 it fails for some runs (`Binding.BlockAcyclicLive`'s doc), so
  `llvm_reports_relabel_entry_redraw` keeps it as a hypothesis there;
* **the order part** (`LlvmLiveMoves`): an order of address reuse along which, with `po ∪ rf`, the
  moves are acyclic and the faulting move is a sink. It is no theorem for every run. A
  move that writes memory another thread already reads, then logs a liveness event, can be left at
  the write along `rf` and entered at the liveness event along the order. Under SC: thread 1's call
  `f(ptr byval(i32) align 4 %q)` reads `*q`, then makes its copy `A`, which `f`'s return ends;
  thread 2's call `g(ptr writable dereferenceable(4) %q, ptr byval(i32) align 4 %s)` stores `*q`
  back, then makes its copy `C` over `A`'s addresses, and `g` faults before it returns (at an
  `unreachable`, say), so `C` is alive at the log's end. A whole-run log may list thread 1's call
  first (its read takes the later store-back); it is consistent, address reuse accepts it, and
  every order puts `A`'s marker and end before `C`'s marker (both copies are stack blocks, which
  LLVM's reuse rule `llvmReuse` does not manage), so the two calls form a cycle of moves whatever
  the order. Each part of the witness is needed: without `dereferenceable(4)` no store-back
  is made, a `byval` without `align` is `unsupported`, and with `C` ended in the log the order
  `C`'s marker, `C`'s end, `A`'s marker, `A`'s end is admissible and no cycle arises. A faulting
  move that writes may also have its write read by an earlier move
  (`Binding.faultSink_of_noWrite`'s doc).

  No module condition that implies the order part is known, and none is ruled out. A
  check of a call's arguments alone would not give it: `lifetime.start` also writes content before
  a liveness event (the block's contents poison, then its lifetime byte, `gLifetime`), and a
  published `alloca` started, ended and started again closes a like cycle. Candidates, all open: a
  per-step shape that puts liveness events first (excluding the steps that write content before
  their liveness event), with a Core lemma that makes the moves acyclic along `po ∪ rf ∪ Before l`
  from it and a Core form of the bridge for faulting moves judged with their writes dropped
  (`ReportsJ (Judge.keep notWrite)`); and, trivially, a module that never spawns
  (`Module.spawns`), whose one
  thread's program order every order of address reuse follows. -/

section
variable {pk : Pick} [HeapRedraws pk] {cfg : SemCfg} {m : Module} {O : Type}
  {race : LlvmRule O} {obs : Event → Option O} {w : Who}

/-- **Under SC, a log consistent as a whole has no cycle of `po ∪ rf ∪ co_L ∪ fr_L`**
(`Graph.NoLiveCycle`, the first part of `hA`): each step of it is one of SC's acyclic
`po ∪ rf ∪ co ∪ fr` (`SC.acyclic_of_cons`). -/
theorem llvmSC_noLiveCycle {L : List (Ev Event BAcc)}
    (hw : (llvmBinding llvmSCModel race obs).WCons L) :
    ((llvmBinding llvmSCModel race obs).graph L).NoLiveCycle llvmLive := by
  intro e _ h
  have hsub : Rel.Sub (((llvmBinding llvmSCModel race obs).graph L).LiveStep llvmLive)
      ((SC.ord : RE ByteMode ByteLoc Byte O).den ((llvmBinding llvmSCModel race obs).graph L)) := by
    rintro a c ⟨-, -, hpo | hrf | ⟨-, -, hco | hfr⟩⟩
    · exact SC.po_sub_ord _ _ (Relation.TransGen.single hpo)
    · exact .inr (.inl hrf)
    · exact .inr (.inr (.inl hco))
    · exact .inr (.inr (.inr (.inl hfr)))
  exact SC.acyclic_of_cons hw.2.1.1 e (transGen_mono hsub h)

/-- **The order part of `hA`** (`Binding.BlockAcyclicLive` without `Graph.NoLiveCycle`): an order
of address reuse of the log's graph (`Graph.AddrOkByC`, with LLVM's reuse rule `llvmReuse` and the
model's happens-before) along which, with `po ∪ rf`, the moves are acyclic (`BlockStepVia`) and no
step leaves the last move (`FaultSinkVia`). -/
def LlvmLiveMoves (sm : SplitModel ByteMode ByteLoc Byte O) (race : LlvmRule O)
    (obs : Event → Option O) (ms : List (Tid × List (Ev Event BAcc)))
    (mv : Tid × List (Ev Event BAcc)) : Prop :=
  ∃ l, ((llvmBinding sm race obs).graph (logOf (ms ++ [mv]))).AddrOkByC llvmLive llvmReuse
      ((llvmBinding sm race obs).model.hb ((llvmBinding sm race obs).graph (logOf (ms ++ [mv])))) l ∧
    (∀ k, ¬ Relation.TransGen ((llvmBinding sm race obs).BlockStepVia
      (fun a c => ((llvmBinding sm race obs).graph (logOf (ms ++ [mv]))).porfStep a c ∨
        Graph.Before l a c) (ms ++ [mv])) k k) ∧
    (llvmBinding sm race obs).FaultSinkVia
      (fun a c => ((llvmBinding sm race obs).graph (logOf (ms ++ [mv]))).porfStep a c ∨
        Graph.Before l a c) ms mv

/-- **`hA` is its two parts** (`Binding.BlockAcyclicLive`). -/
theorem blockAcyclicLive_iff {sm : SplitModel ByteMode ByteLoc Byte O}
    {ms : List (Tid × List (Ev Event BAcc))} {mv : Tid × List (Ev Event BAcc)} :
    (llvmBinding sm race obs).BlockAcyclicLive llvmLive llvmReuse ms mv ↔
      ((llvmBinding sm race obs).graph (logOf (ms ++ [mv]))).NoLiveCycle llvmLive ∧
        LlvmLiveMoves sm race obs ms mv := Iff.rfl

/-- **`llvm_reports_relabel_entry_redraw` under SC, with `hA`'s first part proved**
(`llvmSC_noLiveCycle`): what is left is its order part (`LlvmLiveMoves`) on the logs of the runs
that end at their first fault, consistent as a whole, that address reuse accepts. -/
theorem llvmSC_reports_relabel_entry_redraw {f : FnId} {args : List Val} {spawns : Bool}
    {po : POrc}
    (hA : ∀ ms mv, StopMoves (tprogG (H := GMem pk) cfg m) po
        (gThreadsInit pk (entrySetup m f args) spawns) (ms ++ [mv]) →
        (llvmBinding llvmSCModel race obs).WCons (logOf (ms ++ [mv])) →
      llvmAddrOk llvmSCModel race obs (.fin (logOf (ms ++ [mv]))) →
      LlvmLiveMoves llvmSCModel race obs ms mv)
    (h : PostUB.Reports (ε := Outcome) .stop (llvmWhole llvmSCModel race obs) (tprogG (H := GMem pk) cfg m)
      po (gThreadsInit pk (entrySetup m f args) spawns)) :
    ∃ po', PostUB.Reports (ε := Outcome) .stop (llvmRun llvmSCModel race obs) (tprogG (H := GMem pk) cfg m)
      po' (gThreadsInit pk (entrySetup m f args) spawns) :=
  llvm_reports_relabel_entry_redraw (llvmModel_truncExact _)
    (llvmModel_readsEvents (by intro h; cases h))
    hbLocal_llvmSC
    (fun ms mv hs hw ha => blockAcyclicLive_iff.mpr ⟨llvmSC_noLiveCycle hw, hA ms mv hs hw ha⟩) h

end

end LLVM2Lean.IR
