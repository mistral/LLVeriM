import LLVM2Lean.IR.Concurrency.Bind.Ticks

/-!
# The guessing heap draws its choices again from another log

The relabelled bridge (`PostUB.Reports.of_relabelOn`, `FVM/Libraries/Concurrency/Pool/Keyed.lean`) asks a
step to be drawn again from another shared part (`Prog.RedrawOn`). Over the guessing heap
(`GMem pick`, `IR/Concurrency/Bind/Guess.lean`) a choice reads the log only through the pick, and a
redrawable pick (`Pick.Redraw`) draws every choice from every log at some answer of the oracle. This
module states what a computation of the semantics must do for that (`ShRedraw`) and proves it of the
heap's requests (`HeapRedraw`).

* **`ShRedraw x`**: from the same thread state over any other log, `x` makes the same moves at an
  oracle that differs from its own only at the positions it reads (`Orc.AgreeOutside`), and appends
  the same entries to that log. With a blind pick the redrawn oracle is the same.
* **Closure**: `pure`, `throw`, a computation that leaves the log alone and reads it nowhere
  (`LogFree`), and `bind` and `tryCatch` of computations that also read their oracles at their
  counters (`TickRead`), which lets the two redrawn oracles be spliced at the counter between them.
* **The heap's requests** (`gAccess_redraws`, `heapRedraw_of_pick`): `issue` draws its choice at one
  position of the internal oracle (`issue_shRedraw`, from `Pick.Redraw`); the rest of a request runs
  on the thread part and the records, never on the log (`liftG_logFree`, `grpNext_logFree`,
  `LogHeap.ordered`).

**Nothing beside the log is redrawn**: the thread part shares nothing else (`GSh :=
Logged Unit BOp`); a thread's own knowledge of its blocks (`GThread.ended`, `hid`) is its state, not
shared. So `ShRedraw` replaces the log, which is the whole shared part, and `Prog.RedrawOn` of
`tprogG` with no keys follows (`tprogG_redrawOn`, `Bind/RedrawSem.lean`).
-/

namespace LLVM2Lean
open FVM

/-- **Two oracles agree outside the window from the counters `t` to `t₁`**: at every position below
`t` or from `t₁` on. -/
def Orc.AgreeOutside (o o' : Orc) (t t₁ : Ticks) : Prop :=
  ∀ kd n, (n < t.get kd ∨ t₁.get kd ≤ n) → o.get kd n = o'.get kd n

theorem Orc.AgreeOutside.refl (o : Orc) (t t₁ : Ticks) : Orc.AgreeOutside o o t t₁ :=
  fun _ _ _ => rfl

/-- The oracle `o` with position `k` of its internal oracle answering `n`. -/
def Orc.setInt (o : Orc) (k n : Nat) : Orc :=
  ⟨fun j => if j = k then n else o.int j, o.env⟩

@[simp] theorem Orc.setInt_int_self (o : Orc) (k n : Nat) : (Orc.setInt o k n).int k = n := by
  simp [Orc.setInt]

end LLVM2Lean

namespace LLVM2Lean.IR

open LLVM2Lean FVM FVM.Concurrency FVM.Memory.Binding FVM.Memory.WeakModels FVM.Memory.Races

section
variable {pick : Pick}

/-- **The state with its heap's log replaced by `lg`**: the thread part, the records and every
other field as they are. -/
def StG.withLog (s : StG (GMem pick)) (lg : GLog) : StG (GMem pick) :=
  s.setMem ({ s.mem with log := lg } : LogHeap (GThread pick) BOp)

@[simp] theorem StG.withLog_log (s : StG (GMem pick)) (lg : GLog) :
    (s.withLog lg).mem.log = lg := rfl

@[simp] theorem StG.withLog_ticks (s : StG (GMem pick)) (lg : GLog) :
    HasTicks.ticks (s.withLog lg) = HasTicks.ticks s := rfl

@[simp] theorem StG.withLog_withLog (s : StG (GMem pick)) (lg lg' : GLog) :
    (s.withLog lg).withLog lg' = s.withLog lg' := rfl

end

section
variable (pick : Pick)

/-- **A computation reads the log only through the heap's requests, and draws what they read
again**: from the same thread state over any other log, it makes the same moves at
an oracle that differs from its own only at the positions it reads, and appends the same entries.
The block records are kept (module doc). -/
def ShRedraw {α : Type} (x : MG (GMem pick) α) : Prop :=
  ∀ (o : Orc) (s : StG (GMem pick)) (l : List Event) (r : Except Outcome α) (s₁ : StG (GMem pick)),
    x.run o s = .ret l (r, s₁) →
    ∃ d : GLog, s₁.mem.log = s.mem.log ++ d ∧ ∀ lg : GLog, ∃ o' : Orc,
      Orc.AgreeOutside o o' (HasTicks.ticks s) (HasTicks.ticks s₁) ∧
      x.run o' (s.withLog lg) = .ret l (r, s₁.withLog (lg ++ d))

/-- **A computation that reads neither the log nor the oracles, and keeps the log and the
counters**: from any other log, at any oracle, it makes the same moves and leaves that log as it
is. -/
def LogFree {α : Type} (x : MG (GMem pick) α) : Prop :=
  ∀ (o : Orc) (s : StG (GMem pick)) (l : List Event) (r : Except Outcome α) (s₁ : StG (GMem pick)),
    x.run o s = .ret l (r, s₁) →
    s₁.mem.log = s.mem.log ∧ HasTicks.ticks s₁ = HasTicks.ticks s ∧
      ∀ (o' : Orc) (lg : GLog), x.run o' (s.withLog lg) = .ret l (r, s₁.withLog lg)

variable {pick}

theorem LogFree.shRedraw {α : Type} {x : MG (GMem pick) α} (h : LogFree pick x) :
    ShRedraw pick x := by
  intro o s l r s₁ hr
  obtain ⟨hl, -, hx⟩ := h o s l r s₁ hr
  refine ⟨[], by rw [hl, List.append_nil], fun lg => ⟨o, Orc.AgreeOutside.refl _ _ _, ?_⟩⟩
  rw [List.append_nil]; exact hx o lg

theorem LogFree.pure {α : Type} (a : α) : LogFree pick (Pure.pure a : MG (GMem pick) α) := by
  intro o s l r s₁ hr
  simp only [SemM.run_pure, T.ret.injEq, Prod.mk.injEq] at hr
  obtain ⟨rfl, rfl, rfl⟩ := hr
  exact ⟨rfl, rfl, fun _ _ => rfl⟩

theorem LogFree.throw {α : Type} (e : Outcome) :
    LogFree pick (MonadExcept.throw e : MG (GMem pick) α) := by
  intro o s l r s₁ hr
  simp only [SemM.run_throw, T.ret.injEq, Prod.mk.injEq] at hr
  obtain ⟨rfl, rfl, rfl⟩ := hr
  exact ⟨rfl, rfl, fun _ _ => rfl⟩

theorem ShRedraw.pure {α : Type} (a : α) : ShRedraw pick (Pure.pure a : MG (GMem pick) α) :=
  (LogFree.pure a).shRedraw

theorem ShRedraw.throw {α : Type} (e : Outcome) :
    ShRedraw pick (MonadExcept.throw e : MG (GMem pick) α) :=
  (LogFree.throw e).shRedraw

/-! ## Issuing a request -/

/-- **The run of `issue`**: the choice the pick draws at the internal oracle's next answer and the
log, the operation appended, the counter moved on. -/
theorem issue_run {β : Type} (q : BReq β) (o : Orc) (s : StG (GMem pick)) :
    (issue pick q).run o s =
      .ret [] (.ok (q.gans (pick q (o.int s.ticks.int) s.mem.log)),
        (HasTicks.bump s .int).withLog
          (s.mem.log ++ [BOp.of q (pick q (o.int s.ticks.int) s.mem.log)])) := rfl

/-- **Issuing a request draws its choice again from any log**: the pick draws, from
the other log, the same choice at some answer (`Pick.Redraw`), given at the one position `issue`
reads. -/
theorem issue_shRedraw (hp : Pick.Redraw pick) {β : Type} (q : BReq β) :
    ShRedraw pick (issue pick q) := by
  intro o s l r s₁ hr
  rw [issue_run] at hr
  simp only [T.ret.injEq, Prod.mk.injEq] at hr
  obtain ⟨rfl, rfl, rfl⟩ := hr
  refine ⟨[BOp.of q (pick q (o.int s.ticks.int) s.mem.log)], rfl, fun lg => ?_⟩
  obtain ⟨n, hn⟩ := hp q lg (pick q (o.int s.ticks.int) s.mem.log)
  refine ⟨Orc.setInt o s.ticks.int n, ?_, ?_⟩
  · intro kd j hj
    cases kd
    · have : j ≠ s.ticks.int := by
        rcases hj with hj | hj
        · exact Nat.ne_of_lt hj
        · exact Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.lt_succ_self s.ticks.int) hj)
      simp [Orc.setInt, Orc.get, this]
    · rfl
  · rw [issue_run, StG.withLog_log, show (s.withLog lg).ticks = s.ticks from rfl,
      Orc.setInt_int_self,
      show pick q n lg = pick q (o.int s.ticks.int) s.mem.log from hn]
    rfl


/-! ## Closure under the monad's structure -/

theorem StG.withLog_self (s : StG (GMem pick)) : s.withLog s.mem.log = s := rfl

theorem T_prepend_nil {E α : Type} (x : T E α) : T.prepend [] x = x := by cases x <;> rfl

theorem LogFree.tickRead {α : Type} {x : MG (GMem pick) α} (h : LogFree pick x) : TickRead x := by
  intro s o l r s₁ hr
  obtain ⟨hl, ht, hx⟩ := h o s l r s₁ hr
  refine ⟨fun kd => by rw [ht]; exact Nat.le_refl _, fun o' _ => ?_⟩
  have h' := hx o' s.mem.log
  rw [StG.withLog_self, ← hl, StG.withLog_self] at h'
  exact h'

theorem LogFree.bind {α β : Type} {x : MG (GMem pick) α} {f : α → MG (GMem pick) β}
    (hx : LogFree pick x) (hf : ∀ a, LogFree pick (f a)) : LogFree pick (x >>= f) := by
  intro o s l r s₂ h
  rw [SemM.run_bind] at h
  cases hxr : x.run o s with
  | div d => rw [hxr] at h; cases h
  | ret l₁ p =>
    obtain ⟨r₁, s₁⟩ := p
    rw [hxr] at h
    obtain ⟨hl₁, ht₁, hx'⟩ := hx o s l₁ r₁ s₁ hxr
    cases r₁ with
    | error e =>
      simp only [T.ret_bind] at h
      cases h
      exact ⟨hl₁, ht₁, fun o' lg => by rw [SemM.run_bind, hx' o' lg]; rfl⟩
    | ok a =>
      simp only [T.ret_bind] at h
      obtain ⟨l₂, h₂, rfl⟩ := T.prepend_eq_ret h
      obtain ⟨hl₂, ht₂, hf'⟩ := hf a o s₁ l₂ r s₂ h₂
      refine ⟨hl₂.trans hl₁, ht₂.trans ht₁, fun o' lg => ?_⟩
      rw [SemM.run_bind, hx' o' lg]
      simp only [T.ret_bind]
      rw [hf' o' lg]
      rfl

theorem LogFree.tryCatch {α : Type} {x : MG (GMem pick) α} {h : Outcome → MG (GMem pick) α}
    (hx : LogFree pick x) (hh : ∀ e, LogFree pick (h e)) : LogFree pick (tryCatch x h) := by
  intro o s l r s₂ hr
  rw [SemM.run_tryCatch] at hr
  cases hxr : x.run o s with
  | div d => rw [hxr] at hr; cases hr
  | ret l₁ p =>
    obtain ⟨r₁, s₁⟩ := p
    rw [hxr] at hr
    obtain ⟨hl₁, ht₁, hx'⟩ := hx o s l₁ r₁ s₁ hxr
    cases r₁ with
    | ok a =>
      simp only [T.ret_bind, T.prepend_ret] at hr
      cases hr
      exact ⟨hl₁, ht₁, fun o' lg => by rw [SemM.run_tryCatch, hx' o' lg]; rfl⟩
    | error e =>
      simp only [T.ret_bind] at hr
      obtain ⟨l₂, h₂, rfl⟩ := T.prepend_eq_ret hr
      obtain ⟨hl₂, ht₂, hh'⟩ := hh e o s₁ l₂ r s₂ h₂
      refine ⟨hl₂.trans hl₁, ht₂.trans ht₁, fun o' lg => ?_⟩
      rw [SemM.run_tryCatch, hx' o' lg]
      simp only [T.ret_bind]
      rw [hh' o' lg]
      rfl

/-- **Splicing two redrawn oracles** at the counter `t₁` between two parts: below it the first
part's, from it on the second's. It agrees with `o` outside the whole window when each agrees with
`o` outside its own and the counters move forward. -/
theorem Orc.AgreeOutside.splice {o o₁ o₂ : Orc} {t t₁ t₂ : Ticks}
    (h₁ : Orc.AgreeOutside o o₁ t t₁) (h₂ : Orc.AgreeOutside o o₂ t₁ t₂)
    (hm₁ : ∀ kd, t.get kd ≤ t₁.get kd) (hm₂ : ∀ kd, t₁.get kd ≤ t₂.get kd) :
    Orc.AgreeOutside o (Orc.splice t₁ o₁ o₂) t t₂ := by
  intro kd n hn
  by_cases h1 : n < t₁.get kd
  · rw [Orc.splice_lt h1]
    refine h₁ kd n ?_
    rcases hn with hn | hn
    · exact .inl hn
    · exact absurd (Nat.lt_of_lt_of_le h1 (hm₂ kd)) (Nat.not_lt.mpr hn)
  · rw [Orc.splice_ge (Nat.not_lt.mp h1)]
    refine h₂ kd n ?_
    rcases hn with hn | hn
    · exact absurd (Nat.lt_of_lt_of_le hn (hm₁ kd)) h1
    · exact .inr hn

theorem ShRedraw.bind {α β : Type} {x : MG (GMem pick) α} {f : α → MG (GMem pick) β}
    (htx : TickRead x) (hx : ShRedraw pick x) (htf : ∀ a, TickRead (f a))
    (hf : ∀ a, ShRedraw pick (f a)) : ShRedraw pick (x >>= f) := by
  intro o s l r s₂ h
  rw [SemM.run_bind] at h
  cases hxr : x.run o s with
  | div d => rw [hxr] at h; cases h
  | ret l₁ p =>
    obtain ⟨r₁, s₁⟩ := p
    rw [hxr] at h
    obtain ⟨hm₁, -⟩ := htx s o l₁ r₁ s₁ hxr
    obtain ⟨d₁, hd₁, hx'⟩ := hx o s l₁ r₁ s₁ hxr
    cases r₁ with
    | error e =>
      simp only [T.ret_bind] at h
      cases h
      refine ⟨d₁, hd₁, fun lg => ?_⟩
      obtain ⟨o', ho', hr'⟩ := hx' lg
      exact ⟨o', ho', by rw [SemM.run_bind, hr']; rfl⟩
    | ok a =>
      simp only [T.ret_bind] at h
      obtain ⟨l₂, h₂, rfl⟩ := T.prepend_eq_ret h
      obtain ⟨hm₂, -⟩ := htf a s₁ o l₂ r s₂ h₂
      obtain ⟨d₂, hd₂, hf'⟩ := hf a o s₁ l₂ r s₂ h₂
      refine ⟨d₁ ++ d₂, by rw [hd₂, hd₁, List.append_assoc], fun lg => ?_⟩
      obtain ⟨o₁, ho₁, hr₁⟩ := hx' lg
      obtain ⟨o₂, ho₂, hr₂⟩ := hf' (lg ++ d₁)
      refine ⟨Orc.splice (HasTicks.ticks s₁) o₁ o₂, Orc.AgreeOutside.splice ho₁ ho₂ hm₁ hm₂, ?_⟩
      rw [← List.append_assoc, SemM.run_bind]
      obtain ⟨-, hw₁⟩ := htx (s.withLog lg) o₁ l₁ (.ok a) (s₁.withLog (lg ++ d₁)) hr₁
      rw [hw₁ (Orc.splice (HasTicks.ticks s₁) o₁ o₂)
        (fun kd n _ h2 => (Orc.splice_lt (t := HasTicks.ticks s₁) h2).symm)]
      simp only [T.ret_bind]
      obtain ⟨-, hw₂⟩ := htf a (s₁.withLog (lg ++ d₁)) o₂ l₂ r (s₂.withLog (lg ++ d₁ ++ d₂)) hr₂
      rw [hw₂ (Orc.splice (HasTicks.ticks s₁) o₁ o₂)
        (fun kd n h1 _ => (Orc.splice_ge (t := HasTicks.ticks s₁) h1).symm)]
      rfl

theorem ShRedraw.tryCatch {α : Type} {x : MG (GMem pick) α} {h : Outcome → MG (GMem pick) α}
    (htx : TickRead x) (hx : ShRedraw pick x) (hth : ∀ e, TickRead (h e))
    (hh : ∀ e, ShRedraw pick (h e)) : ShRedraw pick (tryCatch x h) := by
  intro o s l r s₂ hr
  rw [SemM.run_tryCatch] at hr
  cases hxr : x.run o s with
  | div d => rw [hxr] at hr; cases hr
  | ret l₁ p =>
    obtain ⟨r₁, s₁⟩ := p
    rw [hxr] at hr
    obtain ⟨hm₁, -⟩ := htx s o l₁ r₁ s₁ hxr
    obtain ⟨d₁, hd₁, hx'⟩ := hx o s l₁ r₁ s₁ hxr
    cases r₁ with
    | ok a =>
      simp only [T.ret_bind, T.prepend_ret] at hr
      cases hr
      refine ⟨d₁, hd₁, fun lg => ?_⟩
      obtain ⟨o', ho', hr'⟩ := hx' lg
      exact ⟨o', ho', by rw [SemM.run_tryCatch, hr']; rfl⟩
    | error e =>
      simp only [T.ret_bind] at hr
      obtain ⟨l₂, h₂, rfl⟩ := T.prepend_eq_ret hr
      obtain ⟨hm₂, -⟩ := hth e s₁ o l₂ r s₂ h₂
      obtain ⟨d₂, hd₂, hh'⟩ := hh e o s₁ l₂ r s₂ h₂
      refine ⟨d₁ ++ d₂, by rw [hd₂, hd₁, List.append_assoc], fun lg => ?_⟩
      obtain ⟨o₁, ho₁, hr₁⟩ := hx' lg
      obtain ⟨o₂, ho₂, hr₂⟩ := hh' (lg ++ d₁)
      refine ⟨Orc.splice (HasTicks.ticks s₁) o₁ o₂, Orc.AgreeOutside.splice ho₁ ho₂ hm₁ hm₂, ?_⟩
      rw [← List.append_assoc, SemM.run_tryCatch]
      obtain ⟨-, hw₁⟩ := htx (s.withLog lg) o₁ l₁ (.error e) (s₁.withLog (lg ++ d₁)) hr₁
      rw [hw₁ (Orc.splice (HasTicks.ticks s₁) o₁ o₂)
        (fun kd n _ h2 => (Orc.splice_lt (t := HasTicks.ticks s₁) h2).symm)]
      simp only [T.ret_bind]
      obtain ⟨-, hw₂⟩ := hth e (s₁.withLog (lg ++ d₁)) o₂ l₂ r (s₂.withLog (lg ++ d₁ ++ d₂)) hr₂
      rw [hw₂ (Orc.splice (HasTicks.ticks s₁) o₁ o₂)
        (fun kd n h1 _ => (Orc.splice_ge (t := HasTicks.ticks s₁) h1).symm)]
      rfl

variable (pick) in
/-- **`TickRead` and `ShRedraw` together**, the property the walker proves: a part's
counters bound the positions it reads, so the redrawn oracles of two parts splice. -/
def Redraws (α : Type) (x : MG (GMem pick) α) : Prop := TickRead x ∧ ShRedraw pick x

theorem LogFree.redraws {α : Type} {x : MG (GMem pick) α} (h : LogFree pick x) :
    Redraws pick α x :=
  ⟨h.tickRead, h.shRedraw⟩

@[semwalk]
theorem Redraws.pure {α : Type} (a : α) : Redraws pick α (Pure.pure a) := (LogFree.pure a).redraws

@[semwalk]
theorem Redraws.throw {α : Type} (e : Outcome) : Redraws pick α (MonadExcept.throw e) :=
  (LogFree.throw e).redraws

@[semwalk]
theorem Redraws.bind {α β : Type} {x : MG (GMem pick) α} {f : α → MG (GMem pick) β}
    (hx : Redraws pick α x) (hf : ∀ a, Redraws pick β (f a)) : Redraws pick β (x >>= f) :=
  ⟨TickRead.bind hx.1 fun a => (hf a).1,
    ShRedraw.bind hx.1 hx.2 (fun a => (hf a).1) fun a => (hf a).2⟩

@[semwalk]
theorem Redraws.tryCatch {α : Type} {x : MG (GMem pick) α} {h : Outcome → MG (GMem pick) α}
    (hx : Redraws pick α x) (hh : ∀ e, Redraws pick α (h e)) : Redraws pick α (tryCatch x h) :=
  ⟨fun s => (hx.1 s).tryCatch fun _ _ e _ _ => (hh e).1 _,
    ShRedraw.tryCatch hx.1 hx.2 (fun e => (hh e).1) fun e => (hh e).2⟩

instance Redraws.closed : SemM.Closed (Redraws pick) where
  pure a := Redraws.pure a
  bind hx hf := Redraws.bind hx hf

@[semwalk]
theorem Redraws.map {α β : Type} (g : α → β) {x : MG (GMem pick) α} (hx : Redraws pick α x) :
    Redraws pick β (g <$> x) :=
  SemM.Closed.map g hx

@[semwalk]
theorem Redraws.forIn {α γ : Type} {f : α → γ → MG (GMem pick) (ForInStep γ)}
    (hf : ∀ a b, Redraws pick (ForInStep γ) (f a b)) (l : List α) (b : γ) :
    Redraws pick γ (ForIn.forIn l b f) :=
  SemM.Closed.forIn hf l b

@[semwalk]
theorem Redraws.forIn_array {α γ : Type} {f : α → γ → MG (GMem pick) (ForInStep γ)}
    (hf : ∀ a b, Redraws pick (ForInStep γ) (f a b)) (l : Array α) (b : γ) :
    Redraws pick γ (ForIn.forIn l b f) :=
  SemM.Closed.forIn_array hf l b

/-! ## The heap's requests -/

theorem liftExcept_logFree {α : Type} (x : Except Outcome α) :
    LogFree pick (liftExcept (H := GMem pick) x) := by
  cases x <;> (intro o s l r s₁ h; cases h; exact ⟨rfl, rfl, fun _ _ => rfl⟩)

theorem getMem_logFree : LogFree pick (getMem (H := GMem pick)) := by
  intro o s l r s₁ h; cases h; exact ⟨rfl, rfl, fun _ _ => rfl⟩

theorem setMem_logFree (m : Mem) : LogFree pick (setMem (H := GMem pick) m) := by
  intro o s l r s₁ h; cases h; exact ⟨rfl, rfl, fun _ _ => rfl⟩

theorem gRd_logFree : LogFree pick (gRd pick) := by
  intro o s l r s₁ h; cases h; exact ⟨rfl, rfl, fun _ _ => rfl⟩

/-- **The next group reads the thread's counter, never the log.** -/
theorem grpNext_logFree {w : Who} : LogFree pick (grpNext pick) := by
  intro o s l r s₁ h; cases h; exact ⟨rfl, rfl, fun _ _ => rfl⟩

/-- **A computation that reads the state, then goes on from it**, reads the log nowhere when its
continuation does not depend on the log and reads it nowhere. -/
theorem LogFree.get_bind {α : Type} {k : StG (GMem pick) → MG (GMem pick) α}
    (hk : ∀ t lg, k (t.withLog lg) = k t) (hk' : ∀ t, LogFree pick (k t)) :
    LogFree pick (MonadState.get >>= k) := by
  intro o s l r s₁ h
  rw [SemM.run_bind, SemM.run_get] at h
  simp only [T.ret_bind, T_prepend_nil] at h
  obtain ⟨hl, ht, hx⟩ := hk' s o s l r s₁ h
  refine ⟨hl, ht, fun o' lg => ?_⟩
  rw [SemM.run_bind, SemM.run_get]
  simp only [T.ret_bind, T_prepend_nil]
  rw [hk]
  exact hx o' lg

/-- **A change of the state that keeps the log and the counters, and commutes with replacing the
log.** -/
theorem LogFree.modify {g : StG (GMem pick) → StG (GMem pick)}
    (hg : ∀ t lg, g (t.withLog lg) = (g t).withLog lg) (hl : ∀ t, (g t).mem.log = t.mem.log)
    (ht : ∀ t, HasTicks.ticks (g t) = HasTicks.ticks t) : LogFree pick (modify g) := by
  intro o s l r s₁ h
  cases h
  exact ⟨hl s, ht s, fun o' lg => by rw [SemM.run_modify, hg]; rfl⟩

/-- **A function of the thread part reads neither the log nor the oracles** (`liftG`). -/
theorem liftG_logFree {β : Type} (f : GThread pick → Except Outcome (β × GThread pick)) :
    LogFree pick (liftG pick f) := by
  unfold liftG
  refine LogFree.get_bind (fun _ _ => rfl) fun t => ?_
  refine (liftExcept_logFree _).bind fun p => ?_
  refine LogFree.bind (LogFree.modify (fun _ _ => ?_) (fun _ => ?_) (fun _ => ?_))
    fun _ => LogFree.pure _
  all_goals rfl

/-- **The refusal of `unordered` reads the module's flag, never the log.** -/
theorem ordered_logFree {β : Type} (r : CReq β) :
    LogFree pick (LogHeap.ordered (S := GThread pick) (L := BOp) r : MG (GMem pick) Unit) := by
  unfold LogHeap.ordered
  refine LogFree.get_bind (fun _ _ => rfl) fun t => ?_
  split
  · exact LogFree.throw _
  · exact LogFree.pure _

/-! ### The oracle's draws -/

/-- **A computation that keeps the log and reads it nowhere**: from the same state over any other
log, at the same oracle, it makes the same moves and leaves that log as it is. -/
def LogBlind {α : Type} (x : MG (GMem pick) α) : Prop :=
  ∀ (o : Orc) (s : StG (GMem pick)) (l : List Event) (r : Except Outcome α)
    (s₁ : StG (GMem pick)), x.run o s = .ret l (r, s₁) →
    s₁.mem.log = s.mem.log ∧ ∀ lg : GLog, x.run o (s.withLog lg) = .ret l (r, s₁.withLog lg)

theorem LogBlind.shRedraw {α : Type} {x : MG (GMem pick) α} (h : LogBlind x) :
    ShRedraw pick x := by
  intro o s l r s₁ hr
  obtain ⟨hl, hx⟩ := h o s l r s₁ hr
  refine ⟨[], by rw [hl, List.append_nil], fun lg => ⟨o, Orc.AgreeOutside.refl _ _ _, ?_⟩⟩
  rw [List.append_nil]; exact hx lg

@[semwalk]
theorem Redraws.choose (k : ChoiceKind) : Redraws pick Nat (FVM.choose k) :=
  ⟨TickReadAt.choose k, LogBlind.shRedraw fun _ _ _ _ _ h => by
    cases h; exact ⟨rfl, fun _ => rfl⟩⟩

@[semwalk]
theorem ub_redraws {α : Type} (why) : Redraws pick α (ub (H := GMem pick) (α := α) why) :=
  Redraws.throw _
@[semwalk]
theorem unsupported_redraws {α : Type} (why) :
    Redraws pick α (unsupported (H := GMem pick) (α := α) why) :=
  Redraws.throw _

@[semwalk]
theorem Redraws.chooseInt : Redraws pick Nat FVM.chooseInt := Redraws.choose .int

section
variable {w : Who}

theorem kAccess_logFree {β : Type} (r : CReq β) : LogFree pick (kAccess pick r) :=
  liftG_logFree _

theorem recCheck_logFree {β : Type} (r : CReq β) : LogFree pick (recCheck pick r) :=
  liftG_logFree _

@[semwalk] theorem liftExcept_redraws {α : Type} (x : Except Outcome α) :
    Redraws pick α (liftExcept (H := GMem pick) x) := (liftExcept_logFree x).redraws
@[semwalk] theorem getMem_redraws : Redraws pick Mem (getMem (H := GMem pick)) :=
  getMem_logFree.redraws
@[semwalk] theorem setMem_redraws (m : Mem) : Redraws pick Unit (setMem (H := GMem pick) m) :=
  (setMem_logFree m).redraws
@[semwalk] theorem gRd_redraws : Redraws pick Mem.Rd (gRd pick) := gRd_logFree.redraws
@[semwalk] theorem kAccess_redraws {β : Type} (r : CReq β) : Redraws pick β (kAccess pick r) :=
  (kAccess_logFree r).redraws
@[semwalk] theorem liftG_redraws {β : Type} (f : GThread pick → Except Outcome (β × GThread pick)) :
    Redraws pick β (liftG pick f) := (liftG_logFree f).redraws
@[semwalk] theorem recCheck_redraws {β : Type} (r : CReq β) :
    Redraws pick Unit (recCheck pick r) := (recCheck_logFree r).redraws

/-- **Issuing a request in the next group draws again** (`issue_shRedraw`). -/
@[semwalk] theorem issueG_redraws (hp : Pick.Redraw pick) {β : Type} (mk : Nat → BReq β) :
    Redraws pick β (issueG pick mk) :=
  Redraws.bind grpNext_logFree.redraws fun _ =>
    ⟨issue_tickRead pick _, issue_shRedraw hp _⟩

@[semwalk] theorem gLiveCheck_redraws (hp : Pick.Redraw pick) (x : AccLoc) (w z : Bool) :
    Redraws pick (Bool × Bool × Bool) (gLiveCheck pick x w z) := by
  unfold gLiveCheck; semwalk (disch := assumption)

@[semwalk] theorem gLiveOf_redraws (hp : Pick.Redraw pick) (b : BlockId) :
    Redraws pick Mem.Liveness (gLiveOf pick b) := by
  unfold gLiveOf; semwalk (disch := assumption)

theorem guessRead_redraws (hp : Pick.Redraw pick) {β : Type} (r : CReq β) (md : AccMode)
    (x : AccLoc) : Redraws pick β (guessRead pick r md x) := by
  unfold guessRead; semwalk (disch := assumption)

theorem gRmw_redraws (hp : Pick.Redraw pick) (t : Ty) (p : PPtr) (a : Nat) (f : Mem.RmwUpd)
    (upd fail : Atomic) (x : AccLoc) : Redraws pick Val (gRmw pick t p a f upd fail x) := by
  unfold gRmw; semwalk (disch := assumption)

theorem gCopy_redraws (hp : Pick.Redraw pick) (r : CReq Unit) (xs xd : AccLoc) :
    Redraws pick Unit (gCopy pick r xs xd) := by
  unfold gCopy; semwalk (disch := assumption)

@[semwalk] theorem gWrite_redraws (hp : Pick.Redraw pick) {β : Type} (r : CReq β) :
    Redraws pick β (gWrite pick r) := by
  unfold gWrite; semwalk (disch := assumption)

@[semwalk] theorem gWriteChk_redraws (hp : Pick.Redraw pick) {β : Type} (r : CReq β)
    (x : AccLoc) : Redraws pick β (gWriteChk pick r x) := by
  unfold gWriteChk; semwalk (disch := assumption)

@[semwalk] theorem gStoreBack_redraws (hp : Pick.Redraw pick) (r : CReq Unit) (x : AccLoc) :
    Redraws pick Unit (gStoreBack pick r x) := by
  unfold gStoreBack; semwalk (disch := assumption)

@[semwalk] theorem gLifetimeEnd_redraws (hp : Pick.Redraw pick) (r : CReq Unit) (p : PPtr) :
    Redraws pick Unit (gLifetimeEnd pick r p) := by
  unfold gLifetimeEnd; semwalk (disch := assumption)

@[semwalk] theorem gMark_redraws (hp : Pick.Redraw pick) (p : Ptr) :
    Redraws pick Unit (gMark pick p) := by
  unfold gMark; semwalk (disch := assumption)

@[semwalk] theorem gHeapMark_redraws (hp : Pick.Redraw pick) (p : Ptr) :
    Redraws pick Unit (gHeapMark pick p) := by
  unfold gHeapMark; semwalk (disch := assumption)

theorem gHeapAlloc_redraws (hp : Pick.Redraw pick) (r : CReq Ptr) :
    Redraws pick Ptr (gHeapAlloc pick r) := by
  unfold gHeapAlloc; semwalk (disch := assumption)

theorem gHeapAllocW_redraws (hp : Pick.Redraw pick) (r : CReq Ptr) :
    Redraws pick Ptr (gHeapAllocW pick r) := by
  unfold gHeapAllocW; semwalk (disch := assumption)

@[semwalk] theorem gAlloc_redraws (hp : Pick.Redraw pick) (r : CReq Ptr) :
    Redraws pick Ptr (gAlloc pick r) := by
  unfold gAlloc; semwalk (disch := assumption)

theorem gAllocKept_redraws (hp : Pick.Redraw pick) (r : CReq Ptr) :
    Redraws pick Ptr (gAllocKept pick r) := by
  unfold gAllocKept gKeptMark; semwalk (disch := assumption)

theorem gAllocW_redraws (hp : Pick.Redraw pick) (r : CReq Ptr) :
    Redraws pick Ptr (gAllocW pick r) := by
  unfold gAllocW; semwalk (disch := assumption)

theorem gFree_redraws (hp : Pick.Redraw pick) (r : CReq Unit) (p : PPtr) :
    Redraws pick Unit (gFree pick r p) := by
  unfold gFree; semwalk (disch := assumption)

theorem gEnds_redraws (hp : Pick.Redraw pick) {β : Type} (r : CReq β) (v : Byte)
    (ended : Mem → Mem → List BlockId) : Redraws pick β (gEnds pick r v ended) := by
  unfold gEnds; semwalk (disch := assumption)

theorem gDead_redraws (hp : Pick.Redraw pick) {β : Type} (r : CReq β)
    (ended : Mem → Mem → List BlockId) : Redraws pick β (gDead pick r ended) := by
  unfold gDead; semwalk (disch := assumption)

theorem gHide_redraws (_hp : Pick.Redraw pick) (r : CReq Unit) (h : Bool)
    (bs : Mem → List BlockId) : Redraws pick Unit (gHide pick r h bs) := by
  unfold gHide; semwalk (disch := assumption)

theorem gTopAct_logFree : LogFree pick (gTopAct pick) := by
  unfold gTopAct
  exact LogFree.get_bind (fun _ _ => rfl) fun _ => LogFree.pure _

@[semwalk] theorem gTopAct_redraws : Redraws pick Act (gTopAct pick) := gTopAct_logFree.redraws

theorem gPush_redraws (hp : Pick.Redraw pick) (r : CReq Unit) :
    Redraws pick Unit (gPush pick r) := by
  unfold gPush; semwalk (disch := assumption)

theorem gPop_redraws (hp : Pick.Redraw pick) (r : CReq Unit) :
    Redraws pick Unit (gPop pick r) := by
  unfold gPop; semwalk (disch := assumption)

theorem gLifetime_redraws (hp : Pick.Redraw pick) (r : CReq Unit) (start : Bool) (p : PPtr) :
    Redraws pick Unit (gLifetime pick r start p) := by
  unfold gLifetime; semwalk (disch := assumption)

theorem gGrp_logFree : LogFree pick (gGrp pick) := by
  unfold gGrp
  exact LogFree.get_bind (fun _ _ => rfl) fun _ => LogFree.pure _

@[semwalk] theorem gGrp_redraws : Redraws pick Nat (gGrp pick) := gGrp_logFree.redraws

@[semwalk] theorem gRootMarks_redraws (hp : Pick.Redraw pick)
    (ms : List (Nat × Nat × Nat × Keep)) : Redraws pick Unit (gRootMarks pick ms) := by
  unfold gRootMarks; semwalk (disch := assumption)

/-- **A request's root marks draw again** (`gRoots`) when the request does. -/
theorem gRoots_redraws (hp : Pick.Redraw pick) {β : Type} (r : CReq β) {k : MG (GMem pick) β}
    (hk : Redraws pick β k) : Redraws pick β (gRoots pick r k) :=
  Redraws.bind gGrp_redraws fun _ => Redraws.bind hk fun v => Redraws.bind gGrp_redraws fun _ =>
    Redraws.bind (gRootMarks_redraws hp _) fun _ => Redraws.pure v

@[semwalk] theorem gEnter_redraws (hp : Pick.Redraw pick) (r : CReq Nat) (nf : Bool) :
    Redraws pick Nat (gEnter pick r nf) := by
  unfold gEnter; semwalk (disch := assumption)

@[semwalk] theorem gExit_redraws (hp : Pick.Redraw pick) : Redraws pick Unit (gExit pick) := by
  unfold gExit; semwalk (disch := assumption)

theorem gOrdered_redraws {β : Type} (r : CReq β) {k : MG (GMem pick) β} (hk : Redraws pick β k) :
    Redraws pick β (gOrdered pick r k) :=
  Redraws.bind hk fun v => Redraws.bind (ordered_logFree r).redraws fun _ => Redraws.pure v

-- The per-constructor case split over `CReq` in `gAccess` exceeds the default budget (200000).
set_option maxHeartbeats 1000000 in
/-- **The guessing heap's requests draw again from any log**: a guessed read draws
its choice by `issue`, the rest reads neither the log nor the oracles. -/
theorem gAccess_redraws (hp : Pick.Redraw pick) {β : Type} (r : CReq β) :
    Redraws pick β (gAccess pick r) := by
  cases r with
  | load sp t p a ur ao =>
    cases p <;> first | exact guessRead_redraws hp _ _ _ | exact kAccess_redraws _
  | rmw t p a f upd fail =>
    cases p <;> first | exact gRmw_redraws hp _ _ _ _ _ _ _ | exact kAccess_redraws _
  | fence a => exact issueG_redraws hp _
  | copy mv d src n =>
    cases d <;> cases src <;> first | exact gCopy_redraws hp _ _ _ | exact kAccess_redraws _
  | byvalBytes p n a ur =>
    cases p <;> first | exact guessRead_redraws hp _ _ _ | exact kAccess_redraws _
  | lifetime start p => exact gLifetime_redraws hp _ _ _
  | readCStr => exact Redraws.throw _
  | realloc => exact Redraws.throw _
  | finalize => exact Redraws.throw _
  | poisonArg => exact Redraws.throw _
  | poisonParam => exact Redraws.throw _
  | fixedOf b =>
    first
    | exact kAccess_redraws _
    | (simp only [gAccess]; exact kAccess_redraws _)
  | liveOf b => exact gLiveOf_redraws hp _
  | store sp t p v a ao =>
    cases p with
    | val q => exact gWriteChk_redraws hp (.store sp t (.val q) v a ao) (.of q t)
    | noprov x r sl st => exact gWrite_redraws hp (.store sp t (.noprov x r sl st) v a ao)
    | poison => exact gWrite_redraws hp (.store sp t .poison v a ao)
  | memset d v n =>
    cases d with
    | val q => exact gWriteChk_redraws hp (.memset (.val q) v n) (CReq.locAt q n)
    | noprov x r sl st => exact gWrite_redraws hp (.memset (.noprov x r sl st) v n)
    | poison => exact gWrite_redraws hp (.memset .poison v n)
  | storeBack p n ur =>
    cases p with
    | val q => exact gStoreBack_redraws hp (.storeBack (.val q) n ur) (CReq.locAt q n)
    | noprov x r sl st => exact gWrite_redraws hp (.storeBack (.noprov x r sl st) n ur)
    | poison => exact gWrite_redraws hp (.storeBack .poison n ur)
  | alloca x0 x1 x2 x3 => exact gAlloc_redraws hp _
  | malloc x0 x1 x2 x3 x4 => exact gHeapAlloc_redraws hp _
  | calloc x0 x1 x2 x3 => exact gHeapAllocW_redraws hp _
  | allocGlobal x0 x1 x2 x3 x4 x5 x6 x7 =>
    cases x7
    · exact gAlloc_redraws hp _
    · exact gAllocKept_redraws hp _
  | allocFunc x0 x1 x2 => exact gAlloc_redraws hp _
  | allocCopy x0 x1 x2 x3 => exact gAllocW_redraws hp _
  | free x0 x1 => exact gFree_redraws hp _ _
  | freeCopy x0 => exact gDead_redraws hp _ _
  | pushFrame x0 x1 => exact gPush_redraws hp _
  | popFrame => exact gPop_redraws hp _
  | freeStack x0 => exact gEnds_redraws hp _ _ _
  | stacksave x0 => exact gAlloc_redraws hp _
  | stackrestore x0 => exact gDead_redraws hp _ _
  | setHidden x0 x1 => exact gHide_redraws hp _ _ _
  | setFrameHidden x0 => exact gHide_redraws hp _ _ _
  | setNoModRef x0 x1 => exact kAccess_redraws _
  | setRegion x0 x1 => exact kAccess_redraws _
  | actMark nf => exact gEnter_redraws hp _ _
  | actExit => exact gExit_redraws hp
  | since x0 x1 => exact kAccess_redraws _
  | liveHeap => exact kAccess_redraws _
  | expose x0 => exact kAccess_redraws _
  | _ =>
    first
    | exact gWrite_redraws hp _
    | (simp only [gAccess]; exact kAccess_redraws _)

end

/-- **The guessing heap draws again**: every request, run and refused if
`unordered`, reads its oracles at its counters and draws its choices again from any log, the
records kept. -/
def HeapRedraw (pick : Pick) : Prop :=
  ∀ (w : Who) {β : Type} (r : CReq β), Redraws pick β (LHeap.access (H := GMem pick) w r)

/-- **A redrawable pick makes the guessing heap draw again** (`Pick.Redraw`). -/
theorem heapRedraw_of_pick (hp : Pick.Redraw pick) : HeapRedraw pick :=
  fun w _ r => gOrdered_redraws r (gRoots_redraws (w := w) hp r (gAccess_redraws (w := w) hp r))

/-- **The blind pick and the sequentially consistent redrawable pick draw again.** -/
theorem heapRedraw_pickO : HeapRedraw pickO := heapRedraw_of_pick pickO_redraw
theorem heapRedraw_pickSCO : HeapRedraw pickSCO := heapRedraw_of_pick pickSCO_redraw

end

end LLVM2Lean.IR
