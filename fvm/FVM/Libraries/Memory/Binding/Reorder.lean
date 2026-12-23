import FVM.Libraries.Memory.Binding.Pool
import FVM.Libraries.Concurrency.Pool.Keyed

/-!
# A program over requests on a guessing memory: its runs are closed under common-thread re-orderings

A binding's guessing memory answers a read with the value the oracle chooses, not
with what was written before: the memory model judges the log afterwards. When the guessing state
is trivial (a subsingleton: `FVM.Tests.Memory.Binding.ToyLang`'s toy has none), the pool
program of a program over requests (`Binding.prog`) does not read the pool's memory at all:

* **it is blind** (`Binding.prog_blind`): a request's outcome, its logged accesses and the child a
  spawn starts do not depend on the logging memory the step starts from, only the log they are
  appended to does, and no step waits on a predicate;
* **its memory-event hook can emit anything from anywhere** (`Binding.prog_extFree`:
  `Logged.delta` reads the appended accesses);
* **its steps emit at most one event** when each operation logs at most one access
  (`Binding.prog_oneEvent`);
* **its failing requests emit nothing** (`Binding.prog_quietEnds`): an exit or a trap ends a run
  silently;
* **it never requests a barrier** (`Binding.prog_noBarReq`), so under arbitrary continuation a
  thread that has not faulted never waits at one (`PostUB.Reach.noBarWait`), and, under a binding
  whose join faults are `ub` (`Binding.poolKinds`, as by default), the program meets
  `NoPoolEndAfterUB` (`NoPoolEndAfterUB.of_noBarReq`);
* **it reads its oracle at a tick of its own** (`Binding.prog_tickLocal`), whatever its guessing
  state, so its per-move oracles assemble into one (`Binding.prog_assembles`, the obligation of
  `PostUB.Reports.of_relabelOn`, `FVM.Libraries.Concurrency.Pool.Keyed`).

So, under a binding whose join faults are `ub`, its runs with a `ub` fault are closed under
common-thread re-orderings (`Binding.reinterleaveClosed`, from `reinterleaveClosed_sameCommon`),
whatever its errors' kinds, and on every judgement prefix-reachable by common-thread re-orderings
truncation and arbitrary continuation report the same undefined behaviour
(`Binding.rules_coincide_sameCommon`). A join fault of another kind, taken after another thread's
`ub` fault, ends the run with its event, which a re-ordering may move before events that no run
logs after it (`NoPoolEndAfterUB`).
-/

namespace FVM.Memory.Binding

open FVM FVM.Concurrency FVM.Memory.WeakModels
open FVM FVM.Memory

namespace Binding

variable {Q : Type → Type} {Err E Md X V O : Type} {b : Binding Q Err E Md X V O} {C R : Type}

theorem prog_run (p : RProg Q C R) (pick : {β : Type} → (q : Q β) → Nat → b.D.Ch q) (i : Tid)
    (c : C) (o : Orc) (s : b.TSt) :
    ((b.prog p pick).step i c).run o s = T.ret [] (b.stepRes pick o s (p.step i c)) := rfl

/-- **A program over requests on a trivial guessing state is blind to the pool's memory.** -/
theorem prog_blind (hμ : ∀ m m' : b.μ, m = m') (p : RProg Q C R)
    (pick : {β : Type} → (q : Q β) → Nat → b.D.Ch q) : (b.prog p pick).Blind where
  step i c o s m m' l r s₁ h := by
    rw [prog_run] at h ⊢
    simp only [T.ret.injEq] at h
    obtain ⟨rfl, h⟩ := h
    have hm : m'.mem = m.mem := hμ _ _
    cases hp : p.step i c with
    | req q kk =>
      rw [hp] at h
      simp only [stepRes, prog, lens, lrun, hm] at h ⊢
      cases hr : b.run (b.D.dec q (pick q (o.int s.tick))) m.mem with
      | ok x =>
        obtain ⟨v, μ'⟩ := x
        simp only [hr, Prod.mk.injEq] at h ⊢
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨_, _, rfl, Prog.REqv.refl _ _, fun _ => rfl, by simp [Logged.delta_append]⟩
      | error e =>
        simp only [hr, Prod.mk.injEq] at h ⊢
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨_, _, rfl, Prog.REqv.refl _ _, fun _ => rfl, by simp [Logged.delta_self]⟩
    | done r =>
      rw [hp] at h
      simp only [stepRes, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨_, _, rfl, Prog.REqv.refl _ _, fun _ => rfl, by simp [prog, lens, Logged.delta_self]⟩
    | spawn c₀ kk =>
      rw [hp] at h
      simp only [stepRes, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨_, _, rfl, .ok (.spawn c₀ kk fun _ => rfl), fun _ => rfl,
        by simp [prog, lens, Logged.delta_self]⟩
    | join t kk =>
      rw [hp] at h
      simp only [stepRes, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨_, _, rfl, Prog.REqv.refl _ _, fun _ => rfl, by simp [prog, lens, Logged.delta_self]⟩
    | await q r kk =>
      rw [hp] at h
      simp only [stepRes, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨_, _, rfl, Prog.REqv.refl _ _, fun _ => rfl, by simp [prog, lens, Logged.delta_self]⟩
  cond i c o s l q c' s₁ h := by
    rw [prog_run] at h
    simp only [T.ret.injEq] at h
    obtain ⟨-, h⟩ := h
    cases hp : p.step i c with
    | req q kk =>
      rw [hp] at h
      simp only [stepRes] at h
      split at h <;> simp at h
    | await q₀ r₀ kk =>
      rw [hp] at h
      simp only [stepRes, Prod.mk.injEq, Except.ok.injEq, Next.block.injEq, Wait.cond.injEq] at h
      obtain ⟨⟨rfl, -⟩, -⟩ := h
      intro m m'
      exact congrArg (b.wake q₀ r₀) (hμ m.mem m'.mem)
    | _ => rw [hp] at h; simp [stepRes] at h

/-- **The logging memory's hook can emit any accesses from any memory**: append them. -/
theorem prog_extFree (p : RProg Q C R) (pick : {β : Type} → (q : Q β) → Nat → b.D.Ch q) :
    (b.prog p pick).ExtFree :=
  fun m as => ⟨⟨m.mem, m.log ++ as⟩, Logged.delta_append m m.mem as⟩

/-- **A program over requests emits at most one event per step** when each operation logs at most
one access: a request its access, a spawn or a bad join its event, the rest nothing. -/
theorem prog_oneEvent (hacc : ∀ {β : Type} (o : b.Op β) m v m', (b.acc o m v m').length ≤ 1)
    (p : RProg Q C R) (pick : {β : Type} → (q : Q β) → Nat → b.D.Ch q) :
    (b.prog p pick).OneEvent := by
  intro k i th c o l r s₁ l' res k' hrun ha
  rw [prog_run] at hrun
  simp only [T.ret.injEq] at hrun
  obtain ⟨rfl, hrun⟩ := hrun
  cases hp : p.step i c with
  | req q kk =>
    rw [hp] at hrun
    simp only [stepRes, Cfg.stateOf, prog, lens, lrun] at hrun
    split at hrun
    · rename_i v μ' hr
      split at hr
      · rename_i v₀ m₀ hr₀
        simp only [Except.ok.injEq, Prod.mk.injEq] at hr
        obtain ⟨rfl, rfl⟩ := hr
        simp only [Prod.mk.injEq] at hrun
        obtain ⟨rfl, rfl⟩ := hrun
        simp only [Cfg.answer, Next.fault, Next.evs, T.ret.injEq, Prod.mk.injEq] at ha
        obtain ⟨rfl, -, -⟩ := ha
        simpa [tagEv, tagMem, tagAccs, prog, lens, Logged.delta_append] using hacc _ _ _ _
      · cases hr
    · simp only [Prod.mk.injEq] at hrun
      obtain ⟨rfl, rfl⟩ := hrun
      simp only [Cfg.answer, T.ret.injEq, Prod.mk.injEq] at ha
      obtain ⟨rfl, -, -⟩ := ha
      simp [tagEv, tagMem, tagAccs, prog, lens, Logged.delta_self]
  | done r₀ =>
    rw [hp] at hrun
    simp only [stepRes, Prod.mk.injEq] at hrun
    obtain ⟨rfl, rfl⟩ := hrun
    simp only [Cfg.answer, Next.fault, Next.evs, T.ret.injEq, Prod.mk.injEq] at ha
    obtain ⟨rfl, -, -⟩ := ha
    simp [tagEv, tagMem, tagAccs, prog, lens, Cfg.stateOf, Logged.delta_self]
  | spawn c₀ kk =>
    rw [hp] at hrun
    simp only [stepRes, Prod.mk.injEq] at hrun
    obtain ⟨rfl, rfl⟩ := hrun
    simp only [Cfg.answer, Next.fault, Next.evs, T.ret.injEq, Prod.mk.injEq] at ha
    obtain ⟨rfl, -, -⟩ := ha
    simp [tagEv, tagMem, tagAccs, prog, lens, Cfg.stateOf, Logged.delta_self]
  | join t kk =>
    rw [hp] at hrun
    simp only [stepRes, Prod.mk.injEq] at hrun
    obtain ⟨rfl, rfl⟩ := hrun
    simp only [Cfg.answer, Next.fault] at ha
    split at ha
    · rename_i f hf
      simp only [T.ret.injEq, Prod.mk.injEq] at ha
      obtain ⟨rfl, -, -⟩ := ha
      cases f <;> simp [tagEv, tagMem, tagAccs, prog, lens, Cfg.stateOf, Logged.delta_self, Fault.evs]
    · simp only [T.ret.injEq, Prod.mk.injEq] at ha
      obtain ⟨rfl, -, -⟩ := ha
      simp [tagEv, tagMem, tagAccs, prog, lens, Cfg.stateOf, Logged.delta_self, Next.evs]
  | await q r kk =>
    rw [hp] at hrun
    simp only [stepRes, Prod.mk.injEq] at hrun
    obtain ⟨rfl, rfl⟩ := hrun
    simp only [Cfg.answer, Next.fault, Next.evs, T.ret.injEq, Prod.mk.injEq] at ha
    obtain ⟨rfl, -, -⟩ := ha
    simp [tagEv, tagMem, tagAccs, prog, lens, Cfg.stateOf, Logged.delta_self]

/-- **A failing request emits no event**: the guessing memory's error logs nothing, so every
fault of a program over requests other than a bad join (an exit, a trap, UB) is silent. -/
theorem prog_quietEnds (p : RProg Q C R) (pick : {β : Type} → (q : Q β) → Nat → b.D.Ch q) :
    (b.prog p pick).QuietEnds := by
  intro k i th c o l e s₁ l' res k' hrun _ ha
  rw [prog_run] at hrun
  simp only [T.ret.injEq] at hrun
  obtain ⟨rfl, hrun⟩ := hrun
  cases hp : p.step i c with
  | req q kk =>
    rw [hp] at hrun
    simp only [stepRes, Cfg.stateOf, prog, lens, lrun] at hrun
    split at hrun
    · simp only [Prod.mk.injEq] at hrun; exact absurd hrun.1 (by simp)
    · simp only [Prod.mk.injEq] at hrun
      obtain ⟨-, rfl⟩ := hrun
      simp only [Cfg.answer, T.ret.injEq, Prod.mk.injEq] at ha
      obtain ⟨rfl, -, -⟩ := ha
      simp [tagEv, tagMem, tagAccs, prog, lens, Logged.delta_self]
  | _ => rw [hp] at hrun; simp [stepRes] at hrun

/-- **A program over requests never requests a barrier**: its steps end in a request's answer, an
end, a spawn, a join or a wait on a predicate. -/
theorem prog_noBarReq (p : RProg Q C R) (pick : {β : Type} → (q : Q β) → Nat → b.D.Ch q) :
    (b.prog p pick).NoBarReq := by
  intro i c o s l nx s' h q hq
  subst hq
  have h2 : T.ret [] (b.stepRes pick o s (p.step i c)) = T.ret l (.ok (.block (.bar q)), s') := h
  injection h2 with _ h4
  cases hact : p.step i c with
  | req q' kk => rw [hact] at h4; simp only [stepRes] at h4; split at h4 <;> simp at h4
  | done r => rw [hact] at h4; simp [stepRes] at h4
  | spawn c₀ kk => rw [hact] at h4; simp [stepRes] at h4
  | join t kk => rw [hact] at h4; simp [stepRes] at h4
  | await q' r kk => rw [hact] at h4; simp [stepRes] at h4

/-- **A program over requests on a trivial guessing state, whose operations log at most one access,
under a binding whose join faults are `ub`: its runs with a `ub` fault are closed under
common-thread re-orderings**, an exit or any other fault that is not UB ending them last, silently;
it requests no barrier, so none of its threads that has not faulted faults on a barrier. -/
theorem reinterleaveClosed (hμ : ∀ m m' : b.μ, m = m')
    (hacc : ∀ {β : Type} (o : b.Op β) m v m', (b.acc o m v m').length ≤ 1)
    (hj : ∀ why, b.poolKinds.join why = .ub)
    (p : RProg Q C R) (pick : {β : Type} → (q : Q β) → Nat → b.D.Ch q) (po : POrc) (c₀ : C) :
    ReinterleaveClosed (ε := Err) SameCommon (b.prog p pick) po (b.initCfg c₀) :=
  reinterleaveClosed_sameCommon (prog_blind hμ p pick) (prog_extFree p pick)
    (prog_oneEvent hacc p pick) (prog_quietEnds p pick) (Cfg.init_waitsOk _ _ _ _)
    (NoPoolEndAfterUB.of_noBarReq (prog_noBarReq p pick) hj (Cfg.init_noBarWait _ _ _))

/-- **Truncation and arbitrary continuation report the same undefined behaviour** for such a
program, on every judgement prefix-reachable by common-thread re-orderings. -/
theorem rules_coincide_sameCommon (hμ : ∀ m m' : b.μ, m = m')
    (hacc : ∀ {β : Type} (o : b.Op β) m v m', (b.acc o m v m').length ≤ 1)
    (hj : ∀ why, b.poolKinds.join why = .ub)
    (p : RProg Q C R) (pick : {β : Type} → (q : Q β) → Nat → b.D.Ch q)
    (po : POrc) (c₀ : C) {Mdl : RunModel (Ev E (Access X V b.AMd))}
    (hM : PrefixReachableBy SameCommon fun L => Mdl (.fin L)) :
    PostUB.Reports (ε := Err) .stop Mdl (b.prog p pick) po (b.initCfg c₀) ↔
      PostUB.Reports (ε := Err) .arb Mdl (b.prog p pick) po (b.initCfg c₀) :=
  rules_coincide' hM (reinterleaveClosed hμ hacc hj p pick po c₀)

/-! ## The oracle read at the thread's own counter -/

/-- **A program over requests reads its oracle at its own counter**: a request reads the thread's
internal oracle at the tick of its language state and advances the tick; no other step reads the
oracle or moves the tick, and the tick is not in the memory component. -/
theorem prog_tickLocal (p : RProg Q C R) (pick : {β : Type} → (q : Q β) → Nat → b.D.Ch q) :
    (b.prog p pick).TickLocal fun s => ⟨s.tick, 0⟩ where
  set _ _ := rfl
  mono i c o s l r s₁ h kd := by
    rw [prog_run] at h
    simp only [T.ret.injEq] at h
    obtain ⟨-, h⟩ := h
    cases hp : p.step i c with
    | req q kk =>
      rw [hp] at h
      simp only [stepRes] at h
      split at h <;>
        (simp only [Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h; cases kd <;> simp)
    | _ =>
      rw [hp] at h
      simp only [stepRes, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      exact Nat.le_refl _
  window i c o o' s l r s₁ h ho := by
    rw [prog_run] at h ⊢
    simp only [T.ret.injEq] at h
    obtain ⟨rfl, h⟩ := h
    suffices e : b.stepRes pick o' s (p.step i c) = b.stepRes pick o s (p.step i c) by rw [e, h]
    cases hp : p.step i c with
    | req q kk =>
      rw [hp] at h
      have ht : s₁.tick = s.tick + 1 := by
        simp only [stepRes] at h
        split at h <;> (simp only [Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h; rfl)
      have hi : o'.int s.tick = o.int s.tick :=
        (ho .int s.tick (Nat.le_refl _) (by simp [ht])).symm
      simp only [stepRes, hi]
    | _ => rfl

/-- **A program over requests assembles from every start** (`Prog.Assembles`): its threads read
their oracles at ticks of their own (`prog_tickLocal`, `Prog.TickLocal.assembles`). -/
theorem prog_assembles (p : RProg Q C R) (pick : {β : Type} → (q : Q β) → Nat → b.D.Ch q)
    (k₀ : Cfg b.TSt b.LMem E C R) : (b.prog p pick).Assembles k₀ :=
  (prog_tickLocal p pick).assembles k₀

end Binding

end FVM.Memory.Binding

namespace FVM.Concurrency

open FVM.Memory.Binding FVM.Memory.WeakModels
open FVM FVM.Memory

/-! ## Re-orderings by threads and keys, with no keys

A keyed re-ordering (`SameProj (keyTouch ekey mkey)`, `FVM.Libraries.Concurrency.Pool.Keyed`) keeps
each thread's order of the moves that touch it and each key's order of the moves whose events name
it. With no keys it is a whole-move re-ordering (`SameBlocks`), the one the bridge over whole steps
gives (`Binding.prefixReachable_wholeB`): an instance whose records are judged from the log names no
keys, and its re-orderings are the bridge's. -/

section Keys

variable {E M K : Type} {ekey : E → K → Bool} {mkey : M → K → Bool}

/-- **A keyed re-ordering keeps each thread's order**, whatever the keys. -/
theorem SameProj.keyTouch_sameBlocks {ms ms' : List (Tid × List (Ev E M))}
    (h : SameProj (keyTouch ekey mkey) ms ms') : SameBlocks ms ms' :=
  fun t => h (.inl t)

end Keys

end FVM.Concurrency

namespace FVM.Memory.Binding

open FVM FVM.Concurrency FVM.Memory.WeakModels
open FVM FVM.Memory

section Keys

variable {E M K : Type} {ekey : E → K → Bool} {mkey : M → K → Bool}

/-- **With no keys, a keyed re-ordering is a whole-move re-ordering**: each thread's order of the
moves that touch it is all a re-ordering keeps (`SameBlocks`). -/
theorem sameBlocks_iff_keyTouch (hK : K → False) {ms ms' : List (Tid × List (Ev E M))} :
    SameBlocks ms ms' ↔ SameProj (keyTouch ekey mkey) ms ms' := by
  refine ⟨fun h x => ?_, SameProj.keyTouch_sameBlocks⟩
  cases x with
  | inl t => exact h t
  | inr κ => exact (hK κ).elim

/-- **`SameBlocks` is the keyed re-ordering over the empty key type** (`sameBlocks_iff_keyTouch`).
-/
theorem sameBlocks_iff_keyTouch_empty {ekey : E → Empty → Bool} {mkey : M → Empty → Bool}
    {ms ms' : List (Tid × List (Ev E M))} :
    SameBlocks ms ms' ↔ SameProj (keyTouch ekey mkey) ms ms' :=
  sameBlocks_iff_keyTouch Empty.elim

end Keys

end FVM.Memory.Binding
