import FVM.Libraries.Concurrency.Pool.Run

/-!
# Uniform arrivals at barriers

At a strict barrier, an arrival whose key differs from one already recorded in its phase faults
with a key mismatch (`BarFail.diverge`), whatever the arrival's options, unless an earlier check
faults first (`Bar.arrive`). This module gives
conditions under which no run of a pool program reaches that fault, under any schedule, at three
levels of generality (docs: pool, "Uniform arrivals"):

* **uniform arrivals never fault with a key mismatch** (`no_diverge`): when every thread about to
  arrive at barrier `b` carries the key `κ b n` of `b`'s current phase `n` (`ArrUniform`), in every
  reachable configuration;
* **one key per barrier** (`GoodSteps`, `no_diverge_of_good`): the uniformity follows from a
  property of each thread's steps alone, when each thread reaches each barrier at one dynamic
  instance;
* **one key per phase** (`PhSteps`, `no_diverge_of_phSteps`): a barrier reached at several
  instances, in a loop, needs the key of each phase and the count of each thread's arrivals
  against the barrier's phase, which a count per thread that no move reads (`Slots`) and the
  barrier's own counting (`BarAcct`) give (`Pool.Barrier.Uniform.Phase`).

The statements read no memory: they are stated over the barrier objects (`Pool.Barrier.Basic`) and
the pool's answers to the barrier requests (`Cfg.barMove`).

All three exclude rendezvous: the uniformity asks that no thread be about to meet at a rendezvous
(`ArrUniform`), and the per-thread properties admit none (`arrUniform_of_good`'s `hR`, which `B`
must meet, and `PhStatus`). A program whose threads meet at a rendezvous anywhere, before or
between their barrier arrivals, is not covered, whatever its barriers; a rendezvous's own key
agreement (`Rdv.meet`) is not covered either.

**Credits.** Freedom from barrier divergence as a property to prove follows A. Betts, N. Chong,
A. F. Donaldson, S. Qadeer and P. Thomson, "GPUVerify: A Verifier for GPU Kernels", OOPSLA 2012
(docs: credits, "The pool").
-/

namespace FVM.Concurrency

/-! ## Finding barriers

Where a barrier of a configuration is found (`Cfg.bar?`) after the moves that change the
barrier list: none, the replacement of one barrier, a creation. -/

section Bars

variable {σ μ E C R : Type}

/-- The barriers are found in the barrier list alone. -/
theorem Cfg.bar?_of_bars {k k' : Cfg σ μ E C R} (h : k'.bars = k.bars) (b : Tid) :
    k'.bar? b = k.bar? b := by
  simp [Cfg.bar?, h]

/-- Barrier `b` replaced by `o'`, its id: `b` has the new object, the others are as they were. -/
theorem Cfg.bar?_setBar_of {k : Cfg σ μ E C R} {b : Tid} {o o' : Bar} (ho : k.bar? b = some o)
    (hid : o'.id = b) (b' : Tid) :
    (k.setBar o').bar? b' = if b' = b then some o' else k.bar? b' := by
  rw [Cfg.bar?_setBar, hid]
  by_cases h : b' = b
  · subst h; simp [ho]
  · simp [h]

/-- The barriers after a creation: the new one under the creator's next id, which was fresh. -/
theorem Cfg.bar?_create_of {k : Cfg σ μ E C R} {i : Tid} {th : Thr σ μ E C R} {n : Nat}
    {st : Bool} {c : C} {eo : Bool} (hnone : k.bar? th.next = none) (b' : Tid) :
    (k.create i th n st c eo).bar? b' =
      if b' = th.next then some (Bar.mk' th.next n st eo) else k.bar? b' := by
  show (k.bars ++ [Bar.mk' th.next n st eo]).find? (·.id == b') = _
  rw [List.find?_append]
  by_cases hb : b' = th.next
  · subst hb
    have : k.bars.find? (·.id == th.next) = none := hnone
    rw [this, ite_eq_left rfl]; simp [Bar.mk']
  · rw [ite_eq_right hb]
    show _ = k.bars.find? (·.id == b')
    cases k.bars.find? (·.id == b') with
    | some o => rfl
    | none => simp [Bar.mk', Ne.symm hb]

end Bars

/-! ## Uniform arrivals never fault with a key mismatch

A key mismatch (`BarFail.diverge`) is the fault of an arrival whose key differs from one recorded in
its phase. The arrivals of a configuration are **uniform** under `κ` (`ArrUniform`) when every
thread about to arrive at a barrier `b` carries the key `κ b n` of `b`'s current phase `n`, the
same for every thread: what a program whose control flow agrees across a barrier's members gives,
each member reaching the same dynamic instance of the arrival at each phase. The keys recorded at
each barrier are then those of its phase (`KeysOk`), which every move keeps (`keysOk_step`), so no
run, under any schedule, reaches a key mismatch (`no_diverge`). A configuration with no barrier, as
the pool's start, records no key (`KeysOk.of_nil`).

The statements take the uniformity of the arrivals as a hypothesis on every reachable
configuration. The next two sections derive it from properties of each thread's steps. -/

section Uniform

variable {σ μ ε E C R M : Type}

/-- **The keys recorded at each barrier are its phase's** under `κ`. -/
def KeysOk (κ : Tid → Nat → BKey) (k : Cfg σ μ E C R) : Prop :=
  ∀ b o, k.bar? b = some o → ∀ a ∈ o.arrived, a.2.key = κ b o.phase

/-- **The arrivals are uniform** under `κ`: a thread about to arrive at barrier `b`, whatever the
arrival's options, carries the key `κ b n` of `b`'s current phase `n`; and no thread is about to
meet at a rendezvous, whose own key agreement (`Rdv.meet`) this module does not cover. -/
def ArrUniform (κ : Tid → Nat → BKey) (k : Cfg σ μ E C R) : Prop :=
  (∀ i th b key c opt, k.get i = some th → th.status = .blocked (.bar (.arrive b key c opt)) →
    ∀ o, k.bar? b = some o → key = κ b o.phase) ∧
  ∀ i th, k.get i = some th → ∀ r key ms v kd f,
    th.status ≠ .blocked (.bar (.rdv (.meet r key ms v kd f)))

theorem KeysOk.of_bars {κ : Tid → Nat → BKey} {k k' : Cfg σ μ E C R} (h : k'.bars = k.bars)
    (hk : KeysOk κ k) : KeysOk κ k' := by
  intro b o hb
  rw [Cfg.bar?_of_bars h] at hb
  exact hk b o hb

/-- A closed phase has no arrival; an open one keeps its number and its arrivals. -/
theorem Bar.settle_cases (o : Bar) :
    o.settle.arrived = [] ∨ (o.settle.phase = o.phase ∧ o.settle.arrived = o.arrived) := by
  unfold Bar.settle; split
  · exact .inl rfl
  · exact .inr ⟨rfl, rfl⟩

@[simp] theorem Bar.settle_exited (o : Bar) : o.settle.exited = o.exited := by
  unfold Bar.settle; split <;> rfl

/-- Closing a phase never decreases the phase number. -/
theorem Bar.phase_le_settle (o : Bar) : o.phase ≤ o.settle.phase := by
  rcases Bar.settle_phase o with h | h <;> omega

/-- **A barrier full once its phase has settled has no arrival**: the phase has closed. -/
theorem Bar.settle_full {o : Bar} (h : o.settle.full = true) : o.settle.arrived = [] := by
  unfold Bar.settle at h ⊢
  by_cases hf : o.full = true
  · simp [hf]
  · simp only [hf] at h; exact absurd h hf

/-- A barrier updated to `o'` (`Cfg.setBar`) keeps the invariant when `o'`'s keys are its
phase's. -/
theorem KeysOk.setBar {κ : Tid → Nat → BKey} {k : Cfg σ μ E C R} {o' : Bar} (hk : KeysOk κ k)
    (ho : ∀ a ∈ o'.arrived, a.2.key = κ o'.id o'.phase) : KeysOk κ (k.setBar o') := by
  intro b o hb a ha
  rw [Cfg.bar?_setBar] at hb
  split at hb
  · rename_i hbo
    obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.mp hb
    rw [hbo]; exact ho a ha
  · exact hk b o hb a ha

/-- **Every move keeps the recorded keys those of their phase**, when the arrivals are uniform. -/
theorem keysOk_step {p : Prog σ μ ε E C R M} {po : POrc} {κ : Tid → Nat → BKey}
    {k k' : Cfg σ μ E C R} {i : Tid} {l : List (Ev E M)} (hk : KeysOk κ k) (hu : ArrUniform κ k)
    (h : MoveOk p po k i l k') : KeysOk κ k' := by
  cases h.cases with
  | step => exact hk.of_bars rfl
  | join => exact hk.of_bars rfl
  | wake => exact hk.of_bars rfl
  | detach => exact hk.of_bars (Cfg.detachT_bars ..)
  | @bar th r _ _ hth hst hm =>
    cases r with
    | new n s f =>
      simp only [Cfg.barMove, Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at hm
      obtain ⟨-, -, rfl⟩ := hm
      intro b o hb a ha
      simp only [Cfg.bar?, Cfg.create, List.find?_append] at hb
      cases hf : k.bars.find? (·.id == b) with
      | some o₁ =>
        rw [hf] at hb
        cases hb
        exact hk b o (by simpa [Cfg.bar?] using hf) a ha
      | none =>
        rw [hf] at hb
        simp only [Option.none_or, List.find?_cons, List.find?_nil] at hb
        split at hb
        · cases hb; simp [Bar.mk'] at ha
        · cases hb
    | arrive b key c opt =>
      simp only [Cfg.barMove] at hm
      split at hm
      · cases hm
      · rename_i o ho
        split at hm
        · cases hm
        · rename_i o' ha
          simp only [Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at hm
          obtain ⟨-, -, rfl⟩ := hm
          refine (KeysOk.setBar hk ?_).of_bars rfl
          have hkey := hu.1 i th b key c opt hth hst o ho
          rw [Bar.arrive_ok' ha]
          intro a hm'
          rcases Bar.settle_cases (o.record i (opt.arr key)) with h0 | ⟨hp, ha'⟩
          · rw [h0] at hm'; cases hm'
          · rw [hp, Bar.record_phase]
            simp only [Bar.settle_id, Bar.record_id, Cfg.bar?_id ho]
            rw [ha'] at hm'
            rcases Bar.mem_record_arrived hm' with hm' | hm'
            · exact hk b o ho a hm'
            · rw [hm']; exact hkey
    | phase b n c =>
      simp only [Cfg.barMove] at hm
      split at hm
      · cases hm
      · split at hm
        · simp only [Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at hm
          obtain ⟨-, -, rfl⟩ := hm
          exact hk.of_bars rfl
        · split at hm
          · cases hm
          · cases hm
    | test b sel f =>
      simp only [Cfg.barMove] at hm
      split at hm
      · cases hm
      · rename_i o ho
        split at hm
        · cases hm
        simp only [Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at hm
        obtain ⟨-, -, rfl⟩ := hm
        refine (KeysOk.setBar hk ?_).of_bars rfl
        intro a hm'
        rw [Bar.observe_arrived] at hm'
        simp only [Bar.observe_id, Bar.observe_phase, Cfg.bar?_id ho]
        exact hk b o ho a hm'
    | free b c =>
      simp only [Cfg.barMove] at hm
      split at hm
      · cases hm
      · rename_i o ho
        split at hm
        · cases hm
        simp only [Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at hm
        obtain ⟨-, -, rfl⟩ := hm
        refine (KeysOk.setBar hk ?_).of_bars rfl
        intro a hm'
        have h1 := hk b o ho a hm'
        rw [← Cfg.bar?_id ho] at h1
        exact h1
    | drop b kd c =>
      simp only [Cfg.barMove] at hm
      split at hm
      · cases hm
      · rename_i o ho
        split at hm
        · cases hm
        · rename_i o' hd
          simp only [Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at hm
          obtain ⟨-, -, rfl⟩ := hm
          refine (KeysOk.setBar hk ?_).of_bars rfl
          rw [Bar.drop_ok' hd]
          intro a hm'
          rcases Bar.settle_cases (o.recordDrop i) with h0 | ⟨hp, ha'⟩
          · rw [h0] at hm'; cases hm'
          · rw [hp]
            simp only [Bar.settle_id, Bar.recordDrop_id, Bar.recordDrop_phase, Cfg.bar?_id ho]
            rw [ha', Bar.recordDrop_arrived] at hm'; exact hk b o ho a hm'
    | rdv q => exact hk.of_bars (Cfg.rdvMove_bars (q := q) hm)

/-- **No move faults with a key mismatch** from a configuration whose recorded keys are their
phase's and whose arrivals are uniform. -/
theorem no_diverge_move {p : Prog σ μ ε E C R M} {po : POrc} {κ : Tid → Nat → BKey}
    {k k' : Cfg σ μ E C R} {i b : Tid} {l : List (Ev E M)} (hk : KeysOk κ k)
    (hu : ArrUniform κ k) (he : MoveFault p po k i l (.bar b .diverge) k') : False := by
  obtain ⟨th, r, hth, hst, hm, -, -⟩ := MoveFault.bar he
  cases r with
  | new n s f => simp [Cfg.barMove] at hm
  | arrive b' key c opt =>
    simp only [Cfg.barMove] at hm
    split at hm
    · simp at hm
    · rename_i o ho
      split at hm
      · rename_i why hw
        simp only [Option.some.injEq, T.ret.injEq, Prod.mk.injEq, Except.error.injEq,
          Fault.bar.injEq] at hm
        obtain ⟨-, ⟨-, rfl⟩, -⟩ := hm
        have hkey := hu.1 i th b' key c opt hth hst o ho
        have hany : o.arrived.any (·.2.key != key) = false := by
          simp only [List.any_eq_false, bne_iff_ne, ne_eq, Decidable.not_not]
          intro a ha; rw [hk b' o ho a ha, hkey]
        unfold Bar.arrive at hw
        simp only [hany, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at hw
        (repeat' split at hw) <;> cases hw
      · simp at hm
  | phase b' n c =>
    simp only [Cfg.barMove] at hm
    split at hm
    · cases hm
    · split at hm
      · simp at hm
      · split at hm
        · simp at hm
        · cases hm
  | test b' sel f =>
    simp only [Cfg.barMove] at hm
    split at hm
    · simp at hm
    · split at hm <;> simp at hm
  | free b' c =>
    simp only [Cfg.barMove] at hm
    split at hm
    · simp at hm
    · split at hm <;> simp at hm
  | drop b' kd c =>
    simp only [Cfg.barMove] at hm
    split at hm
    · simp at hm
    · rename_i o ho
      split at hm
      · rename_i why hw
        simp only [Option.some.injEq, T.ret.injEq, Prod.mk.injEq, Except.error.injEq,
          Fault.bar.injEq] at hm
        obtain ⟨-, ⟨-, rfl⟩, -⟩ := hm
        unfold Bar.drop at hw
        (repeat' split at hw) <;> cases hw
      · simp at hm
  | rdv q =>
    cases q with
    | meet r key ms v kd f => exact hu.2 i th hth r key ms v kd f hst
    | quit r kd c =>
      simp only [Cfg.barMove, Cfg.rdvMove] at hm
      split at hm
      · simp at hm
      · split at hm
        · rename_i why hw
          simp only [Option.some.injEq, T.ret.injEq, Prod.mk.injEq, Except.error.injEq,
            Fault.bar.injEq] at hm
          obtain ⟨-, ⟨-, rfl⟩, -⟩ := hm
          unfold Rdv.quit at hw
          split at hw
          · cases hw
          · split at hw <;> cases hw
        · simp at hm
    | _ => simp only [Cfg.barMove, Cfg.rdvMove] at hm; (repeat' split at hm) <;> simp at hm

/-- **The recorded keys stay their phase's in every reachable configuration**, from one where
they are, while the arrivals stay uniform. -/
theorem keysOk_reach {p : Prog σ μ ε E C R M} {po : POrc} {κ : Tid → Nat → BKey}
    {k₀ k : Cfg σ μ E C R} {l : List (Ev E M)} (h₀ : KeysOk κ k₀)
    (hu : ∀ l k, Reach p po k₀ l k → ArrUniform κ k) (hr : Reach p po k₀ l k) : KeysOk κ k := by
  induction hr with
  | refl => exact h₀
  | @tail _ _ _ _ _ hr' hs ih => exact keysOk_step ih (hu _ _ hr') hs

/-- **Uniform arrivals never fault with a key mismatch**: from a configuration whose recorded keys
are their phase's, if every reachable configuration's arrivals are uniform under `κ`, no move of
any reachable configuration faults with a key mismatch (`BarFail.diverge`), under any schedule. -/
theorem no_diverge {p : Prog σ μ ε E C R M} {po : POrc} {κ : Tid → Nat → BKey}
    {k₀ k k' : Cfg σ μ E C R} {l l' : List (Ev E M)} {i b : Tid} (h₀ : KeysOk κ k₀)
    (hu : ∀ l k, Reach p po k₀ l k → ArrUniform κ k) (hr : Reach p po k₀ l k)
    (he : MoveFault p po k i l' (.bar b .diverge) k') : False :=
  no_diverge_move (keysOk_reach h₀ hu hr) (hu _ _ hr) he

/-- A configuration with no barrier records no key. -/
theorem KeysOk.of_nil {κ : Tid → Nat → BKey} {k : Cfg σ μ E C R} (h : k.bars = []) :
    KeysOk κ k := by
  intro b o hb
  simp [Cfg.bar?, h] at hb

end Uniform

/-! ## Uniform arrivals from the threads' steps

`no_diverge` takes the uniformity of the arrivals (`ArrUniform`) on every reachable configuration,
a property of the interleavings. It follows from a property of each thread's step alone
(`GoodSteps`): a predicate `G` on the controls a thread may resume at and a predicate `B` on its
barrier requests and waits, such that every step from a control in `G` ends at controls in `G` and
requests in `B` (`GoodNext`), and the pool's answers to the requests in `B` resume at controls in
`G` (`GoodBar`). Then every reachable configuration has its threads' statuses in `G` and `B`
(`goodCfg_reach`), and if every arrival `B` admits at barrier `b` carries one key `K b`, its
arrivals are uniform under `K` at every phase (`arrUniform_of_good`), so no run faults with a key
mismatch (`no_diverge_of_good`). A `B` that admits no barrier request makes the arrivals uniform
under any key function (`arrUniform_of_noBar`).

The key does not depend on the phase: each thread reaches barrier `b` at one dynamic instance
only. A program whose threads reach a barrier at several instances (a loop around the arrival)
needs the key of each phase, `κ b n`, and with it the count of each thread's arrivals against the
barrier's phase: that a thread's `n`-th arrival is at phase `n` holds only because every member
arrives once per phase, a property of the members together, not of one thread's steps. The next
section makes it, with a count per thread that no move reads (`PhSteps`,
`arrUniform_of_phSteps`). -/

section Good

variable {σ μ ε E C R M : Type}

/-- **A thread status whose controls satisfy `G`** and whose barrier request or wait satisfies
`B`: the control it runs at, every control a join may resume at, the control a condition or a
detach resumes at. -/
def GoodStatus (G : C → Prop) (B : BarReq C → Prop) : Status μ C R → Prop
  | .run c => G c
  | .done _ => True
  | .blocked (.join _ f) => ∀ r, G (f r)
  | .blocked (.cond _ c) => G c
  | .blocked (.bar q) => B q
  | .blocked (.detach _ c) => G c

/-- **A step's end whose controls satisfy `G`** and whose barrier request satisfies `B`: the
control it goes on at; a spawned thread's first control and every control its parent may resume
at; a block's (`GoodStatus`). -/
def GoodNext (G : C → Prop) (B : BarReq C → Prop) : Next σ μ C R → Prop
  | .cont c => G c
  | .done _ => True
  | .spawn c₀ _ k _ => G c₀ ∧ ∀ n, G (k n)
  | .block w => GoodStatus (μ := μ) (R := R) G B (.blocked w)

/-- **`B` is closed under the pool's answers to barrier requests** (`Cfg.barMove`): a creation
resumes at a control in `G` whatever the new barrier's id, an arrival that waits waits for its
phase in `B` and one that does not resumes at a control in `G`, and the leave of a phase and a
drop resume at controls in `G`, and a test at a control in `G` whatever its answer, and a free at
a control in `G`. Likewise at a
rendezvous (`Cfg.rdvMove`): a creation resumes in
`G` whatever the id, a meet waits for its meeting in `B`, the leave of a meeting resumes in `G`
whatever it gathered, and a quit resumes in `G`. -/
def GoodBar (G : C → Prop) (B : BarReq C → Prop) : Prop :=
  ∀ q, B q → match q with
    | .new _ _ f _ => ∀ b, G (f b)
    | .arrive b _ c opt => if opt.wait then ∀ n, B (.phase b n c) else G c
    | .phase _ _ c => G c
    | .drop _ _ c => G c
    | .test _ _ f => ∀ a, G (f a)
    | .free _ c => G c
    | .rdv (.new _ f _) => ∀ r, G (f r)
    | .rdv (.meet r _ _ v _ f) => ∀ n, B (.rdv (.gathered r n v f))
    | .rdv (.gathered _ _ _ f) => ∀ g, G (f g)
    | .rdv (.quit _ _ c) => G c

/-- **Every thread's status is in `G` and `B`.** -/
def GoodCfg (G : C → Prop) (B : BarReq C → Prop) (k : Cfg σ μ E C R) : Prop :=
  ∀ th ∈ k.thr, GoodStatus G B th.status

/-- **Every step from a control in `G` ends in `G` and `B`** (`GoodNext`), whatever the thread,
its oracle and its state: a property of the program's step function, which does not mention the
other threads. -/
def GoodSteps (p : Prog σ μ ε E C R M) (G : C → Prop) (B : BarReq C → Prop) : Prop :=
  ∀ i c o s l nx s', G c → (p.step i c).run o s = .ret l (.ok nx, s') → GoodNext (μ := μ) G B nx

theorem GoodNext.status {G : C → Prop} {B : BarReq C → Prop} {nx : Next σ μ C R}
    (h : GoodNext G B nx) (n : Tid) : GoodStatus (μ := μ) (R := R) G B (nx.status n) := by
  cases nx with
  | cont c => exact h
  | done r => trivial
  | spawn c₀ s₀ k => exact h.2 n
  | block w => exact h

theorem GoodCfg.of_thr {G : C → Prop} {B : BarReq C → Prop} {k k' : Cfg σ μ E C R}
    (h : k'.thr = k.thr) (hk : GoodCfg G B k) : GoodCfg G B k' := by
  intro th hth; rw [h] at hth; exact hk th hth

theorem GoodCfg.upd {G : C → Prop} {B : BarReq C → Prop} {k : Cfg σ μ E C R} {t : Tid}
    {th : Thr σ μ E C R} (hk : GoodCfg G B k) (h : GoodStatus G B th.status) :
    GoodCfg G B (k.upd t th) := by
  intro u hu
  simp only [Cfg.upd, List.mem_map] at hu
  obtain ⟨v, hv, rfl⟩ := hu
  split
  · exact h
  · exact hk v hv

theorem GoodCfg.status {G : C → Prop} {B : BarReq C → Prop} {k : Cfg σ μ E C R} {i : Tid}
    {th : Thr σ μ E C R} (hk : GoodCfg G B k) (hth : k.get i = some th) :
    GoodStatus G B th.status :=
  hk th (Cfg.get_mem hth)

/-- The pool's start: one thread, at a control in `G`. -/
theorem GoodCfg.init {G : C → Prop} {B : BarReq C → Prop} {m : μ} {s₀ : σ} {c₀ : C}
    (h : G c₀) : GoodCfg (R := R) (E := E) G B (Cfg.init m s₀ c₀) := by
  intro th hth
  simp only [Cfg.init, List.mem_singleton] at hth
  subst hth; exact h

/-- **Every move keeps the statuses in `G` and `B`.** -/
theorem GoodCfg.step {G : C → Prop} {B : BarReq C → Prop} {p : Prog σ μ ε E C R M} {po : POrc}
    {k k' : Cfg σ μ E C R} {i : Tid} {l : List (Ev E M)} (hB : GoodBar G B)
    (hp : GoodSteps p G B) (hk : GoodCfg G B k) (h : MoveOk p po k i l k') : GoodCfg G B k' := by
  cases h.cases with
  | @step th c l₁ nx s' hth hst hrun _ =>
    have hc : G c := by have := hk.status hth; rw [hst] at this; exact this
    have hnx := hp i c _ _ _ _ _ hc hrun
    intro u hu
    rcases List.mem_append.mp hu with hu | hu
    · refine GoodCfg.upd hk ?_ u hu
      exact hnx.status _
    · cases nx with
      | spawn c₀ s₀ f =>
        simp only [Next.child, List.mem_singleton] at hu
        subst hu; exact hnx.1
      | _ => simp [Next.child] at hu
  | @join th u t f r hth hst hu _ _ =>
    have hf : ∀ r, G (f r) := by have := hk.status hth; rw [hst] at this; exact this
    refine GoodCfg.upd (GoodCfg.upd hk ?_) (hf r)
    exact hk u (Cfg.get_mem hu)
  | @wake th q c hth hst _ =>
    have hc : G c := by have := hk.status hth; rw [hst] at this; exact this
    exact GoodCfg.upd hk hc
  | @detach th u t c hth hst hu _ _ =>
    have hc : G c := by have := hk.status hth; rw [hst] at this; exact this
    unfold Cfg.detachT
    split
    · exact GoodCfg.upd hk hc
    · exact GoodCfg.upd (GoodCfg.upd hk (hk u (Cfg.get_mem hu))) hc
  | @bar th r _ _ hth hst hm =>
    have hr : B r := by have := hk.status hth; rw [hst] at this; exact this
    have hb := hB r hr
    cases r with
    | new n s f =>
      simp only [Cfg.barMove, Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at hm
      obtain ⟨-, -, rfl⟩ := hm
      exact GoodCfg.of_thr
        (k := k.upd i { th with kids := th.kids + 1, status := .run (f th.next) })
        rfl (GoodCfg.upd hk (hb th.next))
    | arrive b key c opt =>
      simp only [Cfg.barMove] at hm
      split at hm
      · cases hm
      · rename_i o ho
        split at hm
        · cases hm
        · simp only [Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at hm
          obtain ⟨-, -, rfl⟩ := hm
          refine GoodCfg.upd (GoodCfg.of_thr (Cfg.setBar_thr _ _) hk) ?_
          cases hw : opt.wait
          · rw [ArrOpt.after_go hw]; simp only [hw, Bool.false_eq_true, ↓reduceIte] at hb
            exact hb
          · rw [ArrOpt.after_wait hw]; simp only [hw, ↓reduceIte] at hb; exact hb o.phase
    | phase b n c =>
      simp only [Cfg.barMove] at hm
      split at hm
      · cases hm
      · split at hm
        · simp only [Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at hm
          obtain ⟨-, -, rfl⟩ := hm
          exact GoodCfg.upd hk hb
        · split at hm <;> cases hm
    | test b sel f =>
      simp only [Cfg.barMove] at hm
      split at hm
      · cases hm
      · split at hm
        · cases hm
        simp only [Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at hm
        obtain ⟨-, -, rfl⟩ := hm
        exact GoodCfg.upd (GoodCfg.of_thr (Cfg.setBar_thr _ _) hk) (hb _)
    | free b c =>
      simp only [Cfg.barMove] at hm
      split at hm
      · cases hm
      · split at hm
        · cases hm
        simp only [Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at hm
        obtain ⟨-, -, rfl⟩ := hm
        exact GoodCfg.upd (GoodCfg.of_thr (Cfg.setBar_thr _ _) hk) hb
    | drop b kd c =>
      simp only [Cfg.barMove] at hm
      split at hm
      · cases hm
      · split at hm
        · cases hm
        · simp only [Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at hm
          obtain ⟨-, -, rfl⟩ := hm
          exact GoodCfg.upd (GoodCfg.of_thr (Cfg.setBar_thr _ _) hk) hb
    | rdv q =>
      cases q with
      | new s f eo =>
        simp only [Cfg.barMove, Cfg.rdvMove, Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at hm
        obtain ⟨-, -, rfl⟩ := hm
        exact GoodCfg.of_thr
          (k := k.upd i { th with kids := th.kids + 1, status := .run (f th.next) })
          rfl (GoodCfg.upd hk (hb th.next))
      | meet r key ms v kd f =>
        simp only [Cfg.barMove, Cfg.rdvMove] at hm
        split at hm
        · cases hm
        · split at hm
          · cases hm
          · simp only [Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at hm
            obtain ⟨-, -, rfl⟩ := hm
            exact GoodCfg.upd (GoodCfg.of_thr (Cfg.setRdv_thr _ _) hk) (hb _)
      | gathered r n _ f =>
        simp only [Cfg.barMove, Cfg.rdvMove] at hm
        split at hm
        · cases hm
        · split at hm
          · simp only [Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at hm
            obtain ⟨-, -, rfl⟩ := hm
            exact GoodCfg.upd hk (hb _)
          · split at hm <;> cases hm
      | quit r kd c =>
        simp only [Cfg.barMove, Cfg.rdvMove] at hm
        split at hm
        · cases hm
        · split at hm
          · cases hm
          · simp only [Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at hm
            obtain ⟨-, -, rfl⟩ := hm
            exact GoodCfg.upd (GoodCfg.of_thr (Cfg.setRdv_thr _ _) hk) hb

/-- **Every reachable configuration has its statuses in `G` and `B`**, from one that has. -/
theorem goodCfg_reach {G : C → Prop} {B : BarReq C → Prop} {p : Prog σ μ ε E C R M} {po : POrc}
    {k₀ k : Cfg σ μ E C R} {l : List (Ev E M)} (hB : GoodBar G B) (hp : GoodSteps p G B)
    (h₀ : GoodCfg G B k₀) (hr : Reach p po k₀ l k) : GoodCfg G B k := by
  induction hr with
  | refl => exact h₀
  | tail _ hs ih => exact GoodCfg.step hB hp ih hs

/-- **Statuses in `G` and `B` have uniform arrivals** when every arrival `B` admits at barrier `b`
carries the key `K b`, and `B` admits no meet at a rendezvous: under `κ b n = K b`, whatever the
phase. -/
theorem arrUniform_of_good {G : C → Prop} {B : BarReq C → Prop} {K : Tid → BKey}
    {k : Cfg σ μ E C R} (hK : ∀ b key c opt, B (.arrive b key c opt) → key = K b)
    (hR : ∀ r key ms v kd f, ¬ B (.rdv (.meet r key ms v kd f)))
    (hk : GoodCfg G B k) : ArrUniform (fun b _ => K b) k := by
  refine ⟨fun i th b key c opt hth hst _ _ => ?_, fun i th hth r key ms v kd f hst => ?_⟩
  · have := hk.status hth
    rw [hst] at this
    exact hK b key c opt this
  · have := hk.status hth
    rw [hst] at this
    exact hR r key ms v kd f this

/-- **A program whose steps keep `G` and `B`, whose arrivals carry one key per barrier and which
makes no meet at a rendezvous, never faults with a key mismatch**: from a configuration in `G` and
`B` whose recorded keys are those keys, no move of any reachable configuration faults with a key
mismatch, under any schedule (`no_diverge`, its uniformity discharged by `goodCfg_reach` and
`arrUniform_of_good`). -/
theorem no_diverge_of_good {G : C → Prop} {B : BarReq C → Prop} {K : Tid → BKey}
    {p : Prog σ μ ε E C R M} {po : POrc} {k₀ k k' : Cfg σ μ E C R} {l l' : List (Ev E M)}
    {i b : Tid} (hB : GoodBar G B) (hp : GoodSteps p G B)
    (hK : ∀ b key c opt, B (.arrive b key c opt) → key = K b)
    (hR : ∀ r key ms v kd f, ¬ B (.rdv (.meet r key ms v kd f))) (h₀ : GoodCfg G B k₀)
    (hk₀ : KeysOk (fun b _ => K b) k₀) (hr : Reach p po k₀ l k)
    (he : MoveFault p po k i l' (.bar b .diverge) k') : False :=
  no_diverge hk₀ (fun _ _ h => arrUniform_of_good hK hR (goodCfg_reach hB hp h₀ h)) hr he

/-- **Statuses with no barrier request or wait have uniform arrivals**, under any `κ`: no thread
is about to arrive. -/
theorem arrUniform_of_noBar {G : C → Prop} {κ : Tid → Nat → BKey} {k : Cfg σ μ E C R}
    (hk : GoodCfg G (fun _ => False) k) : ArrUniform κ k := by
  refine ⟨fun i th b key c opt hth hst _ _ => ?_, fun i th hth r key ms v kd f hst => ?_⟩ <;>
  · have := hk.status hth
    rw [hst] at this
    exact this.elim

end Good

end FVM.Concurrency
