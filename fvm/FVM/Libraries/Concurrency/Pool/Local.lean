import FVM.Libraries.Concurrency.Pool.Commute

/-!
# A move reads and changes only the threads it touches

The bookkeeping of configurations that the closures of `Pool.Blind` and `Pool.Keyed` read, for any
program (docs: pool, "Blind programs"). The memory itself is never compared: two language
states are equal up to the memory when setting any memory in both gives the same state
(`Prog.SEq`), two thread entries when they are equal but for that (`Thr.Eqv`), two step ends when
they are equal but for a spawned child's state's memory (`Next.Eqv`, `Prog.REqv`), and two
configurations agree on an id when its thread entries, its barrier objects and its rendezvous
objects agree (`Cfg.Agrees`).

A move of thread `i` that emits `l` touches `i` and the threads its events are about (`Touches`,
`Pool.Commute`; `touches_self`, `touches_named`, `touches_global`). It leaves the threads and the
barriers it does not touch as they were (`move_frame`, `move_frame_bar`), and the memory as it was,
unless it is a step whose answer sets it (`move_mem`). Whether a thread can move, whether two joins
of a thread are pending, and whether the pool is stuck, depend only on the threads, the barriers
and the rendezvous objects (`Cfg.live_congr`, `Cfg.joinPending_agrees`, `Cfg.stuck_congr`).
So from two configurations that agree on the threads a move touches, a thread whose steps agree
there makes the same move, to configurations that agree there again (`move_local_of`; the answer to
a step, `Cfg.answer_local`; a barrier move, `Cfg.barMove_local`). A blind program's steps agree so
(`move_local`, `Pool.Blind`), and so do those of a program that reads the memory at the keys its
events name (`Pool.Keyed`).
-/

namespace FVM.Concurrency

open FVM FVM.Memory

variable {σ μ ε E C R M : Type}

/-! ## Equal up to the memory -/

/-- **Two language states equal but for their memory component**, which the pool does not read
(`Cfg.stateOf` puts the shared memory there). -/
def Prog.SEq (p : Prog σ μ ε E C R M) (s s' : σ) : Prop := ∀ m, p.L.set m s = p.L.set m s'

theorem Prog.SEq.refl (p : Prog σ μ ε E C R M) (s : σ) : p.SEq s s := fun _ => rfl

theorem Prog.SEq.symm {p : Prog σ μ ε E C R M} {s s' : σ} (h : p.SEq s s') : p.SEq s' s :=
  fun m => (h m).symm

theorem Prog.SEq.trans {p : Prog σ μ ε E C R M} {s₁ s₂ s₃ : σ} (h₁ : p.SEq s₁ s₂)
    (h₂ : p.SEq s₂ s₃) : p.SEq s₁ s₃ := fun m => (h₁ m).trans (h₂ m)

/-- A state with its memory component replaced is equal to it but for its memory. -/
theorem Prog.SEq.set (p : Prog σ μ ε E C R M) (m : μ) (s : σ) : p.SEq s (p.L.set m s) :=
  fun m' => (p.L.set_set m m' s).symm

/-- **Two entries of a thread equal but for the memory component of their language states.** -/
structure Thr.Eqv (p : Prog σ μ ε E C R M) (th th' : Thr σ μ E C R) : Prop where
  /-- the same id -/
  id : th.id = th'.id
  /-- language states equal but for their memory -/
  st : p.SEq th.st th'.st
  /-- the same status -/
  status : th.status = th'.status
  /-- the same history -/
  hist : th.hist = th'.hist
  /-- joined alike -/
  joined : th.joined = th'.joined
  /-- detached alike -/
  detached : th.detached = th'.detached
  /-- the same number of children -/
  kids : th.kids = th'.kids

theorem Thr.Eqv.refl (p : Prog σ μ ε E C R M) (th : Thr σ μ E C R) : Thr.Eqv p th th :=
  ⟨rfl, Prog.SEq.refl p _, rfl, rfl, rfl, rfl, rfl⟩

theorem Thr.Eqv.symm {p : Prog σ μ ε E C R M} {th th' : Thr σ μ E C R} (h : Thr.Eqv p th th') :
    Thr.Eqv p th' th :=
  ⟨h.id.symm, h.st.symm, h.status.symm, h.hist.symm, h.joined.symm, h.detached.symm,
    h.kids.symm⟩

theorem Thr.Eqv.trans {p : Prog σ μ ε E C R M} {th₁ th₂ th₃ : Thr σ μ E C R}
    (h₁ : Thr.Eqv p th₁ th₂) (h₂ : Thr.Eqv p th₂ th₃) : Thr.Eqv p th₁ th₃ :=
  ⟨h₁.id.trans h₂.id, h₁.st.trans h₂.st, h₁.status.trans h₂.status, h₁.hist.trans h₂.hist,
    h₁.joined.trans h₂.joined, h₁.detached.trans h₂.detached, h₁.kids.trans h₂.kids⟩

theorem Thr.Eqv.next {p : Prog σ μ ε E C R M} {th th' : Thr σ μ E C R} (h : Thr.Eqv p th th') :
    th.next = th'.next := by
  simp [Thr.next, h.id, h.kids]

/-- Two optional entries, both absent or equal but for their language states' memory. -/
abbrev Thr.OEqv (p : Prog σ μ ε E C R M) : Option (Thr σ μ E C R) → Option (Thr σ μ E C R) → Prop :=
  Option.Rel (Thr.Eqv p)

theorem Thr.OEqv.refl (p : Prog σ μ ε E C R M) : ∀ o : Option (Thr σ μ E C R), Thr.OEqv p o o
  | none => .none
  | some th => .some (Thr.Eqv.refl p th)

theorem Thr.OEqv.symm {p : Prog σ μ ε E C R M} {o o' : Option (Thr σ μ E C R)}
    (h : Thr.OEqv p o o') : Thr.OEqv p o' o := by
  cases h with
  | none => exact .none
  | some h => exact .some h.symm

theorem Thr.OEqv.trans {p : Prog σ μ ε E C R M} {o₁ o₂ o₃ : Option (Thr σ μ E C R)}
    (h₁ : Thr.OEqv p o₁ o₂) (h₂ : Thr.OEqv p o₂ o₃) : Thr.OEqv p o₁ o₃ := by
  cases h₁ with
  | none => exact h₂
  | some h₁ => cases h₂ with
    | some h₂ => exact .some (h₁.trans h₂)

theorem Thr.OEqv.or {p : Prog σ μ ε E C R M} {a a' b b' : Option (Thr σ μ E C R)}
    (ha : Thr.OEqv p a a') (hb : Thr.OEqv p b b') : Thr.OEqv p (a.or b) (a'.or b') := by
  cases ha with
  | none => exact hb
  | some h => exact .some h

/-- **Two configurations agree on `t`**: `t`'s thread entries are equal but for their language
states' memory, `t`'s barrier objects are equal, and so are its rendezvous objects. Along a run
from the start's configuration,
under truncation or arbitrary continuation, an id names a thread or a barrier, not both
(`PostUB.Reach.get_none_of_bar`, `Cfg.BarIdsOk`: `Thr.next` numbers a thread's spawns and barrier
creations together); a configuration in general may have both. -/
def Cfg.Agrees (p : Prog σ μ ε E C R M) (k k' : Cfg σ μ E C R) (t : Tid) : Prop :=
  Thr.OEqv p (k.get t) (k'.get t) ∧ k.bar? t = k'.bar? t ∧ k.rdv? t = k'.rdv? t

theorem Cfg.Agrees.refl (p : Prog σ μ ε E C R M) (k : Cfg σ μ E C R) (t : Tid) :
    Cfg.Agrees p k k t := ⟨Thr.OEqv.refl p _, rfl, rfl⟩

theorem Cfg.Agrees.symm {p : Prog σ μ ε E C R M} {k k' : Cfg σ μ E C R} {t : Tid}
    (h : Cfg.Agrees p k k' t) : Cfg.Agrees p k' k t := ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩

theorem Cfg.Agrees.trans {p : Prog σ μ ε E C R M} {k₁ k₂ k₃ : Cfg σ μ E C R} {t : Tid}
    (h₁ : Cfg.Agrees p k₁ k₂ t) (h₂ : Cfg.Agrees p k₂ k₃ t) : Cfg.Agrees p k₁ k₃ t :=
  ⟨h₁.1.trans h₂.1, h₁.2.1.trans h₂.2.1, h₁.2.2.trans h₂.2.2⟩

/-- **Two ends of a step equal but for the memory of a spawned child's starting state.** -/
inductive Next.Eqv (p : Prog σ μ ε E C R M) : Next σ μ C R → Next σ μ C R → Prop where
  /-- the same control -/
  | cont (c : C) : Next.Eqv p (.cont c) (.cont c)
  /-- the same result -/
  | done (r : R) : Next.Eqv p (.done r) (.done r)
  /-- the same child, continuation and kind, the child's starting states equal but for their
  memory -/
  | spawn (c₀ : C) {s₀ s₀' : σ} (k : Tid → C) {kd : DropKind} : p.SEq s₀ s₀' →
      Next.Eqv p (.spawn c₀ s₀ k kd) (.spawn c₀ s₀' k kd)
  /-- the same wait -/
  | block (w : Wait μ C R) : Next.Eqv p (.block w) (.block w)

theorem Next.Eqv.refl (p : Prog σ μ ε E C R M) : ∀ nx : Next σ μ C R, Next.Eqv p nx nx
  | .cont c => .cont c
  | .done r => .done r
  | .spawn c₀ s₀ k _ => .spawn c₀ k (Prog.SEq.refl p s₀)
  | .block w => .block w

theorem Next.Eqv.fault {p : Prog σ μ ε E C R M} {nx nx' : Next σ μ C R} (h : Next.Eqv p nx nx')
    (i : Tid) : nx'.fault (ε := ε) i = nx.fault i := by
  cases h <;> rfl

theorem Next.Eqv.evs {p : Prog σ μ ε E C R M} {nx nx' : Next σ μ C R} (h : Next.Eqv p nx nx')
    (i n : Tid) : (nx'.evs i n : List (Ev E M)) = nx.evs i n := by
  cases h <;> rfl

theorem Next.Eqv.status {p : Prog σ μ ε E C R M} {nx nx' : Next σ μ C R} (h : Next.Eqv p nx nx')
    (n : Tid) : nx'.status n = nx.status n := by
  cases h <;> rfl

theorem Next.Eqv.kids {p : Prog σ μ ε E C R M} {nx nx' : Next σ μ C R} (h : Next.Eqv p nx nx')
    (n : Nat) : nx'.kids n = nx.kids n := by
  cases h <;> rfl

theorem Next.Eqv.child {p : Prog σ μ ε E C R M} {nx nx' : Next σ μ C R} (h : Next.Eqv p nx nx')
    (n t : Tid) :
    Thr.OEqv p ((nx.child (E := E) n).find? (·.id == t))
      ((nx'.child (E := E) n).find? (·.id == t)) := by
  cases h with
  | spawn c₀ k hs =>
    simp only [Next.child, List.find?_cons, List.find?_nil]
    split
    · exact .some ⟨rfl, hs, rfl, rfl, rfl, rfl, rfl⟩
    · exact .none
  | _ => exact .none

/-- **Two results of a step equal but for memory**: the same error, or ends equal but for memory. -/
inductive Prog.REqv (p : Prog σ μ ε E C R M) : Except ε (Next σ μ C R) → Except ε (Next σ μ C R) →
    Prop where
  /-- the same error -/
  | error (e : ε) : p.REqv (.error e) (.error e)
  /-- ends equal but for memory -/
  | ok {nx nx' : Next σ μ C R} : Next.Eqv p nx nx' → p.REqv (.ok nx) (.ok nx')

theorem Prog.REqv.refl (p : Prog σ μ ε E C R M) : ∀ r : Except ε (Next σ μ C R), p.REqv r r
  | .error e => .error e
  | .ok nx => .ok (Next.Eqv.refl p nx)

/-! ## Looking threads up after a move -/

/-- A move of `i` touches `i`. -/
theorem touches_self (i : Tid) (l : List (Ev E M)) : Touches i l i := .inl rfl

/-- A move that emits `(i, spawn t)` or `(i, join t)` touches `t`. -/
theorem touches_named {i t : Tid} {l : List (Ev E M)} {pe : PoolEv E M} (h : (i, pe) ∈ l)
    (ht : pe.named? = some t) : Touches i l t :=
  .inr ⟨(i, pe), h, about_of_mem (by simp [threadsOf, ht])⟩

/-- A move that emits a global event (the fault of a stuck pool, or of a join while another join
of its thread is pending) touches every thread and barrier. -/
theorem touches_global {i t : Tid} {l : List (Ev E M)} {pe : PoolEv E M} (h : (i, pe) ∈ l)
    (hg : pe.global = true) : Touches i l t :=
  .inr ⟨(i, pe), h, about_iff_mem.mpr (.inr hg)⟩

/-- **The answer to a step leaves the threads it does not touch as they were.** -/
theorem Cfg.answer_frame {p : Prog σ μ ε E C R M} {k k₁ : Cfg σ μ E C R} {i : Tid}
    {th : Thr σ μ E C R} (hth : k.get i = some th) {l₀ : List E} {x : Except ε (Next σ μ C R) × σ}
    {l : List (Ev E M)} {res : Except (Fault ε) Unit} (h : k.answer p i th l₀ x = .ret l (res, k₁))
    (t : Tid) (ht : ¬ Touches i l t) : k₁.get t = k.get t := by
  have hti : t ≠ i := fun h => ht (h ▸ touches_self i l)
  obtain ⟨r, s₁⟩ := x
  cases r with
  | error e =>
    simp only [Cfg.answer, T.ret.injEq, Prod.mk.injEq] at h
    obtain ⟨-, -, rfl⟩ := h
    simp [Cfg.get_save p k hth, hti]
  | ok nx =>
    simp only [Cfg.answer] at h
    split at h
    · simp only [T.ret.injEq, Prod.mk.injEq] at h
      obtain ⟨-, -, rfl⟩ := h
      simp [Cfg.get_save p k hth, hti]
    · simp only [T.ret.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, -, rfl⟩ := h
      rw [Cfg.get_after p k hth]; simp only [hti, ↓reduceIte]
      cases hc : (nx.child (E := E) th.next).find? (·.id == t) with
      | none => simp
      | some u =>
        obtain ⟨rfl, hu⟩ := Next.find?_child hc
        cases nx with
        | spawn c₀ s₀ kk kd =>
          exact absurd (touches_named (pe := .spawn th.next kd)
            (List.mem_append_right _ (List.mem_singleton_self _)) rfl) ht
        | _ => simp [Next.child] at hu

/-- **The answer to a step depends only on the threads it touches**: from a configuration whose
entries there are equal but for memory, a step that ends alike, in a state equal but for memory,
with the same memory events, is answered with the same events and fault, in a configuration whose
entries there are equal but for memory. -/
theorem Cfg.answer_local_get {p : Prog σ μ ε E C R M} {k k' k₁ : Cfg σ μ E C R} {i : Tid}
    {th th' : Thr σ μ E C R} (hth : k.get i = some th) (hth' : k'.get i = some th')
    (he : Thr.Eqv p th th') {l₀ : List E} {r r' : Except ε (Next σ μ C R)} {s₁ s₁' : σ}
    (hr : p.REqv r r') (hs : p.SEq s₁ s₁')
    (hx : p.ext k.mem (p.L.get s₁) = p.ext k'.mem (p.L.get s₁'))
    {l : List (Ev E M)} {res : Except (Fault ε) Unit}
    (h : k.answer p i th l₀ (r, s₁) = .ret l (res, k₁))
    (hag : ∀ t, Touches i l t → Thr.OEqv p (k.get t) (k'.get t)) :
    ∃ k₁', k'.answer p i th' l₀ (r', s₁') = .ret l (res, k₁') ∧
      ∀ t, Touches i l t → Thr.OEqv p (k₁.get t) (k₁'.get t) := by
  have htm : (tagMem p i k'.mem (p.L.get s₁') : List (Ev E M)) = tagMem p i k.mem (p.L.get s₁) := by
    simp [tagMem, hx]
  -- the configuration a fault keeps: the thread's entry saved
  have saved : ∀ (t : Tid), Touches i l t →
      Thr.OEqv p ((k.save p i th l₀ s₁ th.status).get t)
        ((k'.save p i th' l₀ s₁' th'.status).get t) := by
    intro t ht
    rw [Cfg.get_save p k hth, Cfg.get_save p k' hth']
    split
    · exact .some ⟨he.id, hs, he.status, by rw [he.hist], he.joined, he.detached, he.kids⟩
    · exact hag t ht
  cases hr with
  | error e =>
    simp only [Cfg.answer, T.ret.injEq, Prod.mk.injEq] at h ⊢
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨_, ⟨by rw [htm], rfl, rfl⟩, saved⟩
  | @ok nx nx' hn =>
    simp only [Cfg.answer, hn.fault i] at h ⊢
    split at h
    · rename_i f hf
      simp only [T.ret.injEq, Prod.mk.injEq] at h ⊢
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact ⟨_, ⟨by rw [htm], rfl, rfl⟩, saved⟩
    · rename_i hf
      simp only [T.ret.injEq, Prod.mk.injEq] at h ⊢
      obtain ⟨rfl, rfl, rfl⟩ := h
      refine ⟨_, ⟨by rw [htm, hn.evs, he.next], rfl, rfl⟩, fun t ht => ?_⟩
      rw [Cfg.get_after p k hth, Cfg.get_after p k' hth']
      split
      · exact .some ⟨he.id, hs, by rw [hn.status, he.next], by rw [he.hist], he.joined,
          he.detached, by rw [hn.kids, he.kids]⟩
      · rw [← he.next]; exact (hag t ht).or (hn.child _ t)

/-- **The answer to a step depends only on the threads and objects it touches** (`Cfg.Agrees`):
`Cfg.answer_local_get`, the barriers and the rendezvous objects being left as they were
(`Cfg.answer_bars`, `Cfg.answer_rdvs`). -/
theorem Cfg.answer_local {p : Prog σ μ ε E C R M} {k k' k₁ : Cfg σ μ E C R} {i : Tid}
    {th th' : Thr σ μ E C R} (hth : k.get i = some th) (hth' : k'.get i = some th')
    (he : Thr.Eqv p th th') {l₀ : List E} {r r' : Except ε (Next σ μ C R)} {s₁ s₁' : σ}
    (hr : p.REqv r r') (hs : p.SEq s₁ s₁')
    (hx : p.ext k.mem (p.L.get s₁) = p.ext k'.mem (p.L.get s₁'))
    {l : List (Ev E M)} {res : Except (Fault ε) Unit}
    (h : k.answer p i th l₀ (r, s₁) = .ret l (res, k₁))
    (hag : ∀ t, Touches i l t → Cfg.Agrees p k k' t) :
    ∃ k₁', k'.answer p i th' l₀ (r', s₁') = .ret l (res, k₁') ∧
      ∀ t, Touches i l t → Cfg.Agrees p k₁ k₁' t := by
  obtain ⟨k₁', ha', hget⟩ := Cfg.answer_local_get hth hth' he hr hs hx h fun t ht => (hag t ht).1
  refine ⟨k₁', ha', fun t ht => ⟨hget t ht, ?_⟩⟩
  simp only [Cfg.bar?, Cfg.rdv?, Cfg.answer_bars h, Cfg.answer_bars ha', Cfg.answer_rdvs h,
    Cfg.answer_rdvs ha']
  exact (hag t ht).2

theorem Thr.OEqv.some_left {p : Prog σ μ ε E C R M} {th : Thr σ μ E C R}
    {o : Option (Thr σ μ E C R)}
    (h : Thr.OEqv p (some th) o) : ∃ th', o = some th' ∧ Thr.Eqv p th th' := by
  cases h with
  | some h => exact ⟨_, rfl, h⟩

theorem Thr.OEqv.none_left {p : Prog σ μ ε E C R M} {o : Option (Thr σ μ E C R)}
    (h : Thr.OEqv p none o) : o = none := by
  cases h; rfl

theorem Thr.Eqv.with_status {p : Prog σ μ ε E C R M} {th th' : Thr σ μ E C R} (h : Thr.Eqv p th th')
    (st : Status μ C R) : Thr.Eqv p { th with status := st } { th' with status := st } :=
  ⟨h.id, h.st, rfl, h.hist, h.joined, h.detached, h.kids⟩

theorem Thr.Eqv.with_joined {p : Prog σ μ ε E C R M} {th th' : Thr σ μ E C R} (h : Thr.Eqv p th th')
    (b : Bool) : Thr.Eqv p { th with joined := b } { th' with joined := b } :=
  ⟨h.id, h.st, h.status, h.hist, rfl, h.detached, h.kids⟩

/-- Marking two entries equal but for memory detached alike keeps them so. -/
theorem Thr.Eqv.with_detached {p : Prog σ μ ε E C R M} {th th' : Thr σ μ E C R}
    (h : Thr.Eqv p th th') (b : Bool) :
    Thr.Eqv p { th with detached := b } { th' with detached := b } :=
  ⟨h.id, h.st, h.status, h.hist, h.joined, rfl, h.kids⟩

/-- A wake-up from a join emits one event, which names the joined thread: the join, or the failed
join. -/
theorem Cfg.resume_join_evs {k : Cfg σ μ E C R} {i u : Tid} {th : Thr σ μ E C R} {g : R → C}
    {l : List (Ev E M)} {res : Except (Fault ε) Unit} {k₁ : Cfg σ μ E C R}
    (h : k.resume i th (.join u g) = some (.ret l (res, k₁))) :
    ∃ pe : PoolEv E M, l = [(i, pe)] ∧ pe.named? = some u := by
  simp only [Cfg.resume] at h
  cases hku : k.get u with
  | none =>
    simp only [hku, Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at h
    exact ⟨_, h.1.symm, rfl⟩
  | some v =>
    simp only [hku] at h
    cases hvs : v.status with
    | done r =>
      simp only [hvs] at h
      split at h
      · simp only [Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at h; exact ⟨_, h.1.symm, rfl⟩
      · split at h <;>
        · simp only [Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at h; exact ⟨_, h.1.symm, rfl⟩
    | run _ | blocked _ =>
      simp only [hvs] at h
      split at h
      · simp only [Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at h; exact ⟨_, h.1.symm, rfl⟩
      · split at h
        · simp only [Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at h
          exact ⟨_, h.1.symm, rfl⟩
        · cases h

/-- A detach emits one event, which names the detached thread: the detach, or the failed join. -/
theorem Cfg.resume_detach_evs {k : Cfg σ μ E C R} {i u : Tid} {th : Thr σ μ E C R} {c : C}
    {l : List (Ev E M)} {res : Except (Fault ε) Unit} {k₁ : Cfg σ μ E C R}
    (h : k.resume i th (.detach u c) = some (.ret l (res, k₁))) :
    ∃ pe : PoolEv E M, l = [(i, pe)] ∧ pe.named? = some u := by
  simp only [Cfg.resume] at h
  cases hku : k.get u with
  | none =>
    simp only [hku, Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at h
    exact ⟨_, h.1.symm, rfl⟩
  | some v =>
    simp only [hku] at h
    split at h
    · simp only [Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at h; exact ⟨_, h.1.symm, rfl⟩
    · split at h <;>
      · simp only [Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at h; exact ⟨_, h.1.symm, rfl⟩

/-- **A move leaves the threads it does not touch as they were.** -/
theorem move_frame {p : Prog σ μ ε E C R M} {po : POrc} {k k₁ : Cfg σ μ E C R} {i : Tid}
    {l : List (Ev E M)} {res : Except (Fault ε) Unit} (h : move p po k i = some (.ret l (res, k₁)))
    (t : Tid) (ht : ¬ Touches i l t) : k₁.get t = k.get t := by
  have hti : t ≠ i := fun h => ht (h ▸ touches_self i l)
  unfold move at h
  cases hth : k.get i with
  | none => rw [hth] at h; cases h
  | some th =>
    rw [hth] at h
    dsimp only at h
    cases hst : th.status with
    | done r => rw [hst] at h; cases h
    | run c =>
      rw [hst] at h
      simp only [Option.some.injEq] at h
      cases hr : (p.step i c).run (po.thr i) (k.stateOf p th) with
      | div s => rw [hr] at h; cases h
      | ret l₀ x => rw [hr] at h; exact Cfg.answer_frame hth h t ht
    | blocked w =>
      rw [hst] at h
      cases w with
      | join u g =>
        simp only [Cfg.resume] at h
        cases hku : k.get u with
        | none =>
          simp only [hku, Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at h
          obtain ⟨-, -, rfl⟩ := h; rfl
        | some v =>
          simp only [hku] at h
          cases hvs : v.status with
          | done r =>
            simp only [hvs] at h
            split at h
            · simp only [Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at h
              obtain ⟨-, -, rfl⟩ := h; rfl
            · split at h
              · simp only [Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at h
                obtain ⟨-, -, rfl⟩ := h; rfl
              · simp only [Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at h
                obtain ⟨rfl, -, rfl⟩ := h
                have htu : t ≠ u := fun e => ht (e ▸ touches_named (List.mem_singleton_self _) rfl)
                have hiu : i ≠ u := by
                  rintro rfl; rw [hth] at hku; cases hku; rw [hst] at hvs; cases hvs
                rw [Cfg.get_wake k _ hth hku hiu]; simp [hti, htu]
          | run _ | blocked _ =>
            simp only [hvs] at h
            split at h
            · simp only [Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at h
              obtain ⟨-, -, rfl⟩ := h; rfl
            · split at h
              · simp only [Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at h
                obtain ⟨-, -, rfl⟩ := h; rfl
              · cases h
      | detach u c =>
        simp only [Cfg.resume] at h
        cases hku : k.get u with
        | none =>
          simp only [hku, Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at h
          obtain ⟨-, -, rfl⟩ := h; rfl
        | some v =>
          simp only [hku] at h
          split at h
          · simp only [Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at h
            obtain ⟨-, -, rfl⟩ := h; rfl
          · split at h
            · simp only [Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at h
              obtain ⟨-, -, rfl⟩ := h; rfl
            · simp only [Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, -, rfl⟩ := h
              have htu : t ≠ u := fun e => ht (e ▸ touches_named (List.mem_singleton_self _) rfl)
              rw [Cfg.get_detachT k _ hth hku]; simp [hti, htu]
      | cond q c =>
        simp only [Cfg.resume] at h
        split at h
        · simp only [Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at h
          obtain ⟨-, -, rfl⟩ := h
          rw [Cfg.get_unblock k c hth]; simp [hti]
        · cases h
      | bar q =>
        have h' : k.barMove i th q = some (.ret l (res, k₁)) := h
        cases res with
        | error f => obtain ⟨b, why, -, -, rfl⟩ := Cfg.barMove_err h'; rfl
        | ok u =>
          obtain ⟨pe, st, -, -, -, h2⟩ := Cfg.barMove_ok h'
          rcases h2 with ⟨-, h2⟩ | ⟨-, h2⟩ <;>
            rw [Cfg.get_of_thr h2, Cfg.get_upd_ne _ (by simpa using Cfg.get_id hth) hti]

theorem Cfg.bar?_create (k : Cfg σ μ E C R) (i : Tid) (th : Thr σ μ E C R) (n : Nat) (s : Bool)
    (c : C) (eo : Bool) (t : Tid) :
    (k.create i th n s c eo).bar? t = (k.bar? t).or ([Bar.mk' th.next n s eo].find? (·.id == t)) :=
  List.find?_append

/-- **A barrier move leaves the barriers it does not touch as they were.** -/
theorem Cfg.barMove_frame_bar {k k₁ : Cfg σ μ E C R} {i : Tid} {th : Thr σ μ E C R} {q : BarReq C}
    {l : List (Ev E M)} {res : Except (Fault ε) Unit}
    (h : k.barMove i th q = some (.ret l (res, k₁))) (t : Tid) (ht : ¬ Touches i l t) :
    k₁.bar? t = k.bar? t := by
  cases res with
  | error f => obtain ⟨b, why, -, -, rfl⟩ := Cfg.barMove_err h; rfl
  | ok u =>
    cases q with
    | new n s f =>
      simp only [Cfg.barMove, Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, -, rfl⟩ := h
      have htn : th.next ≠ t := fun e =>
        ht (e ▸ touches_named (pe := .newBar th.next) (List.mem_singleton_self _) rfl)
      rw [Cfg.bar?_create]
      simp [Bar.mk', htn]
    | arrive b key c opt =>
      simp only [Cfg.barMove] at h
      cases hb : k.bar? b with
      | none => simp [hb] at h
      | some o =>
        simp only [hb] at h
        cases ha : o.arrive i (opt.arr key) with
        | error why => simp [ha] at h
        | ok o' =>
          simp only [ha, Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, -, rfl⟩ := h
          have htb : t ≠ b := by
            rintro rfl; exact ht (touches_named (List.mem_singleton_self _) rfl)
          change (k.setBar o').bar? t = k.bar? t
          rw [Cfg.bar?_setBar, Bar.arrive_id ha, Cfg.bar?_id hb, ite_eq_right htb]
    | phase b n c =>
      simp only [Cfg.barMove] at h
      cases hb : k.bar? b with
      | none => simp [hb] at h
      | some o =>
        simp only [hb] at h
        split at h
        · simp only [Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, -, rfl⟩ := h; rfl
        · split at h
          · simp at h
          · cases h
    | drop b kd c =>
      simp only [Cfg.barMove] at h
      cases hb : k.bar? b with
      | none => simp [hb] at h
      | some o =>
        simp only [hb] at h
        cases ha : o.drop i with
        | error why => simp [ha] at h
        | ok o' =>
          simp only [ha, Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, -, rfl⟩ := h
          have htb : t ≠ b := by
            rintro rfl; exact ht (touches_named (List.mem_singleton_self _) rfl)
          change (k.setBar o').bar? t = k.bar? t
          rw [Cfg.bar?_setBar, Bar.drop_id ha, Cfg.bar?_id hb, ite_eq_right htb]
    | test b sel f =>
      simp only [Cfg.barMove] at h
      cases hb : k.bar? b with
      | none => simp [hb] at h
      | some o =>
        simp only [hb] at h
        split at h
        · simp at h
        simp only [Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, -, rfl⟩ := h
        have htb : t ≠ b := by
          rintro rfl; exact ht (touches_named (List.mem_singleton_self _) rfl)
        change (k.setBar (o.observe sel)).bar? t = k.bar? t
        rw [Cfg.bar?_setBar, Bar.observe_id, Cfg.bar?_id hb, ite_eq_right htb]
    | free b c =>
      simp only [Cfg.barMove] at h
      cases hb : k.bar? b with
      | none => simp [hb] at h
      | some o =>
        simp only [hb] at h
        split at h
        · simp at h
        simp only [Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, -, rfl⟩ := h
        have htb : t ≠ b := by
          rintro rfl; exact ht (touches_named (List.mem_singleton_self _) rfl)
        change (k.setBar { o with freed := true }).bar? t = k.bar? t
        rw [Cfg.bar?_setBar]
        exact ite_eq_right (by rw [Cfg.bar?_id hb]; exact htb)
    | rdv q => simp only [Cfg.bar?, Cfg.rdvMove_bars (q := q) h]

/-- **A move leaves the barriers it does not touch as they were.** -/
theorem move_frame_bar {p : Prog σ μ ε E C R M} {po : POrc} {k k₁ : Cfg σ μ E C R} {i : Tid}
    {l : List (Ev E M)} {res : Except (Fault ε) Unit} (h : move p po k i = some (.ret l (res, k₁)))
    (t : Tid) (ht : ¬ Touches i l t) : k₁.bar? t = k.bar? t := by
  unfold move at h
  cases hth : k.get i with
  | none => rw [hth] at h; cases h
  | some th =>
    rw [hth] at h
    dsimp only at h
    cases hst : th.status with
    | done r => rw [hst] at h; cases h
    | run c =>
      rw [hst] at h
      simp only [Option.some.injEq] at h
      cases hr : (p.step i c).run (po.thr i) (k.stateOf p th) with
      | div s => rw [hr] at h; cases h
      | ret l₀ x =>
        rw [hr] at h
        simp only [Cfg.bar?, Cfg.answer_bars (h : k.answer p i th l₀ x = _)]
    | blocked w =>
      rw [hst] at h
      cases w with
      | join u g =>
        simp only [Cfg.resume] at h
        cases hku : k.get u with
        | none =>
          simp only [hku, Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at h
          obtain ⟨-, -, rfl⟩ := h; rfl
        | some v =>
          simp only [hku] at h
          cases hvs : v.status with
          | done r =>
            simp only [hvs] at h
            repeat' split at h
            all_goals
              (simp only [Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at h
               obtain ⟨-, -, rfl⟩ := h; rfl)
          | run _ | blocked _ =>
            simp only [hvs] at h
            split at h
            · simp only [Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at h
              obtain ⟨-, -, rfl⟩ := h; rfl
            · split at h
              · simp only [Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at h
                obtain ⟨-, -, rfl⟩ := h; rfl
              · cases h
      | detach u c =>
        simp only [Cfg.resume] at h
        repeat' split at h
        all_goals
          (simp only [Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at h
           obtain ⟨-, -, rfl⟩ := h; simp [Cfg.bar?])
      | cond q c =>
        simp only [Cfg.resume] at h
        split at h
        · simp only [Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at h
          obtain ⟨-, -, rfl⟩ := h; rfl
        · cases h
      | bar q => exact Cfg.barMove_frame_bar h t ht

/-- **A barrier move leaves the rendezvous objects it does not touch as they were.** -/
theorem Cfg.barMove_frame_rdv {k k₁ : Cfg σ μ E C R} {i : Tid} {th : Thr σ μ E C R}
    {q : BarReq C} {l : List (Ev E M)} {res : Except (Fault ε) Unit}
    (h : k.barMove i th q = some (.ret l (res, k₁))) (t : Tid) (ht : ¬ Touches i l t) :
    k₁.rdv? t = k.rdv? t := by
  cases q with
  | rdv q =>
    cases q with
    | new s f eo =>
      simp only [Cfg.barMove, Cfg.rdvMove, Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, -, rfl⟩ := h
      have htn : th.next ≠ t := fun e =>
        ht (e ▸ touches_named (pe := .rdv th.next .new) (List.mem_singleton_self _) rfl)
      rw [Cfg.rdv?_createRdv]
      simp [Rdv.mk', htn]
    | meet r key ms v kd f =>
      simp only [Cfg.barMove, Cfg.rdvMove] at h
      cases hb : k.rdv? r with
      | none =>
        simp only [hb, Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at h
        obtain ⟨-, -, rfl⟩ := h; rfl
      | some o =>
        simp only [hb] at h
        cases hm : o.meet i key ms v with
        | error why =>
          simp only [hm, Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at h
          obtain ⟨-, -, rfl⟩ := h; rfl
        | ok x =>
          obtain ⟨o', n⟩ := x
          simp only [hm, Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, -, rfl⟩ := h
          have htr : t ≠ r := by
            rintro rfl; exact ht (touches_named (List.mem_singleton_self _) rfl)
          change (k.setRdv o').rdv? t = k.rdv? t
          rw [Cfg.rdv?_setRdv, Rdv.meet_id hm, Cfg.rdv?_id hb, ite_eq_right htr]
    | gathered r n _ f =>
      simp only [Cfg.barMove, Cfg.rdvMove] at h
      repeat' split at h
      all_goals first
        | cases h; done
        | (simp only [Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at h
           obtain ⟨-, -, rfl⟩ := h; rfl)
    | quit r kd c =>
      simp only [Cfg.barMove, Cfg.rdvMove] at h
      cases hb : k.rdv? r with
      | none =>
        simp only [hb, Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at h
        obtain ⟨-, -, rfl⟩ := h; rfl
      | some o =>
        simp only [hb] at h
        cases hq : o.quit i with
        | error why =>
          simp only [hq, Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at h
          obtain ⟨-, -, rfl⟩ := h; rfl
        | ok o' =>
          simp only [hq, Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, -, rfl⟩ := h
          have htr : t ≠ r := by
            rintro rfl; exact ht (touches_named (List.mem_singleton_self _) rfl)
          change (k.setRdv o').rdv? t = k.rdv? t
          rw [Cfg.rdv?_setRdv, Rdv.quit_id hq, Cfg.rdv?_id hb, ite_eq_right htr]
  | _ =>
    simp only [Cfg.barMove] at h
    repeat' split at h
    all_goals first
      | cases h; done
      | (simp only [Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at h
         obtain ⟨-, -, rfl⟩ := h; rfl)

/-- **A move leaves the rendezvous objects it does not touch as they were.** -/
theorem move_frame_rdv {p : Prog σ μ ε E C R M} {po : POrc} {k k₁ : Cfg σ μ E C R} {i : Tid}
    {l : List (Ev E M)} {res : Except (Fault ε) Unit} (h : move p po k i = some (.ret l (res, k₁)))
    (t : Tid) (ht : ¬ Touches i l t) : k₁.rdv? t = k.rdv? t := by
  unfold move at h
  cases hth : k.get i with
  | none => rw [hth] at h; cases h
  | some th =>
    rw [hth] at h
    dsimp only at h
    cases hst : th.status with
    | done r => rw [hst] at h; cases h
    | run c =>
      rw [hst] at h
      simp only [Option.some.injEq] at h
      cases hr : (p.step i c).run (po.thr i) (k.stateOf p th) with
      | div s => rw [hr] at h; cases h
      | ret l₀ x =>
        rw [hr] at h
        simp only [Cfg.rdv?, Cfg.answer_rdvs (h : k.answer p i th l₀ x = _)]
    | blocked w =>
      rw [hst] at h
      cases w with
      | bar q => exact Cfg.barMove_frame_rdv h t ht
      | _ =>
        simp only [Cfg.resume] at h
        repeat' split at h
        all_goals first
          | cases h; done
          | (simp only [Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at h
             obtain ⟨-, -, rfl⟩ := h; first | rfl | simp [Cfg.rdv?, Cfg.detachT_rdvs])

/-- **Whether two joins of a thread are pending depends only on the threads**: configurations that
agree on every thread agree on it (`Cfg.joinPending_congr`). -/
theorem Cfg.joinPending_agrees {p : Prog σ μ ε E C R M} {k k' : Cfg σ μ E C R}
    (hag : ∀ t, Cfg.Agrees p k k' t) (t : Tid) : k.joinPending t = k'.joinPending t := by
  refine Cfg.joinPending_congr (fun a => ?_) t
  have h := (hag a).1
  revert h
  generalize k.get a = o
  generalize k'.get a = o'
  intro h
  cases h with
  | none => rfl
  | some he => exact congrArg some he.status

/-- **Whether a thread can move by a rule other than the stuck rule depends only on the threads,
barriers and rendezvous objects.** -/
theorem Cfg.live_congr {p : Prog σ μ ε E C R M} {k k' : Cfg σ μ E C R}
    (hag : ∀ t, Cfg.Agrees p k k' t) (st : Status μ C R) : k.live st = k'.live st := by
  have hjw : ∀ t, k.joinWakes t = k'.joinWakes t := by
    intro t
    have h := (hag t).1
    unfold Cfg.joinWakes
    rw [Cfg.joinPending_agrees hag t]
    revert h
    generalize k.get t = a
    generalize k'.get t = a'
    intro h
    cases h with
    | none => rfl
    | some he => simp only [he.status, he.detached]
  cases st with
  | run c => rfl
  | done r => rfl
  | blocked w =>
    cases w with
    | join t g => exact hjw t
    | cond q c => rfl
    | detach t c => rfl
    | bar q =>
      cases q with
      | phase b n c => simp only [Cfg.live, (hag b).2.1]
      | new n s f => rfl
      | arrive b key c opt => rfl
      | drop b kd c => rfl
      | test b sel f => rfl
      | free b c => rfl
      | rdv q =>
        cases q with
        | gathered r n _ c => simp only [Cfg.live, (hag r).2.2]
        | _ => rfl

/-- **Whether the pool is stuck depends only on the threads, barriers and rendezvous objects.** -/
theorem Cfg.stuck_congr {p : Prog σ μ ε E C R M} {k k' : Cfg σ μ E C R}
    (hag : ∀ t, Cfg.Agrees p k k' t) : k.stuck = k'.stuck := by
  apply Bool.eq_iff_iff.mpr
  rw [Cfg.stuck_iff, Cfg.stuck_iff]
  constructor
  · intro h t u' hu'
    have h1 := (hag t).1
    rw [hu'] at h1
    obtain ⟨u, hu, he⟩ := h1.symm.some_left
    rw [← Cfg.live_congr hag, he.status]
    exact h t u hu
  · intro h t u hu
    have h1 := (hag t).1
    rw [hu] at h1
    obtain ⟨u', hu', he⟩ := h1.some_left
    rw [Cfg.live_congr hag, he.status]
    exact h t u' hu'

/-- **A barrier or rendezvous move depends only on the threads and objects it touches**: the
moving thread, the barrier or rendezvous it names, and every one for the fault of a stuck pool. -/
theorem Cfg.barMove_local {p : Prog σ μ ε E C R M} {k k' k₁ : Cfg σ μ E C R} {i : Tid}
    {th th' : Thr σ μ E C R} (hth : k.get i = some th) (hth' : k'.get i = some th')
    (he : Thr.Eqv p th th') {q : BarReq C} {l : List (Ev E M)} {res : Except (Fault ε) Unit}
    (h : k.barMove i th q = some (.ret l (res, k₁)))
    (hag : ∀ t, Touches i l t → Cfg.Agrees p k k' t) :
    ∃ k₁', k'.barMove i th' q = some (.ret l (res, k₁')) ∧
      ∀ t, Touches i l t → Cfg.Agrees p k₁ k₁' t := by
  have hid := Cfg.get_id hth
  have hid' := Cfg.get_id hth'
  -- the moving thread's entry with a new status, the others as they were
  have updSt : ∀ (k₂ k₂' : Cfg σ μ E C R) (st : Status μ C R), k₂.get i = some th →
      k₂'.get i = some th' → ∀ t, (t ≠ i → Thr.OEqv p (k₂.get t) (k₂'.get t)) →
      Thr.OEqv p ((k₂.upd i { th with status := st }).get t)
        ((k₂'.upd i { th' with status := st }).get t) := by
    intro k₂ k₂' st h₂ h₂' t ht
    rw [Cfg.get_upd _ (by simpa using hid), Cfg.get_upd _ (by simpa using hid')]
    split
    · rename_i hti; subst hti; rw [h₂, h₂']; exact .some (he.with_status _)
    · rename_i hti; exact ht hti
  cases q with
  | new n s f =>
    simp only [Cfg.barMove, Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at h ⊢
    obtain ⟨rfl, rfl, rfl⟩ := h
    refine ⟨_, ⟨by rw [he.next], rfl, rfl⟩, fun t ht => ⟨?_, ?_, (hag t ht).2.2⟩⟩
    · show Thr.OEqv p ((k.upd i _).get t) ((k'.upd i _).get t)
      rw [Cfg.get_upd _ (by simpa using hid), Cfg.get_upd _ (by simpa using hid')]
      split
      · rename_i hti; subst hti; rw [hth, hth']
        exact .some ⟨he.id, he.st, by rw [he.next], he.hist, he.joined, he.detached,
          by rw [he.kids]⟩
      · exact (hag t ht).1
    · rw [Cfg.bar?_create, Cfg.bar?_create, (hag t ht).2.1, he.next]
  | arrive b key c opt =>
    have hb : ∀ pe : PoolEv E M, l = [(i, pe)] → pe.named? = some b → k'.bar? b = k.bar? b :=
      fun pe hl hn => ((hag b (hl ▸ touches_named (List.mem_singleton_self _) hn)).2.1).symm
    simp only [Cfg.barMove] at h ⊢
    cases hkb : k.bar? b with
    | none =>
      simp only [hkb, Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      rw [hb _ rfl rfl, hkb]
      exact ⟨k', rfl, hag⟩
    | some o =>
      simp only [hkb] at h
      cases ha : o.arrive i (opt.arr key) with
      | error why =>
        simp only [ha, Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        rw [hb _ rfl rfl, hkb]
        simp only [ha]
        exact ⟨k', rfl, hag⟩
      | ok o' =>
        simp only [ha, Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        rw [hb _ rfl rfl, hkb]
        simp only [ha]
        refine ⟨_, rfl, fun t ht => ⟨?_, ?_, (hag t ht).2.2⟩⟩
        · exact updSt (k.setBar o') (k'.setBar o') _ hth hth' t fun _ => (hag t ht).1
        · change (k.setBar o').bar? t = (k'.setBar o').bar? t
          rw [Cfg.bar?_setBar, Cfg.bar?_setBar, (hag t ht).2.1]
  | phase b n c =>
    simp only [Cfg.barMove] at h ⊢
    cases hkb : k.bar? b with
    | none => simp [hkb] at h
    | some o =>
      simp only [hkb] at h
      by_cases hn : n < o.phase
      · simp only [hn, ↓reduceIte, Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        have hb' : k'.bar? b = some o :=
          ((hag b (touches_named (pe := .leave b n _) (List.mem_singleton_self _)
            rfl)).2.1).symm.trans hkb
        rw [hb']
        simp only [hn, ↓reduceIte]
        exact ⟨_, rfl, fun t ht => ⟨updSt k k' _ hth hth' t fun _ => (hag t ht).1, (hag t ht).2⟩⟩
      · simp only [hn, ↓reduceIte] at h
        split at h
        · rename_i hs
          simp only [Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          have hall : ∀ t, Cfg.Agrees p k k' t := fun t =>
            hag t (touches_global (pe := .badBar b .stuck) (List.mem_singleton_self _) rfl)
          have hb' : k'.bar? b = some o := (hall b).2.1.symm.trans hkb
          rw [hb']
          simp only [hn, ↓reduceIte, ← Cfg.stuck_congr hall, hs]
          exact ⟨k', rfl, hag⟩
        · cases h
  | drop b kd c =>
    have hb : ∀ pe : PoolEv E M, l = [(i, pe)] → pe.named? = some b → k'.bar? b = k.bar? b :=
      fun pe hl hn => ((hag b (hl ▸ touches_named (List.mem_singleton_self _) hn)).2.1).symm
    simp only [Cfg.barMove] at h ⊢
    cases hkb : k.bar? b with
    | none =>
      simp only [hkb, Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      rw [hb _ rfl rfl, hkb]
      exact ⟨k', rfl, hag⟩
    | some o =>
      simp only [hkb] at h
      cases ha : o.drop i with
      | error why =>
        simp only [ha, Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        rw [hb _ rfl rfl, hkb]
        simp only [ha]
        exact ⟨k', rfl, hag⟩
      | ok o' =>
        simp only [ha, Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        rw [hb _ rfl rfl, hkb]
        simp only [ha]
        refine ⟨_, rfl, fun t ht => ⟨?_, ?_, (hag t ht).2.2⟩⟩
        · exact updSt (k.setBar o') (k'.setBar o') _ hth hth' t fun _ => (hag t ht).1
        · change (k.setBar o').bar? t = (k'.setBar o').bar? t
          rw [Cfg.bar?_setBar, Cfg.bar?_setBar, (hag t ht).2.1]
  | test b sel f =>
    have hb : ∀ pe : PoolEv E M, l = [(i, pe)] → pe.named? = some b → k'.bar? b = k.bar? b :=
      fun pe hl hn => ((hag b (hl ▸ touches_named (List.mem_singleton_self _) hn)).2.1).symm
    simp only [Cfg.barMove] at h ⊢
    cases hkb : k.bar? b with
    | none =>
      simp only [hkb, Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      rw [hb _ rfl rfl, hkb]
      exact ⟨k', rfl, hag⟩
    | some o =>
      simp only [hkb] at h
      split at h
      · rename_i hfr
        simp only [Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        rw [hb _ rfl rfl, hkb]
        simp only [hfr, ↓reduceIte]
        exact ⟨k', rfl, hag⟩
      rename_i hfr
      simp only [Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      rw [hb _ rfl rfl, hkb]
      simp only [hfr, Bool.false_eq_true, ↓reduceIte]
      refine ⟨_, rfl, fun t ht => ⟨?_, ?_, (hag t ht).2.2⟩⟩
      · exact updSt (k.setBar (o.observe sel)) (k'.setBar (o.observe sel)) _ hth hth' t
          fun _ => (hag t ht).1
      · change (k.setBar (o.observe sel)).bar? t = (k'.setBar (o.observe sel)).bar? t
        rw [Cfg.bar?_setBar, Cfg.bar?_setBar, (hag t ht).2.1]
  | free b c =>
    have hb : ∀ pe : PoolEv E M, l = [(i, pe)] → pe.named? = some b → k'.bar? b = k.bar? b :=
      fun pe hl hn => ((hag b (hl ▸ touches_named (List.mem_singleton_self _) hn)).2.1).symm
    simp only [Cfg.barMove] at h ⊢
    cases hkb : k.bar? b with
    | none =>
      simp only [hkb, Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      rw [hb _ rfl rfl, hkb]
      exact ⟨k', rfl, hag⟩
    | some o =>
      simp only [hkb] at h
      split at h
      · rename_i hfr
        simp only [Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        rw [hb _ rfl rfl, hkb]
        simp only [hfr, ↓reduceIte]
        exact ⟨k', rfl, hag⟩
      rename_i hfr
      simp only [Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      rw [hb _ rfl rfl, hkb]
      simp only [hfr, Bool.false_eq_true, ↓reduceIte]
      refine ⟨_, rfl, fun t ht => ⟨?_, ?_, (hag t ht).2.2⟩⟩
      · exact updSt (k.setBar { o with freed := true }) (k'.setBar { o with freed := true }) _ hth
          hth' t fun _ => (hag t ht).1
      · change (k.setBar { o with freed := true }).bar? t =
          (k'.setBar { o with freed := true }).bar? t
        rw [Cfg.bar?_setBar, Cfg.bar?_setBar, (hag t ht).2.1]
  | rdv q =>
    have hr : ∀ r pe, l = [(i, pe)] → pe.named? = some r → k'.rdv? r = k.rdv? r :=
      fun r pe hl hn => ((hag r (hl ▸ touches_named (List.mem_singleton_self _) hn)).2.2).symm
    cases q with
    | new s f eo =>
      simp only [Cfg.barMove, Cfg.rdvMove, Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at h ⊢
      obtain ⟨rfl, rfl, rfl⟩ := h
      refine ⟨_, ⟨by rw [he.next], rfl, rfl⟩, fun t ht => ⟨?_, (hag t ht).2.1, ?_⟩⟩
      · show Thr.OEqv p ((k.upd i _).get t) ((k'.upd i _).get t)
        rw [Cfg.get_upd _ (by simpa using hid), Cfg.get_upd _ (by simpa using hid')]
        split
        · rename_i hti; subst hti; rw [hth, hth']
          exact .some ⟨he.id, he.st, by rw [he.next], he.hist, he.joined, he.detached,
            by rw [he.kids]⟩
        · exact (hag t ht).1
      · rw [Cfg.rdv?_createRdv, Cfg.rdv?_createRdv, (hag t ht).2.2, he.next]
    | meet r key ms v kd f =>
      simp only [Cfg.barMove, Cfg.rdvMove] at h ⊢
      cases hkr : k.rdv? r with
      | none =>
        simp only [hkr, Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        rw [hr r _ rfl rfl, hkr]
        exact ⟨k', rfl, hag⟩
      | some o =>
        simp only [hkr] at h
        cases hm : o.meet i key ms v with
        | error why =>
          simp only [hm, Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          rw [hr r _ rfl rfl, hkr]
          simp only [hm]
          exact ⟨k', rfl, hag⟩
        | ok x =>
          obtain ⟨o', n⟩ := x
          simp only [hm, Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          rw [hr r _ rfl rfl, hkr]
          simp only [hm]
          refine ⟨_, rfl, fun t ht => ⟨?_, (hag t ht).2.1, ?_⟩⟩
          · exact updSt (k.setRdv o') (k'.setRdv o') _ hth hth' t fun _ => (hag t ht).1
          · change (k.setRdv o').rdv? t = (k'.setRdv o').rdv? t
            rw [Cfg.rdv?_setRdv, Cfg.rdv?_setRdv, (hag t ht).2.2]
    | gathered r n _ f =>
      simp only [Cfg.barMove, Cfg.rdvMove] at h ⊢
      cases hkr : k.rdv? r with
      | none => simp [hkr] at h
      | some o =>
        simp only [hkr] at h
        cases hg : o.result n with
        | some g =>
          simp only [hg, Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          rw [hr r _ rfl rfl, hkr]
          simp only [hg]
          exact ⟨_, rfl, fun t ht => ⟨updSt k k' _ hth hth' t fun _ => (hag t ht).1, (hag t ht).2⟩⟩
        | none =>
          simp only [hg] at h
          split at h
          · rename_i hs
            simp only [Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl, rfl⟩ := h
            have hall : ∀ t, Cfg.Agrees p k k' t := fun t =>
              hag t (touches_global (pe := .badBar r .stuck) (List.mem_singleton_self _) rfl)
            rw [(hall r).2.2.symm.trans hkr]
            simp only [hg, ← Cfg.stuck_congr hall, hs, ↓reduceIte]
            exact ⟨k', rfl, hag⟩
          · cases h
    | quit r kd c =>
      simp only [Cfg.barMove, Cfg.rdvMove] at h ⊢
      cases hkr : k.rdv? r with
      | none =>
        simp only [hkr, Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        rw [hr r _ rfl rfl, hkr]
        exact ⟨k', rfl, hag⟩
      | some o =>
        simp only [hkr] at h
        cases hq : o.quit i with
        | error why =>
          simp only [hq, Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          rw [hr r _ rfl rfl, hkr]
          simp only [hq]
          exact ⟨k', rfl, hag⟩
        | ok o' =>
          simp only [hq, Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          rw [hr r _ rfl rfl, hkr]
          simp only [hq]
          refine ⟨_, rfl, fun t ht => ⟨?_, (hag t ht).2.1, ?_⟩⟩
          · exact updSt (k.setRdv o') (k'.setRdv o') _ hth hth' t fun _ => (hag t ht).1
          · change (k.setRdv o').rdv? t = (k'.setRdv o').rdv? t
            rw [Cfg.rdv?_setRdv, Cfg.rdv?_setRdv, (hag t ht).2.2]

/-- **The memory after the answer to a step is the one the step left.** -/
theorem Cfg.answer_mem {p : Prog σ μ ε E C R M} {k k₁ : Cfg σ μ E C R} {i : Tid}
    {th : Thr σ μ E C R} {l₀ : List E} {r : Except ε (Next σ μ C R)} {s₁ : σ} {l : List (Ev E M)}
    {res : Except (Fault ε) Unit} (h : k.answer p i th l₀ (r, s₁) = .ret l (res, k₁)) :
    k₁.mem = p.L.get s₁ := by
  cases r with
  | error e =>
    simp only [Cfg.answer, T.ret.injEq, Prod.mk.injEq] at h
    obtain ⟨-, -, rfl⟩ := h; rfl
  | ok nx =>
    simp only [Cfg.answer] at h
    split at h <;> (simp only [T.ret.injEq, Prod.mk.injEq] at h; obtain ⟨-, -, rfl⟩ := h; rfl)

/-- **A barrier move leaves the memory as it was.** -/
theorem Cfg.barMove_mem {k k₁ : Cfg σ μ E C R} {i : Tid} {th : Thr σ μ E C R} {q : BarReq C}
    {l : List (Ev E M)} {res : Except (Fault ε) Unit}
    (h : k.barMove i th q = some (.ret l (res, k₁))) : k₁.mem = k.mem := by
  cases q with
  | rdv q => exact Cfg.rdvMove_mem (q := q) h
  | _ =>
    simp only [Cfg.barMove] at h
    repeat' split at h
    all_goals first
      | (simp only [Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at h
         obtain ⟨-, -, rfl⟩ := h; rfl)
      | cases h

/-- **A wake-up leaves the memory as it was.** -/
theorem Cfg.resume_mem {k k₁ : Cfg σ μ E C R} {i : Tid} {th : Thr σ μ E C R} {w : Wait μ C R}
    {l : List (Ev E M)} {res : Except (Fault ε) Unit}
    (h : k.resume i th w = some (.ret l (res, k₁))) : k₁.mem = k.mem := by
  cases w with
  | bar q => exact Cfg.barMove_mem h
  | _ =>
    simp only [Cfg.resume] at h
    repeat' split at h
    all_goals first
      | (simp only [Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at h
         obtain ⟨-, -, rfl⟩ := h; first | rfl | simp)
      | cases h

/-- **A move leaves the memory as it was, or is a step whose answer sets it.** -/
theorem move_mem {p : Prog σ μ ε E C R M} {po : POrc} {k k₁ : Cfg σ μ E C R} {i : Tid}
    {l : List (Ev E M)} {res : Except (Fault ε) Unit}
    (h : move p po k i = some (.ret l (res, k₁))) :
    k₁.mem = k.mem ∨ ∃ th c l₀ r s₁, k.get i = some th ∧ th.status = .run c ∧
      (p.step i c).run (po.thr i) (k.stateOf p th) = .ret l₀ (r, s₁) ∧
      k.answer p i th l₀ (r, s₁) = .ret l (res, k₁) := by
  unfold move at h
  cases hth : k.get i with
  | none => rw [hth] at h; cases h
  | some th =>
    rw [hth] at h
    dsimp only at h
    cases hst : th.status with
    | done r => rw [hst] at h; cases h
    | blocked w => rw [hst] at h; exact .inl (Cfg.resume_mem h)
    | run c =>
      rw [hst] at h
      simp only [Option.some.injEq] at h
      cases hr : (p.step i c).run (po.thr i) (k.stateOf p th) with
      | div s => rw [hr] at h; cases h
      | ret l₀ x =>
        rw [hr] at h
        obtain ⟨r, s₁⟩ := x
        exact .inr ⟨th, c, l₀, r, s₁, rfl, hst, hr, h⟩

/-- **A move depends only on the threads it touches, given how its step depends on the memory**
(`hstep`: from the same thread entry, equal but for memory, the step gives the same events, ends
alike but for memory, with the same memory events, and memories after it related by `P`): from a
configuration whose entries there are equal but for memory, the thread makes the same move, with
the same events and fault, to a configuration whose entries there are equal but for memory, and
whose memory is the one it had, or is related by `P` (`move_local` for a blind program; the keyed
form, `move_key_local`). The step from the second configuration may run at another pool oracle
`po'` (`move_relabel_local_on`, `Pool.Keyed`), the only part of a move that reads the
oracle. A wake-up on a predicate reads the memory, so the predicate must be constant (`hc`). -/
theorem move_local_of {p : Prog σ μ ε E C R M} {po po' : POrc} {k k' k₁ : Cfg σ μ E C R}
    {i : Tid} {l : List (Ev E M)} {res : Except (Fault ε) Unit} (P : μ → μ → Prop)
    (hstep : ∀ th th' c l₀ r s₁, k.get i = some th → k'.get i = some th' → Thr.Eqv p th th' →
      th.status = .run c → (p.step i c).run (po.thr i) (k.stateOf p th) = .ret l₀ (r, s₁) →
      k.answer p i th l₀ (r, s₁) = .ret l (res, k₁) →
      ∃ r' s₁', (p.step i c).run (po'.thr i) (k'.stateOf p th') = .ret l₀ (r', s₁') ∧
        p.REqv r r' ∧ p.SEq s₁ s₁' ∧ p.ext k.mem (p.L.get s₁) = p.ext k'.mem (p.L.get s₁') ∧
        P (p.L.get s₁) (p.L.get s₁'))
    (h : move p po k i = some (.ret l (res, k₁)))
    (hag : ∀ t, Touches i l t → Cfg.Agrees p k k' t)
    (hc : ∀ th q c, k.get i = some th → th.status = .blocked (.cond q c) → ∀ m m', q m = q m') :
    ∃ k₁', move p po' k' i = some (.ret l (res, k₁')) ∧
      (∀ t, Touches i l t → Cfg.Agrees p k₁ k₁' t) ∧
      ((k₁.mem = k.mem ∧ k₁'.mem = k'.mem) ∨ P k₁.mem k₁'.mem) := by
  have hi := (hag i (touches_self i l)).1
  unfold move at h ⊢
  cases hth : k.get i with
  | none => rw [hth] at h; cases h
  | some th =>
    rw [hth] at h hi
    obtain ⟨th', hth', he⟩ := hi.some_left
    rw [hth']
    dsimp only at h ⊢
    rw [← he.status]
    cases hst : th.status with
    | done r => rw [hst] at h; cases h
    | run c =>
      rw [hst] at h
      simp only [Option.some.injEq] at h ⊢
      cases hr : (p.step i c).run (po.thr i) (k.stateOf p th) with
      | div s => rw [hr] at h; cases h
      | ret l₀ x =>
        rw [hr] at h
        obtain ⟨r, s₁⟩ := x
        obtain ⟨r', s₁', hr', hrr, hss, hxx, hP⟩ := hstep th th' c l₀ r s₁ hth hth' he hst hr h
        rw [hr']
        obtain ⟨k₁', ha', hag'⟩ := Cfg.answer_local hth hth' he hrr hss hxx h hag
        exact ⟨k₁', ha', hag', .inr (by rw [Cfg.answer_mem h, Cfg.answer_mem ha']; exact hP)⟩
    | blocked w =>
      rw [hst] at h
      cases w with
      | join u g =>
        dsimp only at h ⊢
        have hu : Touches i l u := by
          obtain ⟨pe, hl, hpe⟩ := Cfg.resume_join_evs h
          rw [hl]; exact touches_named (List.mem_singleton_self _) hpe
        have hku' := (hag u hu).1
        simp only [Cfg.resume] at h ⊢
        cases hku : k.get u with
        | none =>
          rw [hku] at hku'
          rw [hku'.none_left]
          simp only [hku, Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          exact ⟨k', rfl, hag, .inl ⟨rfl, rfl⟩⟩
        | some v =>
          rw [hku] at hku'
          obtain ⟨v', hkv', hv⟩ := hku'.some_left
          simp only [hku] at h
          rw [hkv']
          dsimp only
          rw [← hv.status]
          cases hvs : v.status with
          | done r =>
            simp only [hvs] at h ⊢
            rw [← hv.joined, ← hv.detached]
            split at h
            · rename_i hj
              simp only [hj, ↓reduceIte, Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at h ⊢
              obtain ⟨rfl, rfl, rfl⟩ := h
              exact ⟨k', ⟨rfl, rfl, rfl⟩, hag, .inl ⟨rfl, rfl⟩⟩
            · rename_i hj
              split at h
              · rename_i hd
                simp only [hj, hd, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, T.ret.injEq,
                  Prod.mk.injEq] at h ⊢
                obtain ⟨rfl, rfl, rfl⟩ := h
                exact ⟨k', ⟨rfl, rfl, rfl⟩, hag, .inl ⟨rfl, rfl⟩⟩
              rename_i hd
              simp only [hj, hd, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, T.ret.injEq,
                Prod.mk.injEq] at h ⊢
              obtain ⟨rfl, rfl, rfl⟩ := h
              have hiu : i ≠ u := by
                rintro rfl; rw [hth] at hku; cases hku; rw [hst] at hvs; cases hvs
              refine ⟨_, ⟨rfl, rfl, rfl⟩, fun t ht => ⟨?_, (hag t ht).2⟩, .inl ⟨rfl, rfl⟩⟩
              rw [Cfg.get_wake k _ hth hku hiu, Cfg.get_wake k' _ hth' hkv' hiu]
              split
              · exact .some (he.with_status _)
              · split
                · exact .some (hv.with_joined _)
                · exact (hag t ht).1
          | run _ | blocked _ =>
            simp only [hvs] at h ⊢
            rw [← hv.detached]
            split at h
            · rename_i hd
              simp only [hd, ↓reduceIte, Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at h ⊢
              obtain ⟨rfl, rfl, rfl⟩ := h
              exact ⟨k', ⟨rfl, rfl, rfl⟩, hag, .inl ⟨rfl, rfl⟩⟩
            · rename_i hd
              split at h
              · -- the pending fault's event is global: it touches every thread, so `k` and `k'`
                -- agree on every wait the fault reads
                rename_i hp
                simp only [Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at h
                obtain ⟨rfl, rfl, rfl⟩ := h
                have hall : ∀ t, Cfg.Agrees p k k' t := fun t =>
                  hag t (touches_global (List.mem_singleton_self _) rfl)
                rw [← Cfg.joinPending_agrees hall u]
                refine ⟨k', ?_, hag, .inl ⟨rfl, rfl⟩⟩
                simp only [hd, hp, Bool.false_eq_true, ↓reduceIte]
              · cases h
      | detach u c =>
        dsimp only at h ⊢
        have hu : Touches i l u := by
          obtain ⟨pe, hl, hpe⟩ := Cfg.resume_detach_evs h
          rw [hl]; exact touches_named (List.mem_singleton_self _) hpe
        have hku' := (hag u hu).1
        simp only [Cfg.resume] at h ⊢
        cases hku : k.get u with
        | none =>
          rw [hku] at hku'
          rw [hku'.none_left]
          simp only [hku, Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          exact ⟨k', rfl, hag, .inl ⟨rfl, rfl⟩⟩
        | some v =>
          rw [hku] at hku'
          obtain ⟨v', hkv', hv⟩ := hku'.some_left
          simp only [hku] at h
          rw [hkv']
          dsimp only
          rw [← hv.joined, ← hv.detached]
          split at h
          · rename_i hj
            simp only [hj, ↓reduceIte, Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at h ⊢
            obtain ⟨rfl, rfl, rfl⟩ := h
            exact ⟨k', ⟨rfl, rfl, rfl⟩, hag, .inl ⟨rfl, rfl⟩⟩
          · rename_i hj
            split at h
            · rename_i hd
              simp only [hj, hd, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, T.ret.injEq,
                Prod.mk.injEq] at h ⊢
              obtain ⟨rfl, rfl, rfl⟩ := h
              exact ⟨k', ⟨rfl, rfl, rfl⟩, hag, .inl ⟨rfl, rfl⟩⟩
            rename_i hd
            simp only [hj, hd, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, T.ret.injEq,
              Prod.mk.injEq] at h ⊢
            obtain ⟨rfl, rfl, rfl⟩ := h
            refine ⟨_, ⟨rfl, rfl, rfl⟩, fun t ht => ⟨?_, ?_⟩,
              .inl ⟨Cfg.detachT_mem .., Cfg.detachT_mem ..⟩⟩
            · rw [Cfg.get_detachT k _ hth hku, Cfg.get_detachT k' _ hth' hkv']
              split
              · exact .some ⟨he.id, he.st, rfl, he.hist, he.joined, by rw [he.detached], he.kids⟩
              · split
                · exact .some (hv.with_detached _)
                · exact (hag t ht).1
            · simp only [Cfg.bar?, Cfg.rdv?, Cfg.detachT_bars, Cfg.detachT_rdvs]
              exact (hag t ht).2
      | cond q c =>
        simp only [Cfg.resume] at h ⊢
        rw [hc th q c hth hst k'.mem k.mem]
        split at h
        · rename_i hq
          simp only [hq, ↓reduceIte, Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at h ⊢
          obtain ⟨rfl, rfl, rfl⟩ := h
          refine ⟨_, ⟨rfl, rfl, rfl⟩, fun t ht => ⟨?_, (hag t ht).2⟩, .inl ⟨rfl, rfl⟩⟩
          rw [Cfg.get_unblock k c hth, Cfg.get_unblock k' c hth']
          split
          · exact .some (he.with_status _)
          · exact (hag t ht).1
        · cases h
      | bar q =>
        obtain ⟨k₁', h1, h2⟩ := Cfg.barMove_local hth hth' he h hag
        exact ⟨k₁', h1, h2, .inl ⟨Cfg.barMove_mem h, Cfg.barMove_mem h1⟩⟩

end FVM.Concurrency
