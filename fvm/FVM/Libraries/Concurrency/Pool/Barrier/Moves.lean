import FVM.Libraries.Concurrency.Pool.Basic
import FVM.Libraries.Concurrency.Pool.Barrier.Commute

/-!
# The pool's barrier moves that commute

The pool answers a barrier request by a move of its thread (`Cfg.barMove`; docs: pool, "Barriers in
the pool"). Two such moves of two threads at one barrier touch a common object, so the re-orderings
that keep the order of every thread and barrier never swap them. Some commute all the same, by the
commutation of the barrier's operations (`BarOp.commute`, `Pool.Barrier.Commute`):

* **Configurations equal up to order** (`Cfg.PermBars`): the same memory, threads and rendezvous
  objects, and at each id barrier objects equal up to the order of the phase's arrivals and of the
  members gone (`Bar.Perm`). A barrier move answers alike from both
  (`Cfg.barMove_perm`): the same events, the
  same fault for the same reason, and configurations equal up to order after it.
* **Two arrivals or drops commute** (`Cfg.barMove_commute`): moves of two threads at one barrier,
  of which the first completes no phase and the second, counted first, would complete none either,
  and whose checks on the pending count and the completion pass in the other order
  (`BarOp.Fits`), answer in the other order with the same events, and end in configurations equal
  up to order.
* **A leave commutes** with another thread's arrival or drop that it does not wait for
  (`Cfg.barMove_leave_commute`, `Cfg.barMove_commute_leave`), and with another thread's leave
  (`Cfg.barMove_leaves_commute`), ending in the same configuration: a leave changes only its thread,
  and reads only that its phase has completed, which stays true. A wait at a strict barrier that
  faults in a stuck pool reads every thread, and commutes with nothing.
* **One arrival that completes no phase** (`Cfg.barMove_arrive_open`), provisional: the pool
  answers it by its arrive event, the barrier records it and keeps its phase, the thread waits for
  that phase, and nothing else changes. `Pool.Barrier.Cohort` chains such arrivals.
-/

namespace FVM.Concurrency

variable {σ μ ε E C R M : Type}

/-- **The operation a barrier request asks of its barrier**, made by thread `i`: the barrier, with
an arrival or a drop (`BarOp`); none for a creation or a wait for a phase. -/
def BarReq.op? (i : Tid) : BarReq C → Option (Tid × BarOp)
  | .arrive b key _ opt => some (b, .arrive i (opt.arr key))
  | .drop b _ _ => some (b, .drop i)
  | _ => none

/-- The operation a thread's request asks is that thread's. -/
theorem BarReq.op?_tid {i b : Tid} {r : BarReq C} {x : BarOp} (h : r.op? i = some (b, x)) :
    x.tid = i := by
  cases r <;> simp only [BarReq.op?, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at h <;>
    obtain ⟨-, rfl⟩ := h <;> rfl

/-- **The move that answers an arrival or a drop**: a fault if the barrier does not exist or
faults; otherwise the barrier after the operation, the thread's event, which depends only on the
phase the operation counts in (`BarOp.evPhase`), and its status, which depends only on the phase it
came in. -/
theorem Cfg.barMove_op {i b : Tid} {th : Thr σ μ E C R} {r : BarReq C} {x : BarOp}
    (hx : r.op? i = some (b, x)) :
    ∃ (ev : Nat → PoolEv E M) (st : Nat → Status μ C R), ∀ k : Cfg σ μ E C R,
      k.barMove (ε := ε) i th r = some (match k.bar? b with
        | none => .ret [(i, .badBar b .absent)] (.error (.bar b .absent), k)
        | some o => match x.apply o with
          | .ok o₁ => .ret [(i, ev (x.evPhase o))]
              (.ok (), (k.setBar o₁).upd i { th with status := st o.phase })
          | .error w => .ret [(i, .badBar b w)] (.error (.bar b w), k)) := by
  cases r with
  | arrive b' key c opt =>
    simp only [BarReq.op?, Option.some.injEq, Prod.mk.injEq] at hx
    obtain ⟨rfl, rfl⟩ := hx
    refine ⟨fun n => .arrive b' n opt.kd (opt.arr key), fun n => opt.after b' n c, fun k => ?_⟩
    dsimp only [Cfg.barMove, BarOp.apply]
    cases k.bar? b' with
    | none => rfl
    | some o =>
      dsimp only
      cases o.arrive i (opt.arr key) <;> rfl
  | drop b' kd c =>
    simp only [BarReq.op?, Option.some.injEq, Prod.mk.injEq] at hx
    obtain ⟨rfl, rfl⟩ := hx
    refine ⟨fun n => .drop b' n kd, fun _ => .run c, fun k => ?_⟩
    dsimp only [Cfg.barMove, BarOp.apply]
    cases k.bar? b' with
    | none => rfl
    | some o =>
      dsimp only
      cases o.drop i <;> rfl
  | new => simp [BarReq.op?] at hx
  | phase => simp [BarReq.op?] at hx
  | test => simp [BarReq.op?] at hx
  | free => simp [BarReq.op?] at hx
  | rdv => simp [BarReq.op?] at hx

/-! ## Configurations equal up to order -/

/-- **Two configurations equal up to the order of their barriers' arrivals and members gone**: the
same memory, threads and rendezvous objects, and at each id barrier objects equal up to order
(`Bar.Perm`), or none. A barrier move answers alike from both (`Cfg.barMove_perm`). -/
structure Cfg.PermBars (k k' : Cfg σ μ E C R) : Prop where
  /-- the same memory -/
  mem : k'.mem = k.mem
  /-- the same threads -/
  thr : k'.thr = k.thr
  /-- at each id, barrier objects equal up to order, or none -/
  bar : ∀ b, Option.Rel Bar.Perm (k.bar? b) (k'.bar? b)
  /-- the same rendezvous objects -/
  rdvs : k'.rdvs = k.rdvs

private theorem rel_symm {α : Type} {r : α → α → Prop} (hr : ∀ a b, r a b → r b a) :
    ∀ {x y : Option α}, Option.Rel r x y → Option.Rel r y x
  | _, _, .none => .none
  | _, _, .some h => .some (hr _ _ h)

private theorem rel_trans {α : Type} {r : α → α → Prop}
    (hr : ∀ a b c, r a b → r b c → r a c) :
    ∀ {x y z : Option α}, Option.Rel r x y → Option.Rel r y z → Option.Rel r x z
  | _, _, _, .none, .none => .none
  | _, _, _, .some h, .some h' => .some (hr _ _ _ h h')

private theorem rel_refl {α : Type} {r : α → α → Prop} (hr : ∀ a, r a a) :
    ∀ x : Option α, Option.Rel r x x
  | none => .none
  | some a => .some (hr a)

namespace Cfg.PermBars

/-- A configuration is equal up to order to itself. -/
theorem refl (k : Cfg σ μ E C R) : k.PermBars k :=
  ⟨rfl, rfl, fun b => rel_refl Bar.Perm.refl (k.bar? b), rfl⟩

/-- Equality up to order is symmetric. -/
theorem symm {k k' : Cfg σ μ E C R} (h : k.PermBars k') : k'.PermBars k :=
  ⟨h.mem.symm, h.thr.symm, fun b => rel_symm (fun _ _ => Bar.Perm.symm) (h.bar b), h.rdvs.symm⟩

/-- Equality up to order is transitive. -/
theorem trans {k₁ k₂ k₃ : Cfg σ μ E C R} (h₁ : k₁.PermBars k₂) (h₂ : k₂.PermBars k₃) :
    k₁.PermBars k₃ :=
  ⟨h₂.mem.trans h₁.mem, h₂.thr.trans h₁.thr,
    fun b => rel_trans (r := Bar.Perm) (fun _ _ _ => Bar.Perm.trans) (h₁.bar b) (h₂.bar b),
    h₂.rdvs.trans h₁.rdvs⟩

variable {k k' : Cfg σ μ E C R}

/-- Configurations equal up to order have the same threads. -/
theorem get (h : k.PermBars k') (t : Tid) : k'.get t = k.get t := by
  simp only [Cfg.get, h.thr]

/-- **Updating a barrier by objects equal up to order keeps equality up to order.** -/
theorem setBar (h : k.PermBars k') {o o' : Bar} (ho : o.Perm o') :
    (k.setBar o).PermBars (k'.setBar o') where
  mem := h.mem
  thr := h.thr
  bar b := by
    rw [Cfg.bar?_setBar, Cfg.bar?_setBar, ho.id]
    by_cases hb : b = o.id
    · simp only [hb, ↓reduceIte]
      have hr := h.bar o.id
      revert hr
      cases k.bar? o.id <;> cases k'.bar? o.id <;> intro hr <;> cases hr
      · exact .none
      · exact .some ho
    · simp only [hb, ↓reduceIte]
      exact h.bar b
  rdvs := h.rdvs

/-- Updating a thread alike keeps equality up to order. -/
theorem upd (h : k.PermBars k') (t : Tid) (th : Thr σ μ E C R) :
    (k.upd t th).PermBars (k'.upd t th) where
  mem := h.mem
  thr := by simp only [Cfg.upd, h.thr]
  bar := h.bar
  rdvs := h.rdvs

/-- Updating a rendezvous alike keeps equality up to order. -/
theorem setRdv (h : k.PermBars k') (o : Rdv) : (k.setRdv o).PermBars (k'.setRdv o) where
  mem := h.mem
  thr := h.thr
  bar := h.bar
  rdvs := by simp only [Cfg.setRdv, h.rdvs]

/-- Creating a rendezvous alike keeps equality up to order. -/
theorem createRdv (h : k.PermBars k') (i : Tid) (th : Thr σ μ E C R) (s : Bool) (c : C)
    (eo : Bool) : (k.createRdv i th s c eo).PermBars (k'.createRdv i th s c eo) where
  mem := h.mem
  thr := by simp only [Cfg.createRdv, Cfg.upd, h.thr]
  bar := h.bar
  rdvs := by simp only [Cfg.createRdv, Cfg.upd, h.rdvs]

/-- Creating a barrier alike keeps equality up to order. -/
theorem create (h : k.PermBars k') (i : Tid) (th : Thr σ μ E C R) (n : Nat) (s : Bool) (c : C)
    (eo : Bool) : (k.create i th n s c eo).PermBars (k'.create i th n s c eo) where
  mem := h.mem
  thr := by simp only [Cfg.create, Cfg.upd, h.thr]
  bar b := by
    have hr := h.bar b
    simp only [Cfg.bar?] at hr
    simp only [Cfg.bar?, Cfg.create, List.find?_append]
    revert hr
    cases k.bars.find? (·.id == b) <;> cases k'.bars.find? (·.id == b) <;> intro hr <;> cases hr
    · exact rel_refl Bar.Perm.refl _
    · exact .some (by assumption)
  rdvs := h.rdvs

/-- **A thread can move alike in configurations equal up to order**: a barrier's phase is the same
in both, and so is a rendezvous. -/
theorem live (h : k.PermBars k') (s : Status μ C R) : k'.live s = k.live s := by
  cases s with
  | blocked w =>
    cases w with
    | join t c =>
      simp only [Cfg.live, Cfg.joinWakes, h.get,
        Cfg.joinPending_congr (k := k') (k' := k) (fun a => by rw [h.get])]
    | bar r =>
      cases r with
      | phase b n c =>
        simp only [Cfg.live]
        match k.bar? b, k'.bar? b, h.bar b with
        | none, none, .none => rfl
        | some _, some _, .some ho => simp only [ho.phase]
      | rdv q =>
        cases q with
        | gathered r n _ c => simp only [Cfg.live, Cfg.rdv?, h.rdvs]
        | _ => rfl
      | _ => rfl
    | _ => rfl
  | _ => rfl

/-- **Configurations equal up to order are stuck alike.** -/
theorem stuck (h : k.PermBars k') : k'.stuck = k.stuck := by
  simp only [Cfg.stuck, h.thr, h.get, h.live]

end Cfg.PermBars

/-- **Two answers of a move equal up to order**: the same events and outcome, and configurations
equal up to order after them. -/
def MoveT.PermBars : MoveT σ μ ε E C R M → MoveT σ μ ε E C R M → Prop
  | .ret l (r, k), .ret l' (r', k') => l = l' ∧ r = r' ∧ k.PermBars k'
  | .div s, .div s' => s = s'
  | _, _ => False

/-- **A barrier move answers alike from configurations equal up to order**: it moves from both or
from neither, with the same events and outcome, a fault for the same reason
(`BarOp.apply_perm_error`), and ends in configurations equal up to order. -/
theorem Cfg.barMove_perm {k k' : Cfg σ μ E C R} (h : k.PermBars k') (i : Tid)
    (th : Thr σ μ E C R) (r : BarReq C) :
    Option.Rel MoveT.PermBars (k.barMove (ε := ε) (M := M) i th r) (k'.barMove i th r) := by
  cases r with
  | new n s f eo => exact .some ⟨rfl, rfl, h.create i th n s (f th.next) eo⟩
  | arrive b key c opt =>
    dsimp only [Cfg.barMove]
    match k.bar? b, k'.bar? b, h.bar b with
    | none, none, .none => exact .some ⟨rfl, rfl, h⟩
    | some o, some o', .some hP =>
      dsimp only
      cases ho : o.arrive i (opt.arr key) with
      | error w =>
        have ho' : o'.arrive i (opt.arr key) = .error w :=
          BarOp.apply_perm_error (x := .arrive i (opt.arr key)) hP ho
        rw [ho']
        exact .some ⟨rfl, rfl, h⟩
      | ok o₁ =>
        obtain ⟨o₁', ho', hP₁⟩ := BarOp.apply_perm (x := .arrive i (opt.arr key)) hP ho
        simp only [BarOp.apply] at ho'
        rw [ho', hP.phase]
        exact .some ⟨rfl, rfl, (h.setBar hP₁).upd _ _⟩
  | phase b n c =>
    dsimp only [Cfg.barMove]
    match k.bar? b, k'.bar? b, h.bar b with
    | none, none, .none => exact .none
    | some o, some o', .some hP =>
      dsimp only
      rw [hP.phase, hP.strict, h.stuck, hP.dropsFrom]
      by_cases hc : n < o.phase
      · simp only [hc, ↓reduceIte]
        exact .some ⟨rfl, rfl, h.upd _ _⟩
      · by_cases hs : (o.strict && k.stuck) = true
        · simp only [hc, hs, ↓reduceIte]
          exact .some ⟨rfl, rfl, h⟩
        · simp only [hc, hs, ↓reduceIte, Bool.false_eq_true]
          exact .none
  | drop b kd c =>
    dsimp only [Cfg.barMove]
    match k.bar? b, k'.bar? b, h.bar b with
    | none, none, .none => exact .some ⟨rfl, rfl, h⟩
    | some o, some o', .some hP =>
      dsimp only
      cases ho : o.drop i with
      | error w =>
        have ho' : o'.drop i = .error w := BarOp.apply_perm_error (x := .drop i) hP ho
        rw [ho']
        exact .some ⟨rfl, rfl, h⟩
      | ok o₁ =>
        obtain ⟨o₁', ho', hP₁⟩ := BarOp.apply_perm (x := .drop i) hP ho
        simp only [BarOp.apply] at ho'
        rw [ho', show o'.dropPhase i = o.dropPhase i from hP.evPhase (.drop i)]
        exact .some ⟨rfl, rfl, (h.setBar hP₁).upd _ _⟩
  | test b sel f =>
    dsimp only [Cfg.barMove]
    match k.bar? b, k'.bar? b, h.bar b with
    | none, none, .none => exact .some ⟨rfl, rfl, h⟩
    | some o, some o', .some hP =>
      dsimp only
      rw [Bar.testDone_congr hP.phase, Bar.answer_congr hP.phase, hP.phase, hP.freed, hP.dropsFrom]
      split
      · exact .some ⟨rfl, rfl, h⟩
      · exact .some ⟨rfl, rfl, (h.setBar (hP.observe sel)).upd _ _⟩
  | free b c =>
    dsimp only [Cfg.barMove]
    match k.bar? b, k'.bar? b, h.bar b with
    | none, none, .none => exact .some ⟨rfl, rfl, h⟩
    | some o, some o', .some hP =>
      dsimp only
      rw [hP.freed]
      split
      · exact .some ⟨rfl, rfl, h⟩
      · exact .some ⟨rfl, rfl, (h.setBar hP.free).upd _ _⟩
  | rdv q =>
    have hr : ∀ r, k'.rdv? r = k.rdv? r := fun r => by simp only [Cfg.rdv?, h.rdvs]
    cases q with
    | new s f eo => exact .some ⟨rfl, rfl, h.createRdv i th s (f th.next) eo⟩
    | meet r key ms v kd f =>
      dsimp only [Cfg.barMove, Cfg.rdvMove]
      rw [hr r]
      cases k.rdv? r with
      | none => exact .some ⟨rfl, rfl, h⟩
      | some o =>
        dsimp only
        cases o.meet i key ms v with
        | error w => exact .some ⟨rfl, rfl, h⟩
        | ok p => exact .some ⟨rfl, rfl, (h.setRdv p.1).upd _ _⟩
    | gathered r n _ f =>
      dsimp only [Cfg.barMove, Cfg.rdvMove]
      rw [hr r, h.stuck]
      cases k.rdv? r with
      | none => exact .none
      | some o =>
        dsimp only
        cases o.result n with
        | some g => exact .some ⟨rfl, rfl, h.upd _ _⟩
        | none =>
          dsimp only
          by_cases hs : (o.strict && k.stuck) = true
          · simp only [hs, ↓reduceIte]
            exact .some ⟨rfl, rfl, h⟩
          · simp only [hs, ↓reduceIte, Bool.false_eq_true]
            exact .none
    | quit r kd c =>
      dsimp only [Cfg.barMove, Cfg.rdvMove]
      rw [hr r]
      cases k.rdv? r with
      | none => exact .some ⟨rfl, rfl, h⟩
      | some o =>
        dsimp only
        cases o.quit i with
        | error w => exact .some ⟨rfl, rfl, h⟩
        | ok o' => exact .some ⟨rfl, rfl, (h.setRdv o').upd _ _⟩

/-! ## Every move answers alike -/

namespace Cfg.PermBars

variable {k k' : Cfg σ μ E C R}

/-- A configuration equal up to order to another is that one with its barriers. -/
theorem withBars (h : k.PermBars k') : k' = { k with bars := k'.bars } := by
  obtain ⟨m, t, b, d⟩ := k
  obtain ⟨m', t', b', d'⟩ := k'
  obtain ⟨hm, ht, -, hd⟩ := h
  simp only at hm ht hd
  subst hm ht hd
  rfl

/-- **A configuration whose barriers are another's is equal up to order to it with the barriers
of a configuration equal up to order to that other.** -/
theorem setBars (h : k.PermBars k') {k₁ : Cfg σ μ E C R} (hb : k₁.bars = k.bars) :
    k₁.PermBars { k₁ with bars := k'.bars } where
  mem := rfl
  thr := rfl
  bar b := by
    have e : k₁.bar? b = k.bar? b := by simp only [Cfg.bar?, hb]
    rw [e]
    exact h.bar b
  rdvs := rfl

end Cfg.PermBars

/-- A configuration's threads do not depend on its barriers. -/
@[simp] theorem Cfg.get_withBars (k : Cfg σ μ E C R) (bs : List Bar) (t : Tid) :
    ({ k with bars := bs } : Cfg σ μ E C R).get t = k.get t := rfl

/-- Replacing the barriers keeps whether two joins of a thread are pending. -/
@[simp] theorem Cfg.joinPending_withBars (k : Cfg σ μ E C R) (bs : List Bar) (t : Tid) :
    ({ k with bars := bs } : Cfg σ μ E C R).joinPending t = k.joinPending t := rfl

/-- **A step's answer does not read the barriers**: with other barriers, the same events and
outcome, and the configuration after it with those barriers. -/
theorem Cfg.answer_withBars {p : Prog σ μ ε E C R M} {k k₁ : Cfg σ μ E C R} {i : Tid}
    {th : Thr σ μ E C R} {l : List E} {x : Except ε (Next σ μ C R) × σ}
    {l' : List (Ev E M)} {r : Except (Fault ε) Unit} (bs : List Bar)
    (h : k.answer p i th l x = .ret l' (r, k₁)) :
    ({ k with bars := bs } : Cfg σ μ E C R).answer p i th l x =
      .ret l' (r, { k₁ with bars := bs }) := by
  obtain ⟨_ | nx, s'⟩ := x
  · simp only [Cfg.answer] at h ⊢
    cases h
    rfl
  · simp only [Cfg.answer] at h ⊢
    split at h <;> cases h <;> rfl

/-- **Every move answers alike from configurations equal up to order**: a step and the wake-ups
other than a barrier's read no barrier, and a barrier move answers alike (`Cfg.barMove_perm`). -/
theorem Cfg.move_perm {p : Prog σ μ ε E C R M} {po : POrc} {k k' : Cfg σ μ E C R}
    (h : k.PermBars k') (i : Tid) : Option.Rel MoveT.PermBars (move p po k i) (move p po k' i) := by
  have hk := h.withBars
  unfold move
  rw [h.get i]
  cases hg : k.get i with
  | none => exact .none
  | some th =>
    dsimp only
    cases hs : th.status with
    | run c =>
      rw [hk]
      dsimp only
      have hst : ({ k with bars := k'.bars } : Cfg σ μ E C R).stateOf p th = k.stateOf p th := rfl
      rw [hst]
      cases hr : (p.step i c).run (po.thr i) (k.stateOf p th) with
      | div s => exact .some rfl
      | ret l x =>
        simp only [Cfg.answerT]
        obtain ⟨_ | nx, s'⟩ := x
        · cases ha : k.answer p i th l (.error _, s') with
          | div s => simp [Cfg.answer] at ha
          | ret l' y =>
            obtain ⟨r, k₁⟩ := y
            rw [Cfg.answer_withBars _ ha]
            exact .some ⟨rfl, rfl, h.setBars (Cfg.answer_bars ha)⟩
        · cases ha : k.answer p i th l (.ok nx, s') with
          | div s => simp only [Cfg.answer] at ha; split at ha <;> cases ha
          | ret l' y =>
            obtain ⟨r, k₁⟩ := y
            rw [Cfg.answer_withBars _ ha]
            exact .some ⟨rfl, rfl, h.setBars (Cfg.answer_bars ha)⟩
    | done r => exact .none
    | blocked w =>
      cases w with
      | bar q => exact Cfg.barMove_perm h i th q
      | join t f =>
        rw [hk]
        simp only [Cfg.resume, Cfg.get_withBars, Cfg.joinPending_withBars]
        cases hu : k.get t with
        | none => exact .some ⟨rfl, rfl, h.setBars rfl⟩
        | some u =>
          dsimp only
          split
          · split
            · exact .some ⟨rfl, rfl, h.setBars rfl⟩
            · split
              · exact .some ⟨rfl, rfl, h.setBars rfl⟩
              · exact .some ⟨rfl, rfl, h.setBars rfl⟩
          · split
            · exact .some ⟨rfl, rfl, h.setBars rfl⟩
            · by_cases hp : k.joinPending t = true
              · simp only [hp, ↓reduceIte]
                exact .some ⟨rfl, rfl, h.setBars rfl⟩
              · simp only [hp, Bool.false_eq_true, ↓reduceIte]
                exact .none
      | cond q c =>
        rw [hk]
        simp only [Cfg.resume]
        split
        · exact .some ⟨rfl, rfl, h.setBars rfl⟩
        · exact .none
      | detach t c =>
        rw [hk]
        simp only [Cfg.resume, Cfg.get_withBars]
        cases hu : k.get t with
        | none => exact .some ⟨rfl, rfl, h.setBars rfl⟩
        | some u =>
          dsimp only
          split
          · exact .some ⟨rfl, rfl, h.setBars rfl⟩
          · split
            · exact .some ⟨rfl, rfl, h.setBars rfl⟩
            · by_cases hti : t = i
              · simp only [Cfg.detachT, hti, ↓reduceIte]
                exact .some ⟨rfl, rfl, h.setBars rfl⟩
              · simp only [Cfg.detachT, hti, ↓reduceIte]
                exact .some ⟨rfl, rfl, h.setBars rfl⟩

/-! ## Moves that commute -/

/-- Updating two threads commutes. -/
theorem Cfg.upd_comm (k : Cfg σ μ E C R) {i j : Tid} {A B : Thr σ μ E C R} (hA : A.id = i)
    (hB : B.id = j) (hij : i ≠ j) : (k.upd i A).upd j B = (k.upd j B).upd i A := by
  simp only [Cfg.upd, List.map_map]
  congr 1
  apply List.map_congr_left
  intro u _
  by_cases hi : u.id = i <;> by_cases hj : u.id = j <;> simp_all [Function.comp, Ne.symm hij]

/-- Updating a barrier twice keeps the second object. -/
theorem Cfg.setBar_setBar (k : Cfg σ μ E C R) {o o' : Bar} (h : o'.id = o.id) :
    (k.setBar o).setBar o' = k.setBar o' := by
  simp only [Cfg.setBar, List.map_map]
  congr 1
  apply List.map_congr_left
  intro u _
  by_cases hu : u.id = o.id <;> simp_all [Function.comp]

/-- Updating a barrier and a thread commutes. -/
theorem Cfg.upd_setBar (k : Cfg σ μ E C R) (i : Tid) (A : Thr σ μ E C R) (o : Bar) :
    (k.upd i A).setBar o = (k.setBar o).upd i A := rfl

/-- Updating a thread keeps the barriers. -/
@[simp] theorem Cfg.bar?_upd (k : Cfg σ μ E C R) (t : Tid) (th : Thr σ μ E C R) (b : Tid) :
    (k.upd t th).bar? b = k.bar? b := rfl

/-- The barrier an update puts at its own id is found there. -/
theorem Cfg.bar?_setBar_self {k : Cfg σ μ E C R} {o o₁ : Bar} {b : Tid} (hb : k.bar? b = some o)
    (h : o₁.id = b) : (k.setBar o₁).bar? b = some o₁ := by
  simp [Cfg.bar?_setBar, h, hb]

/-- **Two arrivals or drops of two threads at one barrier commute** when the first completes no
phase and the second, counted first, would complete none either, and their checks on the pending
count and the completion pass in the other order (`BarOp.commute`): in the other order the pool
answers both, with the same events, and ends in a configuration equal up to order. -/
theorem Cfg.barMove_commute {k k₁ k₂ : Cfg σ μ E C R} {i j b : Tid} {thi thj : Thr σ μ E C R}
    {ri rj : BarReq C} {x y : BarOp} {li lj : List (Ev E M)} (hij : i ≠ j) (hti : thi.id = i)
    (htj : thj.id = j) (hx : ri.op? i = some (b, x)) (hy : rj.op? j = some (b, y))
    (h₁ : k.barMove (ε := ε) i thi ri = some (.ret li (.ok (), k₁)))
    (h₂ : k₁.barMove (ε := ε) j thj rj = some (.ret lj (.ok (), k₂)))
    (hp : (k₁.bar? b).map Bar.phase = (k.bar? b).map Bar.phase)
    (hc : ∀ o, k.bar? b = some o → (y.record o).full = false)
    (hs : ∀ o, k.bar? b = some o → y.Fits o ∧ x.Fits (y.record o)) :
    ∃ k₁' k₂', k.barMove (ε := ε) j thj rj = some (.ret lj (.ok (), k₁')) ∧
      k₁'.barMove (ε := ε) i thi ri = some (.ret li (.ok (), k₂')) ∧ k₂.PermBars k₂' := by
  obtain ⟨evx, stx, Hx⟩ := Cfg.barMove_op (ε := ε) (M := M) (th := thi) hx
  obtain ⟨evy, sty, Hy⟩ := Cfg.barMove_op (ε := ε) (M := M) (th := thj) hy
  rw [Hx] at h₁
  rw [Hy] at h₂
  cases hb : k.bar? b with
  | none => simp [hb] at h₁
  | some o =>
    cases ho : x.apply o with
    | error w => simp [hb, ho] at h₁
    | ok o₁ =>
      simp only [hb, ho, Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at h₁
      obtain ⟨rfl, -, rfl⟩ := h₁
      have hb₁ := Cfg.bar?_setBar_self (k := k) hb ((BarOp.apply_id ho).trans (Cfg.bar?_id hb))
      rw [Cfg.bar?_upd, hb₁] at hp h₂
      simp only [hb, Option.map_some, Option.some.injEq] at hp
      cases hy₁ : y.apply o₁ with
      | error w => simp [hy₁] at h₂
      | ok o₂ =>
        simp only [hy₁, Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at h₂
        obtain ⟨rfl, -, rfl⟩ := h₂
        obtain ⟨o₁', o₂', hy', hp', hx', hP⟩ :=
          BarOp.commute (.inl (by rw [BarReq.op?_tid hx, BarReq.op?_tid hy]; exact hij)) ho hy₁ hp
            (hc o hb) (hs o hb)
        have hb₁' :=
          Cfg.bar?_setBar_self (k := k) hb ((BarOp.apply_id hy').trans (Cfg.bar?_id hb))
        have hxy : x.tid ≠ y.tid := by rw [BarReq.op?_tid hx, BarReq.op?_tid hy]; exact hij
        have hey := BarOp.evPhase_apply_other hxy ho hp (hc o hb)
        have hex := BarOp.evPhase_apply_other (Ne.symm hxy) hy' hp'
          ((BarOp.apply_phase_eq_iff ho).mp hp)
        refine ⟨(k.setBar o₁').upd j { thj with status := sty o.phase },
          ((k.setBar o₂').upd i { thi with status := stx o.phase }).upd j
            { thj with status := sty o.phase }, ?_, ?_, ?_⟩
        · rw [Hy, hb]; simp only [hy', hey]
        · rw [Hx, Cfg.bar?_upd, hb₁']
          simp only [hx', hp', hex, Option.some.injEq, T.ret.injEq, true_and]
          rw [Cfg.upd_setBar, Cfg.setBar_setBar _ (BarOp.apply_id hx'),
            ← Cfg.upd_comm _ (A := { thi with status := stx o.phase })
              (B := { thj with status := sty o.phase }) hti htj hij]
        · rw [Cfg.upd_setBar, Cfg.setBar_setBar _ (BarOp.apply_id hy₁), hp]
          exact (((Cfg.PermBars.refl k).setBar hP).upd _ _).upd _ _

/-- **The move that answers a wait for a completed phase** is its leave, the thread resumed. -/
theorem Cfg.barMove_leave {k : Cfg σ μ E C R} {i b : Tid} {th : Thr σ μ E C R} {n : Nat} {c : C}
    {o : Bar} (hb : k.bar? b = some o) (hn : n < o.phase) :
    k.barMove (ε := ε) (M := M) i th (.phase b n c) =
      some (.ret [(i, .leave b n (o.dropsFrom n))] (.ok (), k.unblock i th c)) := by
  simp [Cfg.barMove, hb, hn]

/-- A wait for a phase answered without a fault is the leave of a completed phase. -/
theorem Cfg.barMove_leave_ok {k k₁ : Cfg σ μ E C R} {i b : Tid} {th : Thr σ μ E C R} {n : Nat}
    {c : C} {l : List (Ev E M)}
    (h : k.barMove (ε := ε) i th (.phase b n c) = some (.ret l (.ok (), k₁))) :
    ∃ o, k.bar? b = some o ∧ n < o.phase ∧ l = [(i, .leave b n (o.dropsFrom n))] ∧
      k₁ = k.unblock i th c := by
  simp only [Cfg.barMove] at h
  cases hb : k.bar? b with
  | none => simp [hb] at h
  | some o =>
    simp only [hb] at h
    by_cases hn : n < o.phase
    · simp only [hn, ↓reduceIte, Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at h
      exact ⟨o, rfl, hn, h.1.symm, h.2.2.symm⟩
    · by_cases hs : (o.strict && k.stuck) = true <;> simp [hn, hs] at h

/-- **A leave, then another thread's arrival or drop, commute**: the leave changes only its thread,
and the phase it left stays completed. -/
theorem Cfg.barMove_leave_commute {k k₁ k₂ : Cfg σ μ E C R} {i j b b' : Tid}
    {thi thj : Thr σ μ E C R} {n : Nat} {c : C} {rj : BarReq C} {y : BarOp} {li lj : List (Ev E M)}
    (hij : i ≠ j) (hti : thi.id = i) (htj : thj.id = j) (hy : rj.op? j = some (b', y))
    (h₁ : k.barMove (ε := ε) i thi (.phase b n c) = some (.ret li (.ok (), k₁)))
    (h₂ : k₁.barMove (ε := ε) j thj rj = some (.ret lj (.ok (), k₂))) :
    ∃ k₁', k.barMove (ε := ε) j thj rj = some (.ret lj (.ok (), k₁')) ∧
      k₁'.barMove (ε := ε) i thi (.phase b n c) = some (.ret li (.ok (), k₂)) := by
  obtain ⟨o, hb, hn, rfl, rfl⟩ := Cfg.barMove_leave_ok h₁
  obtain ⟨evy, sty, Hy⟩ := Cfg.barMove_op (ε := ε) (M := M) (th := thj) hy
  rw [Hy, Cfg.unblock, Cfg.bar?_upd] at h₂
  cases hb' : k.bar? b' with
  | none => simp [hb'] at h₂
  | some o' =>
    cases hy₁ : y.apply o' with
    | error w => simp [hb', hy₁] at h₂
    | ok o₂ =>
      simp only [hb', hy₁, Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at h₂
      obtain ⟨rfl, -, rfl⟩ := h₂
      refine ⟨(k.setBar o₂).upd j { thj with status := sty o'.phase }, ?_, ?_⟩
      · rw [Hy, hb']
        simp only [hy₁]
      · have hid : o₂.id = b' := (BarOp.apply_id hy₁).trans (Cfg.bar?_id hb')
        obtain ⟨o'', hb'', hn'', hdf⟩ : ∃ o'', ((k.setBar o₂).upd j
            { thj with status := sty o'.phase }).bar? b = some o'' ∧ n < o''.phase ∧
              o''.dropsFrom n = o.dropsFrom n := by
          rw [Cfg.bar?_upd, Cfg.bar?_setBar]
          by_cases he : b = o₂.id
          · have hbb : b' = b := hid.symm.trans he.symm
            subst hbb
            rw [hb] at hb'
            cases hb'
            exact ⟨o₂, by rw [ite_eq_left he, hb]; rfl,
              Nat.lt_of_lt_of_le hn (BarOp.apply_phase hy₁), BarOp.apply_dropsFrom hy₁ hn⟩
          · exact ⟨o, by rw [ite_eq_right he, hb], hn, rfl⟩
        rw [Cfg.barMove_leave hb'' hn'', hdf, Cfg.unblock, Cfg.upd_setBar,
          Cfg.upd_comm _ (A := { thi with status := .run c })
            (B := { thj with status := sty o'.phase }) hti htj hij]

/-- **Another thread's arrival or drop, then a leave of a phase that had completed before it,
commute**: the leave does not wait for it. -/
theorem Cfg.barMove_commute_leave {k k₁ k₂ : Cfg σ μ E C R} {i j b b' : Tid}
    {thi thj : Thr σ μ E C R} {n : Nat} {c : C} {rj : BarReq C} {y : BarOp} {li lj : List (Ev E M)}
    (hij : i ≠ j) (hti : thi.id = i) (htj : thj.id = j) (hy : rj.op? j = some (b', y))
    (h₁ : k.barMove (ε := ε) j thj rj = some (.ret lj (.ok (), k₁)))
    (h₂ : k₁.barMove (ε := ε) i thi (.phase b n c) = some (.ret li (.ok (), k₂)))
    (hn : ∀ o, k.bar? b = some o → n < o.phase) :
    ∃ k₁', k.barMove (ε := ε) i thi (.phase b n c) = some (.ret li (.ok (), k₁')) ∧
      k₁'.barMove (ε := ε) j thj rj = some (.ret lj (.ok (), k₂)) := by
  obtain ⟨evy, sty, Hy⟩ := Cfg.barMove_op (ε := ε) (M := M) (th := thj) hy
  rw [Hy] at h₁
  cases hb' : k.bar? b' with
  | none => simp [hb'] at h₁
  | some o' =>
    cases hy₁ : y.apply o' with
    | error w => simp [hb', hy₁] at h₁
    | ok o₂ =>
      simp only [hb', hy₁, Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at h₁
      obtain ⟨rfl, -, rfl⟩ := h₁
      obtain ⟨o'', hb'', -, rfl, rfl⟩ := Cfg.barMove_leave_ok h₂
      rw [Cfg.bar?_upd, Cfg.bar?_setBar] at hb''
      obtain ⟨o, hb, hdf⟩ : ∃ o, k.bar? b = some o ∧ o''.dropsFrom n = o.dropsFrom n := by
        split at hb''
        · rename_i he
          have hbb : b' = b :=
            ((BarOp.apply_id hy₁).trans (Cfg.bar?_id hb')).symm.trans he.symm
          subst hbb
          simp only [hb', Option.map_some, Option.some.injEq] at hb''
          subst hb''
          exact ⟨o', hb', BarOp.apply_dropsFrom hy₁ (hn o' hb')⟩
        · exact ⟨o'', hb'', rfl⟩
      refine ⟨k.unblock i thi c, by rw [Cfg.barMove_leave hb (hn o hb), hdf], ?_⟩
      simp only [Cfg.unblock]
      rw [Hy, Cfg.bar?_upd, hb']
      simp only [hy₁, Cfg.upd_setBar,
        Cfg.upd_comm _ (A := { thi with status := .run c })
          (B := { thj with status := sty o'.phase }) hti htj hij]

/-- **Two threads' leaves commute**: each changes only its thread. -/
theorem Cfg.barMove_leaves_commute {k k₁ k₂ : Cfg σ μ E C R} {i j b b' : Tid}
    {thi thj : Thr σ μ E C R} {n m : Nat} {c d : C} {li lj : List (Ev E M)}
    (hij : i ≠ j) (hti : thi.id = i) (htj : thj.id = j)
    (h₁ : k.barMove (ε := ε) i thi (.phase b n c) = some (.ret li (.ok (), k₁)))
    (h₂ : k₁.barMove (ε := ε) j thj (.phase b' m d) = some (.ret lj (.ok (), k₂))) :
    ∃ k₁', k.barMove (ε := ε) j thj (.phase b' m d) = some (.ret lj (.ok (), k₁')) ∧
      k₁'.barMove (ε := ε) i thi (.phase b n c) = some (.ret li (.ok (), k₂)) := by
  obtain ⟨o, hb, hn, rfl, rfl⟩ := Cfg.barMove_leave_ok h₁
  obtain ⟨o', hb', hm, rfl, rfl⟩ := Cfg.barMove_leave_ok h₂
  simp only [Cfg.unblock, Cfg.bar?_upd] at hb'
  refine ⟨k.unblock j thj d, Cfg.barMove_leave hb' hm, ?_⟩
  rw [Cfg.barMove_leave (by simpa [Cfg.unblock] using hb) hn]
  simp only [Cfg.unblock, Cfg.upd_comm _ (A := { thi with status := .run c })
    (B := { thj with status := .run d }) hti htj hij]

/-! ## One arrival that completes no phase -/

/-- **The move that answers an arrival its barrier accepts.** Provisional: the arrive event at the
phase the arrival came in, the barrier's answer in place of the barrier, and the thread waiting
for that phase or running on, as the arrival asks (`ArrOpt.after`). `Cfg.barMove_op` gives the
same move for every arrival or drop, with the event and the status left abstract. -/
theorem Cfg.barMove_arrive {k : Cfg σ μ E C R} {i b : Tid} {th : Thr σ μ E C R} {key : BKey}
    {c : C} {opt : ArrOpt} {o o' : Bar} (hb : k.bar? b = some o)
    (ha : o.arrive i (opt.arr key) = .ok o') :
    k.barMove (ε := ε) (M := M) i th (.arrive b key c opt) =
      some (.ret [(i, .arrive b o.phase opt.kd (opt.arr key))]
        (.ok (), (k.setBar o').upd i { th with status := opt.after b o.phase c })) := by
  simp only [Cfg.barMove, hb, ha]

/-- **One arrival that completes no phase.** Provisional: when thread `i`'s barrier accepts its
arrival and keeps its phase, as it does for an arrival below its phase's count that passes its
checks (`Bar.arrive_open`), the barrier's answer is the arrival recorded (`Bar.record`: appended
to the phase's arrivals, unless the operation changes only the pending count), with no phase
closed. The pool answers by the arrive event at that phase, puts the recorded barrier in place,
and leaves the thread waiting for the phase, as an arrival that waits asks; every other thread,
and the memory, stay as they were. The thread leaves once the phase completes
(`Cfg.barMove_leave`), and not before (`Cfg.barMove_leave_early`). -/
theorem Cfg.barMove_arrive_open {k : Cfg σ μ E C R} {i b : Tid} {th : Thr σ μ E C R}
    {key : BKey} {c : C} {opt : ArrOpt} {o o' : Bar} (hg : k.get i = some th)
    (hb : k.bar? b = some o) (ha : o.arrive i (opt.arr key) = .ok o') (hp : o'.phase = o.phase)
    (hw : opt.wait = true) :
    o' = o.record i (opt.arr key) ∧
      ∃ k', k.barMove (ε := ε) (M := M) i th (.arrive b key c opt) =
          some (.ret [(i, .arrive b o.phase opt.kd (opt.arr key))] (.ok (), k')) ∧
        k' = (k.setBar o').upd i { th with status := .blocked (.bar (.phase b o.phase c)) } ∧
        k'.bar? b = some o' ∧
        k'.get i = some { th with status := .blocked (.bar (.phase b o.phase c)) } ∧
        (∀ j, j ≠ i → k'.get j = k.get j) ∧ k'.mem = k.mem := by
  have hid : o'.id = b := (Bar.arrive_id ha).trans (Cfg.bar?_id hb)
  have hti : ({ th with status := .blocked (.bar (.phase b o.phase c)) } : Thr σ μ E C R).id = i :=
    (Cfg.get_id hg :)
  refine ⟨?_, _, by rw [Cfg.barMove_arrive hb ha, ArrOpt.after_wait hw], rfl,
    by rw [Cfg.bar?_upd]; exact Cfg.bar?_setBar_self hb hid,
    Cfg.get_upd_self (by rw [Cfg.get_setBar]; exact hg) hti,
    fun j hj => by rw [Cfg.get_upd_ne _ hti hj, Cfg.get_setBar], rfl⟩
  rw [Bar.arrive_ok' ha] at hp ⊢
  exact Bar.settle_of_not_full (Bar.not_full_of_settle (by rw [hp, Bar.record_phase]))

end FVM.Concurrency
