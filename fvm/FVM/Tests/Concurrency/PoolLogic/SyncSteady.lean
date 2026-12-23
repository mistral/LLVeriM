import FVM.Libraries.Concurrency.PoolLogic.SyncRule

/-!
# Tests of `FVM.Libraries.Concurrency.PoolLogic.SyncRule.Steady`: joins of steady threads

The combined rule with steady threads (`syncGhost X cy rc (some q)`): a toy of two roles, a
member, which holds barrier and rendezvous slots and joins, and a helper, which is steady (it never
waits at a join, a phase or a meeting; it may write memory and arrive at a barrier without
waiting). The tests check the end condition
(`SyncEndOkS`) on both sides of the line it draws, and the argument that makes it sound: in a pool
where no thread can move, no thread is blocked on a join of a helper (`SteadyOk.joinsLive`).
`SyncSteadyRun` proves a program that uses the rule: a member blocks on the join of a helper while
it holds slots of both kinds.
-/

namespace FVM.Tests.Concurrency.PoolLogic.SyncSteady

open FVM FVM.Concurrency

/-- The toy's two roles: a member, which may wait, and a helper, which is steady. -/
inductive Role where
  /-- a member: holds slots, waits at phases and meetings, joins helpers -/
  | member
  /-- a helper: steady -/
  | helper

/-- The helpers are steady. -/
def never : Role → Prop
  | .member => False
  | .helper => True

variable {σ μ E C R Blk Loc Cell Info : Type}

/-- A member may block on a join of a helper whatever slots it holds: no `Idle` asked. -/
example (v : SyncV Role Blk Loc Cell Info) (t : Tid) (f : R → C) (h : v.1 t = some .helper) :
    SyncEndOkS (σ := σ) (μ := μ) (some never) .member v (.block (.join t f)) :=
  ⟨fun h' => h'.elim, .inr ⟨.helper, h, trivial⟩⟩

/-- **The negative case**: a member blocks on a join of another member only with every slot of
both kinds over, as without helpers. -/
example (v : SyncV Role Blk Loc Cell Info) (t : Tid) (f : R → C) (h : v.1 t = some .member) :
    SyncEndOkS (σ := σ) (μ := μ) (some never) .member v (.block (.join t f)) ↔
      v.2.1.Idle ∧ v.2.2.1.Idle := by
  constructor
  · rintro ⟨-, hj | ⟨xt, hx, hq⟩⟩
    · exact hj
    · rw [h] at hx; cases hx; exact hq.elim
  · exact fun hi => ⟨fun h' => h'.elim, .inl hi⟩

/-- A join of a thread the member holds no permission for gets nothing from the relaxation. -/
example (v : SyncV Role Blk Loc Cell Info) (t : Tid) (f : R → C) (h : v.1 t = none) :
    SyncEndOkS (σ := σ) (μ := μ) (some never) .member v (.block (.join t f)) →
      v.2.1.Idle ∧ v.2.2.1.Idle := by
  rintro ⟨-, hj | ⟨xt, hx, -⟩⟩
  · exact hj
  · rw [h] at hx; cases hx

/-- A helper never blocks on a join. -/
example (v : SyncV Role Blk Loc Cell Info) (t : Tid) (f : R → C) :
    ¬ SyncEndOkS (σ := σ) (μ := μ) (some never) .helper v (.block (.join t f)) :=
  fun h => h.1 trivial

/-- A helper never arrives at a barrier waiting. -/
example (v : SyncV Role Blk Loc Cell Info) (b : Tid) (key : BKey) (c : C) (opt : ArrOpt)
    (hw : opt.wait = true) :
    ¬ SyncEndOkS (σ := σ) (μ := μ) (R := R) (some never) .helper v
      (.block (.bar (.arrive b key c opt))) := fun h => by
  have h' : opt.wait = false := h.1 trivial
  rw [hw] at h'; cases h'

/-- A helper arrives at a barrier without waiting. -/
example (v : SyncV Role Blk Loc Cell Info) (b : Tid) (key : BKey) (c : C) (opt : ArrOpt)
    (hw : opt.wait = false) :
    SyncEndOkS (σ := σ) (μ := μ) (R := R) (some never) .helper v
      (.block (.bar (.arrive b key c opt))) :=
  ⟨fun _ => hw, trivial⟩

/-- A helper never asks to meet. -/
example (v : SyncV Role Blk Loc Cell Info) (r : Tid) (key : BKey) (ms : List Tid)
    (val : List Nat) (kd : DropKind) (f : Gather → C) :
    ¬ SyncEndOkS (σ := σ) (μ := μ) (R := R) (some never) .helper v
      (.block (.bar (.rdv (.meet r key ms val kd f)))) :=
  fun h => h.1 trivial

/-- Without steady threads, the end condition is `SyncEndOk`'s. -/
example (x : Role) (v : SyncV Role Blk Loc Cell Info) (nx : Next σ μ C R) :
    SyncEndOkS none x v nx = SyncEndOk v nx := rfl

/-- **Why the relaxation is sound**: in a pool where no thread can move, no thread is blocked on a
join that `steadyJn` admits, since the helper it waits for can move. -/
example {g : Ghost Role} {k : Cfg σ μ E C R} (h : SteadyOk never g k) (hs : k.stuck = true)
    {t u : Tid} {th : Thr σ μ E C R} {f : R → C} (ht : k.get t = some th)
    (hst : th.status = .blocked (.join u f)) (hj : steadyJn never g t u) : False := by
  have hlive := (Cfg.stuck_iff k).1 hs
  have hl := hlive t th ht
  rw [hst] at hl
  obtain ⟨th', hu, hlu⟩ := h.joinsLive t u hj (by simpa [Cfg.live] using hl)
  have hl' := hlive u th' hu
  rw [hlu] at hl'
  simp at hl'

end FVM.Tests.Concurrency.PoolLogic.SyncSteady
