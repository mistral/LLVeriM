import FVM.Tests.Concurrency.PoolLogic.Logic
import FVM.Libraries.Concurrency.PoolLogic.AgreedMeet

/-!
# Tests of agreed groups closed at a meeting

A rendezvous of two members `a` and `b` (`π₂`) with two meetings: the first opens a group on the
cell (0,0), of value `5`, which `a` opens; the second closes it, and `a` takes the cell in full out
of it, `b` nothing (`plan₂`). The tests check the plan's obligations, what an arrival owes the
groups (`arrive_open`, `arrive_close`, `arrive_other`, and `arrive_close_whole` through
`AgMArrive_whole`), who may write and take (`writes_b`, `takes_a`), and that the rule's component
starts in agreement with a pool of one thread (`start_ok`).

A second plan (`planS`) closes, at the same meeting, a group of two cells written by different
members with different values: `a` writes `5` into (0,0), `b` writes `7` into (0,1), each its own
cell (`AgMeet.Wm`), and each takes its own cell out of the closing meeting, a split into two
shares. The tests check its cover and split, that `b` arrives at the closing meeting having
written its own cell alone (`arrive_close_own`), and that a member's arrival owes its own cell
(`arrive_close_owes`); at `plan₂`, where `b` writes every cell, the same arrival owes the cell.
-/

namespace FVM.Tests.Concurrency.PoolLogic.AgreedMeet

open FVM FVM.Memory FVM.Concurrency FVM.Tests.Core.Memory.Toy MProp

/-- The memory layer's test resources. -/
abbrev MP := MProp Nat (Nat × Nat) Nat Nat

/-- The first member. -/
def a : Tid := Tid.root.child 0

/-- The second member. -/
def b : Tid := Tid.root.child 1

/-- The members are distinct. -/
theorem a_ne_b : a ≠ b := by
  simp [a, b, Tid.child_inj]

/-- **The rendezvous**: members `a` and `b`, two meetings listing both, nothing handed in. -/
def π₂ : RdvProtocol Nat (Nat × Nat) Nat Nat where
  slots := [a, b]
  meetings := 2
  level _ := 0
  strict := false
  exitOrd := false
  key _ := []
  mem _ := [a, b]
  pre _ _ _ := emp
  post _ _ _ := emp
  slots_nodup := by simp [a_ne_b]
  mem_nodup _ _ := by simp [a_ne_b]
  mem_slots _ _ _ h := h
  uniform h := by cases h
  level_mono _ _ _ _ _ _ _ := Nat.le_refl 0
  rule _ _ _ _ h := h

/-- The group's cells: the cell (0,0). -/
def W₀ : Nat × Nat → Prop := (· = (0, 0))

/-- The group's value: `5`. -/
def V₀ : Nat × Nat → Nat := fun _ => 5

/-- **The group the second meeting closes**: opened before the first by `a`, members `a` and `b`;
`a` takes the cell in full out of the closing meeting, `b` nothing. -/
def A₂ : AgMeet Nat (Nat × Nat) Nat Nat where
  openAt := 0
  opener := a
  W := W₀
  V := V₀
  M := [a, b]
  out t := if t = a then ownPt W₀ (fun _ => Perm.full) V₀ else emp

open Classical in
/-- **The plan**: at `π₂`, meeting `1` closes `A₂`; nothing else. -/
noncomputable def plan₂ : AgPlan Nat (Nat × Nat) Nat Nat where
  grp π j := if π = π₂ ∧ j = 1 then some A₂ else none
  lt π j A h := by
    split at h
    · rename_i e; obtain ⟨rfl, rfl⟩ := e; cases h; exact ⟨by decide, by decide⟩
    · cases h
  opener_live π j A h := by
    split at h
    · rename_i e; obtain ⟨rfl, rfl⟩ := e; cases h; simp [π₂, A₂]
    · cases h
  M_ne π j A h := by
    split at h
    · cases h; simp [A₂]
    · cases h
  M_live π j A h := by
    split at h
    · rename_i e; obtain ⟨rfl, rfl⟩ := e; cases h; intro t ht; exact ⟨ht, ht⟩
    · cases h
  cover π j A h := by
    split at h
    · cases h; exact AgPlan.cover_whole (by simp [A₂]) fun _ _ hl => hl
    · cases h
  split π j A h r hr := by
    split at h
    · rename_i e; obtain ⟨rfl, rfl⟩ := e; cases h
      refine ⟨r, Res.emp, (Res.Join.emp_left_iff.2 rfl).comm, by simpa [A₂] using hr, ?_⟩
      refine ⟨Res.emp, Res.emp, Res.Join.emp_left_iff.2 rfl, ?_, rfl⟩
      simp [A₂, Ne.symm a_ne_b, emp]
    · cases h

/-- The plan names `A₂` at the closing meeting. -/
theorem plan₂_grp : plan₂.grp π₂ 1 = some A₂ := by
  simp [plan₂]

/-- The plan names nothing at the opening meeting. -/
theorem plan₂_grp_zero : plan₂.grp π₂ 0 = none := by
  simp [plan₂]

/-- A rendezvous view holding `t`'s own slot of rendezvous `r` at position `p`, under `π₂`. -/
def rv (r t : Tid) (p : Nat) : RdvView Nat (Nat × Nat) Nat Nat :=
  fun r' t' => if r' = r ∧ t' = t then some (π₂, p) else none

/-- A combined view whose rendezvous part is `rv r t p`. -/
def sv (r t : Tid) (p : Nat) : SyncV Unit Nat (Nat × Nat) Nat Nat :=
  (Perms.empty, BarView.empty, rv r t p, 0)

/-- **The opener's arrival at the opening meeting** owes the group's opening. -/
theorem arrive_open (r : Tid) (q : AgMV (Nat × Nat)) (key : BKey) (val : List Nat)
    (kd : DropKind) (f : Gather → Unit)
    (h : AgMArrive plan₂ a (sv r a 0) q (.rdv (.meet r key [a, b] val kd f))) :
    (q (r, 1)).op = true := by
  have := (h π₂ 0 0 (by simp [sv, rv]) (Nat.le_refl 0) (by decide) (by simp [π₂])
    (fun _ h₁ h₂ => absurd h₂ (by omega)) 1 A₂ plan₂_grp).1 rfl rfl
  exact this

/-- **A member's arrival at the closing meeting** owes having written the cell. -/
theorem arrive_close (r : Tid) (q : AgMV (Nat × Nat)) (key : BKey) (val : List Nat)
    (kd : DropKind) (f : Gather → Unit)
    (h : AgMArrive plan₂ b (sv r b 1) q (.rdv (.meet r key [a, b] val kd f))) :
    (q (r, 1)).ws (0, 0) := by
  exact (h π₂ 1 1 (by simp [sv, rv]) (Nat.le_refl 1) (by decide) (by simp [π₂])
    (fun _ h₁ h₂ => absurd h₂ (by omega)) 1 A₂ plan₂_grp).2 rfl (by simp [A₂]) (0, 0) rfl rfl

/-- **The same, through `AgMArrive_whole`**: at `plan₂` every member writes every cell, so the
arrival owes the group's cells without the write sets. -/
theorem arrive_close_whole (r : Tid) (q : AgMV (Nat × Nat)) (key : BKey) (val : List Nat)
    (kd : DropKind) (f : Gather → Unit)
    (h : AgMArrive plan₂ b (sv r b 1) q (.rdv (.meet r key [a, b] val kd f))) :
    ∀ l, W₀ l → (q (r, 1)).ws l := by
  have hW : ∀ π j A, plan₂.grp π j = some A → ∀ m l, A.W l → A.Wm m l := by
    intro π j A hA m l hl
    simp only [plan₂] at hA
    split at hA
    · cases hA; exact hl
    · cases hA
  exact (AgMArrive_whole hW).1 h π₂ 1 1 (by simp [sv, rv]) (Nat.le_refl 1) (by decide)
    (by simp [π₂]) (fun _ h₁ h₂ => absurd h₂ (by omega)) 1 A₂ plan₂_grp |>.2 rfl (by simp [A₂])

/-! ## Write sets: two cells, each written by its own member -/

/-- The cells of the group with write sets: (0,0) and (0,1). -/
def WS : Nat × Nat → Prop := fun l => l = (0, 0) ∨ l = (0, 1)

/-- Its values: `5` at (0,0), `7` elsewhere. -/
def VS : Nat × Nat → Nat := fun l => if l = (0, 0) then 5 else 7

/-- **A group whose members write different cells**: opened before the first meeting by `a`,
members `a` and `b`; `a` writes (0,0), `b` writes (0,1); out of the closing meeting, each takes in
full the cell it wrote. -/
def AS : AgMeet Nat (Nat × Nat) Nat Nat where
  openAt := 0
  opener := a
  W := WS
  V := VS
  M := [a, b]
  Wm t := if t = a then (· = (0, 0)) else (· = (0, 1))
  out t := if t = a then ownPt (· = (0, 0)) (fun _ => Perm.full) VS
    else ownPt (· = (0, 1)) (fun _ => Perm.full) VS

open Classical in
/-- **The plan with write sets**: at `π₂`, meeting `1` closes `AS`; nothing else. -/
noncomputable def planS : AgPlan Nat (Nat × Nat) Nat Nat where
  grp π j := if π = π₂ ∧ j = 1 then some AS else none
  lt π j A h := by
    split at h
    · rename_i e; obtain ⟨rfl, rfl⟩ := e; cases h; exact ⟨by decide, by decide⟩
    · cases h
  opener_live π j A h := by
    split at h
    · rename_i e; obtain ⟨rfl, rfl⟩ := e; cases h; simp [π₂, AS]
    · cases h
  M_ne π j A h := by
    split at h
    · cases h; simp [AS]
    · cases h
  M_live π j A h := by
    split at h
    · rename_i e; obtain ⟨rfl, rfl⟩ := e; cases h; intro t ht; exact ⟨ht, ht⟩
    · cases h
  cover π j A h := by
    split at h
    · cases h
      rintro l (rfl | rfl)
      · exact ⟨a, by simp [AS], by simp [AS]⟩
      · exact ⟨b, by simp [AS], by simp [AS, Ne.symm a_ne_b]⟩
    · cases h
  split π j A h r hr := by
    split at h
    · rename_i e; obtain ⟨rfl, rfl⟩ := e; cases h
      have hd : ∀ l : Nat × Nat, l = (0, 0) → ¬ l = (0, 1) := by
        rintro _ rfl h; exact absurd (congrArg Prod.snd h) (by decide)
      change ownPt (fun l => l = (0, 0) ∨ l = (0, 1)) (fun _ => Perm.full) VS r at hr
      rw [← ownPt_union hd] at hr
      obtain ⟨x, y, hxy, hx, hy⟩ := hr
      refine ⟨x, y, hxy, by simpa [AS] using hx, y, Res.emp, (Res.Join.emp_left_iff.2 rfl).comm,
        by simpa [AS, Ne.symm a_ne_b] using hy, rfl⟩
    · cases h

/-- The plan with write sets names `AS` at the closing meeting. -/
theorem planS_grp : planS.grp π₂ 1 = some AS := by
  simp [planS]

/-- **`b` arrives at the closing meeting having written its own cell alone**: (0,1), not (0,0),
which `a` writes. -/
theorem arrive_close_own (r : Tid) (q : AgMV (Nat × Nat)) (key : BKey) (val : List Nat)
    (kd : DropKind) (f : Gather → Unit) (hq : (q (r, 1)).ws = (· = (0, 1))) :
    AgMArrive planS b (sv r b 1) q (.rdv (.meet r key [a, b] val kd f)) := by
  intro π p j' hv hpj _ _ hfirst j A hA
  simp only [sv, rv, and_self, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hv
  obtain ⟨rfl, rfl⟩ := hv
  simp only [planS] at hA
  split at hA
  · rename_i e; obtain ⟨-, rfl⟩ := e; cases hA
    have hj : j' = 1 := by
      refine Classical.byContradiction fun hne => hfirst 1 (Nat.le_refl _) (by omega) ?_
      simp [π₂]
    subst hj
    refine ⟨fun h0 => absurd h0 (by simp [AS]), fun _ _ l _ hl => ?_⟩
    rw [hq]
    simpa [AS, Ne.symm a_ne_b] using hl
  · cases hA

/-- **A member's arrival at the closing meeting owes its own cell**: `a`'s owes (0,0). -/
theorem arrive_close_owes (r : Tid) (q : AgMV (Nat × Nat)) (key : BKey) (val : List Nat)
    (kd : DropKind) (f : Gather → Unit)
    (h : AgMArrive planS a (sv r a 1) q (.rdv (.meet r key [a, b] val kd f))) :
    (q (r, 1)).ws (0, 0) :=
  (h π₂ 1 1 (by simp [sv, rv]) (Nat.le_refl 1) (by decide) (by simp [π₂])
    (fun _ h₁ h₂ => absurd h₂ (by omega)) 1 AS planS_grp).2 rfl (by simp [AS]) (0, 0)
    (Or.inl rfl) (by simp [AS])

/-- **At `plan₂`, the same partial write does not pay `b`'s arrival**: there `b` writes every
cell, and (0,0) is not written. -/
theorem not_arrive_close_partial (r : Tid) (q : AgMV (Nat × Nat)) (key : BKey) (val : List Nat)
    (kd : DropKind) (f : Gather → Unit) (hq : (q (r, 1)).ws = (· = (0, 1))) :
    ¬ AgMArrive plan₂ b (sv r b 1) q (.rdv (.meet r key [a, b] val kd f)) := by
  intro h
  have := arrive_close r q key val kd f h
  rw [hq] at this
  exact absurd this (by decide)

/-- **Any other request owes the groups nothing.** -/
theorem arrive_other (i r : Tid) (v : SyncV Unit Nat (Nat × Nat) Nat Nat) (q : AgMV (Nat × Nat))
    (c : Unit) : AgMArrive plan₂ i v q (.phase r 0 c : BarReq Unit) :=
  trivial

/-- **`b`, its slot between the meetings, may write the group** closed at meeting `1`. -/
theorem writes_b (r : Tid) : AgMWrites plan₂ (rv r b 1) (r, 1) π₂ A₂ := by
  refine ⟨plan₂_grp, ⟨b, 1, by simp [rv], by simp [A₂], show 0 < 1 by decide, Nat.le_refl 1⟩, ?_⟩
  intro t π' p' h
  simp only [rv] at h
  split at h
  · cases h; rfl
  · cases h

/-- **`a`, its slot past the closing meeting, may take its share.** -/
theorem takes_a (r : Tid) : AgMTakes plan₂ (rv r a 2) a (r, 1) π₂ A₂ :=
  ⟨plan₂_grp, ⟨2, by simp [rv], show 1 < 2 by decide⟩, by simp [π₂]⟩

/-- **`b` before the opening meeting may not write**: its slot is not past it. -/
theorem not_writes_b (r : Tid) : ¬ ∃ π A, AgMWrites plan₂ (rv r b 0) (r, 1) π A := by
  rintro ⟨π, A, -, ⟨m, p, hm, -, hlo, -⟩, -⟩
  simp only [rv] at hm
  split at hm
  · cases hm; exact absurd hlo (Nat.not_lt_zero _)
  · cases hm

/-- **The rule's component starts in agreement** with a pool of one thread, at the plan. -/
theorem start_ok (m s₀ : TM) (c₀ : Unit) :
    (agMeetGhost (σ := TM) (μ := TM) (E := Nat) (C := Unit) (R := Unit) Unit BarCarry.none
      RdvCarry.none plan₂).Ok
      ((agMeetGhost (σ := TM) (μ := TM) (E := Nat) (C := Unit) (R := Unit) Unit BarCarry.none
        RdvCarry.none plan₂).start ())
      (Cfg.init m s₀ c₀) :=
  (agMeetGhost (σ := TM) (μ := TM) (E := Nat) (C := Unit) (R := Unit) Unit BarCarry.none
    RdvCarry.none plan₂).start_ok () m s₀ c₀

end FVM.Tests.Concurrency.PoolLogic.AgreedMeet
