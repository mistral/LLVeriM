import FVM.Libraries.Concurrency.PoolLogic.PhaseRule

/-!
# Tests of `FVM.Libraries.Concurrency.PoolLogic.PhaseRule`: entries a meeting carries

The barriers' ghost state across the moves of a rendezvous meeting that carries barrier entries
(the combined rule's `RdvCarry`), on a barrier `b` of two members and one phase whose over slots
move (`proto`, `BarProtocol.moves`), created by thread `t`, which holds both slots:

* `t` hands slot `1` in at meeting `0` of rendezvous `r` (`BarGhost.mhandIn`): `t` still holds it
  (`view`), but no view shows it (`mview`), so `t`'s view is its old one without it;
* the meeting hands it out to thread `u` (`BarGhost.reassign`): `u` holds it, still hidden;
* `u` leaves the meeting (`BarGhost.mreveal`): its view shows the slot, `t`'s does not;
* an election's share-out (`BarView.gatherAll` to the leader, nothing to the others) is a
  partition (`BarView.SharesL`); what a meeting may carry excludes a pending slot and an over
  slot of a barrier whose over slots do not move (`BarView.MCarried`); a drop asks
  `moves = false`, which the default protocol has.
-/

namespace FVM.Tests.Concurrency.PoolLogic.MeetViews

open FVM FVM.Memory FVM.Concurrency MProp

/-- The views of the toy. -/
abbrev BV := BarView Nat (Nat × Nat) Nat Nat

/-- The ghost states of the toy. -/
abbrev BG := BarGhost Nat (Nat × Nat) Nat Nat

/-- A barrier of two members and one phase, handing in and taking out nothing, whose slots move
once their phase is over. -/
def proto : BarProtocol Nat (Nat × Nat) Nat Nat where
  slots := 2
  phases := 1
  level _ := 0
  strict := false
  key _ := []
  pre _ _ := emp
  post _ _ := emp
  phase_rule _ _ _ h := h
  moves := true

/-- The barrier's id. -/
def b : Tid := [0]
/-- The creator. -/
def t : Tid := []
/-- The member that takes the slot out. -/
def u : Tid := [1]
/-- The rendezvous whose meeting carries the slot. -/
def r : Tid := [2]

/-- The ghost state after `t` created `b`: it holds both slots, idle at phase `0`. -/
def bg₀ : BG := BarGhost.empty.create b proto t

/-- What `t` hands in: slot `1`. -/
def W : BV := fun b' s => if b' = b ∧ s = 1 then some (proto, 0) else none

/-- The ghost state after the hand-in at meeting `0` of `r`. -/
def bg₁ : BG := bg₀.mhandIn r 0 t W

/-- The ghost state after the meeting handed slot `1` out to `u`. -/
def bg₂ : BG := bg₁.reassign [t, u] fun v => if v = u then W else BarView.empty

/-- The ghost state after `u` left the meeting. -/
def bg₃ : BG := bg₂.mreveal r 0 u

/-- The creator holds slot `1`. -/
theorem view_t₀ : bg₀.view t b 1 = some (proto, 0) := rfl

example : bg₀.mview t b 1 = some (proto, 0) := by
  rw [BarGhost.mview_of_none rfl]; exact view_t₀

/-- The hand-in hides the slot from its holder, which still holds it. -/
example : bg₁.view t b 1 = some (proto, 0) ∧ bg₁.mview t b 1 = none ∧
    bg₁.mtransit b 1 = some (r, 0) ∧ bg₁.mcarried r 0 t = W := by
  refine ⟨view_t₀, BarGhost.mview_of_some rfl, rfl, by simp [bg₁, BarGhost.mhandIn]⟩

/-- The holder's view after the hand-in is its view without what it handed in. -/
example : bg₁.mview t = (bg₀.mview t).without W := BarGhost.mhandIn_mview_self

/-- The other slot stays in sight. -/
example : bg₁.mview t b 0 = some (proto, 0) := by
  rw [BarGhost.mview_of_none rfl]; rfl

/-- The share-out gives the slot to `u`, still hidden: no view changes. -/
example : bg₂.view u b 1 = some (proto, 0) ∧ bg₂.view t b 1 = none ∧ bg₂.mview u b 1 = none := by
  refine ⟨rfl, rfl, BarGhost.mview_of_some rfl⟩

example (v : Tid) : bg₂.mview v = bg₁.mview v := by
  refine BarGhost.reassign_mview (fun v' _ b' s y h => ?_) v
  by_cases hv : v' = u
  · subst hv
    simp only [ite_true, W] at h
    split at h
    · rename_i e; obtain ⟨rfl, rfl⟩ := e; rfl
    · cases h
  · simp [hv, BarView.empty] at h

/-- `u`'s leave shows it the slot; `t` sees nothing of it. -/
example : bg₃.mview u b 1 = some (proto, 0) ∧ bg₃.mview t b 1 = none ∧
    bg₃.mtransit b 1 = none := by
  refine ⟨rfl, rfl, rfl⟩

/-- `u`'s share is what it held in transit. -/
example : bg₃.mview u = (bg₂.mview u).union (bg₂.mheld r 0 u) := BarGhost.mreveal_mview_self

/-- An election's share-out: the leader `u` takes all that `t` and `u` handed in
(`BarView.gatherAll`), `t` nothing. -/
example : BarView.SharesL [t, u] (fun v => if v = t then W else BarView.empty)
    (fun v => if v = u then W else .empty) := by
  refine ⟨fun v hv b' s y h => ?_, fun v hv b' s y h => ?_, fun v₁ h₁ v₂ h₂ hne b' s => ?_⟩
  · by_cases e : v = u
    · subst e; exact ⟨t, by simp, by simpa using h⟩
    · simp [e, BarView.empty] at h
  · by_cases e : v = t
    · subst e; exact ⟨u, by simp, by simpa using h⟩
    · simp [e, BarView.empty] at h
  · by_cases e : v₁ = u
    · subst e; exact .inr (by simp [Ne.symm hne, BarView.empty])
    · exact .inl (by simp [e, BarView.empty])

/-- The leader's share is what the members handed in together. -/
example : BarView.gatherAll [t, u] (fun v => if v = t then W else BarView.empty) b 1 = W b 1 :=
  rfl

/-- A meeting may carry an idle slot, a slot whose phases are over of a barrier whose over slots
move, an observer right, nothing. -/
example : W.MCarried := by
  intro b' s π e h
  simp only [W] at h; split at h
  · cases h; exact ⟨by decide, fun _ => rfl⟩
  · cases h

example : BarView.MCarried (fun b' s => if b' = b ∧ s = 0 then some (proto, 1) else none : BV) := by
  intro b' s π e h
  dsimp only at h
  split at h
  · cases h; exact ⟨by decide, fun _ => rfl⟩
  · cases h

example : (BarView.empty : BV).MCarried := BarView.empty_mcarried

/-- A meeting carries no pending slot. -/
example : ¬ BarView.MCarried (fun b' s => if b' = b ∧ s = 0 then some (proto, proto.phases + 2)
    else none : BV) := fun h => by
  have := (h b 0 proto (proto.phases + 2) (by simp)).1; omega

/-- Nor an over slot of a barrier whose over slots do not move, the default. -/
example : ¬ BarView.MCarried (fun b' s => if b' = b ∧ s = 0 then
    some ({ proto with moves := false }, 1) else none : BV) := fun h => by
  have := (h b 0 { proto with moves := false } 1 (by simp)).2 rfl; cases this

/-- The default protocol's over slots do not move, so its members may drop it. -/
example : ({ proto with moves := false } : BarProtocol Nat (Nat × Nat) Nat Nat).moves = false := rfl

end FVM.Tests.Concurrency.PoolLogic.MeetViews
