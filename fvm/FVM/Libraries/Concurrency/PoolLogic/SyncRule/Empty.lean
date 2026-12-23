import FVM.Libraries.Concurrency.PoolLogic.SyncRule

/-!
# Barriers and rendezvous in one program: meetings that carry nothing

At the default carry of meetings (`RdvCarry.none`), no meeting carries a barrier entry, and the
combined rule reads as it did before meetings could carry any:

* under the agreement, nothing is in transit through a meeting (`SyncOkAll.mtransit_none`), so a
  thread's view hides nothing (`SyncOkAll.mview_eq`, `SyncOkAll.view_eq`);
* a move that keeps what is in transit and what was handed in keeps what meetings carry
  (`MeetCarryOk.none_keep`, `SyncOkAll.meet_keep`), whatever it does to the rendezvous;
* a meeting arrival that hands in nothing is the meeting rule's request with the level rule across
  kinds (`syncRequestAssn_meet_of`), and a leave of a meeting that takes out nothing is the leave
  at the thread's view (`gathered_of_none`).
-/

namespace FVM.Concurrency

open FVM FVM.Memory MProp

variable {μ Blk Loc Cell Info Γ : Type} {Op : Type → Type} {Err : Type}
  [MemModel μ Blk Loc Cell Info Γ Op Err] {σ ε E C R M X : Type}

namespace MeetCarryOk

variable {bg bg' : BarGhost Blk Loc Cell Info} {rg rg' : RdvGhost Blk Loc Cell Info}

/-- **The agreement at the default carry survives a move that keeps what is in transit and what
was handed in**, whatever the move does to the slots and the rendezvous: nothing was in transit
and nothing handed in before it, so nothing is after it. Provisional. -/
theorem none_keep {k : Cfg σ μ E C R} (h : MeetCarryOk RdvCarry.none bg rg) (hm : MeetsOk rg k)
    (ht : ∀ b s, bg'.mtransit b s = bg.mtransit b s)
    (hc : ∀ r j t, bg'.mcarried r j t = bg.mcarried r j t) :
    MeetCarryOk RdvCarry.none bg' rg' :=
  of_none (fun b s => (ht b s).trans (h.none_mtransit hm b s))
    (fun r j t => (hc r j t).trans (h.none_mcarried r j t))

end MeetCarryOk

namespace SyncOkAll

variable {cy : BarCarry Blk Loc Cell Info} {g : SyncG X Blk Loc Cell Info} {k : Cfg σ μ E C R}

/-- **At the default carry of meetings, nothing is in transit through a meeting.** Provisional. -/
theorem mtransit_none (hok : SyncOkAll cy g k) (b : Tid) (s : Nat) :
    g.2.1.mtransit b s = none :=
  hok.2.2.2.2.2.2.none_mtransit hok.2.2.1 b s

/-- **At the default carry of meetings, a thread's barrier view hides nothing.** Provisional. -/
theorem mview_eq (hok : SyncOkAll cy g k) : g.2.1.mview = g.2.1.view :=
  BarGhost.mview_eq_of hok.mtransit_none

/-- **At the default carry of meetings, a thread's combined view** is its join permissions, its
whole barrier view, its rendezvous view and its count. Provisional. -/
theorem view_eq (hok : SyncOkAll cy g k) (t : Tid) :
    g.view t = (g.1.perms t, g.2.1.view t, g.2.2.1.view t, g.2.2.2 t) := by
  simp only [SyncG.view, hok.mview_eq]

/-- **What meetings carry after a move** that keeps what is in transit and what was handed in, at
the default carry: the agreement holds of the barriers' ghost state after it, beside any
rendezvous ghost state. Provisional. -/
theorem meet_keep (hok : SyncOkAll cy g k) {bg' : BarGhost Blk Loc Cell Info}
    {rg' : RdvGhost Blk Loc Cell Info} (ht : ∀ b s, bg'.mtransit b s = g.2.1.mtransit b s)
    (hc : ∀ r j t, bg'.mcarried r j t = g.2.1.mcarried r j t) :
    MeetCarryOk RdvCarry.none bg' rg' :=
  hok.2.2.2.2.2.2.none_keep hok.2.2.1 ht hc

/-- **A thread's view at the combined component** (`syncGhost`), at the default carry of meetings:
its join permissions, its whole barrier view, its rendezvous view and its count. Provisional. -/
theorem ghost_view {g₀ : Ghost X} {bg : BarGhost Blk Loc Cell Info}
    {rg : RdvGhost Blk Loc Cell Info} {kd : Tid → Nat} (hok : SyncOkAll cy (g₀, bg, rg, kd) k)
    (t : Tid) :
    (syncGhost X cy : PGhost X σ μ E C R Blk Loc Cell Info).view (g₀, bg, rg, kd) t =
      (g₀.perms t, bg.view t, rg.view t, kd t) :=
  hok.view_eq t

/-- **At the default carry of meetings, a thread's barrier view hides nothing**, for the barrier
ghost state the agreement names. Provisional. -/
theorem bar_mview {g₀ : Ghost X} {bg : BarGhost Blk Loc Cell Info}
    {rg : RdvGhost Blk Loc Cell Info} {kd : Tid → Nat} (hok : SyncOkAll cy (g₀, bg, rg, kd) k) :
    bg.mview = bg.view :=
  hok.mview_eq

/-- **The agreement from its other six parts**, at the default carry of meetings, after a move
that keeps what is in transit and what was handed in (by default, definitionally): what meetings
carry follows from the agreement before the move (`MeetCarryOk.none_keep`). Provisional. -/
theorem of_six {bg₀ : BarGhost Blk Loc Cell Info} {rg₀ : RdvGhost Blk Loc Cell Info}
    {k₀ : Cfg σ μ E C R} (hmc : MeetCarryOk RdvCarry.none bg₀ rg₀) (hmo : MeetsOk rg₀ k₀)
    (h : HoldOk g.1 k ∧ BarsOk g.2.1 k ∧ MeetsOk g.2.2.1 k ∧ KidsOk g.2.2.2 k ∧
      CrossOk g.2.1 g.2.2.1 ∧ CarryOk cy g.2.1 k)
    (ht : ∀ b s, g.2.1.mtransit b s = bg₀.mtransit b s := by intros; rfl)
    (hc : ∀ r j t, g.2.1.mcarried r j t = bg₀.mcarried r j t := by intros; rfl) :
    SyncOkAll cy g k :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2, hmc.none_keep hmo ht hc⟩

end SyncOkAll

section Assn

variable {Inv : Tid → X → SyncV X Blk Loc Cell Info → C → SAssn Blk Loc Cell Info σ E}
  {Wt : Tid → X → SyncV X Blk Loc Cell Info → Wait μ C R → SAssn Blk Loc Cell Info σ E}

/-- **A meeting arrival that hands in nothing**: the meeting rule's request at the thread's barrier
view, with the level rule across kinds, is the combined request at the default carry of meetings,
the thread handing in the empty view. -/
theorem syncRequestAssn_meet_of
    {carryIn : BarProtocol Blk Loc Cell Info → Nat → Nat → BarView Blk Loc Cell Info → Prop}
    {i : Tid} {x : X} {v : SyncV X Blk Loc Cell Info} {r : Tid} {key : BKey} {ms : List Tid}
    {val : List Nat} {kd : DropKind} {f : Gather → C} {o : Orc} {s : σ} {h : List E}
    {a : Res Blk Loc Cell Info} (hc : RdvCross v r i)
    (hr : rdvRequestAssn (rdvInv Inv v.2.1) (rdvWt Wt v.2.1) i x (v.1, v.2.2.1, v.2.2.2)
      (.rdv (.meet r key ms val kd f)) o s h a) :
    syncRequestAssn carryIn (RdvCarry.none : RdvCarry Blk Loc Cell Info).meetIn Inv Wt i x v
      (.rdv (.meet r key ms val kd f)) o s h a :=
  ⟨hc, BarView.empty, BarView.empty_sub _, BarView.empty_mcarried,
    fun _ _ _ _ _ _ _ _ => ⟨rfl, fun hne => absurd rfl hne⟩, by simpa using hr⟩

/-- **A leave of a meeting that takes out nothing**: a leave at the thread's view gives the
combined rule's at the default carry of meetings, whose share is empty. Provisional. -/
theorem gathered_of_none
    (hg : ∀ i x (v : SyncV X Blk Loc Cell Info) r n val f (π : RdvProtocol Blk Loc Cell Info) j g
      o s h a, v.2.2.1 r i = some (π, j + 1) → (∃ vals, g = π.gatherOf j vals ∧ vals i = val) →
      (Wt i x v (.bar (.rdv (.gathered r n val f))) o s h ∗ π.post j i g) a →
      Inv i x v (f g) o s h a) :
    ∀ i x (v : SyncV X Blk Loc Cell Info) r n val f (π : RdvProtocol Blk Loc Cell Info) j g o s h
      a, v.2.2.1 r i = some (π, j + 1) → (∃ vals, g = π.gatherOf j vals ∧ vals i = val) →
      ∀ (Ws : Tid → BarView Blk Loc Cell Info) (G : BarView Blk Loc Cell Info),
      (RdvCarry.none : RdvCarry Blk Loc Cell Info).meetOut π j i g Ws G → G.MCarried →
      (Wt i x v (.bar (.rdv (.gathered r n val f))) o s h ∗ π.post j i g) a →
      Inv i x (v.1, v.2.1.union G, v.2.2.1, v.2.2.2) (f g) o s h a := by
  intro i x v r n val f π j g o s h a hv hvals _ G hG _ ha
  have hG' : G = BarView.empty := hG
  subst hG'
  rw [BarView.union_empty]
  exact hg i x v r n val f π j g o s h a hv hvals ha

end Assn

end FVM.Concurrency
