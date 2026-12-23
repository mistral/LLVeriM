import FVM.Libraries.Concurrency.PoolLogic.RdvRule.Pool

/-!
# Barriers and rendezvous in one program: barrier entries a meeting carries

At the combined rule (`PoolLogic.SyncRule`), a rendezvous meeting may carry barrier entries
between its members, as a barrier phase carries observer rights (`BarCarry`): each member hands
some in with its arrival, and each takes out a share of what the attending members handed in, the
shares a partition (`BarView.SharesL`) that depends on the meeting's gather (an election gives all
to its leader). What may be handed in and taken out is the specification's, keyed by the protocol
(`RdvCarry`); a meeting may carry entries whose state does not change while they are in transit
(`BarView.MCarried`): idle slots, unspent completion rights of the open phase, observer rights, and
over slots of a barrier whose over slots move.

An entry in transit stays held by a thread (`BarGhost.mtransit`): by the member that handed it in
until the meeting completes, then by the one whose share holds it (`BarGhost.reassign`), until that
member leaves (`BarGhost.mreveal`); no view shows it meanwhile (`BarGhost.mview`). Each holder
waits at the meeting, whose level is below the entry's next phase (the level rule across kinds,
`RdvCross`, at the hand-in), so the level rule and the threads' ends bind it as any slot it holds.
`MeetCarryOk` is what the ghost state keeps of it.
-/

namespace FVM.Concurrency

open FVM FVM.Memory MProp

/-- **What rendezvous meetings carry between their members**, keyed by the protocol (a protocol
cannot name views, which name barrier protocols): what member `t` may hand in at meeting `j` when
it brings payload `v` (`meetIn`), what it takes out given the meeting's gather and what each member
handed in (`meetOut`), and the obligation that, whatever payloads the attending members bring, some
partition of what they handed in gives each what it takes out (`meet_split`). -/
structure RdvCarry (Blk Loc Cell Info : Type) where
  /-- what member `t` may hand in at meeting `j` with payload `v` -/
  meetIn : RdvProtocol Blk Loc Cell Info → Nat → Tid → List Nat → BarView Blk Loc Cell Info → Prop
  /-- what member `t` may take out of meeting `j`, given its gather and what each member handed
  in -/
  meetOut : RdvProtocol Blk Loc Cell Info → Nat → Tid → Gather →
    (Tid → BarView Blk Loc Cell Info) → BarView Blk Loc Cell Info → Prop
  /-- **the share-out**: for every choice of payloads, some partition of what the attending members
  handed in gives each what it may take out of the meeting's gather -/
  meet_split : ∀ (π : RdvProtocol Blk Loc Cell Info) j (vals : Tid → List Nat)
    (Ws : Tid → BarView Blk Loc Cell Info), j < π.meetings →
    (∀ t ∈ π.live j, meetIn π j t (vals t) (Ws t)) →
    ∃ G, BarView.SharesL (π.live j) Ws G ∧ ∀ t ∈ π.live j, meetOut π j t (π.gatherOf j vals) Ws (G t)

namespace RdvCarry

variable {Blk Loc Cell Info : Type}

/-- **No meeting carries anything**: nothing handed in, nothing taken out. -/
def none : RdvCarry Blk Loc Cell Info where
  meetIn _ _ _ _ W := W = BarView.empty
  meetOut _ _ _ _ _ G := G = BarView.empty
  meet_split _ _ _ Ws _ h := ⟨fun _ => BarView.empty, ⟨fun _ _ _ _ _ e => (by cases e),
    fun t ht _ _ _ e => (by rw [show Ws t = BarView.empty from h t ht] at e; cases e),
    fun _ _ _ _ _ _ _ => .inl rfl⟩, fun _ _ => rfl⟩

/-- **The shares of meeting `j`** the ghost state gives out once it completes with gather `g`, from
what each member handed in (`Ws`): the partition the obligation gives, for payloads the gather
lists, once every attending member handed in what it may. -/
noncomputable def share (rc : RdvCarry Blk Loc Cell Info) (π : RdvProtocol Blk Loc Cell Info)
    (j : Nat) (g : Gather) (Ws : Tid → BarView Blk Loc Cell Info) : Tid → BarView Blk Loc Cell Info :=
  open Classical in
  if h : j < π.meetings ∧ ∃ vals, g = π.gatherOf j vals ∧
      ∀ t ∈ π.live j, rc.meetIn π j t (vals t) (Ws t) then
    Classical.choose (rc.meet_split π j (Classical.choose h.2) Ws h.1
      (Classical.choose_spec h.2).2)
  else fun _ => BarView.empty

/-- **The shares partition what the attending members handed in, and each is what its member may
take out of the gather.** Provisional. -/
theorem share_spec (rc : RdvCarry Blk Loc Cell Info) {π : RdvProtocol Blk Loc Cell Info} {j : Nat}
    {g : Gather} {Ws : Tid → BarView Blk Loc Cell Info} (hj : j < π.meetings)
    {vals : Tid → List Nat} (hg : g = π.gatherOf j vals)
    (h : ∀ t ∈ π.live j, rc.meetIn π j t (vals t) (Ws t)) :
    BarView.SharesL (π.live j) Ws (rc.share π j g Ws) ∧
      ∀ t ∈ π.live j, rc.meetOut π j t g Ws (rc.share π j g Ws t) := by
  have hc : j < π.meetings ∧ ∃ vals, g = π.gatherOf j vals ∧
      ∀ t ∈ π.live j, rc.meetIn π j t (vals t) (Ws t) := ⟨hj, vals, hg, h⟩
  unfold share
  rw [dite_eq_left hc]
  obtain ⟨hs, hout⟩ := Classical.choose_spec (rc.meet_split π j (Classical.choose hc.2) Ws hc.1
    (Classical.choose_spec hc.2).2)
  refine ⟨hs, fun t ht => ?_⟩
  have key : ∀ g', g' = π.gatherOf j (Classical.choose hc.2) →
      rc.meetOut π j t g' Ws (Classical.choose (rc.meet_split π j (Classical.choose hc.2) Ws hc.1
        (Classical.choose_spec hc.2).2) t) := fun g' e => e ▸ hout t ht
  exact key g (Classical.choose_spec hc.2).1

/-- Provisional: with nothing handed in, a member's share is empty at the default carry. -/
theorem none_share {π : RdvProtocol Blk Loc Cell Info} {j : Nat} {g : Gather}
    {Ws : Tid → BarView Blk Loc Cell Info} {t : Tid} (ht : t ∈ π.live j) :
    (none : RdvCarry Blk Loc Cell Info).share π j g Ws t = BarView.empty := by
  unfold share
  split
  · rename_i hc
    exact (Classical.choose_spec ((none : RdvCarry Blk Loc Cell Info).meet_split π j
      (Classical.choose hc.2) Ws hc.1 (Classical.choose_spec hc.2).2)).2 t ht
  · rfl

end RdvCarry

namespace RdvCarry

variable {Blk Loc Cell Info : Type}

/-- **With nothing handed in, every attending member's share is empty**, whatever the carry.
Provisional. -/
theorem share_empty (rc : RdvCarry Blk Loc Cell Info) {π : RdvProtocol Blk Loc Cell Info}
    {j : Nat} {g : Gather} {Ws : Tid → BarView Blk Loc Cell Info}
    (h : ∀ t ∈ π.live j, Ws t = BarView.empty) {u : Tid} (hu : u ∈ π.live j) :
    rc.share π j g Ws u = BarView.empty := by
  unfold share
  split
  · rename_i hc
    have hs := (Classical.choose_spec (rc.meet_split π j (Classical.choose hc.2) Ws hc.1
      (Classical.choose_spec hc.2).2)).1
    funext b s
    cases e : Classical.choose (rc.meet_split π j (Classical.choose hc.2) Ws hc.1
      (Classical.choose_spec hc.2).2) u b s with
    | none => rfl
    | some y =>
      obtain ⟨t, ht, hy⟩ := hs.1 u hu b s y e
      rw [h t ht] at hy; cases hy
  · rfl

end RdvCarry

/-- **A gather names each attending member's payload**: two choices of payloads that gather alike
agree on the attending members. Provisional. -/
theorem RdvProtocol.gatherOf_val {Blk Loc Cell Info : Type} {π : RdvProtocol Blk Loc Cell Info}
    {j : Nat} {vals vals' : Tid → List Nat} (h : π.gatherOf j vals = π.gatherOf j vals') {t : Tid}
    (ht : t ∈ π.live j) : vals t = vals' t := by
  unfold RdvProtocol.gatherOf at h
  have key : ∀ l : List Tid, l.map (fun t => (t, vals t)) = l.map (fun t => (t, vals' t)) →
      t ∈ l → vals t = vals' t := by
    intro l
    induction l with
    | nil => intro _ hm; cases hm
    | cons a l ih =>
      intro e hm
      simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq, true_and] at e
      rcases List.mem_cons.1 hm with rfl | hm
      · exact e.1
      · exact ih e.2 hm
  exact key _ h ht

/-- **At a meeting a move completes, every attending member waits there**: before the move the
meeting was open, so no member was past it and each attending member had a slot; after it, every
member has reached it. The moves that complete a meeting change no slot of an attending member but
to make it wait at the meeting (`hsl`). Provisional. -/
theorem MeetOk.wait_of_complete {Blk Loc Cell Info : Type} {π : RdvProtocol Blk Loc Cell Info}
    {o o' : Rdv} {sl sl' : Tid → Option RSlot} {nm nm' : Nat → Option Nat} {fin fin' : Nat → Bool}
    {gat gat' : Nat → Option Gather} (h : MeetOk π o sl nm fin gat)
    (h' : MeetOk π o' sl' nm' fin' gat') {j : Nat} (hj : j < π.meetings) (hf : fin j = false)
    (hf' : fin' j = true) (hsl : ∀ t ∈ π.live j, sl' t = sl t ∨ ∃ v, sl' t = some (.wait j v)) :
    ∀ t ∈ π.live j, ∃ v, sl' t = some (.wait j v) := by
  intro t ht
  rcases hsl t ht with e | hw
  · have hr := h'.finAll j hf' t (π.mem_of_live hj ht)
    rw [e] at hr ⊢
    cases hs : sl t with
    | none =>
      rcases h.over t hs j hj (π.mem_of_live hj ht) with hf₁ | ⟨hl, -⟩
      · rw [hf] at hf₁; cases hf₁
      · exact absurd ht hl
    | some sg =>
      rw [hs] at hr
      cases sg with
      | idle u p =>
        have := h.passed t j hj (π.mem_of_live hj ht) (by rw [hs]; exact hr)
        rw [hf] at this; cases this
      | wait j' v =>
        simp only [RSlot.reached] at hr
        rcases Nat.lt_or_ge j j' with hlt | hge
        · have := h.passed t j hj (π.mem_of_live hj ht) (by rw [hs]; exact hlt)
          rw [hf] at this; cases this
        · exact ⟨v, by rw [show j' = j by omega]⟩
  · exact hw

/-- **The meetings a quit completes**: member `t`, idle at position `p` from which it quits
(`RdvProtocol.Quits`), leaves; a meeting whose gather the quit records was open before, lists `t`,
which does not attend it, and every attending member waits at it with the payload the gather
lists. Provisional. -/
theorem MeetOk.quit_complete {Blk Loc Cell Info : Type} {π : RdvProtocol Blk Loc Cell Info}
    {o o' : Rdv} {sl : Tid → Option RSlot} {nm : Nat → Option Nat} {fin fin' : Nat → Bool}
    {gat gat' : Nat → Option Gather} (h : MeetOk π o sl nm fin gat) {t u : Tid} {p : Nat}
    (hs : sl t = some (.idle u p)) (hq : π.Quits t p)
    (h' : MeetOk π o' (RSlot.upd sl t Option.none) nm fin' gat') {j : Nat} {g : Gather}
    (hg' : gat' j = some g) (hg : gat j = Option.none) :
    fin j = false ∧ t ∈ π.mem j ∧ t ∉ π.live j ∧
      ∀ vals, g = π.gatherOf j vals → ∀ t' ∈ π.live j, sl t' = some (.wait j (vals t')) := by
  have hf : fin j = false := by
    have := h.gatFin j; rw [hg] at this; exact this.symm
  have hf' : fin' j = true := by
    have := h'.gatFin j; rw [hg'] at this; exact this.symm
  obtain ⟨n, hnj⟩ := Option.isSome_iff_exists.1 (h'.finNum j hf')
  have hj : j < π.meetings := h.nmMeet j n hnj
  -- the member the open meeting missed is `t`
  obtain ⟨t₀, ht₀, hs₀, hnw₀⟩ := h.notAll j n hnj hf
  have htm : t ∈ π.mem j := by
    by_cases e : t₀ = t
    · rw [← e]; exact ht₀
    · have hr := h'.finAll j hf' t₀ ht₀
      rw [RSlot.upd_ne _ _ e] at hr
      exfalso
      cases hs' : sl t₀ with
      | none => exact hs₀ hs'
      | some sg =>
        rw [hs'] at hr
        cases sg with
        | idle u' p' =>
          have := h.passed t₀ j hj ht₀ (by rw [hs']; exact hr)
          rw [hf] at this; cases this
        | wait j' v =>
          simp only [RSlot.reached] at hr
          rcases Nat.lt_or_ge j j' with hlt | hge
          · have := h.passed t₀ j hj ht₀ (by rw [hs']; exact hlt)
            rw [hf] at this; cases this
          · exact hnw₀ v (by rw [hs', show j' = j by omega])
  have hpj : p ≤ j := by
    rcases Nat.lt_or_ge j p with hlt | hge
    · have := h.passed t j hj htm (by rw [hs]; exact hlt)
      rw [hf] at this; cases this
    · exact hge
  have htl : t ∉ π.live j := (hq j hpj hj htm).1
  refine ⟨hf, htm, htl, fun vals hv t' ht' => ?_⟩
  have hne : t' ≠ t := fun e => htl (e ▸ ht')
  obtain ⟨v, hv'⟩ := MeetOk.wait_of_complete h h' hj hf hf'
    (fun t'' ht'' => .inl (RSlot.upd_ne _ _ (fun e => htl (e ▸ ht'')))) t' ht'
  rw [RSlot.upd_ne _ _ hne] at hv'
  obtain ⟨vals₀, hv₀, hvals₀⟩ := h'.gatOf j g hg'
  have e1 := hvals₀ t' v (by rw [RSlot.upd_ne _ _ hne]; exact hv')
  rw [hv', ← e1, RdvProtocol.gatherOf_val (hv₀.symm.trans hv) ht']

/-- **What a barrier holds does not see the holders**, each slot handed to a thread of its own.
Provisional. -/
theorem BarProtocol.holds_remap {Blk Loc Cell Info : Type} (π : BarProtocol Blk Loc Cell Info)
    (o : Bar) {sl sl' : Nat → Option BarSlot}
    (h : ∀ s, sl' s = sl s ∨ ∃ n, sl' s = (sl s).map (BarSlot.give n)) :
    π.holds o sl' = π.holds o sl := by
  unfold BarProtocol.holds
  congr 1
  · refine sepAll_congr fun s _ => ?_
    rcases h s with e | ⟨n, e⟩
    · rw [e]
    · rw [e]; exact held_give _ _ _ _ _
  · refine sepAll_congr fun c _ => ?_
    have hl : π.lent o sl' c = π.lent o sl c := by
      rcases h (π.owner c) with e | ⟨n, e⟩
      · exact π.lent_give o (n := o.id) (.inl e)
      · exact π.lent_give o (.inr e)
    rw [hl]
    rcases h (π.rIdx o.phase c) with e | ⟨n, e⟩
    · rw [e]
    · rw [e, heldR_give]

/-- **A meeting's share-out keeps what the barriers hold**: entries handed to other threads hold
the same. Provisional. -/
theorem barsHeld_reassign {Blk Loc Cell Info σ μ E C R : Type} {bg : BarGhost Blk Loc Cell Info}
    {k : Cfg σ μ E C R} (L : List Tid) (G : Tid → BarView Blk Loc Cell Info) :
    barsHeld (bg.reassign L G) k = barsHeld bg k :=
  barsHeld_congr rfl fun b _ => barHeld_congr rfl rfl fun π o => π.holds_remap o fun s => by
    rcases bg.reassign_slot L G b s with e | ⟨u, -, -, e⟩
    · exact .inl e
    · exact .inr ⟨u, e⟩

/-- **A meeting's share-out keeps what barrier phases carry**: it hands idle slots on, which phases
neither carry nor count as waiting. Provisional. -/
theorem CarryOk.reassign {Blk Loc Cell Info σ μ E C R : Type} {cy : BarCarry Blk Loc Cell Info}
    {bg : BarGhost Blk Loc Cell Info} {k : Cfg σ μ E C R} (h : CarryOk cy bg k) (L : List Tid)
    (G : Tid → BarView Blk Loc Cell Info) : CarryOk cy (bg.reassign L G) k := by
  have hw : ∀ b s m, BarSlot.waitAt m ((bg.reassign L G).slot b s) =
      BarSlot.waitAt m (bg.slot b s) := by
    intro b s m
    rcases bg.reassign_slot L G b s with e | ⟨u, -, -, e⟩
    · rw [e]
    · rw [e]
      cases bg.slot b s with
      | none => rfl
      | some sg => cases sg <;> rfl
  refine ⟨fun b' s' b m ht => ?_, h.vals, fun b π o s hp ho hs hwt => ?_,
    fun b π o m hp ho hm hm' => ?_⟩
  · obtain ⟨h1, h2⟩ := h.transit b' s' b m ht
    refine ⟨?_, h2⟩
    rcases bg.reassign_slot L G b' s' with e | ⟨u, -, -, e⟩ <;> simp [e, h1]
  · rw [hw] at hwt; exact h.cur b π o s hp ho hs hwt
  · obtain ⟨h1, h2⟩ := h.prev b π o m hp ho hm hm'
    exact ⟨h1, fun sl hsl hwt => h2 sl hsl (by rw [hw] at hwt; exact hwt)⟩

/-- **A barrier with an entry a meeting may carry has no member gone**: a member slot or a
completion right idle at a phase before the last keeps the phases open, and one at the last is of
a barrier whose over slots move (`BarProtocol.moves`). Provisional. -/
theorem BarOk.exited_nil_of_idle {Blk Loc Cell Info : Type} {π : BarProtocol Blk Loc Cell Info}
    {o : Bar} {sl : Nat → Option BarSlot} (h : BarOk π o sl) {s : Nat} {t : Tid} {m : Nat}
    (hs : sl s = some (.idle t m)) (hss : s < π.slots + 2 * π.rights)
    (hm : m = π.phases → π.moves = true) : o.exited = [] := by
  rcases Nat.lt_or_ge s π.slots with hc | hc
  · have h1 := h.slot s hc
    rw [hs] at h1
    obtain ⟨e, hle⟩ := h1
    rcases Nat.lt_or_ge m π.phases with hlt | hge
    · exact h.exited_nil (by omega)
    · exact h.moves (hm (Nat.le_antisymm hle hge))
  · obtain ⟨c, t', -, ⟨-, -, hlt⟩ | ⟨-, -, hlt, -⟩⟩ := h.right_entry hs hc hss
    · exact h.exited_nil hlt
    · exact h.exited_nil (by omega)

/-- **What meetings carry agrees with the ghost states**, for what they may carry `rc`:


* an entry in transit through meeting `j` of `r` is an idle entry held by a member waiting at that
  meeting (`transit`);
* what a member handed in at a meeting is, when not nothing, what `meetIn` allows for some payload,
  at a rendezvous with a protocol (`recorded`);
* while a meeting is open, what each member waiting at it handed in is what `meetIn` allows with
  its payload, what a meeting may carry (`BarView.MCarried`), and in transit through the meeting,
  held by it at the value it handed in (`opened`);
* once a meeting has completed with gather `g`, every attending member handed in what `meetIn`
  allows with the payload `g` lists, what a meeting may carry (`hand`), and the share of each
  member still waiting at it (`RdvCarry.share`) is in transit through it, held by that member at
  the value handed in (`done`);
* an entry in transit through a meeting is in what its holder handed in, while the meeting is open,
  and in its share, once it has completed (`exact`);
* a member hands something in only at a meeting every member of which attends it (`attend`), so
  that no quit completes a meeting that carries entries. -/
structure MeetCarryOk {Blk Loc Cell Info : Type} (rc : RdvCarry Blk Loc Cell Info)
    (bg : BarGhost Blk Loc Cell Info) (rg : RdvGhost Blk Loc Cell Info) : Prop where
  /-- an entry in transit is an idle entry held by a member waiting at the meeting carrying it -/
  transit : ∀ b s r j, bg.mtransit b s = some (r, j) →
    ∃ t m v, bg.slot b s = some (.idle t m) ∧ rg.slot r t = some (.wait j v)
  /-- what a member handed in, when not nothing, is what `meetIn` allows for some payload -/
  recorded : ∀ r j t, bg.mcarried r j t ≠ BarView.empty →
    ∃ π v, rg.protocol r = some π ∧ rc.meetIn π j t v (bg.mcarried r j t)
  /-- at an open meeting, what each member waiting at it handed in is allowed, carried, and in
  transit, held by it -/
  opened : ∀ r π j t v, rg.protocol r = some π → rg.slot r t = some (.wait j v) →
    rg.fin r j = false → rc.meetIn π j t v (bg.mcarried r j t) ∧ (bg.mcarried r j t).MCarried ∧
      ∀ b s y, bg.mcarried r j t b s = some y → bg.mtransit b s = some (r, j) ∧ bg.view t b s = some y
  /-- at a completed meeting, every attending member handed in what is allowed with the payload
  the gather lists, what a meeting may carry -/
  hand : ∀ r π j g, rg.protocol r = some π → rg.gat r j = some g → ∀ vals, g = π.gatherOf j vals →
    ∀ t ∈ π.live j, rc.meetIn π j t (vals t) (bg.mcarried r j t) ∧ (bg.mcarried r j t).MCarried
  /-- at a completed meeting, the share of each attending member still waiting at it is in transit,
  held by it -/
  done : ∀ r π j g t v, rg.protocol r = some π → rg.gat r j = some g → rg.slot r t = some (.wait j v) →
    t ∈ π.live j → ∀ b s y, rc.share π j g (bg.mcarried r j) t b s = some y →
      bg.mtransit b s = some (r, j) ∧ bg.view t b s = some y
  /-- an entry in transit is in what its holder handed in, or, once the meeting has completed, in
  its share -/
  exact : ∀ b s r j t m π, bg.mtransit b s = some (r, j) → bg.slot b s = some (.idle t m) →
    rg.protocol r = some π → t ∈ π.live j →
    (rg.fin r j = false → (bg.mcarried r j t b s).isSome) ∧
    ∀ g, rg.gat r j = some g → (rc.share π j g (bg.mcarried r j) t b s).isSome
  /-- a member hands something in only at a meeting all of whose members attend it -/
  attend : ∀ r π j t, rg.protocol r = some π → bg.mcarried r j t ≠ BarView.empty →
    π.live j = π.mem j

namespace MeetCarryOk

variable {Blk Loc Cell Info : Type} {rc : RdvCarry Blk Loc Cell Info}
  {bg bg' : BarGhost Blk Loc Cell Info} {rg rg' : RdvGhost Blk Loc Cell Info}

/-- **Nothing in transit, nothing recorded**: the agreement at the default carry. Provisional. -/
theorem of_none (hT : ∀ b s, bg.mtransit b s = Option.none)
    (hC : ∀ r j t, bg.mcarried r j t = BarView.empty) : MeetCarryOk RdvCarry.none bg rg :=
  ⟨fun b s r j h => (by rw [hT b s] at h; cases h),
   fun r j t h => absurd (hC r j t) h,
   fun r π j t v _ _ _ => ⟨hC r j t, (by rw [hC r j t]; exact BarView.empty_mcarried),
     fun b s y h => (by rw [hC r j t] at h; cases h)⟩,
   fun r π j g _ _ vals _ t _ => ⟨hC r j t, (by rw [hC r j t]; exact BarView.empty_mcarried)⟩,
   fun r π j g t v _ _ _ ht b s y h => (by rw [RdvCarry.none_share ht] at h; cases h),
   fun b s r j t m π h => (by rw [hT b s] at h; cases h),
   fun r π j t _ h => absurd (hC r j t) h⟩

/-- **The start**: no barrier, no rendezvous. Provisional. -/
theorem empty : MeetCarryOk rc (BarGhost.empty : BarGhost Blk Loc Cell Info) RdvGhost.empty :=
  ⟨fun _ _ _ _ h => (by cases h), fun _ _ _ h => absurd rfl h,
   fun _ _ _ _ _ h => (by cases h), fun _ _ _ _ h => (by cases h),
   fun _ _ _ _ _ _ h => (by cases h), fun _ _ _ _ _ _ _ h => (by cases h),
   fun _ _ _ _ h => (by cases h)⟩

/-- Provisional: at the default carry, nothing was ever handed in. -/
theorem none_mcarried (h : MeetCarryOk RdvCarry.none bg rg) (r : Tid) (j : Nat) (t : Tid) :
    bg.mcarried r j t = BarView.empty :=
  Classical.byContradiction fun hne => by
    obtain ⟨π, v, -, hin⟩ := h.recorded r j t hne
    exact hne hin

/-- **At the default carry, nothing is in transit**, the rendezvous agreeing with their ghost
state: a holder waits at an attending meeting. Provisional. -/
theorem none_mtransit {σ μ E C R : Type} {k : Cfg σ μ E C R}
    (h : MeetCarryOk RdvCarry.none bg rg) (hm : MeetsOk rg k) (b : Tid) (s : Nat) :
    bg.mtransit b s = Option.none := by
  cases e : bg.mtransit b s with
  | none => rfl
  | some x =>
    obtain ⟨r, j⟩ := x
    obtain ⟨t, m, v, hs, hw⟩ := h.transit b s r j e
    obtain ⟨π, hp⟩ := Option.isSome_iff_exists.1 (hm.slot_protocol r t _ hw)
    obtain ⟨o, -, hok⟩ := hm.object r π hp
    have hl := hok.waitLive t j v hw
    obtain ⟨h1, h2⟩ := h.exact b s r j t m π e hs hp hl
    cases hf : rg.fin r j
    · have := h1 hf; rw [h.none_mcarried] at this; cases this
    · have hg := hok.gatFin j; rw [hf] at hg
      obtain ⟨g, hg⟩ := Option.isSome_iff_exists.1 hg
      have := h2 g hg; rw [RdvCarry.none_share hl] at this; cases this

/-- Provisional: at the default carry, every thread sees its whole view. -/
theorem none_mview {σ μ E C R : Type} {k : Cfg σ μ E C R}
    (h : MeetCarryOk RdvCarry.none bg rg) (hm : MeetsOk rg k) : bg.mview = bg.view :=
  BarGhost.mview_eq_of (h.none_mtransit hm)

/-- **A thread that waits at no meeting holds no entry in transit**, so it sees its whole view.
Provisional. -/
theorem mview_eq (h : MeetCarryOk rc bg rg) {t : Tid}
    (ht : ∀ r j v, rg.slot r t ≠ some (.wait j v)) : bg.mview t = bg.view t :=
  BarGhost.mview_eq fun b s sg hm hs he => by
    obtain ⟨⟨r, j⟩, e⟩ := Option.isSome_iff_exists.1 hm
    obtain ⟨t', m, v, hs', hw⟩ := h.transit b s r j e
    rw [hs] at hs'
    cases hs'
    have e' : t' = t := he
    rw [e'] at hw
    exact ht r j v hw

/-- **A barrier move keeps what meetings carry**, the barriers' ghost state after it taking back
the entries in transit and the record: an entry in transit stays the idle slot it was, and a
thread waiting at a meeting keeps its view. Provisional. -/
theorem bar (h : MeetCarryOk rc bg rg)
    (hS : ∀ b s t m, bg.slot b s = some (.idle t m) → (bg.mtransit b s).isSome →
      bg'.slot b s = some (.idle t m))
    (hV : ∀ r t j v, rg.slot r t = some (.wait j v) → bg'.view t = bg.view t) :
    MeetCarryOk rc { bg' with mtransit := bg.mtransit, mcarried := bg.mcarried } rg := by
  refine ⟨fun b s r j e => ?_, h.recorded, fun r π j t v hp hw hf => ?_, h.hand,
    fun r π j g t v hp hg hw hl b s y hy => ?_, fun b s r j t m π e hs hp hl => ?_, h.attend⟩
  · obtain ⟨t, m, v, hs, hw⟩ := h.transit b s r j e
    exact ⟨t, m, v, hS b s t m hs (by rw [e]; rfl), hw⟩
  · obtain ⟨h1, h2, h3⟩ := h.opened r π j t v hp hw hf
    refine ⟨h1, h2, fun b s y hy => ?_⟩
    obtain ⟨e, hv⟩ := h3 b s y hy
    exact ⟨e, by show bg'.view t b s = _; rw [hV r t j v hw]; exact hv⟩
  · obtain ⟨e, hv⟩ := h.done r π j g t v hp hg hw hl b s y hy
    exact ⟨e, by show bg'.view t b s = _; rw [hV r t j v hw]; exact hv⟩
  · obtain ⟨t', m', v, hs', hw⟩ := h.transit b s r j e
    have h1 := hS b s t' m' hs' (by rw [e]; rfl)
    have hs₂ : bg'.slot b s = some (.idle t m) := hs
    rw [h1] at hs₂
    simp only [Option.some.injEq, BarSlot.idle.injEq] at hs₂
    obtain ⟨rfl, rfl⟩ := hs₂
    exact h.exact b s r j t' m' π e hs' hp hl

/-- **A spawn keeps what meetings carry**: the parent and the child wait at no meeting, so no entry
passed is in transit, and every member waiting at a meeting keeps its slot and its view.
Provisional. -/
theorem give (h : MeetCarryOk rc bg rg) {i n : Tid} {W : BarView Blk Loc Cell Info}
    {U : RdvView Blk Loc Cell Info} (hW : W.Sub (bg.view i))
    (hi : ∀ r j v, rg.slot r i ≠ some (.wait j v)) (hn : ∀ r j v, rg.slot r n ≠ some (.wait j v)) :
    MeetCarryOk rc (bg.give n W) (rg.give n U) := by
  have hrw : ∀ r t j v, (rg.give n U).slot r t = some (.wait j v) ↔
      rg.slot r t = some (.wait j v) := by
    intro r t j v
    simp only [RdvGhost.give]
    split
    · cases rg.slot r t with
      | none => simp
      | some sg => cases sg <;> simp [RSlot.give]
    · exact Iff.rfl
  have hti : ∀ r t j v, rg.slot r t = some (.wait j v) → t ≠ i := fun r t j v hw e => by
    rw [e] at hw; exact hi r j v hw
  have htn : ∀ r t j v, rg.slot r t = some (.wait j v) → t ≠ n := fun r t j v hw e => by
    rw [e] at hw; exact hn r j v hw
  have hnot : ∀ b s r j, bg.mtransit b s = some (r, j) → W b s = Option.none := by
    intro b s r j e
    obtain ⟨t, m, v, hs, hw⟩ := h.transit b s r j e
    cases hy : W b s with
    | none => rfl
    | some y =>
      obtain ⟨-, sg, -, hs', hwho, -, -⟩ := BarGhost.give_slot_of_some (n := n) hW hy
      rw [hs] at hs'
      cases hs'
      exact absurd hwho (hti r t j v hw)
  have hview : ∀ r t j v, rg.slot r t = some (.wait j v) → (bg.give n W).view t = bg.view t :=
    fun r t j v hw => BarGhost.give_view_other hW (hti r t j v hw) (htn r t j v hw)
  refine ⟨fun b s r j e => ?_, h.recorded, fun r π j t v hp hw hf => ?_, h.hand,
    fun r π j g t v hp hg hw hl b s y hy => ?_, fun b s r j t m π e hs hp hl => ?_, h.attend⟩
  · obtain ⟨t, m, v, hs, hw⟩ := h.transit b s r j e
    exact ⟨t, m, v, by rw [BarGhost.give_slot_of_none (hnot b s r j e)]; exact hs,
      (hrw r t j v).2 hw⟩
  · have hw' := (hrw r t j v).1 hw
    obtain ⟨h1, h2, h3⟩ := h.opened r π j t v hp hw' hf
    refine ⟨h1, h2, fun b s y hy => ?_⟩
    obtain ⟨e, hv⟩ := h3 b s y hy
    exact ⟨e, by rw [hview r t j v hw']; exact hv⟩
  · have hw' := (hrw r t j v).1 hw
    obtain ⟨e, hv⟩ := h.done r π j g t v hp hg hw' hl b s y hy
    exact ⟨e, by rw [hview r t j v hw']; exact hv⟩
  · rw [BarGhost.give_slot_of_none (hnot b s r j e)] at hs
    exact h.exact b s r j t m π e hs hp hl

/-- **A rendezvous's creation keeps what meetings carry**: the new rendezvous `r₀`, whose id had no
protocol, has no record and no member waiting; the others are kept. Provisional. -/
theorem create (h : MeetCarryOk rc bg rg) {r₀ : Tid} (π : RdvProtocol Blk Loc Cell Info) (i : Tid)
    (hfresh : rg.protocol r₀ = Option.none)
    (hsp : ∀ r t sg, rg.slot r t = some sg → (rg.protocol r).isSome) :
    MeetCarryOk rc bg (rg.create r₀ π i) := by
  have hne : ∀ r t j v, rg.slot r t = some (.wait j v) → r ≠ r₀ := fun r t j v hw e => by
    have := hsp r t _ hw; rw [e, hfresh] at this; cases this
  have hrec : ∀ r j t, bg.mcarried r j t ≠ BarView.empty → r ≠ r₀ := fun r j t hc e => by
    obtain ⟨π', v, hp, -⟩ := h.recorded r j t hc; rw [e, hfresh] at hp; cases hp
  refine ⟨fun b s r j e => ?_, fun r j t hc => ?_, fun r π' j t v hp hw hf => ?_,
    fun r π' j g hp hg => ?_, fun r π' j g t v hp hg hw => ?_,
    fun b s r j t m π' e hs hp hl => ?_, fun r π' j t hp hc => ?_⟩
  · obtain ⟨t, m, v, hs, hw⟩ := h.transit b s r j e
    exact ⟨t, m, v, hs, by simp only [RdvGhost.create, hne r t j v hw, ite_false]; exact hw⟩
  · have e := hrec r j t hc
    simp only [RdvGhost.create, e, ite_false]; exact h.recorded r j t hc
  · by_cases e : r = r₀
    · rw [e] at hw; simp [RdvGhost.create] at hw
    · simp only [RdvGhost.create, e, ite_false] at hp hw hf
      exact h.opened r π' j t v hp hw hf
  · by_cases e : r = r₀
    · rw [e] at hg; simp [RdvGhost.create] at hg
    · simp only [RdvGhost.create, e, ite_false] at hp hg; exact h.hand r π' j g hp hg
  · by_cases e : r = r₀
    · rw [e] at hg; simp [RdvGhost.create] at hg
    · simp only [RdvGhost.create, e, ite_false] at hp hg hw; exact h.done r π' j g t v hp hg hw
  · obtain ⟨t', m', v, -, hw⟩ := h.transit b s r j e
    have e' := hne r t' j v hw
    simp only [RdvGhost.create, e', ite_false] at hp ⊢
    exact h.exact b s r j t m π' e hs hp hl
  · have e' := hrec r j t hc
    simp only [RdvGhost.create, e', ite_false] at hp; exact h.attend r π' j t hp hc

/-- **A quit keeps what meetings carry**: the quitting member `i` waits at no meeting; a meeting of
`r₀` its quit completes had an absent member, so nothing was handed in there and every share is
empty, and its attending members waited there; every other slot, completion and gather is kept.
Provisional. -/
theorem quit (h : MeetCarryOk rc bg rg) {r₀ i : Tid}
    (hP : rg'.protocol = rg.protocol)
    (hS : ∀ r t, ¬(r = r₀ ∧ t = i) → rg'.slot r t = rg.slot r t)
    (hi : ∀ j v, rg'.slot r₀ i ≠ some (.wait j v))
    (hi₀ : ∀ j v, rg.slot r₀ i ≠ some (.wait j v))
    (hFG : ∀ r j, r ≠ r₀ → rg'.fin r j = rg.fin r j ∧ rg'.gat r j = rg.gat r j)
    (hK : ∀ j g, rg.gat r₀ j = some g → rg'.gat r₀ j = some g)
    (hKf : ∀ j, rg'.fin r₀ j = false → rg.fin r₀ j = false)
    (hN : ∀ π j g, rg.protocol r₀ = some π → rg'.gat r₀ j = some g → rg.gat r₀ j = Option.none →
      rg.fin r₀ j = false ∧ π.live j ≠ π.mem j ∧
      ∀ vals, g = π.gatherOf j vals → ∀ t ∈ π.live j, rg.slot r₀ t = some (.wait j (vals t))) :
    MeetCarryOk rc bg rg' := by
  have hP' : ∀ r, rg'.protocol r = rg.protocol r := fun r => by rw [hP]
  have hslot : ∀ r t j v, rg'.slot r t = some (.wait j v) → rg.slot r t = some (.wait j v) := by
    intro r t j v hw
    by_cases e : r = r₀ ∧ t = i
    · rw [e.1, e.2] at hw; exact absurd hw (hi j v)
    · rwa [hS r t e] at hw
  have hslot' : ∀ r t j v, rg.slot r t = some (.wait j v) → rg'.slot r t = some (.wait j v) := by
    intro r t j v hw
    by_cases e : r = r₀ ∧ t = i
    · rw [e.1, e.2] at hw; exact absurd hw (hi₀ j v)
    · rwa [hS r t e]
  have hfin : ∀ r j, rg'.fin r j = false → rg.fin r j = false := by
    intro r j hf
    by_cases e : r = r₀
    · rw [e] at hf ⊢; exact hKf j hf
    · rw [← (hFG r j e).1]; exact hf
  have hempty : ∀ π j g, rg.protocol r₀ = some π → rg'.gat r₀ j = some g →
      rg.gat r₀ j = Option.none → ∀ t, bg.mcarried r₀ j t = BarView.empty :=
    fun π j g hp hg hn t => Classical.byContradiction fun hc =>
      (hN π j g hp hg hn).2.1 (h.attend r₀ π j t hp hc)
  refine ⟨fun b s r j e => ?_, fun r j t hc => ?_, fun r π j t v hp hw hf => ?_,
    fun r π j g hp hg vals hgv t ht => ?_, fun r π j g t v hp hg hw hl b s y hy => ?_,
    fun b s r j t m π e hs hp hl => ⟨fun hf => ?_, fun g hg => ?_⟩, fun r π j t hp hc => ?_⟩
  · obtain ⟨t, m, v, hs, hw⟩ := h.transit b s r j e
    exact ⟨t, m, v, hs, hslot' r t j v hw⟩
  · rw [hP']; exact h.recorded r j t hc
  · rw [hP'] at hp; exact h.opened r π j t v hp (hslot r t j v hw) (hfin r j hf)
  · rw [hP'] at hp
    by_cases e : r = r₀
    · rw [e] at hp hg ⊢
      cases ho : rg.gat r₀ j with
      | some g' =>
        have e' : g' = g := Option.some.inj ((hK j g' ho).symm.trans hg)
        rw [e'] at ho
        exact h.hand r₀ π j g hp ho vals hgv t ht
      | none =>
        obtain ⟨hf, -, hw⟩ := hN π j g hp hg ho
        have := h.opened r₀ π j t (vals t) hp (hw vals hgv t ht) hf
        exact ⟨this.1, this.2.1⟩
    · rw [(hFG r j e).2] at hg; exact h.hand r π j g hp hg vals hgv t ht
  · rw [hP'] at hp
    have hw' := hslot r t j v hw
    by_cases e : r = r₀
    · rw [e] at hp hg hw' hy ⊢
      cases ho : rg.gat r₀ j with
      | some g' =>
        have e' : g' = g := Option.some.inj ((hK j g' ho).symm.trans hg)
        rw [e'] at ho
        exact h.done r₀ π j g t v hp ho hw' hl b s y hy
      | none =>
        rw [RdvCarry.share_empty rc (fun t _ => hempty π j g hp hg ho t) hl] at hy; cases hy
    · rw [(hFG r j e).2] at hg; exact h.done r π j g t v hp hg hw' hl b s y hy
  · rw [hP'] at hp; exact (h.exact b s r j t m π e hs hp hl).1 (hfin r j hf)
  · rw [hP'] at hp
    by_cases er : r = r₀
    · rw [er] at hp hg e ⊢
      cases ho : rg.gat r₀ j with
      | some g' =>
        have e' : g' = g := Option.some.inj ((hK j g' ho).symm.trans hg)
        rw [e'] at ho
        exact (h.exact b s r₀ j t m π e hs hp hl).2 g ho
      | none =>
        have := (h.exact b s r₀ j t m π e hs hp hl).1 (hN π j g hp hg ho).1
        rw [hempty π j g hp hg ho t] at this; cases this
    · rw [(hFG r j er).2] at hg; exact (h.exact b s r j t m π e hs hp hl).2 g hg
  · rw [hP'] at hp; exact h.attend r π j t hp hc

/-- **A member's leave of a completed meeting keeps what meetings carry**: the entries it holds in
transit through the meeting (its share, `BarGhost.mheld`) leave transit (`BarGhost.mreveal`), and
every other member keeps its slot. Provisional. -/
theorem leave (h : MeetCarryOk rc bg rg) {r₀ i : Tid} {j₀ : Nat} {val : List Nat}
    (hbp : ∀ b s sg, bg.slot b s = some sg → (bg.protocol b).isSome)
    (hP : rg'.protocol = rg.protocol)
    (hS : ∀ r t, ¬(r = r₀ ∧ t = i) → rg'.slot r t = rg.slot r t)
    (hi : rg.slot r₀ i = some (.wait j₀ val)) (hi' : ∀ j v, rg'.slot r₀ i ≠ some (.wait j v))
    (hF : rg'.fin = rg.fin) (hG : rg'.gat = rg.gat) :
    MeetCarryOk rc (bg.mreveal r₀ j₀ i) rg' := by
  have hP' : ∀ r, rg'.protocol r = rg.protocol r := fun r => by rw [hP]
  have htr : ∀ b s r j, (bg.mreveal r₀ j₀ i).mtransit b s = some (r, j) →
      bg.mtransit b s = some (r, j) ∧ bg.mheld r₀ j₀ i b s = Option.none := by
    intro b s r j e
    change (if (bg.mheld r₀ j₀ i b s).isSome then Option.none else bg.mtransit b s) =
      some (r, j) at e
    cases hm : bg.mheld r₀ j₀ i b s with
    | none =>
      simp only [hm, Option.isSome_none, Bool.false_eq_true, ite_false] at e; exact ⟨e, rfl⟩
    | some y => simp [hm] at e
  have hkeep : ∀ b s r j t y, bg.mtransit b s = some (r, j) → bg.view t b s = some y →
      ¬(r = r₀ ∧ t = i) → (bg.mreveal r₀ j₀ i).mtransit b s = some (r, j) := by
    intro b s r j t y e hv hn
    change (if (bg.mheld r₀ j₀ i b s).isSome then Option.none else bg.mtransit b s) = some (r, j)
    have hm : bg.mheld r₀ j₀ i b s = Option.none := by
      show (if bg.mtransit b s = some (r₀, j₀) then bg.view i b s else Option.none) = Option.none
      by_cases e' : bg.mtransit b s = some (r₀, j₀)
      · rw [ite_eq_left e']
        have er : r = r₀ := (Prod.mk.inj (Option.some.inj (e.symm.trans e'))).1
        exact BarGhost.view_other hv (fun e'' => hn ⟨er, e''.symm⟩)
      · rw [ite_eq_right e']
    rw [hm]; simpa using e
  have hslot : ∀ r t j v, rg'.slot r t = some (.wait j v) →
      ¬(r = r₀ ∧ t = i) ∧ rg.slot r t = some (.wait j v) := by
    intro r t j v hw
    by_cases e : r = r₀ ∧ t = i
    · rw [e.1, e.2] at hw; exact absurd hw (hi' j v)
    · exact ⟨e, by rwa [hS r t e] at hw⟩
  refine ⟨fun b s r j e => ?_, fun r j t hc => ?_, fun r π j t v hp hw hf => ?_,
    fun r π j g hp hg => ?_, fun r π j g t v hp hg hw hl b s y hy => ?_,
    fun b s r j t m π e hs hp hl => ?_, fun r π j t hp hc => ?_⟩
  · obtain ⟨e₀, hm⟩ := htr b s r j e
    obtain ⟨t, m, v, hs, hw⟩ := h.transit b s r j e₀
    refine ⟨t, m, v, hs, ?_⟩
    by_cases et : r = r₀ ∧ t = i
    · exfalso
      obtain ⟨rfl, rfl⟩ := et
      rw [hi] at hw
      simp only [Option.some.injEq, RSlot.wait.injEq] at hw
      obtain ⟨rfl, -⟩ := hw
      obtain ⟨πb, hb⟩ := Option.isSome_iff_exists.1 (hbp b s _ hs)
      change (if bg.mtransit b s = some (r, j₀) then bg.view t b s else Option.none) =
        Option.none at hm
      rw [ite_eq_left e₀, BarGhost.view_of hb hs] at hm
      simp [BarSlot.who] at hm
    · rw [hS r t et]; exact hw
  · rw [hP']; exact h.recorded r j t hc
  · rw [hP'] at hp
    obtain ⟨hn, hw'⟩ := hslot r t j v hw
    obtain ⟨h1, h2, h3⟩ := h.opened r π j t v hp hw' (by rw [← hF]; exact hf)
    refine ⟨h1, h2, fun b s y hy => ?_⟩
    obtain ⟨e, hv⟩ := h3 b s y hy
    exact ⟨hkeep b s r j t y e hv hn, hv⟩
  · rw [hP'] at hp; rw [hG] at hg; exact h.hand r π j g hp hg
  · rw [hP'] at hp; rw [hG] at hg
    obtain ⟨hn, hw'⟩ := hslot r t j v hw
    obtain ⟨e, hv⟩ := h.done r π j g t v hp hg hw' hl b s y hy
    exact ⟨hkeep b s r j t y e hv hn, hv⟩
  · rw [hP'] at hp
    obtain ⟨e₀, -⟩ := htr b s r j e
    obtain ⟨h1, h2⟩ := h.exact b s r j t m π e₀ hs hp hl
    exact ⟨fun hf => h1 (by rw [← hF]; exact hf), fun g hg => h2 g (by rw [← hG]; exact hg)⟩
  · rw [hP'] at hp; exact h.attend r π j t hp hc

/-- **What a member waiting at a completed meeting holds in transit through it is its share**
(`RdvCarry.share`), the entries in transit being slots of barriers with a protocol. Provisional. -/
theorem mheld_eq (h : MeetCarryOk rc bg rg) {r t : Tid} {j : Nat} {v : List Nat}
    {π : RdvProtocol Blk Loc Cell Info} {g : Gather}
    (hbp : ∀ b s sg, bg.slot b s = some sg → (bg.protocol b).isSome)
    (hp : rg.protocol r = some π) (hw : rg.slot r t = some (.wait j v)) (hl : t ∈ π.live j)
    (hg : rg.gat r j = some g) : bg.mheld r j t = rc.share π j g (bg.mcarried r j) t := by
  funext b s
  show (if bg.mtransit b s = some (r, j) then bg.view t b s else Option.none) = _
  by_cases e : bg.mtransit b s = some (r, j)
  · rw [ite_eq_left e]
    cases hy : rc.share π j g (bg.mcarried r j) t b s with
    | some y => exact (h.done r π j g t v hp hg hw hl b s y hy).2
    | none =>
      obtain ⟨t', m, v', hs, -⟩ := h.transit b s r j e
      by_cases ht : t' = t
      · rw [ht] at hs
        have := (h.exact b s r j t m π e hs hp hl).2 g hg
        rw [hy] at this; cases this
      · obtain ⟨πb, hb⟩ := Option.isSome_iff_exists.1 (hbp b s _ hs)
        rw [BarGhost.view_of hb hs]; simp [BarSlot.who, ht]
  · rw [ite_eq_right e]
    cases hy : rc.share π j g (bg.mcarried r j) t b s with
    | none => rfl
    | some y => exact absurd (h.done r π j g t v hp hg hw hl b s y hy).1 e

/-- **An arrival at a meeting that stays open keeps what meetings carry**: member `i` hands in `W`,
idle entries it holds (`BarGhost.mhandIn`), which enter transit through the meeting, as `meetIn`
allows with the payload it brings; it waits there; every other member keeps its slot, and the other
meetings are kept. Provisional. -/
theorem arrive (h : MeetCarryOk rc bg rg) {r₀ i : Tid} {j₀ : Nat} {val : List Nat}
    {π : RdvProtocol Blk Loc Cell Info} {W : BarView Blk Loc Cell Info}
    (hP : rg'.protocol = rg.protocol) (hp₀ : rg.protocol r₀ = some π)
    (hS : ∀ r t, ¬(r = r₀ ∧ t = i) → rg'.slot r t = rg.slot r t)
    (hSi : rg'.slot r₀ i = some (.wait j₀ val)) (hiw : ∀ r j v, rg.slot r i ≠ some (.wait j v))
    (hFG : ∀ r j, ¬(r = r₀ ∧ j = j₀) → rg'.fin r j = rg.fin r j ∧ rg'.gat r j = rg.gat r j)
    (hf₀ : rg.fin r₀ j₀ = false) (hg₀' : rg'.gat r₀ j₀ = Option.none)
    (hWv : W.Sub (bg.view i))
    (hWi : ∀ b s y, W b s = some y → ∃ m, bg.slot b s = some (.idle i m)) (hWc : W.MCarried)
    (hin : rc.meetIn π j₀ i val W) (hatt : W ≠ BarView.empty → π.live j₀ = π.mem j₀) :
    MeetCarryOk rc (bg.mhandIn r₀ j₀ i W) rg' := by
  have hP' : ∀ r, rg'.protocol r = rg.protocol r := fun r => by rw [hP]
  have hti : ∀ r t j v, rg.slot r t = some (.wait j v) → t ≠ i := fun r t j v hw e => by
    rw [e] at hw; exact hiw r j v hw
  have hslot : ∀ r t j v, rg'.slot r t = some (.wait j v) →
      (r = r₀ ∧ t = i ∧ j = j₀ ∧ v = val) ∨ (t ≠ i ∧ rg.slot r t = some (.wait j v)) := by
    intro r t j v hw
    by_cases e : r = r₀ ∧ t = i
    · rw [e.1, e.2, hSi] at hw
      simp only [Option.some.injEq, RSlot.wait.injEq] at hw
      exact .inl ⟨e.1, e.2, hw.1.symm, hw.2.symm⟩
    · rw [hS r t e] at hw; exact .inr ⟨hti r t j v hw, hw⟩
  have hslot' : ∀ r t j v, rg.slot r t = some (.wait j v) → rg'.slot r t = some (.wait j v) :=
    fun r t j v hw => by rw [hS r t (fun e => hti r t j v hw e.2)]; exact hw
  have hT : ∀ b s, (bg.mhandIn r₀ j₀ i W).mtransit b s =
      if (W b s).isSome then some (r₀, j₀) else bg.mtransit b s := fun _ _ => rfl
  have hC : ∀ r j t, (bg.mhandIn r₀ j₀ i W).mcarried r j t =
      if r = r₀ ∧ j = j₀ ∧ t = i then W else bg.mcarried r j t := fun _ _ _ => rfl
  have hCo : ∀ r j t, t ≠ i → (bg.mhandIn r₀ j₀ i W).mcarried r j t = bg.mcarried r j t :=
    fun r j t ht => by rw [hC, ite_eq_right (fun e => ht e.2.2)]
  have hCi : (bg.mhandIn r₀ j₀ i W).mcarried r₀ j₀ i = W := by rw [hC, ite_eq_left ⟨rfl, rfl, rfl⟩]
  have hCr : ∀ r j, ¬(r = r₀ ∧ j = j₀) →
      (bg.mhandIn r₀ j₀ i W).mcarried r j = bg.mcarried r j :=
    fun r j e => funext fun t => by rw [hC, ite_eq_right (fun e' => e ⟨e'.1, e'.2.1⟩)]
  have hTo : ∀ b s r j, bg.mtransit b s = some (r, j) →
      (bg.mhandIn r₀ j₀ i W).mtransit b s = some (r, j) := by
    intro b s r j e
    obtain ⟨t, m, v, hs, hw⟩ := h.transit b s r j e
    have hWn : W b s = Option.none := by
      cases hy : W b s with
      | none => rfl
      | some y =>
        obtain ⟨m', hs'⟩ := hWi b s y hy
        rw [hs] at hs'
        simp only [Option.some.injEq, BarSlot.idle.injEq] at hs'
        rw [hs'.1] at hw; exact absurd hw (hiw r j v)
    rw [hT, hWn]; simpa using e
  have hfin : ∀ r j, rg'.fin r j = false → rg.fin r j = false := by
    intro r j hf
    by_cases e : r = r₀ ∧ j = j₀
    · rw [e.1, e.2]; exact hf₀
    · rw [← (hFG r j e).1]; exact hf
  refine ⟨fun b s r j e => ?_, fun r j t hc => ?_, fun r π' j t v hp hw hf => ?_,
    fun r π' j g hp hg => ?_, fun r π' j g t v hp hg hw hl b s y hy => ?_,
    fun b s r j t m π' e hs hp hl => ?_, fun r π' j t hp hc => ?_⟩
  -- an entry in transit
  · rw [hT] at e
    cases hy : W b s with
    | some y =>
      rw [hy] at e
      simp only [Option.isSome_some, ite_true, Option.some.injEq, Prod.mk.injEq] at e
      obtain ⟨m, hs⟩ := hWi b s y hy
      rw [← e.1, ← e.2]
      exact ⟨i, m, val, hs, hSi⟩
    | none =>
      rw [hy] at e
      simp only [Option.isSome_none, Bool.false_eq_true, ite_false] at e
      obtain ⟨t, m, v, hs, hw⟩ := h.transit b s r j e
      exact ⟨t, m, v, hs, hslot' r t j v hw⟩
  -- what a member handed in
  · rw [hP']
    by_cases e : r = r₀ ∧ j = j₀ ∧ t = i
    · rw [e.1, e.2.1, e.2.2] at hc ⊢
      exact ⟨π, val, hp₀, by rw [hCi]; exact hin⟩
    · rw [hC, ite_eq_right e] at hc ⊢; exact h.recorded r j t hc
  -- an open meeting
  · rw [hP'] at hp
    rcases hslot r t j v hw with ⟨er, et, ej, ev⟩ | ⟨ht, hw'⟩
    · rw [er, hp₀] at hp
      cases hp
      rw [er, et, ej, ev, hCi]
      refine ⟨hin, hWc, fun b s y hy => ⟨?_, hWv b s y hy⟩⟩
      rw [hT, hy]; simp
    · rw [hCo r j t ht]
      obtain ⟨h1, h2, h3⟩ := h.opened r π' j t v hp hw' (hfin r j hf)
      refine ⟨h1, h2, fun b s y hy => ?_⟩
      obtain ⟨e, hv⟩ := h3 b s y hy
      exact ⟨hTo b s r j e, hv⟩
  -- a completed meeting
  · rw [hP'] at hp
    by_cases e : r = r₀ ∧ j = j₀
    · rw [e.1, e.2, hg₀'] at hg; cases hg
    · rw [(hFG r j e).2] at hg; rw [hCr r j e]; exact h.hand r π' j g hp hg
  -- the shares of a completed meeting
  · rw [hP'] at hp
    by_cases e : r = r₀ ∧ j = j₀
    · rw [e.1, e.2, hg₀'] at hg; cases hg
    · rw [(hFG r j e).2] at hg
      rcases hslot r t j v hw with ⟨er, -, ej, -⟩ | ⟨-, hw'⟩
      · exact absurd ⟨er, ej⟩ e
      · rw [hCr r j e] at hy
        obtain ⟨e', hv⟩ := h.done r π' j g t v hp hg hw' hl b s y hy
        exact ⟨hTo b s r j e', hv⟩
  -- an entry in transit is in what its holder handed in, or its share
  · have hs₂ : bg.slot b s = some (.idle t m) := hs
    rw [hP'] at hp
    cases hy : W b s with
    | some y =>
      have e' := e
      rw [hT, hy] at e'
      simp only [Option.isSome_some, ite_true, Option.some.injEq, Prod.mk.injEq] at e'
      obtain ⟨m', hs'⟩ := hWi b s y hy
      rw [hs₂] at hs'
      simp only [Option.some.injEq, BarSlot.idle.injEq] at hs'
      rw [← e'.1, ← e'.2, hs'.1]
      refine ⟨fun _ => ?_, fun g hg => ?_⟩
      · rw [hCi, hy]; rfl
      · rw [hg₀'] at hg; cases hg
    | none =>
      have e' : bg.mtransit b s = some (r, j) := by rw [hT, hy] at e; simpa using e
      obtain ⟨t', m', v, hs', hw⟩ := h.transit b s r j e'
      rw [hs₂] at hs'
      simp only [Option.some.injEq, BarSlot.idle.injEq] at hs'
      rw [← hs'.1] at hw
      have ht := hti r t j v hw
      obtain ⟨h1, h2⟩ := h.exact b s r j t m π' e' hs₂ hp hl
      refine ⟨fun hf => ?_, fun g hg => ?_⟩
      · rw [hCo r j t ht]; exact h1 (hfin r j hf)
      · by_cases er : r = r₀ ∧ j = j₀
        · rw [er.1, er.2, hg₀'] at hg; cases hg
        · rw [hCr r j er]; rw [(hFG r j er).2] at hg; exact h2 g hg
  -- a hand-in only at a meeting every member attends
  · rw [hP'] at hp
    by_cases e : r = r₀ ∧ j = j₀ ∧ t = i
    · rw [e.1, hp₀] at hp
      cases hp
      rw [e.1, e.2.1, e.2.2, hCi] at hc
      rw [e.2.1]; exact hatt hc
    · rw [hC, ite_eq_right e] at hc; exact h.attend r π' j t hp hc

/-- **A meeting's completion hands out its shares**: once every attending member of meeting `j₀` of
`r₀` waits at it with the payload the gather `g` lists, the meeting having completed, each holds
its share of what they handed in (`BarGhost.reassign`), still in transit until its leave; the
other meetings and every slot are kept. Provisional. -/
theorem complete (h : MeetCarryOk rc bg rg) {r₀ : Tid} {j₀ : Nat}
    {π : RdvProtocol Blk Loc Cell Info} {g : Gather} {vals : Tid → List Nat}
    (hP : rg'.protocol = rg.protocol) (hp₀ : rg.protocol r₀ = some π) (hS : rg'.slot = rg.slot)
    (hFG : ∀ r j, ¬(r = r₀ ∧ j = j₀) → rg'.fin r j = rg.fin r j ∧ rg'.gat r j = rg.gat r j)
    (hf₀ : rg.fin r₀ j₀ = false) (hf₀' : rg'.fin r₀ j₀ = true) (hg₀' : rg'.gat r₀ j₀ = some g)
    (hj : j₀ < π.meetings) (hgv : g = π.gatherOf j₀ vals)
    (hw : ∀ t ∈ π.live j₀, rg.slot r₀ t = some (.wait j₀ (vals t))) :
    MeetCarryOk rc (bg.reassign (π.live j₀) (rc.share π j₀ g (bg.mcarried r₀ j₀))) rg' := by
  have hP' : ∀ r, rg'.protocol r = rg.protocol r := fun r => by rw [hP]
  have hop : ∀ t ∈ π.live j₀, rc.meetIn π j₀ t (vals t) (bg.mcarried r₀ j₀ t) ∧
      (bg.mcarried r₀ j₀ t).MCarried ∧ ∀ b s y, bg.mcarried r₀ j₀ t b s = some y →
        bg.mtransit b s = some (r₀, j₀) ∧ bg.view t b s = some y :=
    fun t ht => h.opened r₀ π j₀ t (vals t) hp₀ (hw t ht) hf₀
  obtain ⟨hsh, -⟩ := rc.share_spec hj hgv (fun t ht => (hop t ht).1)
  generalize hGs : rc.share π j₀ g (bg.mcarried r₀ j₀) = Gs at hsh ⊢
  -- an entry of a share was handed in, so is in transit through the meeting
  have hGt : ∀ u ∈ π.live j₀, ∀ b s y, Gs u b s = some y →
      bg.mtransit b s = some (r₀, j₀) ∧ ∃ t ∈ π.live j₀, bg.view t b s = some y := by
    intro u hu b s y hy
    obtain ⟨t, ht, hWt⟩ := hsh.1 u hu b s y hy
    obtain ⟨e, hv⟩ := (hop t ht).2.2 b s y hWt
    exact ⟨e, t, ht, hv⟩
  have hre : ∀ u ∈ π.live j₀, ∀ b s, (Gs u b s).isSome →
      (bg.reassign (π.live j₀) Gs).slot b s = (bg.slot b s).map (BarSlot.give u) :=
    fun u hu b s hy => bg.reassign_slot_of hsh.2.2 hu hy
  have hnone : ∀ b s r j, bg.mtransit b s = some (r, j) → ¬(r = r₀ ∧ j = j₀) →
      ∀ u ∈ π.live j₀, Gs u b s = Option.none := by
    intro b s r j e hn u hu
    cases hy : Gs u b s with
    | none => rfl
    | some y =>
      have := (hGt u hu b s y hy).1
      rw [e] at this
      simp only [Option.some.injEq, Prod.mk.injEq] at this
      exact absurd this hn
  have hvsame : ∀ t b s, (∀ u ∈ π.live j₀, Gs u b s = Option.none) →
      (bg.reassign (π.live j₀) Gs).view t b s = bg.view t b s := by
    intro t b s hn
    have := bg.reassign_slot_none (L := π.live j₀) (G := Gs) hn
    simp only [BarGhost.view, this] <;> rfl
  have hvre : ∀ u ∈ π.live j₀, ∀ b s y, Gs u b s = some y →
      (bg.reassign (π.live j₀) Gs).view u b s = some y := by
    intro u hu b s y hy
    obtain ⟨-, t, -, hv⟩ := hGt u hu b s y hy
    obtain ⟨πb, n⟩ := y
    obtain ⟨hb, sg, hs, -, hn⟩ := BarGhost.view_eq_some hv
    have hs' := hre u hu b s (by rw [hy]; rfl)
    rw [hs] at hs'
    rw [BarGhost.view_of (bg := bg.reassign (π.live j₀) Gs) hb hs']
    simp [hn]
  refine ⟨fun b s r j e => ?_, fun r j t hc => ?_, fun r π' j t v hp hw' hf => ?_,
    fun r π' j g' hp hg' => ?_, fun r π' j g' t v hp hg' hw' hl b s y hy => ?_,
    fun b s r j t m π' e hs hp hl => ?_, fun r π' j t hp hc => ?_⟩
  -- an entry in transit
  · have e : bg.mtransit b s = some (r, j) := e
    obtain ⟨t, m, v, hs, hwt⟩ := h.transit b s r j e
    by_cases hr : ∃ u ∈ π.live j₀, (Gs u b s).isSome
    · obtain ⟨u, hu, hy⟩ := hr
      obtain ⟨y, hy'⟩ := Option.isSome_iff_exists.1 hy
      have e₀ := (hGt u hu b s y hy').1
      rw [e] at e₀
      simp only [Option.some.injEq, Prod.mk.injEq] at e₀
      rw [e₀.1, e₀.2]
      refine ⟨u, m, vals u, by rw [hre u hu b s hy, hs]; rfl, ?_⟩
      rw [hS]; exact hw u hu
    · have hn : ∀ u ∈ π.live j₀, Gs u b s = Option.none := fun u hu => by
        cases hy : Gs u b s with
        | none => rfl
        | some y => exact absurd ⟨u, hu, by rw [hy]; rfl⟩ hr
      exact ⟨t, m, v, by rw [bg.reassign_slot_none hn]; exact hs, by rw [hS]; exact hwt⟩
  -- what a member handed in
  · rw [hP']; exact h.recorded r j t hc
  -- an open meeting
  · rw [hP'] at hp
    have hn : ¬(r = r₀ ∧ j = j₀) := fun e => by rw [e.1, e.2, hf₀'] at hf; cases hf
    rw [hS] at hw'
    obtain ⟨h1, h2, h3⟩ := h.opened r π' j t v hp hw' (by rw [← (hFG r j hn).1]; exact hf)
    refine ⟨h1, h2, fun b s y hy => ?_⟩
    obtain ⟨e, hv⟩ := h3 b s y hy
    exact ⟨e, by rw [hvsame t b s (hnone b s r j e hn)]; exact hv⟩
  -- a completed meeting
  · rw [hP'] at hp
    by_cases e : r = r₀ ∧ j = j₀
    · obtain ⟨rfl, rfl⟩ := e
      rw [hp₀] at hp; cases hp
      rw [hg₀'] at hg'; cases hg'
      intro vals' hv' t ht
      rw [← RdvProtocol.gatherOf_val (hgv.symm.trans hv') ht]
      exact ⟨(hop t ht).1, (hop t ht).2.1⟩
    · rw [(hFG r j e).2] at hg'; exact h.hand r π' j g' hp hg'
  -- the shares of a completed meeting
  · rw [hP'] at hp
    rw [hS] at hw'
    by_cases e : r = r₀ ∧ j = j₀
    · obtain ⟨rfl, rfl⟩ := e
      rw [hp₀] at hp; cases hp
      rw [hg₀'] at hg'; cases hg'
      change rc.share π j g (bg.mcarried r j) t b s = some y at hy
      rw [hGs] at hy
      exact ⟨(hGt t hl b s y hy).1, hvre t hl b s y hy⟩
    · rw [(hFG r j e).2] at hg'
      obtain ⟨e', hv⟩ := h.done r π' j g' t v hp hg' hw' hl b s y hy
      exact ⟨e', by rw [hvsame t b s (hnone b s r j e' e)]; exact hv⟩
  -- an entry in transit is in what its holder handed in, or its share
  · have e : bg.mtransit b s = some (r, j) := e
    rw [hP'] at hp
    by_cases hr : ∃ u ∈ π.live j₀, (Gs u b s).isSome
    · obtain ⟨u, hu, hy⟩ := hr
      obtain ⟨y, hy'⟩ := Option.isSome_iff_exists.1 hy
      have e₀ := (hGt u hu b s y hy').1
      rw [e] at e₀
      simp only [Option.some.injEq, Prod.mk.injEq] at e₀
      obtain ⟨t₀, m₀, -, hs₀, -⟩ := h.transit b s r j e
      have hs' := hre u hu b s hy
      rw [hs, hs₀] at hs'
      simp only [Option.map_some, Option.some.injEq, BarSlot.give, BarSlot.idle.injEq] at hs'
      obtain ⟨rfl, -⟩ := hs'
      obtain ⟨rfl, rfl⟩ := e₀
      rw [hp₀] at hp; cases hp
      refine ⟨fun hf => ?_, fun g' hg' => ?_⟩
      · rw [hf₀'] at hf; cases hf
      · rw [hg₀'] at hg'; cases hg'
        change (rc.share π j g (bg.mcarried r j) t b s).isSome = true
        rw [hGs]; exact hy
    · have hn : ∀ u ∈ π.live j₀, Gs u b s = Option.none := fun u hu => by
        cases hy : Gs u b s with
        | none => rfl
        | some y => exact absurd ⟨u, hu, by rw [hy]; rfl⟩ hr
      have hs₂ : bg.slot b s = some (.idle t m) := by rw [← bg.reassign_slot_none hn]; exact hs
      obtain ⟨h1, h2⟩ := h.exact b s r j t m π' e hs₂ hp hl
      by_cases er : r = r₀ ∧ j = j₀
      · obtain ⟨rfl, rfl⟩ := er
        refine ⟨fun hf => ?_, fun g' hg' => ?_⟩
        · rw [hf₀'] at hf; cases hf
        · exfalso
          rw [hp₀] at hp; cases hp
          obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (h1 hf₀)
          obtain ⟨u, hu, hyu⟩ := hsh.2.1 t hl b s y hy
          rw [hn u hu] at hyu; cases hyu
      · exact ⟨fun hf => h1 (by rw [← (hFG r j er).1]; exact hf),
          fun g' hg' => h2 g' (by rw [← (hFG r j er).2]; exact hg')⟩
  -- a hand-in only at a meeting every member attends
  · rw [hP'] at hp; exact h.attend r π' j t hp hc

/-- **An arrival that completes its meeting keeps what meetings carry**: member `i` hands in `W` as
at an arrival that leaves the meeting open (`MeetCarryOk.arrive`), and the meeting, every attending
member now waiting at it with the payload its gather `g` lists, hands out its shares
(`MeetCarryOk.complete`). Provisional. -/
theorem arrive_complete (h : MeetCarryOk rc bg rg) {r₀ i : Tid} {j₀ : Nat} {val : List Nat}
    {π : RdvProtocol Blk Loc Cell Info} {W : BarView Blk Loc Cell Info} {g : Gather}
    {vals : Tid → List Nat}
    (hP : rg'.protocol = rg.protocol) (hp₀ : rg.protocol r₀ = some π)
    (hS : ∀ r t, ¬(r = r₀ ∧ t = i) → rg'.slot r t = rg.slot r t)
    (hSi : rg'.slot r₀ i = some (.wait j₀ val)) (hiw : ∀ r j v, rg.slot r i ≠ some (.wait j v))
    (hFG : ∀ r j, ¬(r = r₀ ∧ j = j₀) → rg'.fin r j = rg.fin r j ∧ rg'.gat r j = rg.gat r j)
    (hf₀ : rg.fin r₀ j₀ = false) (hf₀' : rg'.fin r₀ j₀ = true) (hg₀' : rg'.gat r₀ j₀ = some g)
    (hj : j₀ < π.meetings) (hgv : g = π.gatherOf j₀ vals)
    (hw : ∀ t ∈ π.live j₀, rg'.slot r₀ t = some (.wait j₀ (vals t)))
    (hWv : W.Sub (bg.view i))
    (hWi : ∀ b s y, W b s = some y → ∃ m, bg.slot b s = some (.idle i m)) (hWc : W.MCarried)
    (hin : rc.meetIn π j₀ i val W) (hatt : W ≠ BarView.empty → π.live j₀ = π.mem j₀) :
    MeetCarryOk rc ((bg.mhandIn r₀ j₀ i W).reassign (π.live j₀)
      (rc.share π j₀ g ((bg.mhandIn r₀ j₀ i W).mcarried r₀ j₀))) rg' := by
  let rgm : RdvGhost Blk Loc Cell Info :=
    { rg' with fin := fun r j => if r = r₀ ∧ j = j₀ then false else rg'.fin r j,
               gat := fun r j => if r = r₀ ∧ j = j₀ then Option.none else rg'.gat r j }
  have hA : MeetCarryOk rc (bg.mhandIn r₀ j₀ i W) rgm :=
    h.arrive (rg' := rgm) hP hp₀ hS hSi hiw
      (fun r j e => by
        show (if r = r₀ ∧ j = j₀ then false else rg'.fin r j) = _ ∧
          (if r = r₀ ∧ j = j₀ then Option.none else rg'.gat r j) = _
        rw [ite_eq_right e, ite_eq_right e]; exact hFG r j e)
      hf₀ (by show (if r₀ = r₀ ∧ j₀ = j₀ then Option.none else rg'.gat r₀ j₀) = Option.none
              rw [ite_eq_left ⟨rfl, rfl⟩]) hWv hWi hWc hin hatt
  exact hA.complete (rg' := rg') rfl (by show rg'.protocol r₀ = _; rw [hP]; exact hp₀) rfl
    (fun r j e => by
      show _ = (if r = r₀ ∧ j = j₀ then false else rg'.fin r j) ∧
        _ = (if r = r₀ ∧ j = j₀ then Option.none else rg'.gat r j)
      rw [ite_eq_right e, ite_eq_right e]; exact ⟨rfl, rfl⟩)
    (by show (if r₀ = r₀ ∧ j₀ = j₀ then false else rg'.fin r₀ j₀) = false
        rw [ite_eq_left ⟨rfl, rfl⟩])
    hf₀' hg₀' hj hgv hw

/-- **The shares an arrival that completes its meeting hands out**: they partition what the
attending members handed in (`BarView.SharesL`, member `i` having handed in `W`), and each entry of
a share is in transit through the meeting, was held by an attending member, and is one a meeting
may carry. Provisional. -/
theorem arrive_shares (h : MeetCarryOk rc bg rg) {r₀ i : Tid} {j₀ : Nat} {val : List Nat}
    {π : RdvProtocol Blk Loc Cell Info} {W : BarView Blk Loc Cell Info} {g : Gather}
    {vals : Tid → List Nat} (hp₀ : rg.protocol r₀ = some π) (hf₀ : rg.fin r₀ j₀ = false)
    (hj : j₀ < π.meetings) (hgv : g = π.gatherOf j₀ vals)
    (hw : ∀ t ∈ π.live j₀, t ≠ i → rg.slot r₀ t = some (.wait j₀ (vals t))) (hvi : vals i = val)
    (hWv : W.Sub (bg.view i)) (hWc : W.MCarried) (hin : rc.meetIn π j₀ i val W) :
    BarView.SharesL (π.live j₀) ((bg.mhandIn r₀ j₀ i W).mcarried r₀ j₀)
        (rc.share π j₀ g ((bg.mhandIn r₀ j₀ i W).mcarried r₀ j₀)) ∧
      ∀ u ∈ π.live j₀, ∀ b s y,
        rc.share π j₀ g ((bg.mhandIn r₀ j₀ i W).mcarried r₀ j₀) u b s = some y →
        (bg.mhandIn r₀ j₀ i W).mtransit b s = some (r₀, j₀) ∧ ∃ t ∈ π.live j₀,
          bg.view t b s = some y ∧ y.2 ≤ y.1.phases + 1 ∧ (y.2 = y.1.phases → y.1.moves = true) := by
  have hC : ∀ t, (bg.mhandIn r₀ j₀ i W).mcarried r₀ j₀ t =
      if t = i then W else bg.mcarried r₀ j₀ t := fun t => by
    show (if r₀ = r₀ ∧ j₀ = j₀ ∧ t = i then W else bg.mcarried r₀ j₀ t) = _
    by_cases e : t = i
    · rw [ite_eq_left ⟨rfl, rfl, e⟩, ite_eq_left e]
    · rw [ite_eq_right (fun e' => e e'.2.2), ite_eq_right e]
  have hfact : ∀ t ∈ π.live j₀,
      rc.meetIn π j₀ t (vals t) ((bg.mhandIn r₀ j₀ i W).mcarried r₀ j₀ t) ∧
      ∀ b s y, (bg.mhandIn r₀ j₀ i W).mcarried r₀ j₀ t b s = some y →
        (bg.mhandIn r₀ j₀ i W).mtransit b s = some (r₀, j₀) ∧ bg.view t b s = some y ∧
          y.2 ≤ y.1.phases + 1 ∧ (y.2 = y.1.phases → y.1.moves = true) := by
    intro t ht
    rw [hC t]
    by_cases e : t = i
    · rw [ite_eq_left e, e, hvi]
      refine ⟨hin, fun b s y hy => ⟨?_, hWv b s y hy, (hWc b s y.1 y.2 hy).1,
        (hWc b s y.1 y.2 hy).2⟩⟩
      show (if (W b s).isSome then some (r₀, j₀) else bg.mtransit b s) = some (r₀, j₀)
      rw [hy]; rfl
    · rw [ite_eq_right e]
      obtain ⟨h1, h2, h3⟩ := h.opened r₀ π j₀ t (vals t) hp₀ (hw t ht e) hf₀
      refine ⟨h1, fun b s y hy => ?_⟩
      obtain ⟨e', hv⟩ := h3 b s y hy
      refine ⟨?_, hv, (h2 b s y.1 y.2 hy).1, (h2 b s y.1 y.2 hy).2⟩
      show (if (W b s).isSome then some (r₀, j₀) else bg.mtransit b s) = some (r₀, j₀)
      split
      · rfl
      · exact e'
  obtain ⟨hsh, -⟩ := rc.share_spec hj hgv (fun t ht => (hfact t ht).1)
  refine ⟨hsh, fun u hu b s y hy => ?_⟩
  obtain ⟨t, ht, hWt⟩ := hsh.1 u hu b s y hy
  obtain ⟨e, hv, hle, hmv⟩ := (hfact t ht).2 b s y hWt
  exact ⟨e, t, ht, hv, hle, hmv⟩

end MeetCarryOk

end FVM.Concurrency
