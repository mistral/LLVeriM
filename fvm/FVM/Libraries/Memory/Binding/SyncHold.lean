import FVM.Libraries.Memory.Binding.LogicRaceHold
import FVM.Libraries.Memory.Binding.LogicRaceAt
import FVM.Libraries.Concurrency.PoolLogic.SyncRule
import FVM.Libraries.Concurrency.PoolLogic.SyncRule.Empty
import FVM.Libraries.Concurrency.Pool.Barrier.Moves

/-!
# The holders of the barriers and rendezvous together

The resources the barriers' and rendezvous's component holds (`syncHeld`: `barsHeld ∗ rdvsHeld`)
are, barrier by barrier, what each slot handed in or has to take out (`BarProtocol.held`) and what
each completion right of the open phase owes (`BarProtocol.heldR`), and, rendezvous by
rendezvous, member slot by member slot, what it handed in or has to take out (`RdvProtocol.held`).
These are the component's holders (`SHx`, `syncIds`): a barrier's slot waiting at phase `n` is
tagged with that phase (`.bar b n`), a completion right of the open phase that has been spent
with the open phase, a rendezvous's slot waiting at meeting `j` with that meeting (`.rdv r j`),
and any other holder holds nothing (`syncTag`).
Provisional: no released language uses it yet, so a release may change or remove it without an
alias (docs: building a language on FVM, "Keeping in step with FVM").

* `syncHeld_eq`: under the component's agreement, the held resource is the separating
  conjunction over the holders of their pieces (`syncPiece`); so it splits into named pieces
  (`sync_split`), an untagged holder holds nothing (`sync_emp_of_none`), and a configuration
  with the same barriers, a spawn and a join keep the holders (`sync_keep_cfg`,
  `sync_keep_spawn`, `sync_keep_join`).
* The component's moves, the ghost state after each given explicitly (`PInvXK.exchange`,
  `sync_give_pinv`): a creation and a drop move nothing (`sync_move_new`, `sync_move_drop`), a
  leave takes out what its slot is owed (`sync_move_leave`). A member's arrival keeps the combined
  agreement at the ghost state the phase rule gives it (`sync_arrive_agree`) and hands in its
  slot's `hand`; a completion spends a right of the open phase and hands in its `give`. While the
  phase stays open, what is handed in goes to one holder, the arriving slot or the spent right
  (`sync_give_one`); a move that completes the phase hands it to the barrier's whole block of
  holders (`syncIds_block`, `sync_give_block`), every slot waiting at the phase and every right of
  it spent, which then hold the slots' `post`s (`sync_move_arrive`, `sync_move_spend`).
* So the component's holders are a `HoldSplit` for the requests that are not rendezvous requests
  (`syncHoldSplit`), and a program proved at the component whose runs never block a thread on a
  rendezvous request has race-free graphs (`SyncPSpec.race_free_graph_modes`,
  `SyncPSpec.scRaceFreeA_modes`).
* The rendezvous's moves: a rendezvous slot waiting at a meeting is tagged with the pool's number
  of the meeting. Over the agreement after a move of one rendezvous (`rdvMoveAt`,
  `meetsOk_moveAt`, `sync_rdv_frame'`), a creation moves nothing (`sync_move_rdv_new`), a meeting
  arrival hands in its `pre` to its slot, or, when it completes the meeting, to the meeting's
  attending members, whose `pre`s become their `post`s (`sync_give_list`, `sync_move_meet`), a
  gathering takes out its slot's `post` (`sync_move_gathered`), and a quit re-splits every
  meeting it completes within the meeting (`regroup_core`, `sync_move_quit`). So the holders are
  a `HoldSplit` for every request (`syncHoldSplitAll`), and every program proved at the component
  has race-free graphs (`SyncPSpec.race_free_graph_modes'`, `SyncPSpec.scRaceFreeA_modes'`).

The component here is `syncGhost X` at its defaults: nothing carried, no steady thread and no
hand-over. A program proved with hand-overs (`syncGhost`'s option `hd`, `some es`), whose joins move
join permissions to the joiner, has no race-freedom theorem in this module.
-/

namespace FVM.Memory.Binding

open FVM FVM.Concurrency FVM.Memory MemModel MProp

/-- **A holder of the barriers' and rendezvous's component**: slot `s` of barrier `b`, completion
right `c` of barrier `b`'s open phase, or member slot `t` of rendezvous `r`. -/
inductive SHx where
  /-- slot `s` of barrier `b` -/
  | bar (b : Tid) (s : Nat)
  /-- completion right `c` of barrier `b`'s open phase -/
  | right (b : Tid) (c : Nat)
  /-- member slot `t` of rendezvous `r` -/
  | rdv (r t : Tid)
  deriving DecidableEq

section Defs

variable {Blk Loc Cell Info : Type} {σ μ E C R X : Type}

/-- **Barrier `b`'s holders**: its members' slots and its completion rights, once it has a
protocol and an object. -/
def barHx (bg : BarGhost Blk Loc Cell Info) (k : Cfg σ μ E C R) (b : Tid) : List SHx :=
  match bg.protocol b, k.bar? b with
  | some π, some _ =>
    (List.range π.slots).map (SHx.bar b) ++ (List.range π.rights).map (SHx.right b)
  | _, _ => []

/-- **Rendezvous `r`'s holders**: its member slots, once it has a protocol. -/
def rdvHx (rg : RdvGhost Blk Loc Cell Info) (r : Tid) : List SHx :=
  match rg.protocol r with
  | some π => π.slots.map (SHx.rdv r)
  | none => []

open Classical in
/-- **The live holders**: every barrier's slots and rights, then every rendezvous's member slots,
when the barriers' ids and the rendezvous's ids are distinct (as the component's agreement says);
none otherwise. -/
noncomputable def syncIds (g : SyncG X Blk Loc Cell Info) (k : Cfg σ μ E C R) : List SHx :=
  if (k.bars.map Bar.id).Nodup ∧ g.2.2.1.ids.Nodup then
    (k.bars.map Bar.id).flatMap (barHx g.2.1 k) ++ g.2.2.1.ids.flatMap (rdvHx g.2.2.1)
  else []

/-- **A holder's phase or meeting**: a barrier slot waiting or pending at phase `n`, that phase; a
completion right of the open phase, spent, that phase; a rendezvous slot waiting at meeting `j`,
the pool's number of that meeting (`RdvGhost.num`, which the agreement gives every waiting slot);
any other holder, none. -/
def syncTag (g : SyncG X Blk Loc Cell Info) (k : Cfg σ μ E C R) : SHx → Option Ph
  | .bar b s => match g.2.1.slot b s with
    | some (.wait _ n) => some (.bar b n)
    | some (.pend _ n) => some (.bar b n)
    | _ => none
  | .right b c => match g.2.1.protocol b, k.bar? b with
    | some π, some o =>
      if o.phase < π.phases ∧ g.2.1.slot b (π.rIdx o.phase c) = none then some (.bar b o.phase)
      else none
    | _, _ => none
  | .rdv r t => match g.2.2.1.slot r t with
    | some (.wait j _) => some (.rdv r ((g.2.2.1.num r j).getD j))
    | _ => none

/-- **What a holder holds**: a member's slot, `BarProtocol.held` at the barrier's object; a
completion right, nothing while it is lent to a pending owner (`BarProtocol.lent`), else
`BarProtocol.heldR` at its entry of the open phase; a rendezvous slot, `RdvProtocol.held` at its
gatherings; nothing without a protocol or object. -/
def syncPiece (g : SyncG X Blk Loc Cell Info) (k : Cfg σ μ E C R) :
    SHx → MProp Blk Loc Cell Info
  | .bar b s => match g.2.1.protocol b, k.bar? b with
    | some π, some o => π.held o (g.2.1.slot b s) s
    | _, _ => emp
  | .right b c => match g.2.1.protocol b, k.bar? b with
    | some π, some o =>
      if π.lent o (g.2.1.slot b) c then emp else π.heldR o (g.2.1.slot b (π.rIdx o.phase c)) c
    | _, _ => emp
  | .rdv r t => match g.2.2.1.protocol r with
    | some π => π.held (g.2.2.1.gat r) t (g.2.2.1.slot r t)
    | none => emp

/-- **Pieces that agree with the ghost state**: each live holder's piece is what it holds, and a
holder that is not live holds nothing. -/
def SyncOk (g : SyncG X Blk Loc Cell Info) (k : Cfg σ μ E C R)
    (κ : SHx → Res Blk Loc Cell Info) : Prop :=
  (∀ hx ∈ syncIds g k, syncPiece g k hx (κ hx)) ∧
    ∀ hx, hx ∉ syncIds g k → κ hx = Res.emp

end Defs

section Lemmas

variable {Blk Loc Cell Info : Type} {σ μ E C R X : Type}

/-- A separating conjunction over a flattened list is the nested one. -/
theorem sepAll_flatMap {α β : Type} (l : List α) (f : α → List β)
    (A : β → MProp Blk Loc Cell Info) :
    sepAll (l.flatMap f) A = sepAll l (fun x => sepAll (f x) A) := by
  induction l with
  | nil => rfl
  | cons t ts ih => simp only [List.flatMap_cons, sepAll_append, sepAll, ih]

/-- A flattened list of distinct lists with no item in two of them, over distinct items, is
distinct. -/
theorem nodup_flatMap_of {α β : Type} {f : α → List β} (hf : ∀ a, (f a).Nodup)
    (hd : ∀ a b x, x ∈ f a → x ∈ f b → a = b) :
    ∀ {l : List α}, l.Nodup → (l.flatMap f).Nodup
  | [], _ => List.nodup_nil
  | a :: l, hl => by
    rw [List.nodup_cons] at hl
    rw [List.flatMap_cons]
    refine List.nodup_append.2 ⟨hf a, nodup_flatMap_of hf hd hl.2, fun x hx y hy hxy => ?_⟩
    subst hxy
    obtain ⟨b, hb, hxb⟩ := List.mem_flatMap.1 hy
    exact hl.1 (hd a b x hx hxb ▸ hb)

/-- A barrier's holders are its slots and its rights. -/
theorem mem_barHx {bg : BarGhost Blk Loc Cell Info} {k : Cfg σ μ E C R} {b : Tid} {x : SHx}
    (h : x ∈ barHx bg k b) : (∃ s, x = .bar b s) ∨ ∃ c, x = .right b c := by
  unfold barHx at h
  split at h
  · rcases List.mem_append.1 h with h | h
    · obtain ⟨s, -, rfl⟩ := List.mem_map.1 h; exact .inl ⟨s, rfl⟩
    · obtain ⟨c, -, rfl⟩ := List.mem_map.1 h; exact .inr ⟨c, rfl⟩
  · cases h

/-- The barrier a holder of a barrier belongs to. -/
def SHx.obj? : SHx → Option Tid
  | .bar b _ | .right b _ => some b
  | .rdv _ _ => none

/-- A holder among barrier `b`'s holders belongs to `b`. -/
theorem obj?_of_mem_barHx {bg : BarGhost Blk Loc Cell Info} {k : Cfg σ μ E C R} {b : Tid}
    {x : SHx} (h : x ∈ barHx bg k b) : x.obj? = some b := by
  rcases mem_barHx h with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl

/-- A rendezvous's holders are its member slots. -/
theorem mem_rdvHx {rg : RdvGhost Blk Loc Cell Info} {r : Tid} {x : SHx}
    (h : x ∈ rdvHx rg r) : ∃ t, x = .rdv r t := by
  unfold rdvHx at h
  split at h
  · obtain ⟨t, -, rfl⟩ := List.mem_map.1 h; exact ⟨t, rfl⟩
  · cases h

/-- **The live holders are distinct.** -/
theorem syncIds_nodup (g : SyncG X Blk Loc Cell Info) (k : Cfg σ μ E C R) :
    (syncIds g k).Nodup := by
  unfold syncIds
  split
  · rename_i hnd
    refine List.nodup_append.2 ⟨?_, ?_, ?_⟩
    · refine nodup_flatMap_of (fun b => ?_) (fun a b x ha hb => ?_) hnd.1
      · unfold barHx
        split
        · refine List.nodup_append.2 ⟨List.pairwise_map.2 (List.nodup_range.imp fun hab e =>
            hab (by cases e; rfl)), List.pairwise_map.2 (List.nodup_range.imp fun hab e =>
            hab (by cases e; rfl)), fun x hx y hy hxy => ?_⟩
          subst hxy
          obtain ⟨_, -, rfl⟩ := List.mem_map.1 hx
          obtain ⟨_, -, h⟩ := List.mem_map.1 hy
          cases h
        · exact List.nodup_nil
      · have h1 := obj?_of_mem_barHx ha
        rw [obj?_of_mem_barHx hb] at h1
        cases h1; rfl
    · refine nodup_flatMap_of (fun r => ?_) (fun a b x ha hb => ?_) hnd.2
      · unfold rdvHx
        split
        · rename_i π _
          exact List.pairwise_map.2 (π.slots_nodup.imp fun hab e => hab (by cases e; rfl))
        · exact List.nodup_nil
      · obtain ⟨_, rfl⟩ := mem_rdvHx ha
        obtain ⟨_, h⟩ := mem_rdvHx hb
        cases h; rfl
    · intro x hx y hy hxy
      subst hxy
      obtain ⟨b, -, hb⟩ := List.mem_flatMap.1 hx
      obtain ⟨r, -, hr⟩ := List.mem_flatMap.1 hy
      obtain ⟨_, h⟩ := mem_rdvHx hr
      subst h
      rcases mem_barHx hb with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
  · exact List.nodup_nil

/-- **A barrier's held resource is the conjunction over its holders.** -/
theorem barHeld_eq_hx (g : SyncG X Blk Loc Cell Info) (k : Cfg σ μ E C R) (b : Tid) :
    barHeld g.2.1 k b = sepAll (barHx g.2.1 k b) (syncPiece g k) := by
  cases hp : g.2.1.protocol b with
  | none => simp only [barHeld, barHx, hp]; rfl
  | some π =>
    cases ho : k.bar? b with
    | none => simp only [barHeld, barHx, hp, ho]; rfl
    | some o =>
      simp only [barHeld, barHx, hp, ho, BarProtocol.holds, sepAll_append, sepAll_map]
      congr 1
      · exact sepAll_congr fun s _ => by simp only [syncPiece, hp, ho]
      · exact sepAll_congr fun c _ => by simp only [syncPiece, hp, ho]

/-- **A rendezvous's held resource is the conjunction over its holders.** -/
theorem rdvHeld_eq_hx (g : SyncG X Blk Loc Cell Info) (k : Cfg σ μ E C R) (r : Tid) :
    rdvHeld g.2.2.1 r = sepAll (rdvHx g.2.2.1 r) (syncPiece g k) := by
  cases hp : g.2.2.1.protocol r with
  | none => simp only [rdvHeld, rdvHx, hp]; rfl
  | some π =>
    simp only [rdvHeld, rdvHx, hp, sepAll_map]
    exact sepAll_congr fun t _ => by simp only [syncPiece, hp]

/-- **The held resource is the conjunction over the holders of their pieces**, when the
barriers' ids and the rendezvous's ids are distinct, as the component's agreement says. -/
theorem syncHeld_eq (g : SyncG X Blk Loc Cell Info) (k : Cfg σ μ E C R)
    (hb : (k.bars.map Bar.id).Nodup) (hr : g.2.2.1.ids.Nodup) :
    syncHeld g k = sepAll (syncIds g k) (syncPiece g k) := by
  unfold syncHeld syncIds barsHeld rdvsHeld
  simp only [hb, hr, and_self, ite_true]
  rw [sepAll_append, sepAll_flatMap, sepAll_flatMap]
  congr 1
  · exact sepAll_congr fun b _ => barHeld_eq_hx g k b
  · exact sepAll_congr fun r _ => rdvHeld_eq_hx g k r

/-- **The held resource splits into named pieces over the live holders.** -/
theorem sync_split (g : SyncG X Blk Loc Cell Info) (k : Cfg σ μ E C R)
    (h : Res Blk Loc Cell Info) (hok : SyncOkAll BarCarry.none g k) (hh : syncHeld g k h) :
    ∃ κ, SyncOk g k κ ∧ JoinAll κ (syncIds g k) h := by
  obtain ⟨-, hbo, hmo, -, -, -⟩ := hok
  rw [syncHeld_eq g k hbo.nodup hmo.ids_nodup] at hh
  obtain ⟨κ, hj, hA⟩ := joinAll_of_sepAll (syncIds_nodup g k) hh
  classical
  refine ⟨fun hx => if hx ∈ syncIds g k then κ hx else Res.emp,
    ⟨fun hx hm => ?_, fun hx hn => ?_⟩,
    JoinAll.congr (fun hx hm => by simp [hm]) hj⟩
  · simp only [hm, ↓reduceIte]; exact hA hx hm
  · simp [hn]

/-- **An untagged live holder holds nothing**: a barrier slot that does not wait and a rendezvous
slot that does not wait hold `emp`. -/
theorem sync_emp_of_none (g : SyncG X Blk Loc Cell Info) (k : Cfg σ μ E C R)
    (κ : SHx → Res Blk Loc Cell Info) (hx : SHx) (hκ : SyncOk g k κ) (hm : hx ∈ syncIds g k)
    (ht : syncTag g k hx = none) : κ hx = Res.emp := by
  have hp := hκ.1 hx hm
  cases hx with
  | bar b s =>
    have hs : ∀ t n, g.2.1.slot b s ≠ some (.wait t n) := fun t n e => by
      simp only [syncTag, e] at ht; cases ht
    have hs' : ∀ t n, g.2.1.slot b s ≠ some (.pend t n) := fun t n e => by
      simp only [syncTag, e] at ht; cases ht
    have hheld : ∀ (π : BarProtocol Blk Loc Cell Info) (o : Bar),
        π.held o (g.2.1.slot b s) s = emp := fun π o => by
      cases e : g.2.1.slot b s with
      | none => rfl
      | some sg => cases sg with
        | idle t n => rfl
        | wait t n => exact absurd e (hs t n)
        | pend t n => exact absurd e (hs' t n)
    simp only [syncPiece] at hp
    revert hp
    cases g.2.1.protocol b <;> cases k.bar? b <;> simp only [hheld] <;> exact id
  | right b c =>
    simp only [syncPiece] at hp
    simp only [syncTag] at ht
    cases hpb : g.2.1.protocol b with
    | none => rw [hpb] at hp; exact hp
    | some π =>
      cases hob : k.bar? b with
      | none => rw [hpb, hob] at hp; exact hp
      | some o =>
        rw [hpb, hob] at hp ht
        dsimp only at hp ht
        by_cases hl : π.lent o (g.2.1.slot b) c = true
        · simp only [hl, ↓reduceIte] at hp; exact hp
        simp only [hl, Bool.false_eq_true, ↓reduceIte] at hp
        cases e : g.2.1.slot b (π.rIdx o.phase c) with
        | some sg => rw [e] at hp; exact hp
        | none =>
          rw [e] at hp
          have hph : ¬ o.phase < π.phases := fun h => by simp [h, e] at ht
          simp only [BarProtocol.heldR, hph, ↓reduceIte] at hp; exact hp
  | rdv r t =>
    have hs : ∀ j v, g.2.2.1.slot r t ≠ some (.wait j v) := fun j v e => by
      simp only [syncTag, e] at ht; cases ht
    have hheld : ∀ (π : RdvProtocol Blk Loc Cell Info),
        π.held (g.2.2.1.gat r) t (g.2.2.1.slot r t) = emp := fun π => by
      cases e : g.2.2.1.slot r t with
      | none => rfl
      | some sg => cases sg with
        | idle t' n => rfl
        | wait j v => exact absurd e (hs j v)
    simp only [syncPiece] at hp
    revert hp
    cases g.2.2.1.protocol r <;> simp only [hheld] <;> exact id

/-- **A configuration with the same barriers keeps the holders.** -/
theorem sync_keep_cfg (g : SyncG X Blk Loc Cell Info) (k k' : Cfg σ μ E C R)
    (κ : SHx → Res Blk Loc Cell Info) (hκ : SyncOk g k κ) (hb : k'.bars = k.bars) :
    SyncOk g k' κ ∧ syncIds g k' = syncIds g k ∧ syncTag g k' = syncTag g k := by
  have hbar : ∀ b, k'.bar? b = k.bar? b := Cfg.bar?_of_bars hb
  have hpc : syncPiece g k' = syncPiece g k := by
    funext hx; cases hx <;> simp only [syncPiece, hbar]
  have hids : syncIds g k' = syncIds g k := by
    unfold syncIds barHx; simp only [hb, hbar]
  have htg : syncTag g k' = syncTag g k := by
    funext hx; cases hx <;> simp only [syncTag, hbar]
  refine ⟨⟨fun hx hm => ?_, fun hx hn => hκ.2 hx (hids ▸ hn)⟩, hids, htg⟩
  rw [hpc]; rw [hids] at hm; exact hκ.1 hx hm

/-- **A spawn keeps the holders**: it passes slots to the child, which keeps every slot's phase or
meeting and what it holds (`held_give`; a rendezvous slot that waits is not passed). -/
theorem sync_keep_spawn (g : SyncG X Blk Loc Cell Info) (k : Cfg σ μ E C R) (i n : Tid) (x : X)
    (q : Perms X × BarView Blk Loc Cell Info × RdvView Blk Loc Cell Info)
    (κ : SHx → Res Blk Loc Cell Info) (hκ : SyncOk g k κ) :
    SyncOk (g.spawn i n x q) k κ ∧ syncIds (g.spawn i n x q) k = syncIds g k ∧
      syncTag (g.spawn i n x q) k = syncTag g k := by
  have hids : syncIds (g.spawn i n x q) k = syncIds g k := rfl
  have hpc : syncPiece (g.spawn i n x q) k = syncPiece g k := by
    funext hx
    cases hx with
    | bar b s =>
      simp only [syncPiece, SyncG.spawn, BarGhost.give]
      split
      · rename_i π o _ _
        by_cases hc : (q.2.1 b s).isSome = true
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hc)]; exact held_give π o n _ s
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hc)]
      · rfl
    | right b c =>
      simp only [syncPiece, SyncG.spawn, BarGhost.give]
      split
      · rename_i π o _ _
        have hl : π.lent o (fun s => if (q.2.1 b s).isSome = true then
            (g.2.1.slot b s).map (BarSlot.give n) else g.2.1.slot b s) c =
            π.lent o (g.2.1.slot b) c :=
          π.lent_give o (n := n) (by
            by_cases hq : (q.2.1 b (π.owner c)).isSome = true <;> simp [hq])
        simp only [hl]
        by_cases hc : (q.2.1 b (π.rIdx o.phase c)).isSome = true
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hc), heldR_give π o n _ c]
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hc)]
      · rfl
    | rdv r t =>
      simp only [syncPiece, SyncG.spawn, RdvGhost.give]
      split
      · by_cases hc : (q.2.2 r t).isSome = true
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hc)]
          rcases g.2.2.1.slot r t with _ | ⟨u, p⟩ | ⟨j, v⟩ <;> rfl
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hc)]
      · rfl
  have htag : syncTag (g.spawn i n x q) k = syncTag g k := by
    funext hx
    cases hx with
    | bar b s =>
      simp only [syncTag, SyncG.spawn, BarGhost.give]
      by_cases hc : (q.2.1 b s).isSome = true
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hc)]
        rcases g.2.1.slot b s with _ | ⟨u, m⟩ | ⟨u, m⟩ <;> rfl
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hc)]
    | right b c =>
      simp only [syncTag, SyncG.spawn, BarGhost.give]
      split
      · rename_i π o _ _
        by_cases hc : (q.2.1 b (π.rIdx o.phase c)).isSome = true
        · simp [hc]
        · simp [hc]
      · rfl
    | rdv r t =>
      simp only [syncTag, SyncG.spawn, RdvGhost.give]
      by_cases hc : (q.2.2 r t).isSome = true
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hc)]
        rcases g.2.2.1.slot r t with _ | ⟨u, p⟩ | ⟨j, v⟩ <;> rfl
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hc)]
  exact ⟨⟨fun hx hm => by rw [hpc]; exact hκ.1 hx (hids ▸ hm),
    fun hx hn => hκ.2 hx (hids ▸ hn)⟩,
    hids, htag⟩

/-- **A join or a detach keeps the holders**: it changes the join permissions only. -/
theorem sync_keep_join (g : SyncG X Blk Loc Cell Info) (k : Cfg σ μ E C R) (t : Tid)
    (κ : SHx → Res Blk Loc Cell Info) (hκ : SyncOk g k κ) :
    SyncOk (g.1.join t, g.2.1, g.2.2.1, g.2.2.2) k κ ∧
      syncIds (g.1.join t, g.2.1, g.2.2.1, g.2.2.2) k = syncIds g k ∧
      syncTag (g.1.join t, g.2.1, g.2.2.1, g.2.2.2) k = syncTag g k :=
  ⟨hκ, rfl, rfl⟩

/-- **A member slot's update leaves the rights' entries**: they lie beyond the slots. -/
theorem setSlot_rIdx {Blk Loc Cell Info : Type} {bg : BarGhost Blk Loc Cell Info} {b b' : Tid}
    {s : Nat} {v : Option BarSlot} {π π' : BarProtocol Blk Loc Cell Info}
    (hbp : bg.protocol b = some π) (hp' : bg.protocol b' = some π') (hs : s < π.slots)
    (m c : Nat) : (bg.setSlot b s v).slot b' (π'.rIdx m c) = bg.slot b' (π'.rIdx m c) := by
  simp only [BarGhost.setSlot]
  split
  · rename_i h; obtain ⟨rfl, e⟩ := h; rw [hbp] at hp'; cases hp'
    have := π.slots_le_rIdx m c; omega
  · rfl


/-- **Whether a right is lent depends only on whether its owner is pending, and where**: two slot
states whose owner entries are pending alike, at objects of one phase, lend it alike. -/
theorem lent_eq_of_pend_iff {Blk Loc Cell Info : Type} (π : BarProtocol Blk Loc Cell Info)
    {o o' : Bar} {sl sl' : Nat → Option BarSlot} {c : Nat} (hph : o'.phase = o.phase)
    (h : ∀ t n, sl' (π.owner c) = some (.pend t n) ↔ sl (π.owner c) = some (.pend t n)) :
    π.lent o' sl' c = π.lent o sl c := by
  by_cases hp : ∃ t n, sl (π.owner c) = some (.pend t n)
  · obtain ⟨t, n, e⟩ := hp
    rw [π.lent_of_pend e, π.lent_of_pend ((h t n).2 e), hph]
  · rw [π.lent_of_not_pend (fun t n e => hp ⟨t, n, e⟩),
      π.lent_of_not_pend (fun t n e => hp ⟨t, n, (h t n).1 e⟩)]

/-- Setting a slot that is not pending to a state that is not pending keeps which slots are
pending. -/
theorem setSlot_pend_iff {Blk Loc Cell Info : Type} {bg : BarGhost Blk Loc Cell Info} {b : Tid}
    {s : Nat} {v : Option BarSlot} (hv : ∀ t n, v ≠ some (.pend t n))
    (hs : ∀ t n, bg.slot b s ≠ some (.pend t n)) (b' : Tid) (s' : Nat) (t : Tid) (n : Nat) :
    (bg.setSlot b s v).slot b' s' = some (.pend t n) ↔ bg.slot b' s' = some (.pend t n) := by
  show (if b' = b ∧ s' = s then v else bg.slot b' s') = _ ↔ _
  split
  · rename_i e; obtain ⟨rfl, rfl⟩ := e
    exact ⟨fun h => absurd h (hv t n), fun h => absurd h (hs t n)⟩
  · exact Iff.rfl

/-- **A right keeps its piece and tag** when its barrier keeps its protocol, its object keeps its
phase, and the right's entries stay. -/
theorem rightHx_eq {g g' : SyncG X Blk Loc Cell Info} {k k' : Cfg σ μ E C R} {b' : Tid} {c : Nat}
    (hp : g'.2.1.protocol b' = g.2.1.protocol b')
    (hob : ∀ o, k.bar? b' = some o → ∃ o', k'.bar? b' = some o' ∧ o'.phase = o.phase)
    (hnone : k.bar? b' = none → k'.bar? b' = none)
    (hsl : ∀ π, g.2.1.protocol b' = some π → ∀ m,
      g'.2.1.slot b' (π.rIdx m c) = g.2.1.slot b' (π.rIdx m c))
    (hlent : ∀ π o o', g.2.1.protocol b' = some π → k.bar? b' = some o →
      k'.bar? b' = some o' → π.lent o' (g'.2.1.slot b') c = π.lent o (g.2.1.slot b') c) :
    syncPiece g' k' (.right b' c) = syncPiece g k (.right b' c) ∧
      syncTag g' k' (.right b' c) = syncTag g k (.right b' c) := by
  simp only [syncPiece, syncTag]
  rw [hp]
  cases hpb : g.2.1.protocol b' with
  | none => exact ⟨rfl, rfl⟩
  | some π =>
    cases hk : k.bar? b' with
    | none => rw [hnone hk]; exact ⟨rfl, rfl⟩
    | some o =>
      obtain ⟨o', ho', hph⟩ := hob o hk
      rw [ho']
      dsimp only
      rw [hlent π o o' hpb hk ho', hph, hsl π hpb, heldR_phase hph]
      exact ⟨rfl, rfl⟩

/-- **A live slot of a barrier is below its count.** -/
theorem bar_lt_of_mem {g : SyncG X Blk Loc Cell Info} {k : Cfg σ μ E C R} {b : Tid} {s : Nat}
    {π : BarProtocol Blk Loc Cell Info} (hbp : g.2.1.protocol b = some π)
    (hm : SHx.bar b s ∈ syncIds g k) : s < π.slots := by
  unfold syncIds at hm
  split at hm
  · rcases List.mem_append.1 hm with h | h
    · obtain ⟨b', -, hb⟩ := List.mem_flatMap.1 h
      unfold barHx at hb
      split at hb
      · rename_i π₂ _ hp₂ _
        rcases List.mem_append.1 hb with hb | hb
        · obtain ⟨t, ht, e⟩ := List.mem_map.1 hb; cases e
          rw [hbp] at hp₂; cases hp₂; exact List.mem_range.1 ht
        · obtain ⟨_, -, e⟩ := List.mem_map.1 hb; cases e
      · cases hb
    · obtain ⟨r, -, hr⟩ := List.mem_flatMap.1 h
      obtain ⟨_, e⟩ := mem_rdvHx hr; cases e
  · cases hm

/-- **A right holds nothing once the phases are over.** -/
theorem heldR_over {Blk Loc Cell Info : Type} (π : BarProtocol Blk Loc Cell Info) (o : Bar)
    (sg : Option BarSlot) (c : Nat) (h : π.phases ≤ o.phase) : π.heldR o sg c = emp := by
  cases sg <;> simp [BarProtocol.heldR, Nat.not_lt.2 h]

end Lemmas
/-! ## Iterated joins over concatenations -/

section JoinApp

variable {Blk Loc Cell Info : Type} {α : Type}

/-- **An iterated join over a concatenation** is the join of the two iterated joins. -/
theorem JoinAll.append_iff {ρ : α → Res Blk Loc Cell Info} :
    ∀ {A B : List α} {r : Res Blk Loc Cell Info},
      JoinAll ρ (A ++ B) r ↔ ∃ ra rb, JoinAll ρ A ra ∧ JoinAll ρ B rb ∧ Res.Join ra rb r
  | [], B, r => by
    constructor
    · intro h; exact ⟨Res.emp, r, rfl, h, Res.Join.emp_left_iff.mpr rfl⟩
    · rintro ⟨ra, rb, rfl, hb, hj⟩
      rw [Res.Join.emp_left_iff] at hj; subst hj; exact hb
  | t :: A, B, r => by
    constructor
    · rintro ⟨b, hj, hb⟩
      obtain ⟨ra', rb, hA, hB, hj'⟩ := (JoinAll.append_iff (A := A) (B := B)).1 hb
      obtain ⟨ab, h1, h2⟩ := Res.Join.assoc' hj' hj
      exact ⟨ab, rb, ⟨ra', h1, hA⟩, hB, h2⟩
    · rintro ⟨ra, rb, ⟨b', hj, hA⟩, hB, hj2⟩
      obtain ⟨bc, h1, h2⟩ := Res.Join.assoc hj hj2
      exact ⟨bc, h2, (JoinAll.append_iff (A := A) (B := B)).2 ⟨b', rb, hA, hB, h1⟩⟩

/-- **Items holding nothing join to nothing.** -/
theorem JoinAll.of_emp {ρ : α → Res Blk Loc Cell Info} :
    ∀ {N : List α}, (∀ x ∈ N, ρ x = Res.emp) → JoinAll ρ N Res.emp
  | [], _ => rfl
  | t :: N, h => ⟨Res.emp,
      by rw [h t (List.mem_cons_self ..)]; exact Res.Join.emp_left_iff.mpr rfl,
      JoinAll.of_emp fun x hx => h x (List.mem_cons_of_mem _ hx)⟩

/-- **Inserting items that hold nothing keeps an iterated join.** -/
theorem JoinAll.insert_emp {ρ : α → Res Blk Loc Cell Info} {A N B : List α}
    {r : Res Blk Loc Cell Info} (h : JoinAll ρ (A ++ B) r) (hN : ∀ x ∈ N, ρ x = Res.emp) :
    JoinAll ρ (A ++ N ++ B) r := by
  obtain ⟨ra, rb, hA, hB, hj⟩ := JoinAll.append_iff.1 h
  rw [List.append_assoc]
  exact JoinAll.append_iff.2 ⟨ra, rb, hA, JoinAll.append_iff.2
    ⟨Res.emp, rb, JoinAll.of_emp hN, hB, Res.Join.emp_left_iff.mpr rfl⟩, hj⟩

/-- **An iterated join is a function** of the parts. -/
theorem JoinAll.unique {ρ : α → Res Blk Loc Cell Info} :
    ∀ {l : List α} {r r' : Res Blk Loc Cell Info}, JoinAll ρ l r → JoinAll ρ l r' → r = r'
  | [], _, _, h, h' => h.trans h'.symm
  | _ :: _, _, _, ⟨b, hj, hb⟩, ⟨b', hj', hb'⟩ => by
    have := JoinAll.unique hb hb'
    subst this
    exact Res.Join.unique hj hj'

/-- **Removing items that hold nothing keeps an iterated join.** -/
theorem JoinAll.erase_emp {ρ : α → Res Blk Loc Cell Info} {A N B : List α}
    {r : Res Blk Loc Cell Info} (h : JoinAll ρ (A ++ N ++ B) r) (hN : ∀ x ∈ N, ρ x = Res.emp) :
    JoinAll ρ (A ++ B) r := by
  rw [List.append_assoc] at h
  obtain ⟨ra, rnb, hA, hNB, hj⟩ := JoinAll.append_iff.1 h
  obtain ⟨rn, rb, hN', hB, hj'⟩ := JoinAll.append_iff.1 hNB
  have e := JoinAll.unique hN' (JoinAll.of_emp hN)
  subst e
  rw [Res.Join.emp_left_iff] at hj'
  subst hj'
  exact JoinAll.append_iff.2 ⟨ra, _, hA, hB, hj⟩

/-- **An iterated join over a mapped list** is one over the list, of the parts read through the
map. -/
theorem JoinAll.map_iff {β : Type} {ρ : β → Res Blk Loc Cell Info} {f : α → β} :
    ∀ {l : List α} {r : Res Blk Loc Cell Info}, JoinAll ρ (l.map f) r ↔ JoinAll (ρ ∘ f) l r
  | [], _ => Iff.rfl
  | t :: l, r => by
    simp only [List.map_cons, JoinAll, Function.comp]
    exact exists_congr fun b => and_congr Iff.rfl (JoinAll.map_iff (l := l))

/-- **Swapping one block's parts for others with the same join** keeps the iterated join, the
parts outside the block unchanged. -/
theorem JoinAll.swap_block {ρ ρ' : α → Res Blk Loc Cell Info} {P T Q : List α}
    {r rT : Res Blk Loc Cell Info} (h : JoinAll ρ (P ++ T ++ Q) r) (hT : JoinAll ρ T rT)
    (hT' : JoinAll ρ' T rT) (hout : ∀ x ∈ P ++ Q, ρ' x = ρ x) :
    JoinAll ρ' (P ++ T ++ Q) r := by
  rw [List.append_assoc] at h ⊢
  obtain ⟨rP, rTQ, hP, hTQ, hj⟩ := JoinAll.append_iff.1 h
  obtain ⟨rT₀, rQ, hT₀, hQ, hj'⟩ := JoinAll.append_iff.1 hTQ
  have e := JoinAll.unique hT₀ hT
  subst e
  refine JoinAll.append_iff.2 ⟨rP, rTQ, JoinAll.congr (fun x hx => (hout x
    (List.mem_append_left _ hx)).symm) hP, JoinAll.append_iff.2 ⟨rT₀, rQ, hT',
    JoinAll.congr (fun x hx => (hout x (List.mem_append_right _ hx)).symm) hQ, hj'⟩, hj⟩

/-- A flattened list over items on which two functions agree is the same. -/
theorem flatMap_congr_mem {β : Type} {f f' : α → List β} :
    ∀ {l : List α}, (∀ a ∈ l, f a = f' a) → l.flatMap f = l.flatMap f'
  | [], _ => rfl
  | a :: l, h => by
    rw [List.flatMap_cons, List.flatMap_cons, h a (List.mem_cons_self ..),
      flatMap_congr_mem fun x hx => h x (List.mem_cons_of_mem _ hx)]

end JoinApp

/-! ## The named invariant across a component's move, with the result given -/

section Exchange

variable {μ Blk Loc Cell Info Γ : Type} {Op : Type → Type} {Err : Type}
  [MemModel μ Blk Loc Cell Info Γ Op Err] {σ ε E C R X M : Type} {p : Prog σ μ ε E C R M}
  {K : PGhost X σ μ E C R Blk Loc Cell Info}

/-- **A component's move keeps the named invariant, at a result given**: a ghost state `g'` that
agrees with the configuration after the move, keeps the indices and the others' views, and new
parts `ai` (the moving thread's, satisfying its assertion at its new status) and `h'` (held, as
`g'` says) that together are the thread's old part with the old held part. The shared part, the
remainder and the others' parts stay. -/
theorem PInvXK.exchange (sp : PSpec p X K) {po : POrc} {g : K.St} {k k' : Cfg σ μ E C R}
    {rS c h : Res Blk Loc Cell Info} {ρ : Tid → Res Blk Loc Cell Info}
    (hk : PInvXK sp po g k rS c h ρ) {i : Tid} {th : Thr σ μ E C R} {r : BarReq C}
    {l : List (Ev E M)} (hth : k.get i = some th) (hst : th.status = .blocked (.bar r))
    (hb : k.barMove (ε := ε) i th r = some (.ret l (.ok (), k'))) {g' : K.St}
    (hgo' : K.Ok g' k') (hix : K.ix g' = K.ix g) (hvo : ∀ j, j ≠ i → K.view g' j = K.view g j)
    {ai h' a : Res Blk Loc Cell Info} (ha : Res.Join (ρ i) h a) (hj' : Res.Join ai h' a)
    (hW' : ∀ th' : Thr σ μ E C R, k'.get i = some th' →
      stOf K.Joins K.detached K.ReqA sp.Inv sp.Post sp.Wt i (K.ix g i) (K.view g' i) th'.status
        (po.thr i) (k.stateOf p th) th.hist ai)
    (hH' : K.Hold g' k' h') : PInvXK sp po g' k' rS c h' (setR ρ i ai) := by
  have hcase : StepCase p po k i l k' := StepCase.bar hth hst hb
  have hok' := hcase.idsOk hk.ids
  have hi := Cfg.mem_ids_of_get hth
  have hthj : th.joined = false := joined_false hk.jd hth (by rw [hst]; intro r h; cases h)
  obtain ⟨hmem, hids, hoth, th', hth', hst', hhist, hj''⟩ := Cfg.barMove_keeps hth hb
  have hth'j : th'.joined = false := hj''.trans hthj
  obtain ⟨bt, b, w, hbt, hbh, hw, hcw⟩ := hk.sum
  obtain ⟨O, hO, hOs⟩ := hbt.pick hi hk.ids.nodup
  obtain ⟨Oh, hOh, hOb⟩ := Res.Join.assoc hO hbh
  obtain ⟨a₀, ha₀, haO⟩ := Res.Join.assoc' hOh.comm hOb
  have e := Res.Join.unique ha ha₀
  subst e
  have hstate : k'.stateOf p th' = k.stateOf p th := by
    simp only [Cfg.stateOf, hmem, hst']
  obtain ⟨bc, hbc, hab⟩ := Res.Join.assoc hj' haO
  obtain ⟨bt', hbt', hb'⟩ := Res.Join.assoc' hbc.comm hab
  refine ⟨by rw [hmem]; exact hk.wf, fun j u hu huj => ?_, hgo', hok',
    by rw [hmem]; exact hk.sh, ?_, hH', bt', b, w, ?_, ?_, hw, by rw [hmem]; exact hcw⟩
  · by_cases hji : j = i
    · subst hji; rw [hth'] at hu; cases hu; rw [hth'j] at huj; cases huj
    · rw [hoth j hji] at hu; exact hk.jd j u hu huj
  · rw [hids]
    intro j hj
    by_cases hji : j = i
    · subst hji
      rw [setR_same, threadAssn_of hth' hth'j, hstate, hhist, hix]
      exact hW' th' hth'
    · rw [setR_ne ρ _ hji]
      have := hk.ta j hj
      simp only [threadAssn, hoth j hji, congrFun hix j, hvo j hji, Cfg.stateOf, hmem] at this ⊢
      exact this
  · rw [hids]
    exact hOs.unpick hi hk.ids.nodup hbt'
  · exact hb'

end Exchange

/-! ## A leave, at the barriers' and rendezvous's component -/

section Leave

variable {μ Blk Loc Cell Info Γ : Type} {Op : Type → Type} {Err : Type}
  [MemModel μ Blk Loc Cell Info Γ Op Err] {σ ε E C R X M : Type} {p : Prog σ μ ε E C R M}

/-- **A barrier's slots are live holders**, once it has a protocol and an object. -/
theorem bar_mem_syncIds {g : SyncG X Blk Loc Cell Info} {k : Cfg σ μ E C R} {b : Tid}
    {π : BarProtocol Blk Loc Cell Info} {o : Bar} {s : Nat} (hok : SyncOkAll BarCarry.none g k)
    (hbp : g.2.1.protocol b = some π) (ho : k.bar? b = some o) (hs : s < π.slots) :
    SHx.bar b s ∈ syncIds g k := by
  obtain ⟨-, hbo, hmo, -, -, -⟩ := hok
  unfold syncIds
  simp only [hbo.nodup, hmo.ids_nodup, and_self, ↓reduceIte]
  apply List.mem_append_left
  refine List.mem_flatMap.2 ⟨b, List.mem_map.2 ⟨o, Cfg.bar?_mem ho, Cfg.bar?_id ho⟩, ?_⟩
  simp only [barHx, hbp, ho]
  exact List.mem_append_left _ (List.mem_map.2 ⟨s, List.mem_range.2 hs, rfl⟩)

/-- **A barrier's completion rights are live holders**, once it has a protocol and an object. -/
theorem right_mem_syncIds {g : SyncG X Blk Loc Cell Info} {k : Cfg σ μ E C R} {b : Tid}
    {π : BarProtocol Blk Loc Cell Info} {o : Bar} {c : Nat} (hok : SyncOkAll BarCarry.none g k)
    (hbp : g.2.1.protocol b = some π) (ho : k.bar? b = some o) (hc : c < π.rights) :
    SHx.right b c ∈ syncIds g k := by
  obtain ⟨-, hbo, hmo, -, -, -⟩ := hok
  unfold syncIds
  simp only [hbo.nodup, hmo.ids_nodup, and_self, ↓reduceIte]
  apply List.mem_append_left
  refine List.mem_flatMap.2 ⟨b, List.mem_map.2 ⟨o, Cfg.bar?_mem ho, Cfg.bar?_id ho⟩, ?_⟩
  simp only [barHx, hbp, ho]
  exact List.mem_append_right _ (List.mem_map.2 ⟨c, List.mem_range.2 hc, rfl⟩)

/-- **A leave moves resources as `Flow.take` says**: the thread waiting at a completed phase `n`
of barrier `b` in slot `s₁` takes out that slot's piece (`post n s₁`), which the slot's holder,
tagged with the phase, held; every other holder keeps its piece and tag, and the live holders
stay. -/
theorem sync_move_leave (sp : PSpec p X (syncGhost X)) {po : POrc} {g : SyncG X Blk Loc Cell Info}
    {k k' : Cfg σ μ E C R} {i : Tid} {th : Thr σ μ E C R} {b : Tid} {n : Nat} {c : C}
    {l : List (Ev E M)} {rS cc h : Res Blk Loc Cell Info} {ρ : Tid → Res Blk Loc Cell Info}
    {κ : SHx → Res Blk Loc Cell Info} (hk : PInvXK sp po g k rS cc h ρ) (hκ : SyncOk g k κ)
    (hJ : JoinAll κ (syncIds g k) h) (hth : k.get i = some th)
    (hst : th.status = .blocked (.bar (.phase b n c)))
    (hb : k.barMove (ε := ε) i th (.phase b n c) = some (.ret l (.ok (), k'))) :
    ∃ (g' : SyncG X Blk Loc Cell Info) (h' : Res Blk Loc Cell Info)
      (ρ' : Tid → Res Blk Loc Cell Info) (κ' : SHx → Res Blk Loc Cell Info),
      PInvXK sp po g' k' rS cc h' ρ' ∧ SyncOk g' k' κ' ∧ JoinAll κ' (syncIds g' k') h' ∧
      (∀ j, j ≠ i → ρ' j = ρ j) ∧
      (∀ hx, hx ∈ syncIds g k → hx ∉ syncIds g' k' → κ hx = Res.emp) ∧
      (∀ hx, hx ∈ syncIds g' k' → hx ∉ syncIds g k → κ' hx = Res.emp) ∧
      Flow (syncTag g k) (syncTag g' k') κ κ' (ρ i) (ρ' i) i l := by
  obtain ⟨o, ho, hn, rfl, rfl⟩ := Cfg.barMove_leave_ok hb
  have hok := hk.ok
  obtain ⟨g₀, bg, rg, kd⟩ := g
  have hMV : bg.mview = bg.view := SyncOkAll.mview_eq hk.ok
  obtain ⟨hho, hbo, hmo, hko, hco, hcy, hmc⟩ := hok
  obtain ⟨s₁, hs⟩ := hbo.waits i b n (by rw [Cfg.barWait_of_get hth, hst]; rfl)
  obtain ⟨π, hbp⟩ := Option.isSome_iff_exists.1 (hbo.slot_protocol b s₁ _ hs)
  obtain ⟨o₀, ho₀, hok⟩ := hbo.object b π hbp
  rw [ho] at ho₀; cases ho₀
  have hlt : s₁ < π.slots := hok.wait_lt hs
  have hget := Cfg.get_unblock k c hth
  have hbars : (k.unblock i th c).bars = k.bars := rfl
  have hbar : ∀ b', (k.unblock i th c).bar? b' = if b' = b then some o else k.bar? b' :=
      fun b' => by
    rw [Cfg.bar?_of_bars hbars]; by_cases h : b' = b
    · subst h; simp [ho]
    · simp [h]
  let bg' := bg.setSlot b s₁ (some (.idle i (n + 1)))
  have hMV' : bg'.mview = bg'.view := BarGhost.mview_eq_of (SyncOkAll.mtransit_none hk.ok)
  have hviewi : bg'.view i = bg.view i := by
    rw [BarGhost.setSlot_view bg hbp]
    simp only [Option.bind_some, BarSlot.who, BarSlot.entry, ite_true]
    exact BarView.set_same (by rw [BarGhost.view_of hbp hs]; simp [BarSlot.who, BarSlot.entry])
  have hvo : ∀ j, j ≠ i → bg'.view j = bg.view j :=
    fun j hj => view_setSlot_other hbp hs rfl (fun sg' e => by cases e; rfl) hj
  -- the agreement after the leave
  have hbo' : BarsOk bg' (k.unblock i th c) :=
    hbo.move hth hget rfl hbar (fun o'' ho'' => .inl (by rw [← hbars]; exact ho''))
      (by rw [hbars]) hbp ho (hok.leave hs hn) (fun t ht => .inl ht) ⟨_, hs, rfl⟩
      (fun sg' e => by cases e; rfl)
      (fun b'' n' h => by rw [hst] at h; cases h; exact ⟨rfl, hs⟩)
      (fun b'' n' => ⟨(fun h => by cases h), (fun ⟨_, e⟩ => by cases e)⟩)
      (fun n' e => by cases e) (fun n' e => by cases e)
      ⟨(fun _ h => by cases h), (fun _ _ h => by cases h)⟩
  have hirw : k.rdvWait i = none := by
    unfold Cfg.rdvWait; rw [hth]; simp [hst, Status.rdvWait]
  have hrw : ∀ t, (k.unblock i th c).rdvWait t = k.rdvWait t := fun t => by
    unfold Cfg.rdvWait; rw [hget t]
    by_cases ht : t = i
    · subst ht; simp [hth, hst, Status.rdvWait]
    · simp [ht]
  have hmo' : MeetsOk rg (k.unblock i th c) := hmo.frame rfl
    (fun t ht => by
      rw [Cfg.has_iff] at ht ⊢; obtain ⟨u, hu⟩ := ht; rw [hget t]
      by_cases hti : t = i
      · subst hti; exact ⟨{ th with status := .run c }, by simp⟩
      · exact ⟨u, by simp [hti, hu]⟩)
    (fun t => by
      unfold Cfg.kidsOf; rw [hget t]
      by_cases hti : t = i
      · subst hti; simp [hth]
      · simp [hti])
    hrw
    (fun r t u q π' hp hsl hah => by
      by_cases hu : u = i
      · subst hu
        exact ⟨{ th with status := .run c }, by rw [hget u]; simp, fun v e => (by cases e),
          fun _ _ e => (by cases e)⟩
      · rw [hget u]; simp only [hu, ↓reduceIte]; exact hmo.active r t u q π' hp hsl hah)
  have hko' : KidsOk kd (k.unblock i th c) := fun t th₁ ht => by
    rw [hget t] at ht
    by_cases hti : t = i
    · subst hti; simp at ht; subst ht; exact hko t th hth
    · simp only [hti, ↓reduceIte] at ht; exact hko t th₁ ht
  have hco' : CrossOk bg' rg := by
    refine ⟨fun b' s t n' π₁ r t' q π' hs' hp hs'' hp' => ?_,
      fun r t j v π₁ b' s n' π' hs' hp hs'' hp' hn' => ?_,
      fun r t j v π₁ b' s n' π' hs' hp hs'' hp' hn' => ?_⟩
    · simp only [bg', BarGhost.setSlot] at hs' hp
      split at hs'
      · cases hs'
      · exact hco.bar b' s t n' π₁ r t' q π' hs' hp hs'' hp'
    · simp only [bg', BarGhost.setSlot] at hs'' hp'
      split at hs''
      · cases hs''
        obtain ⟨m, -, hw⟩ := hmo.slot_waits r i j v hs'
        rw [hirw] at hw; cases hw
      · exact hco.rdv r t j v π₁ b' s n' π' hs' hp hs'' hp' hn'
    · simp only [bg', BarGhost.setSlot] at hs'' hp'
      split at hs''
      all_goals first
        | (cases hs''; done)
        | exact hco.rdv_pend r t j v π₁ b' s n' π' hs' hp hs'' hp' hn'
        | (cases hs''
           obtain ⟨m, -, hw⟩ := hmo.slot_waits r i j v hs'
           simp [Cfg.rdvWait, hth, hst, Status.rdvWait] at hw)
  have hok' : SyncOkAll BarCarry.none (g₀, bg', rg, kd) (k.unblock i th c) :=
    .of_six hmc hmo ⟨hho.upd hth hget rfl rfl, hbo', hmo', hko', hco',
      hcy.leave_move (sl := s₁) hbp ho rfl rfl rfl rfl
        (fun b' s' hb' => by rw [BarGhost.setSlot_slot_ne _ hb'])
        (fun s' hs' => by have : s' ≠ s₁ := by omega
                          simp [bg', BarGhost.setSlot, this]) hbar
        (fun s' _ hne => by simp [bg', BarGhost.setSlot, hne])
        (fun m => by simp [bg', BarGhost.setSlot, BarSlot.waitAt])⟩
  -- the pieces: the leaving slot's is its `post`
  have hids : syncIds (g₀, bg', rg, kd) (k.unblock i th c) = syncIds (g₀, bg, rg, kd) k := rfl
  have hm₁ : SHx.bar b s₁ ∈ syncIds (g₀, bg, rg, kd) k := bar_mem_syncIds hk.ok hbp ho hlt
  have hpost : π.post n s₁ (κ (.bar b s₁)) := by
    have := hκ.1 _ hm₁
    simp only [syncPiece] at this
    rw [hbp, ho, hs] at this
    simpa only [BarProtocol.held, hn, ↓reduceIte] using this
  obtain ⟨H', hjH, hJ'⟩ := hJ.pick hm₁ (syncIds_nodup _ _)
  obtain ⟨bt, bb, w, hbt, hbh, -, -⟩ := hk.sum
  have hi := Cfg.mem_ids_of_get hth
  obtain ⟨O, hO, -⟩ := hbt.pick hi hk.ids.nodup
  obtain ⟨a, ha, -⟩ := Res.Join.assoc hO.comm hbh
  obtain ⟨ai, hai, haH⟩ := Res.Join.assoc' hjH ha
  -- the thread's assertion before, and after with the slot's `post`
  have hthj : th.joined = false := joined_false hk.jd hth (by rw [hst]; intro r h; cases h)
  have hWt : sp.Wt i (g₀.ix i) (SyncG.view (g₀, bg, rg, kd) i) (.bar (.phase b n c)) (po.thr i)
      (k.stateOf p th) th.hist (ρ i) := by
    have := hk.ta i hi; rw [threadAssn_of hth hthj, hst] at this; exact this
  have hv : (SyncG.view (g₀, bg, rg, kd) i).2.1 b s₁ = some (π, n + 1) := by
    show bg.mview i b s₁ = _
    rw [hMV, BarGhost.view_of hbp hs]; simp [BarSlot.who, BarSlot.entry]
  have hInv := sp.ob.1 i (g₀.ix i) (SyncG.view (g₀, bg, rg, kd) i) b n c s₁ π (po.thr i)
    (k.stateOf p th) th.hist ai hv (fun _ => BarView.empty) BarView.empty rfl
    (BarView.empty_carried b)
    ⟨ρ i, κ (.bar b s₁), hai, hWt, hpost⟩
  simp only [BarView.union_empty] at hInv
  have hview : SyncG.view (g₀, bg', rg, kd) i = SyncG.view (g₀, bg, rg, kd) i := by
    simp only [SyncG.view, hMV, hMV', hviewi]
  -- the new pieces
  have hpc : ∀ hx, hx ≠ SHx.bar b s₁ →
      syncPiece (g₀, bg', rg, kd) (k.unblock i th c) hx = syncPiece (g₀, bg, rg, kd) k hx := by
    intro hx hne
    cases hx with
    | bar b' s' =>
      have hsl : bg'.slot b' s' = bg.slot b' s' := by
        simp only [bg', BarGhost.setSlot]
        split
        · rename_i h; obtain ⟨rfl, rfl⟩ := h; exact absurd rfl hne
        · rfl
      simp only [syncPiece, hsl]; rfl
    | right b' c' =>
      exact (rightHx_eq (g := (g₀, bg, rg, kd)) (g' := (g₀, bg', rg, kd)) rfl
        (fun o h => ⟨o, h, rfl⟩) id (fun π' hp' m => setSlot_rIdx hbp hp' hlt m c')
        (fun π' o₁ o₂ _ h1 h2 => by
          have h1' : k.bar? b' = some o₁ := h1
          have h2' : k.bar? b' = some o₂ := h2
          rw [h1'] at h2'; cases h2'
          exact lent_eq_of_pend_iff π' rfl (setSlot_pend_iff (by intro t n e; cases e)
            (by rw [hs]; intro t n e; cases e) b' _))).1
    | rdv r t => rfl
  have htg : ∀ hx, hx ≠ SHx.bar b s₁ →
      syncTag (g₀, bg', rg, kd) (k.unblock i th c) hx = syncTag (g₀, bg, rg, kd) k hx := by
    intro hx hne
    cases hx with
    | bar b' s' =>
      have hsl : bg'.slot b' s' = bg.slot b' s' := by
        simp only [bg', BarGhost.setSlot]
        split
        · rename_i h; obtain ⟨rfl, rfl⟩ := h; exact absurd rfl hne
        · rfl
      simp only [syncTag, hsl]
    | right b' c' =>
      exact (rightHx_eq (g := (g₀, bg, rg, kd)) (g' := (g₀, bg', rg, kd)) rfl
        (fun o h => ⟨o, h, rfl⟩) id (fun π' hp' m => setSlot_rIdx hbp hp' hlt m c')
        (fun π' o₁ o₂ _ h1 h2 => by
          have h1' : k.bar? b' = some o₁ := h1
          have h2' : k.bar? b' = some o₂ := h2
          rw [h1'] at h2'; cases h2'
          exact lent_eq_of_pend_iff π' rfl (setSlot_pend_iff (by intro t n e; cases e)
            (by rw [hs]; intro t n e; cases e) b' _))).2
    | rdv r t => rfl
  have hκ' : SyncOk (g₀, bg', rg, kd) (k.unblock i th c) (setR κ (.bar b s₁) Res.emp) := by
    refine ⟨fun hx hm => ?_, fun hx hn => by
      have hne : hx ≠ SHx.bar b s₁ := fun e => hn (hids ▸ e ▸ hm₁)
      rw [setR_ne κ _ hne]; exact hκ.2 hx (hids ▸ hn)⟩
    by_cases hx₁ : hx = SHx.bar b s₁
    · subst hx₁
      rw [setR_same]
      have hb' : (k.unblock i th c).bar? b = some o := by rw [hbar b]; simp
      have hsl : bg'.slot b s₁ = some (.idle i (n + 1)) := by
        simp only [bg', BarGhost.setSlot, and_self, ↓reduceIte]
      simp only [syncPiece]
      rw [show bg'.protocol b = some π from hbp, hb', hsl]
      rfl
    · rw [setR_ne κ _ hx₁, hpc hx hx₁]; exact hκ.1 hx (hids ▸ hm)
  have hH' : syncHeld (g₀, bg', rg, kd) (k.unblock i th c) H' := by
    rw [syncHeld_eq _ _ hbo'.nodup hmo'.ids_nodup]
    exact sepAll_of_joinAll (hids ▸ hJ') hκ'.1
  have hP := PInvXK.exchange (K := syncGhost X) sp hk hth hst hb (g' := (g₀, bg', rg, kd)) hok'
    rfl
    (fun j hj => by simp only [syncGhost, SyncG.view, hMV, hMV', hvo j hj]) ha haH
    (fun th' hth' => by
      rw [hget i] at hth'; simp only [ite_true, Option.some.injEq] at hth'; subst hth'
      show sp.Inv i (g₀.ix i) (SyncG.view (g₀, bg', rg, kd) i) c (po.thr i) (k.stateOf p th)
        th.hist ai
      rw [hview]; exact hInv) hH'
  refine ⟨(g₀, bg', rg, kd), H', setR ρ i ai, setR κ (.bar b s₁) Res.emp, hP, hκ',
    hids ▸ hJ',
    fun j hj => setR_ne ρ _ hj, fun hx hm hn' => absurd (hids ▸ hm) hn',
    fun hx hm hn' => absurd (hids ▸ hm) hn', ?_⟩
  refine .take (.bar b n) [SHx.bar b s₁] (κ (.bar b s₁)) (κ (.bar b s₁)) Res.emp
    (by simp) (by rw [setR_same]; exact hai)
    ⟨Res.emp, (Res.Join.emp_left_iff.mpr rfl).comm, rfl⟩
    ⟨Res.emp, by rw [setR_same]; exact Res.Join.emp_left_iff.mpr rfl, rfl⟩
    (Res.Join.emp_left_iff.mpr rfl) (fun hx hx' => .inl ⟨setR_ne κ _ (fun e => hx' (e ▸
      List.mem_singleton_self _)), htg hx (fun e => hx' (e ▸ List.mem_singleton_self _))⟩)
    (fun hx hx' => .inr (by
      rw [List.mem_singleton] at hx'; subst hx'
      simp only [syncTag]; rw [hs]))
    (fun hx hx' => .inl (by rw [List.mem_singleton] at hx'; subst hx'; exact setR_same _ _ _))
    (.inr ⟨_, List.mem_singleton_self _, .inl ⟨_, rfl⟩⟩)

/-- **A drop moves no resource** (`Flow.keep`): the dropping thread holds its slot idle after its
last phase, which holds nothing, gives it up, and keeps its part; every holder keeps its piece and
tag (if the drop completes the phase, no slot is left), and the live holders stay. -/
theorem sync_move_drop (sp : PSpec p X (syncGhost X)) {po : POrc} {g : SyncG X Blk Loc Cell Info}
    {k k' : Cfg σ μ E C R} {i : Tid} {th : Thr σ μ E C R} {b : Tid} {dk : DropKind} {c : C}
    {l : List (Ev E M)} {rS cc h : Res Blk Loc Cell Info} {ρ : Tid → Res Blk Loc Cell Info}
    {κ : SHx → Res Blk Loc Cell Info} (hk : PInvXK sp po g k rS cc h ρ) (hκ : SyncOk g k κ)
    (hJ : JoinAll κ (syncIds g k) h) (hth : k.get i = some th)
    (hst : th.status = .blocked (.bar (.drop b dk c)))
    (hb : k.barMove (ε := ε) i th (.drop b dk c) = some (.ret l (.ok (), k'))) :
    ∃ (g' : SyncG X Blk Loc Cell Info) (h' : Res Blk Loc Cell Info)
      (ρ' : Tid → Res Blk Loc Cell Info) (κ' : SHx → Res Blk Loc Cell Info),
      PInvXK sp po g' k' rS cc h' ρ' ∧ SyncOk g' k' κ' ∧ JoinAll κ' (syncIds g' k') h' ∧
      (∀ j, j ≠ i → ρ' j = ρ j) ∧
      (∀ hx, hx ∈ syncIds g k → hx ∉ syncIds g' k' → κ hx = Res.emp) ∧
      (∀ hx, hx ∈ syncIds g' k' → hx ∉ syncIds g k → κ' hx = Res.emp) ∧
      Flow (syncTag g k) (syncTag g' k') κ κ' (ρ i) (ρ' i) i l := by
  have hok := hk.ok
  obtain ⟨g₀, bg, rg, kd⟩ := g
  have hMV : bg.mview = bg.view := SyncOkAll.mview_eq hk.ok
  obtain ⟨hho, hbo, hmo, hko, hco, hcy, hmc⟩ := hok
  have hb₀ := hb
  simp only [Cfg.barMove] at hb
  cases ho : k.bar? b with
  | none => simp [ho] at hb
  | some o =>
  simp only [ho] at hb
  cases hd : o.drop i with
  | error why => simp [hd] at hb
  | ok o' =>
  simp only [hd, Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at hb
  obtain ⟨-, -, rfl⟩ := hb
  have hi := Cfg.mem_ids_of_get hth
  have hthj : th.joined = false := joined_false hk.jd hth (by rw [hst]; intro r h; cases h)
  have hA0 := hk.ta i hi
  rw [threadAssn_of hth hthj, hst] at hA0
  rw [SyncOkAll.ghost_view hk.ok] at hA0
  obtain ⟨s₁, π, hv, hmv, honly, hA⟩ := hA0
  have hiw : k.barWait i = none := by rw [Cfg.barWait_of_get hth, hst]; rfl
  obtain ⟨hbp, sg, hsl, hwho, hph⟩ := BarGhost.view_eq_some hv
  have hidle : bg.slot b s₁ = some (.idle i π.phases) := by
    cases sg with
    | idle t m => simp only [BarSlot.who, BarSlot.entry] at hwho hph; subst hwho hph; exact hsl
    | wait t m =>
      simp only [BarSlot.who] at hwho; subst hwho
      have := hbo.slot_waits b s₁ _ m hsl; rw [hiw] at this; cases this
    | pend t m => simp only [BarSlot.entry] at hph; omega
  obtain ⟨o₀, ho₀, hok⟩ := hbo.object b π hbp
  rw [ho] at ho₀; cases ho₀
  have hss : s₁ < π.slots := hok.last_lt hidle
  have hph' : o.phase = π.phases := by
    have := hok.slot s₁ hss; rw [hidle] at this; exact this.1.symm
  rw [← hph'] at hidle
  have hothers : ∀ s' sg', s' ≠ s₁ → bg.slot b s' = some sg' → sg'.who ≠ i :=
      fun s' sg' hne hs' e => by
    have := honly s' hne
    change bg.view i b s' = none at this
    rw [BarGhost.view_of hbp hs'] at this; simp [e] at this
  have ho' := Bar.drop_ok hd (by simp [hok.arrived_nil (Nat.le_of_eq hph'.symm)])
  subst ho'
  have hid : ({ o with exited := o.exited ++ [i] } : Bar).settle.id = b := by
    rw [Bar.settle_id]; show o.id = b; exact Cfg.bar?_id ho
  have hget : ∀ t,
      ((k.setBar ({ o with exited := o.exited ++ [i] } : Bar).settle).unblock i th c).get t =
      if t = i then some { th with status := .run c } else k.get t :=
    Cfg.get_upd_status (k := k.setBar _) hth _
  have hbar : ∀ b', ((k.setBar ({ o with exited := o.exited ++ [i] } : Bar).settle).unblock i th
      c).bar? b' = if b' = b then some ({ o with exited := o.exited ++ [i] } : Bar).settle
      else k.bar? b' := fun b' => by
    have e : ((k.setBar ({ o with exited := o.exited ++ [i] } : Bar).settle).unblock i th c).bar? b'
        = (k.setBar ({ o with exited := o.exited ++ [i] } : Bar).settle).bar? b' :=
      Cfg.bar?_of_bars rfl b'
    rw [e]; exact Cfg.bar?_setBar_of ho hid b'
  let bg' := bg.setSlot b s₁ none
  have hMV' : bg'.mview = bg'.view := BarGhost.mview_eq_of (SyncOkAll.mtransit_none hk.ok)
  have hviewi := BarGhost.setSlot_view bg hbp (s := s₁) none i
  simp only [Option.bind_none] at hviewi
  have hvo : ∀ j, j ≠ i → bg'.view j = bg.view j :=
    fun j hj => view_setSlot_other hbp hidle rfl (fun sg' e => by cases e) hj
  have hbo' : BarsOk bg' ((k.setBar ({ o with exited := o.exited ++ [i] } : Bar).settle).unblock
      i th c) := by
    refine hbo.move hth hget rfl hbar (fun o'' ho'' => ?_) (Cfg.setBar_ids _ _) hbp ho
      (hok.drop hidle hph' hothers hmv) (fun t ht => ?_) ⟨_, hidle, rfl⟩ (fun sg' e => by cases e)
      (fun b'' n' h => by rw [hst] at h; cases h)
      (fun b'' n' => ⟨(fun h => by cases h), (fun ⟨_, e⟩ => by cases e)⟩)
      (fun n' e => by cases e) (fun n' e => by cases e)
      ⟨(fun _ h => by cases h), (fun _ _ h => by cases h)⟩
    · rcases Cfg.mem_setBar (show o'' ∈ (k.setBar _).bars from ho'') with h | h
      · exact .inl h
      · exact .inr (h.trans hid)
    · have : t ∈ o.exited ++ [i] := by unfold Bar.settle at ht; split at ht <;> exact ht
      rcases List.mem_append.1 this with h | h
      · exact .inl h
      · exact .inr (List.mem_singleton.1 h)
  have hget' := hget
  have hirw : k.rdvWait i = none := by
    unfold Cfg.rdvWait; rw [hth]; simp [hst, Status.rdvWait]
  have hrw : ∀ t, ((k.setBar ({ o with exited := o.exited ++ [i] } : Bar).settle).unblock i th
      c).rdvWait t = k.rdvWait t := fun t => by
    unfold Cfg.rdvWait; rw [hget t]
    by_cases ht : t = i
    · subst ht; simp [hth, hst, Status.rdvWait]
    · simp [ht]
  have hmo' : MeetsOk rg ((k.setBar ({ o with exited := o.exited ++ [i] } : Bar).settle).unblock
      i th c) := hmo.frame rfl
    (fun t ht => by
      rw [Cfg.has_iff] at ht ⊢; obtain ⟨u, hu⟩ := ht; rw [hget t]
      by_cases hti : t = i
      · subst hti; exact ⟨{ th with status := .run c }, by simp⟩
      · exact ⟨u, by simp [hti, hu]⟩)
    (fun t => by
      unfold Cfg.kidsOf; rw [hget t]
      by_cases hti : t = i
      · subst hti; simp [hth]
      · simp [hti])
    hrw
    (fun r t u q π' hp hsl hah => by
      by_cases hu : u = i
      · subst hu
        exact ⟨{ th with status := .run c }, by rw [hget u]; simp, fun v e => (by cases e),
          fun _ _ e => (by cases e)⟩
      · rw [hget u]; simp only [hu, ↓reduceIte]; exact hmo.active r t u q π' hp hsl hah)
  have hko' : KidsOk kd ((k.setBar ({ o with exited := o.exited ++ [i] } : Bar).settle).unblock
      i th c) := fun t th₁ ht => by
    rw [hget t] at ht
    by_cases hti : t = i
    · subst hti; simp at ht; subst ht; exact hko t th hth
    · simp only [hti, ↓reduceIte] at ht; exact hko t th₁ ht
  have hco' : CrossOk bg' rg := by
    refine ⟨fun b' s t n' π₁ r t' q π' hs' hp hs'' hp' => ?_,
      fun r t j v π₁ b' s n' π' hs' hp hs'' hp' hn' => ?_,
      fun r t j v π₁ b' s n' π' hs' hp hs'' hp' hn' => ?_⟩
    · simp only [bg', BarGhost.setSlot] at hs' hp
      split at hs'
      · cases hs'
      · exact hco.bar b' s t n' π₁ r t' q π' hs' hp hs'' hp'
    · simp only [bg', BarGhost.setSlot] at hs'' hp'
      split at hs''
      · cases hs''
      · exact hco.rdv r t j v π₁ b' s n' π' hs' hp hs'' hp' hn'
    · simp only [bg', BarGhost.setSlot] at hs'' hp'
      split at hs''
      all_goals first
        | (cases hs''; done)
        | exact hco.rdv_pend r t j v π₁ b' s n' π' hs' hp hs'' hp' hn'
        | (cases hs''
           obtain ⟨m, -, hw⟩ := hmo.slot_waits r i j v hs'
           simp [Cfg.rdvWait, hth, hst, Status.rdvWait] at hw)
  have hok' : SyncOkAll BarCarry.none (g₀, bg', rg, kd)
      ((k.setBar ({ o with exited := o.exited ++ [i] } : Bar).settle).unblock i th c) :=
    .of_six hmc hmo ⟨hho.upd hth hget rfl rfl, hbo', hmo', hko', hco',
      hcy.drop_move hbp ho hok (Nat.le_of_eq hph'.symm)
        (Bar.phase_le_settle ({ o with exited := o.exited ++ [i] } : Bar)) rfl rfl rfl
        (fun b' s' hb' => by rw [BarGhost.setSlot_slot_ne _ hb'])
        (fun s' hs' => by have : s' ≠ s₁ := by omega
                          simp [bg', BarGhost.setSlot, this]) hbar
        (fun s' _ => by
          by_cases e : s' = s₁
          · subst e; exact .inr (by simp [bg', BarGhost.setSlot])
          · exact .inl (by simp [bg', BarGhost.setSlot, e]))⟩
  -- the holders and their pieces stay
  have hbids : ((k.setBar ({ o with exited := o.exited ++ [i] } : Bar).settle).unblock i th
      c).bars.map Bar.id = k.bars.map Bar.id := Cfg.setBar_ids _ _
  have hbx : barHx bg' ((k.setBar ({ o with exited := o.exited ++ [i] } : Bar).settle).unblock
      i th c) = barHx bg k := funext fun b' => by
    unfold barHx; rw [hbar b']
    by_cases hb' : b' = b
    · subst hb'; simp only [ite_true, ho]
      rw [show bg'.protocol b' = bg.protocol b' from rfl]
      cases bg.protocol b' <;> rfl
    · simp only [hb', ite_false]; rfl
  have hids : syncIds (g₀, bg', rg, kd)
      ((k.setBar ({ o with exited := o.exited ++ [i] } : Bar).settle).unblock i th c) =
      syncIds (g₀, bg, rg, kd) k := by
    unfold syncIds; dsimp only; rw [hbids, hbx]
  have hm₁ : SHx.bar b s₁ ∈ syncIds (g₀, bg, rg, kd) k :=
    bar_mem_syncIds hk.ok hbp ho hss
  have he₁ : κ (.bar b s₁) = Res.emp := by
    have := hκ.1 _ hm₁
    simp only [syncPiece] at this
    rw [hbp, ho, hidle] at this
    exact this
  have hsame : ∀ s', s' < π.slots → s' ≠ s₁ →
      π.held ({ o with exited := o.exited ++ [i] } : Bar).settle (bg.slot b s') s' =
        π.held o (bg.slot b s') s' := by
    intro s' hs' _
    have hle : o.phase ≤ ({ o with exited := o.exited ++ [i] } : Bar).settle.phase :=
      Bar.phase_le_settle ({ o with exited := o.exited ++ [i] } : Bar)
    have hsk := hok.slot s' hs'
    cases e : bg.slot b s' with
    | none => rfl
    | some sg =>
      rw [e] at hsk
      cases sg with
      | idle t m => rfl
      | wait t m =>
        simp only [slotOk] at hsk
        have h1 : m < o.phase := by omega
        have h2 : m < ({ o with exited := o.exited ++ [i] } : Bar).settle.phase := by omega
        simp only [BarProtocol.held, h1, h2, ↓reduceIte]
      | pend t m =>
        simp only [slotOk] at hsk
        have h1 : m < o.phase := by omega
        have h2 : m < ({ o with exited := o.exited ++ [i] } : Bar).settle.phase := by omega
        simp only [BarProtocol.held, h1, h2, ↓reduceIte]
  have hκ' : SyncOk (g₀, bg', rg, kd)
      ((k.setBar ({ o with exited := o.exited ++ [i] } : Bar).settle).unblock i th c) κ := by
    refine ⟨fun hx hm => ?_, fun hx hn => hκ.2 hx (hids ▸ hn)⟩
    rw [hids] at hm
    have hp := hκ.1 hx hm
    cases hx with
    | bar b' s' =>
      by_cases hb' : b' = b
      · subst hb'
        by_cases hs' : s' = s₁
        · subst hs'
          rw [he₁]
          simp only [syncPiece]
          rw [show bg'.protocol b' = some π from hbp, hbar b']
          simp only [bg', BarGhost.setSlot, and_self, ↓reduceIte]
          rfl
        · have hlt : s' < π.slots := bar_lt_of_mem hbp hm
          simp only [syncPiece] at hp ⊢
          rw [hbp, ho] at hp
          rw [show bg'.protocol b' = some π from hbp, hbar b']
          simp only [bg', BarGhost.setSlot, hs', and_false, ↓reduceIte]
          rw [hsame s' hlt hs']; exact hp
      · simp only [syncPiece] at hp ⊢
        rw [show bg'.protocol b' = bg.protocol b' from rfl, hbar b']
        simp only [hb', bg', BarGhost.setSlot, false_and, ↓reduceIte]
        exact hp
    | right b' c' =>
      by_cases hb' : b' = b
      · subst hb'
        have hle : π.phases ≤ ({ o with exited := o.exited ++ [i] } : Bar).settle.phase := by
          have : o.phase ≤ ({ o with exited := o.exited ++ [i] } : Bar).settle.phase :=
            Bar.phase_le_settle ({ o with exited := o.exited ++ [i] } : Bar)
          omega
        simp only [syncPiece] at hp ⊢
        rw [hbp, ho] at hp
        dsimp only at hp
        rw [show bg'.protocol b' = some π from hbp, hbar b']
        simp only [ite_true]
        split at hp <;> (try rw [heldR_over _ _ _ _ (Nat.le_of_eq hph'.symm)] at hp) <;>
          split <;> (try rw [heldR_over _ _ _ _ hle]) <;> exact hp
      · simp only [syncPiece] at hp ⊢
        rw [show bg'.protocol b' = bg.protocol b' from rfl, hbar b']
        simp only [hb', bg', BarGhost.setSlot, false_and, ↓reduceIte]
        exact hp
    | rdv r t => exact hp
  have hH' : syncHeld (g₀, bg', rg, kd)
      ((k.setBar ({ o with exited := o.exited ++ [i] } : Bar).settle).unblock i th c) h := by
    rw [syncHeld_eq _ _ hbo'.nodup hmo'.ids_nodup]
    exact sepAll_of_joinAll (hids ▸ hJ) hκ'.1
  obtain ⟨bt, bb, w, hbt, hbh, -, -⟩ := hk.sum
  obtain ⟨O, hO, -⟩ := hbt.pick hi hk.ids.nodup
  obtain ⟨a, ha, -⟩ := Res.Join.assoc hO.comm hbh
  have hP := PInvXK.exchange (K := syncGhost X) sp hk hth hst hb₀ (g' := (g₀, bg', rg, kd)) hok'
    rfl (fun j hj => by simp only [syncGhost, SyncG.view, hMV, hMV', hvo j hj]) ha ha
    (fun th' hth' => by
      rw [hget i] at hth'; simp only [ite_true, Option.some.injEq] at hth'; subst hth'
      show sp.Inv i (g₀.ix i) (SyncG.view (g₀, bg', rg, kd) i) c (po.thr i) (k.stateOf p th)
        th.hist (ρ i)
      simp only [SyncG.view]; rw [hMV', hviewi]; exact hA) hH'
  refine ⟨(g₀, bg', rg, kd), h, setR ρ i (ρ i), κ, hP, hκ', hids ▸ hJ,
    fun j hj => setR_ne ρ _ hj, fun hx hm hn' => absurd (hids ▸ hm) hn',
    fun hx hm hn' => absurd (hids ▸ hm) hn', .keep (setR_same _ _ _) fun hx => ?_⟩
  by_cases hx₁ : hx = SHx.bar b s₁
  · subst hx₁; exact .inr ⟨he₁, he₁⟩
  · refine .inl ⟨rfl, ?_⟩
    cases hx with
    | bar b' s' =>
      have hsl : bg'.slot b' s' = bg.slot b' s' := by
        simp only [bg', BarGhost.setSlot]
        split
        · rename_i e; obtain ⟨rfl, rfl⟩ := e; exact absurd rfl hx₁
        · rfl
      simp only [syncTag, hsl]
    | right b' c' =>
      by_cases hb' : b' = b
      · subst hb'
        have hle : π.phases ≤ ({ o with exited := o.exited ++ [i] } : Bar).settle.phase := by
          have : o.phase ≤ ({ o with exited := o.exited ++ [i] } : Bar).settle.phase :=
            Bar.phase_le_settle ({ o with exited := o.exited ++ [i] } : Bar)
          omega
        simp only [syncTag]
        rw [show bg'.protocol b' = some π from hbp, hbar b', hbp, ho]
        simp only [ite_true]
        have h1 : ¬ ({ o with exited := o.exited ++ [i] } : Bar).settle.phase < π.phases := by
          omega
        have h2 : ¬ o.phase < π.phases := by omega
        simp only [h1, h2, false_and, ↓reduceIte]
      · simp only [syncTag]
        rw [show bg'.protocol b' = bg.protocol b' from rfl, hbar b']
        simp only [hb', ↓reduceIte, bg', BarGhost.setSlot, false_and]
    | rdv r t => rfl

/-- **A creation moves no resource** (`Flow.keep`): the new barrier's slots are idle, held by the
creator, and hold nothing; they join the live holders, which held nothing before (they were not
live); every other holder keeps its piece and tag. -/
theorem sync_move_new (sp : PSpec p X (syncGhost X)) {po : POrc} {g : SyncG X Blk Loc Cell Info}
    {k k' : Cfg σ μ E C R} {i : Tid} {th : Thr σ μ E C R} {n : Nat} {st eo : Bool}
    {f : Tid → C} {l : List (Ev E M)} {rS cc h : Res Blk Loc Cell Info}
    {ρ : Tid → Res Blk Loc Cell Info} {κ : SHx → Res Blk Loc Cell Info}
    (hk : PInvXK sp po g k rS cc h ρ) (hκ : SyncOk g k κ) (hJ : JoinAll κ (syncIds g k) h)
    (hth : k.get i = some th) (hst : th.status = .blocked (.bar (.new n st f eo)))
    (hb : k.barMove (ε := ε) i th (.new n st f eo) = some (.ret l (.ok (), k'))) :
    ∃ (g' : SyncG X Blk Loc Cell Info) (h' : Res Blk Loc Cell Info)
      (ρ' : Tid → Res Blk Loc Cell Info) (κ' : SHx → Res Blk Loc Cell Info),
      PInvXK sp po g' k' rS cc h' ρ' ∧ SyncOk g' k' κ' ∧ JoinAll κ' (syncIds g' k') h' ∧
      (∀ j, j ≠ i → ρ' j = ρ j) ∧
      (∀ hx, hx ∈ syncIds g k → hx ∉ syncIds g' k' → κ hx = Res.emp) ∧
      (∀ hx, hx ∈ syncIds g' k' → hx ∉ syncIds g k → κ' hx = Res.emp) ∧
      Flow (syncTag g k) (syncTag g' k') κ κ' (ρ i) (ρ' i) i l := by
  have hok := hk.ok
  obtain ⟨g₀, bg, rg, kd⟩ := g
  have hMV : bg.mview = bg.view := SyncOkAll.mview_eq hk.ok
  obtain ⟨hho, hbo, hmo, hko, hco, hcy, hmc⟩ := hok
  have hb₀ := hb
  simp only [Cfg.barMove, Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at hb
  obtain ⟨-, -, rfl⟩ := hb
  have hi := Cfg.mem_ids_of_get hth
  have hthj : th.joined = false := joined_false hk.jd hth (by rw [hst]; intro r h; cases h)
  obtain ⟨hfresh, hnone, hbp, hsl0⟩ := hbo.fresh hth
  have hV : ∀ sl, bg.view i th.next sl = none := fun sl => BarGhost.view_none (hsl0 sl)
  have hA0 := hk.ta i hi
  rw [threadAssn_of hth hthj, hst] at hA0
  rw [SyncOkAll.ghost_view hk.ok] at hA0
  -- the id the creation clause names is the one the pool gives
  have hnx : th.next = i.child (kd i) := by
    show th.id.child th.kids = i.child (kd i)
    rw [Cfg.get_id hth]; exact congrArg i.child (hko i th hth).symm
  obtain ⟨π, rfl, rfl, hπ⟩ := hA0 fun sl => by have := hV sl; rw [hnx] at this; exact this
  have hget : ∀ t, (k.create i th π.slots π.strict (f th.next) eo).get t =
      if t = i then some { th with kids := th.kids + 1, status := .run (f th.next) } else k.get t :=
    Cfg.get_upd_of (k := k) hth rfl
  have hbar := Cfg.bar?_create_of (i := i) (n := π.slots) (st := π.strict) (c := f th.next)
    (eo := eo) hnone
  have hview := BarGhost.create_view bg (π := π) (t := i) hbp
  let bg' := bg.create th.next π i
  have hMV' : (bg.create th.next π i).mview = (bg.create th.next π i).view :=
    BarGhost.mview_eq_of (SyncOkAll.mtransit_none hk.ok)
  have hbo' : BarsOk bg' (k.create i th π.slots π.strict (f th.next) eo) :=
    hbo.create hth (by rw [hst]; rfl) π (f th.next) eo
  have hirw : k.rdvWait i = none := by
    unfold Cfg.rdvWait; rw [hth]; simp [hst, Status.rdvWait]
  have hmo' : MeetsOk rg (k.create i th π.slots π.strict (f th.next) eo) := hmo.frame rfl
    (fun t ht => by
      rw [Cfg.has_iff] at ht ⊢; obtain ⟨u, hu⟩ := ht; rw [hget t]
      by_cases hti : t = i
      · subst hti; exact ⟨{ th with kids := th.kids + 1, status := .run (f th.next) }, by simp⟩
      · exact ⟨u, by simp [hti, hu]⟩)
    (fun t => by
      unfold Cfg.kidsOf; rw [hget t]
      by_cases hti : t = i
      · subst hti; simp [hth]
      · simp [hti])
    (fun t => by
      unfold Cfg.rdvWait; rw [hget t]
      by_cases ht : t = i
      · subst ht; simp [hth, hst, Status.rdvWait]
      · simp [ht])
    (fun r t u q π' hp hsl hah => by
      by_cases hu : u = i
      · subst hu
        exact ⟨{ th with kids := th.kids + 1, status := .run (f th.next) }, by rw [hget u]; simp,
          fun v e => (by cases e), fun _ _ e => (by cases e)⟩
      · rw [hget u]; simp only [hu, ↓reduceIte]; exact hmo.active r t u q π' hp hsl hah)
  have hko' : KidsOk (kidsBump kd i) (k.create i th π.slots π.strict (f th.next) eo) :=
      fun t th₁ ht => by
    rw [hget t] at ht
    by_cases hti : t = i
    · subst hti; simp at ht; subst ht
      simp only [kidsBump, ↓reduceIte]; exact congrArg (· + 1) (hko t th hth)
    · simp only [hti, ↓reduceIte] at ht
      simp only [kidsBump, hti, ↓reduceIte]; exact hko t th₁ ht
  have hco' : CrossOk bg' rg := by
    refine ⟨fun b' s t n' π₁ r t' q π' hs' hp hs'' hp' => ?_,
      fun r t j v π₁ b' s n' π' hs' hp hs'' hp' hn' => ?_,
      fun r t j v π₁ b' s n' π' hs' hp hs'' hp' hn' => ?_⟩
    · simp only [bg', BarGhost.create] at hs' hp
      split at hs'
      · simp only [BarProtocol.startSlots] at hs'
        split at hs' <;> (try split at hs') <;> cases hs'
      · rename_i hb'; simp only [hb', ↓reduceIte] at hp
        exact hco.bar b' s t n' π₁ r t' q π' hs' hp hs'' hp'
    · simp only [bg', BarGhost.create] at hs'' hp'
      split at hs''
      · simp only [BarProtocol.startSlots] at hs''
        split at hs'' <;> (try split at hs'') <;> (try cases hs'') <;>
          (obtain ⟨m, -, hw⟩ := hmo.slot_waits r i j v hs'; rw [hirw] at hw; cases hw)
      · rename_i hb'; simp only [hb', ↓reduceIte] at hp'
        exact hco.rdv r t j v π₁ b' s n' π' hs' hp hs'' hp' hn'
    · simp only [bg', BarGhost.create] at hs'' hp'
      split at hs''
      · simp only [BarProtocol.startSlots] at hs''
        split at hs'' <;> (try split at hs'') <;> cases hs''
      · rename_i hb'; simp only [hb', ↓reduceIte] at hp'
        exact hco.rdv_pend r t j v π₁ b' s n' π' hs' hp hs'' hp' hn'
  have hok' : SyncOkAll BarCarry.none (g₀, bg', rg, kidsBump kd i)
      (k.create i th π.slots π.strict (f th.next) eo) :=
    .of_six hmc hmo ⟨hho.upd hth hget rfl rfl, hbo', hmo', hko', hco',
      hcy.create hbp hnone (fun b' hb' => by rw [hbar, ite_eq_right hb'])
        (fun o' ho' => by rw [hbar, ite_eq_left rfl] at ho'; cases ho'; rfl)⟩
  -- the holders: the new barrier's slots join, holding nothing
  have hold : ∀ b ∈ k.bars.map Bar.id, b ≠ th.next := fun b hb e => by
    obtain ⟨o, ho, rfl⟩ := List.mem_map.1 hb; exact hfresh o ho e
  have hbx : ∀ b ∈ k.bars.map Bar.id,
      barHx bg' (k.create i th π.slots π.strict (f th.next) eo) b = barHx bg k b := by
    intro b hb
    have hne := hold b hb
    unfold barHx; rw [hbar b]; simp only [hne, ↓reduceIte, bg', BarGhost.create]
  have hids : syncIds (g₀, bg, rg, kd) k =
      (k.bars.map Bar.id).flatMap (barHx bg k) ++ rg.ids.flatMap (rdvHx rg) := by
    unfold syncIds; simp only [hbo.nodup, hmo.ids_nodup, and_self, ↓reduceIte]
  have hids' : syncIds (g₀, bg', rg, kidsBump kd i)
      (k.create i th π.slots π.strict (f th.next) eo) =
      (k.bars.map Bar.id).flatMap (barHx bg k) ++
        barHx bg' (k.create i th π.slots π.strict (f th.next) eo) th.next ++
          rg.ids.flatMap (rdvHx rg) := by
    unfold syncIds
    simp only [hbo'.nodup, hmo.ids_nodup, and_self, ↓reduceIte]
    show ((k.bars ++ [Bar.mk' th.next π.slots π.strict eo]).map Bar.id).flatMap _ ++ _ = _
    rw [List.map_append, List.flatMap_append, flatMap_congr_mem hbx]
    simp only [List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rfl
  have hnotold : ∀ hx : SHx, hx.obj? = some th.next → hx ∉ syncIds (g₀, bg, rg, kd) k := by
    intro hx hob hm'
    rw [hids] at hm'
    rcases List.mem_append.1 hm' with h' | h'
    · obtain ⟨b, hb, hx'⟩ := List.mem_flatMap.1 h'
      rw [obj?_of_mem_barHx hx'] at hob; cases hob
      exact hold _ hb rfl
    · obtain ⟨r, -, hx'⟩ := List.mem_flatMap.1 h'
      obtain ⟨_, e⟩ := mem_rdvHx hx'; subst e; cases hob
  have hnew : ∀ hx ∈ barHx bg' (k.create i th π.slots π.strict (f th.next) eo) th.next,
      κ hx = Res.emp := by
    intro hx hm
    exact hκ.2 _ (hnotold hx (obj?_of_mem_barHx hm))
  have hJ' : JoinAll κ (syncIds (g₀, bg', rg, kidsBump kd i)
      (k.create i th π.slots π.strict (f th.next) eo)) h := by
    rw [hids']; rw [hids] at hJ; exact hJ.insert_emp hnew
  have hsub : ∀ hx, hx ∈ syncIds (g₀, bg, rg, kd) k →
      hx ∈ syncIds (g₀, bg', rg, kidsBump kd i)
      (k.create i th π.slots π.strict (f th.next) eo) := by
    intro hx hm; rw [hids] at hm; rw [hids']
    rcases List.mem_append.1 hm with h' | h'
    · exact List.mem_append_left _ (List.mem_append_left _ h')
    · exact List.mem_append_right _ h'
  have hslot : ∀ b' s', b' ≠ th.next → bg'.slot b' s' = bg.slot b' s' := fun b' s' hne => by
    simp only [bg', BarGhost.create, hne, ↓reduceIte]
  have hκ' : SyncOk (g₀, bg', rg, kidsBump kd i)
      (k.create i th π.slots π.strict (f th.next) eo) κ := by
    refine ⟨fun hx hm => ?_, fun hx hn => hκ.2 hx fun hm => hn (hsub hx hm)⟩
    cases hx with
    | bar b' s' =>
      by_cases hb' : b' = th.next
      · subst hb'
        have he : κ (.bar th.next s') = Res.emp := hκ.2 _ (hnotold _ rfl)
        rw [he]
        simp only [syncPiece]
        rw [hbar th.next]
        simp only [bg', BarGhost.create, ↓reduceIte]
        by_cases hs : s' < π.slots + π.rights <;>
          simp [hs, BarProtocol.held, BarProtocol.startSlots] <;> rfl
      · have hm' : SHx.bar b' s' ∈ syncIds (g₀, bg, rg, kd) k := by
          rw [hids', List.mem_append, List.mem_append] at hm
          rw [hids]
          rcases hm with (h' | h') | h'
          · exact List.mem_append_left _ h'
          · have := obj?_of_mem_barHx h'; cases this; exact absurd rfl hb'
          · exact List.mem_append_right _ h'
        have hp := hκ.1 _ hm'
        simp only [syncPiece] at hp ⊢
        rw [hbar b']
        simp only [hb', ↓reduceIte, bg', BarGhost.create]
        exact hp
    | right b' c' =>
      by_cases hb' : b' = th.next
      · subst hb'
        have hlt : c' < π.rights := by
          rw [hids', List.mem_append, List.mem_append] at hm
          rcases hm with (h' | h') | h'
          · obtain ⟨b, hb, hx'⟩ := List.mem_flatMap.1 h'
            have := obj?_of_mem_barHx hx'; cases this; exact absurd rfl (hold _ hb)
          · unfold barHx at h'
            rw [show bg'.protocol th.next = some π by simp [bg', BarGhost.create], hbar th.next]
              at h'
            simp only [ite_true] at h'
            rcases List.mem_append.1 h' with h'' | h''
            · obtain ⟨_, -, e⟩ := List.mem_map.1 h''; cases e
            · obtain ⟨c, hc, e⟩ := List.mem_map.1 h''; cases e; exact List.mem_range.1 hc
          · obtain ⟨r, -, hx'⟩ := List.mem_flatMap.1 h'
            obtain ⟨_, e⟩ := mem_rdvHx hx'; cases e
        rw [hκ.2 _ (hnotold _ rfl)]
        simp only [syncPiece]
        rw [show bg'.protocol th.next = some π by simp [bg', BarGhost.create], hbar th.next]
        simp only [ite_true]
        have hr : bg'.slot th.next (π.rIdx (Bar.mk' th.next π.slots π.strict eo).phase c') =
            some (.idle i 0) := by
          have : π.rIdx (Bar.mk' th.next π.slots π.strict eo).phase c' <
              π.slots + π.rights := by
            simp only [Bar.mk', BarProtocol.rIdx]; omega
          simp only [bg', BarGhost.create, BarProtocol.startSlots, ↓reduceIte, this]
        rw [hr]; split <;> rfl
      · have hm' : SHx.right b' c' ∈ syncIds (g₀, bg, rg, kd) k := by
          rw [hids', List.mem_append, List.mem_append] at hm
          rw [hids]
          rcases hm with (h' | h') | h'
          · exact List.mem_append_left _ h'
          · have := obj?_of_mem_barHx h'; cases this; exact absurd rfl hb'
          · exact List.mem_append_right _ h'
        have hrx := rightHx_eq (g := (g₀, bg, rg, kd)) (g' := (g₀, bg', rg, kidsBump kd i))
          (k := k) (k' := k.create i th π.slots π.strict (f th.next) eo) (b' := b') (c := c')
          (by simp [bg', BarGhost.create, hb'])
          (fun o h => ⟨o, by rw [hbar b']; simp [hb', h], rfl⟩)
          (fun h => by rw [hbar b']; simp [hb', h]) (fun π' _ m => hslot b' _ hb')
          (fun π' o₁ o₂ _ h1 h2 => by
            rw [hbar b'] at h2; simp [hb', h1] at h2; subst h2
            exact lent_eq_of_pend_iff π' rfl (fun t n => by rw [hslot b' _ hb']))
        rw [hrx.1]
        exact hκ.1 _ hm'
    | rdv r t =>
      have hm' : SHx.rdv r t ∈ syncIds (g₀, bg, rg, kd) k := by
        rw [hids', List.mem_append, List.mem_append] at hm
        rw [hids]
        rcases hm with (h' | h') | h'
        · obtain ⟨b, -, hx⟩ := List.mem_flatMap.1 h'
          have := obj?_of_mem_barHx hx; cases this
        · have := obj?_of_mem_barHx h'; cases this
        · exact List.mem_append_right _ h'
      exact hκ.1 _ hm'
  have hH' : syncHeld (g₀, bg', rg, kidsBump kd i)
      (k.create i th π.slots π.strict (f th.next) eo) h := by
    rw [syncHeld_eq (g₀, bg', rg, kidsBump kd i) _ hbo'.nodup hmo.ids_nodup]
    exact sepAll_of_joinAll hJ' hκ'.1
  obtain ⟨bt, bb, w, hbt, hbh, -, -⟩ := hk.sum
  obtain ⟨O, hO, -⟩ := hbt.pick hi hk.ids.nodup
  obtain ⟨a, ha, -⟩ := Res.Join.assoc hO.comm hbh
  have hkb : kidsBump kd i i = kd i + 1 := by simp [kidsBump]
  have hP := PInvXK.exchange (K := syncGhost X) sp hk hth hst hb₀
    (g' := (g₀, bg', rg, kidsBump kd i)) hok' rfl
    (fun j hj => by
      simp only [syncGhost, SyncG.view, bg', hMV, hMV', hview, hj, ↓reduceIte, kidsBump])
    ha ha
    (fun th' hth' => by
      rw [hget i] at hth'; simp only [ite_true, Option.some.injEq] at hth'; subst hth'
      show sp.Inv i (g₀.ix i) (SyncG.view (g₀, bg', rg, kidsBump kd i) i) (f th.next) (po.thr i)
        (k.stateOf p th) th.hist (ρ i)
      simp only [SyncG.view, bg', hMV', hview, ↓reduceIte, hkb]
      rw [hnx]; exact hπ) hH'
  refine ⟨(g₀, bg', rg, kidsBump kd i), h, setR ρ i (ρ i), κ, hP, hκ', hJ',
    fun j hj => setR_ne ρ _ hj, fun hx hm hn' => absurd (hsub hx hm) hn',
    fun hx _ hn' => hκ.2 hx hn', .keep (setR_same _ _ _) fun hx => ?_⟩
  by_cases hnew' : hx.obj? = some th.next
  · exact .inr ⟨hκ.2 _ (hnotold _ hnew'), hκ.2 _ (hnotold _ hnew')⟩
  · refine .inl ⟨rfl, ?_⟩
    cases hx with
    | bar b' s' =>
      have hb' : b' ≠ th.next := fun e => hnew' (by rw [e]; rfl)
      simp only [syncTag, hslot b' s' hb']
    | right b' c' =>
      have hb' : b' ≠ th.next := fun e => hnew' (by rw [e]; rfl)
      exact (rightHx_eq (g := (g₀, bg, rg, kd)) (g' := (g₀, bg', rg, kidsBump kd i))
          (k := k) (k' := k.create i th π.slots π.strict (f th.next) eo) (b' := b') (c := c')
          (by simp [bg', BarGhost.create, hb'])
          (fun o h => ⟨o, by rw [hbar b']; simp [hb', h], rfl⟩)
          (fun h => by rw [hbar b']; simp [hb', h]) (fun π' _ m => hslot b' _ hb')
          (fun π' o₁ o₂ _ h1 h2 => by
            rw [hbar b'] at h2; simp [hb', h1] at h2; subst h2
            exact lent_eq_of_pend_iff π' rfl (fun t n => by rw [hslot b' _ hb']))).2
    | rdv r t => rfl


/-- Handing in nothing keeps the slots. -/
theorem handIn_empty_slot {Blk Loc Cell Info : Type} (bg : BarGhost Blk Loc Cell Info) (b : Tid)
    (n s : Nat) : (bg.handIn b n s BarView.empty).slot = bg.slot := by
  funext b' s'; simp [BarGhost.handIn, BarView.empty]

/-- Handing in nothing keeps the views. -/
theorem handIn_empty_view {Blk Loc Cell Info : Type} (bg : BarGhost Blk Loc Cell Info) (b : Tid)
    (n s : Nat) : (bg.handIn b n s BarView.empty).view = bg.view := by
  funext t b' s'; simp [BarGhost.view, BarGhost.handIn, BarView.empty]

/-- Handing in nothing keeps the level rule across kinds. -/
theorem crossOk_handIn_empty {Blk Loc Cell Info : Type} {bg : BarGhost Blk Loc Cell Info}
    {rg : RdvGhost Blk Loc Cell Info} (h : CrossOk bg rg) (b : Tid) (n s : Nat) :
    CrossOk (bg.handIn b n s BarView.empty) rg := by
  have e := handIn_empty_slot bg b n s
  exact ⟨fun b' s' t n' π r t' p π' hs hp hs' hp' =>
      h.bar b' s' t n' π r t' p π' (by rw [← e]; exact hs) hp hs' hp',
    fun r t j v π b' s' n' π' hs hp hs' hp' hn =>
      h.rdv r t j v π b' s' n' π' hs hp (by rw [← e]; exact hs') hp' hn,
    fun r t j v π b' s' n' π' hs hp hs' hp' hn =>
      h.rdv_pend r t j v π b' s' n' π' hs hp (by rw [← e]; exact hs') hp' hn⟩

/-- **A member's arrival keeps the combined agreement** at the ghost state the phase rule gives
it: its slot waits at the open phase, and the rights of the next phase that the slot owns are
issued to it, idle at that phase. The others' views stay; its own view is `BarView.arriveSet`'s.
The arrival records the checks it asks (`tb`, `nt`, `ne`), which the agreement does not read; its
slot did not poll the phase (`BarProtocol.polls`), as a slot waiting at it does not. -/
theorem sync_arrive_agree {g₀ : Ghost X} {bg : BarGhost Blk Loc Cell Info}
    {rg : RdvGhost Blk Loc Cell Info} {kd : Tid → Nat} {k : Cfg σ μ E C R} {i b : Tid}
    {th : Thr σ μ E C R} {key : BKey} {c : C} {opt : ArrOpt} {o : Bar}
    {π : BarProtocol Blk Loc Cell Info} {s₁ : Nat} {tb : Option Nat} {nt ne : Bool}
    (hok : SyncOkAll BarCarry.none (g₀, bg, rg, kd) k)
    (hth : k.get i = some th) (hst : th.status = .blocked (.bar (.arrive b key c opt)))
    (ho : k.bar? b = some o) (hbp : bg.protocol b = some π) (hss : s₁ < π.slots)
    (hidle : bg.slot b s₁ = some (.idle i o.phase)) (hn : o.phase < π.phases)
    (hkey : π.strict = true → key = π.key o.phase) (hpoll : π.polls o.phase s₁ = false)
    (hgate : π.ObsGate (bg.view i) b o.phase)
    (hlv : (bg.view i).LevelOk b s₁ (π.level o.phase))
    (hcross : BarCross (SyncG.view (g₀, bg, rg, kd) i) b)
    (hcar : BarCarry.none.carryIn π o.phase s₁ (bg.carried b o.phase s₁) ∧
      bg.Live b o.phase (bg.carried b o.phase s₁)) :
    SyncOkAll BarCarry.none (g₀, (bg.issue b (π.issues o.phase s₁) i (o.phase + 1)).setSlot b s₁
        (some (.wait i o.phase)), rg, kd)
      ((k.setBar ({ o with
        arrived := o.arrived ++ [(i, ({ key, tx := (π.up o.phase s₁ : Int), txBound := tb,
                                        needTested := nt, noExcess := ne } : BarArr))],
        tx := o.tx + π.up o.phase s₁ } : Bar).settle).upd i
        { th with status := .blocked (.bar (.phase b o.phase c)) }) ∧
    (∀ j, j ≠ i → ((bg.issue b (π.issues o.phase s₁) i (o.phase + 1)).setSlot b s₁
        (some (.wait i o.phase))).view j = bg.view j) ∧
    ((bg.issue b (π.issues o.phase s₁) i (o.phase + 1)).setSlot b s₁
        (some (.wait i o.phase))).view i = (bg.view i).arriveSet π b s₁ o.phase := by
  obtain ⟨hho, hbo, hmo, hko, hco, hcy, hmc⟩ := hok
  have hMV : bg.mview = bg.view := hmc.none_mview hmo
  obtain ⟨o₀, ho₀, hok⟩ := hbo.object b π hbp
  rw [ho] at ho₀; cases ho₀
  have hirw : k.rdvWait i = none := by
    unfold Cfg.rdvWait; rw [hth]; simp [hst, Status.rdvWait]
  generalize hO : ({ o with
      arrived := o.arrived ++ [(i, ({ key, tx := (π.up o.phase s₁ : Int), txBound := tb,
                                      needTested := nt, noExcess := ne } : BarArr))],
      tx := o.tx + π.up o.phase s₁ } : Bar).settle = o'
  have hid : o'.id = b := by rw [← hO, Bar.settle_id]; show o.id = b; exact Cfg.bar?_id ho
  have hX : ∀ s', π.issues o.phase s₁ s' = true → s' ≠ s₁ ∧ bg.slot b s' = none := by
    intro s' hx
    obtain ⟨-, c', hc', hown, rfl⟩ := π.issues_iff.1 hx
    refine ⟨by have := π.slots_le_rIdx (o.phase + 1) c'; omega, ?_⟩
    rw [hok.next c' hc', hown, hidle]; rfl
  have hslot : ((bg.issue b (π.issues o.phase s₁) i (o.phase + 1)).setSlot b s₁
      (some (.wait i o.phase))).slot b = π.arriveSlots (bg.slot b) s₁ i o.phase := by
    funext s'; simp [BarGhost.setSlot, BarGhost.issue, BarProtocol.arriveSlots]
  have hok' : BarOk π o' (π.arriveSlots (bg.slot b) s₁ i o.phase) := by
    rw [← hO]; exact hok.arrive hss hidle hn hkey hpoll (hok.obsGateAt_of_view hgate)
  have hget : ∀ t, ((k.setBar o').upd i
      { th with status := .blocked (.bar (.phase b o.phase c)) }).get t =
      if t = i then some { th with status := .blocked (.bar (.phase b o.phase c)) } else k.get t :=
    Cfg.get_upd_status (k := k.setBar _) hth _
  have hbar : ∀ b', ((k.setBar o').upd i
      { th with status := .blocked (.bar (.phase b o.phase c)) }).bar? b' =
      if b' = b then some o' else k.bar? b' := fun b' => by
    rw [Cfg.bar?_of_bars (Cfg.upd_bars _ _ _)]; exact Cfg.bar?_setBar_of ho hid b'
  have hs₁ : (bg.issue b (π.issues o.phase s₁) i (o.phase + 1)).slot b s₁ =
      some (.idle i o.phase) := by
    simp [BarGhost.issue, π.issues_lt hss, hidle]
  have hsl : ∀ b' s', ((bg.issue b (π.issues o.phase s₁) i (o.phase + 1)).setSlot b s₁
      (some (.wait i o.phase))).slot b' s' =
      if b' = b ∧ s' = s₁ then some (.wait i o.phase) else
      if b' = b ∧ π.issues o.phase s₁ s' = true then some (.idle i (o.phase + 1)) else
      bg.slot b' s' := fun b' s' => rfl
  refine ⟨.of_six hmc hmo ⟨hho.upd hth hget rfl rfl, ?_, ?_, ?_, ?_, ?_⟩, fun j hj => ?_, ?_⟩
  · refine hbo.moveIssue (X := π.issues o.phase s₁) (m := o.phase + 1) hth hget rfl hbar
      (fun o'' ho'' => ?_) (Cfg.setBar_ids _ _) hbp ho hok'
      (fun t ht => .inl (by rw [← hO, Bar.settle_exited] at ht; exact ht))
      ⟨_, hidle, rfl⟩ (fun sg' e => by cases e; rfl) hX
      (fun b'' n' h => by rw [hst] at h; cases h)
      (fun b'' n' => ⟨fun h => by cases h; exact ⟨rfl, rfl⟩,
        fun ⟨e1, e2⟩ => by cases e2; subst e1; rfl⟩)
      (fun n' e b' s' m π' hne hs' hb' hm => ?_) (fun n' e b' s' m π' hne hs' hb' hm => ?_)
      ⟨(fun _ h => by cases h), (fun _ _ h => by cases h)⟩
    · rcases Cfg.mem_setBar (by simpa using ho'') with h | h
      · exact .inl h
      · exact .inr (h.trans hid)
    · cases e
      simp only [BarGhost.issue] at hs'
      by_cases e2 : b' = b ∧ π.issues o.phase s₁ s' = true
      · rw [ite_eq_left e2] at hs'; cases hs'
        obtain ⟨rfl, e3⟩ := e2
        rw [hbp] at hb'; cases hb'
        obtain ⟨-, c', hc', -⟩ := π.issues_iff.1 e3
        exact π.rights_level (by omega) o.phase hm
      · rw [ite_eq_right e2] at hs'
        have := hlv b' s' π' m hne
          (by rw [BarGhost.view_of hb' hs']; simp [BarSlot.who, BarSlot.entry])
          (by rw [BarProtocol.nextAt_of_lt (by omega)]; exact hm)
        rwa [BarProtocol.nextAt_of_lt (by omega)] at this
    · cases e
      have := hlv b' s' π' (π'.phases + 2 + m) hne
        (by rw [BarGhost.view_of hb' hs']; simp [BarSlot.who, BarSlot.entry])
        (by rw [BarProtocol.nextAt_pend]; exact hm)
      rwa [BarProtocol.nextAt_pend] at this
  · exact hmo.frame rfl
      (fun t ht => by
        rw [Cfg.has_iff] at ht ⊢; obtain ⟨u, hu⟩ := ht; rw [hget t]
        by_cases hti : t = i
        · subst hti
          exact ⟨{ th with status := .blocked (.bar (.phase b o.phase c)) }, by simp⟩
        · exact ⟨u, by simp [hti, hu]⟩)
      (fun t => by
        unfold Cfg.kidsOf; rw [hget t]
        by_cases hti : t = i
        · subst hti; simp [hth]
        · simp [hti])
      (fun t => by
        unfold Cfg.rdvWait; rw [hget t]
        by_cases ht : t = i
        · subst ht; simp [hth, hst, Status.rdvWait]
        · simp [ht])
      (fun r t u q π' hp hsl hah => by
        by_cases hu : u = i
        · subst hu
          exact ⟨{ th with status := .blocked (.bar (.phase b o.phase c)) }, by rw [hget u]; simp,
            fun v e => (by cases e), fun _ _ e => (by cases e)⟩
        · rw [hget u]; simp only [hu, ↓reduceIte]; exact hmo.active r t u q π' hp hsl hah)
  · intro t th₁ ht
    rw [hget t] at ht
    by_cases hti : t = i
    · subst hti; simp at ht; subst ht; exact hko t th hth
    · simp only [hti, ↓reduceIte] at ht; exact hko t th₁ ht
  · refine ⟨fun b' s t n' π₁ r t' q π' hs' hp hs'' hp' => ?_,
      fun r t j v π₁ b' s n' π' hs' hp hs'' hp' hn' => ?_,
      fun r t j v π₁ b' s n' π' hs' hp hs'' hp' hn' => ?_⟩
    · dsimp only at hs' hp hs'' hp'
      rw [hsl] at hs'
      by_cases e1 : b' = b ∧ s = s₁
      · rw [ite_eq_left e1] at hs'; cases hs'
        obtain ⟨rfl, rfl⟩ := e1
        change bg.protocol b' = some π₁ at hp
        rw [hbp] at hp; cases hp
        refine hcross _ _ o.phase (by
          show bg.mview i b' s = _
          rw [hMV, BarGhost.view_of hbp hidle]; simp [BarSlot.who, BarSlot.entry]) hn r t' π' q ?_
        show rg.view i r t' = _
        simp only [RdvGhost.view, hp', hs'']
        simp [RSlot.who, RSlot.pos]
      · rw [ite_eq_right e1] at hs'
        by_cases e2 : b' = b ∧ π.issues o.phase s₁ s = true
        · rw [ite_eq_left e2] at hs'; cases hs'
        · rw [ite_eq_right e2] at hs'
          exact hco.bar b' s t n' π₁ r t' q π' hs' hp hs'' hp'
    · dsimp only at hs' hp hs'' hp'
      rw [hsl] at hs''
      by_cases e1 : b' = b ∧ s = s₁
      · rw [ite_eq_left e1] at hs''; cases hs''
      · rw [ite_eq_right e1] at hs''
        by_cases e2 : b' = b ∧ π.issues o.phase s₁ s = true
        · rw [ite_eq_left e2] at hs''; cases hs''
          obtain ⟨m, -, hw⟩ := hmo.slot_waits r i j v hs'
          rw [hirw] at hw; cases hw
        · rw [ite_eq_right e2] at hs''
          exact hco.rdv r t j v π₁ b' s n' π' hs' hp hs'' hp' hn'
    · dsimp only at hs' hp hs'' hp'
      rw [hsl] at hs''
      split at hs''
      · cases hs''
      · split at hs''
        · cases hs''
        · exact hco.rdv_pend r t j v π₁ b' s n' π' hs' hp hs'' hp' hn'
  · refine hcy.arrival (o' := o') hbp ho hok (by rw [hslot]; exact hok') hn ?_ rfl rfl rfl
      (fun b' s' hb' => by rw [BarGhost.setSlot_slot_ne _ hb', BarGhost.issue_slot_ne _ hb'])
      (fun s hs => ?_) hbar (fun s hs => ?_)
    · have := hok'.slot s₁ hss
      rw [BarProtocol.arriveSlots_lt hss, ite_eq_left rfl] at this
      simp only [slotOk] at this; omega
    · have h1 : s ≠ s₁ := by omega
      have h2 : π.issues o.phase s₁ s = false := by
        cases e : π.issues o.phase s₁ s
        · rfl
        · obtain ⟨-, c', hc', -, rfl⟩ := π.issues_iff.1 e
          have := π.rIdx_lt (o.phase + 1) hc'; omega
      simp [BarGhost.setSlot, BarGhost.issue, h1, h2]
    · rw [hslot, BarProtocol.arriveSlots_lt hs]
      by_cases e : s = s₁
      · subst e; exact .inr ⟨fun m => by simp [BarSlot.waitAt], hcar⟩
      · rw [ite_eq_right e]; exact .inl rfl
  · rw [view_setSlot_other (bg := bg.issue b (π.issues o.phase s₁) i (o.phase + 1)) hbp hs₁
      rfl (fun sg' e => by cases e; rfl) hj, BarGhost.issue_view_other (fun s hx => (hX s hx).2) hj]
  · funext b' s'
    rw [BarView.arriveSet_apply]
    simp only [BarGhost.view, BarGhost.setSlot, BarGhost.issue]
    by_cases hb' : b' = b
    · subst hb'
      rw [hbp]
      by_cases e1 : s' = s₁
      · subst e1; simp [BarSlot.who, BarSlot.entry]
      · by_cases e2 : π.issues o.phase s₁ s' = true
        · simp [e1, e2, BarSlot.who, BarSlot.entry]
        · simp [e1, e2]
    · simp [hb']

/-- **The pieces with one block swapped**: the holders in `B` read `κb`, the others `κ`. -/
def blockSet (B : List SHx) (κb κ : SHx → Res Blk Loc Cell Info) :
    SHx → Res Blk Loc Cell Info :=
  fun x => if x ∈ B then κb x else κ x

/-- **A barrier's holders are a block of the live holders**, the holders outside it belonging to
other barriers or to rendezvous. -/
theorem syncIds_block {g : SyncG X Blk Loc Cell Info} {k : Cfg σ μ E C R} {b : Tid} {o : Bar}
    (hok : SyncOkAll BarCarry.none g k) (ho : k.bar? b = some o) :
    ∃ P Q, syncIds g k = P ++ barHx g.2.1 k b ++ Q ∧ ∀ x ∈ P ++ Q, x.obj? ≠ some b := by
  obtain ⟨-, hbo, hmo, -, -, -⟩ := hok
  have hmem : b ∈ k.bars.map Bar.id := List.mem_map.2 ⟨o, Cfg.bar?_mem ho, Cfg.bar?_id ho⟩
  obtain ⟨L₁, L₂, hL⟩ := List.append_of_mem hmem
  have hnd := hbo.nodup
  rw [hL, List.nodup_append] at hnd
  have hb₁ : b ∉ L₁ := fun h => hnd.2.2 b h b (List.mem_cons_self ..) rfl
  have hb₂ : b ∉ L₂ := (List.nodup_cons.1 hnd.2.1).1
  refine ⟨L₁.flatMap (barHx g.2.1 k), L₂.flatMap (barHx g.2.1 k) ++
    g.2.2.1.ids.flatMap (rdvHx g.2.2.1), ?_, ?_⟩
  · unfold syncIds
    simp only [hbo.nodup, hmo.ids_nodup, and_self, ↓reduceIte]
    rw [hL]
    simp only [List.flatMap_append, List.flatMap_cons, List.append_assoc]
  · intro x hx e
    rcases List.mem_append.1 hx with h | h
    · obtain ⟨b', hb', hx'⟩ := List.mem_flatMap.1 h
      rw [obj?_of_mem_barHx hx'] at e; cases e; exact hb₁ hb'
    · rcases List.mem_append.1 h with h | h
      · obtain ⟨b', hb', hx'⟩ := List.mem_flatMap.1 h
        rw [obj?_of_mem_barHx hx'] at e; cases e; exact hb₂ hb'
      · obtain ⟨r, -, hx'⟩ := List.mem_flatMap.1 h
        obtain ⟨_, e'⟩ := mem_rdvHx hx'; subst e'; simp [SHx.obj?] at e

/-- **What a barrier move needs of the thread and the ghost state after it**: the move's
agreement at `g'`, the others' views kept, the thread's resource split into what it hands in `d`
and its assertion's part `ai` at its new status, and the resource the component holds after. -/
theorem sync_give_pinv (sp : PSpec p X (syncGhost X)) {po : POrc}
    {g g' : SyncG X Blk Loc Cell Info} {k k' : Cfg σ μ E C R} {i : Tid} {th : Thr σ μ E C R}
    {r : BarReq C} {l : List (Ev E M)} {rS cc h : Res Blk Loc Cell Info}
    {ρ : Tid → Res Blk Loc Cell Info} (hk : PInvXK sp po g k rS cc h ρ)
    (hth : k.get i = some th) (hst : th.status = .blocked (.bar r))
    (hb : k.barMove (ε := ε) i th r = some (.ret l (.ok (), k')))
    (hok' : SyncOkAll BarCarry.none g' k') (hix : g'.1.ix = g.1.ix)
    (hvo : ∀ j, j ≠ i → g'.view j = g.view j)
    {d ai : Res Blk Loc Cell Info} (hdai : Res.Join d ai (ρ i))
    (hW' : ∀ th' : Thr σ μ E C R, k'.get i = some th' →
      stOf (syncGhost X : PGhost X σ μ E C R Blk Loc Cell Info).Joins
        (syncGhost X : PGhost X σ μ E C R Blk Loc Cell Info).joined
        (syncGhost X : PGhost X σ μ E C R Blk Loc Cell Info).ReqA sp.Inv sp.Post sp.Wt i
        (g.1.ix i) (g'.view i) th'.status (po.thr i) (k.stateOf p th) th.hist ai) :
    ∃ h', Res.Join d h h' ∧ ∀ κ', SyncOk g' k' κ' → JoinAll κ' (syncIds g' k') h' →
      PInvXK sp po g' k' rS cc h' (setR ρ i ai) := by
  have hi := Cfg.mem_ids_of_get hth
  obtain ⟨bt, bb, w, hbt, hbh, -, -⟩ := hk.sum
  obtain ⟨O, hO, -⟩ := hbt.pick hi hk.ids.nodup
  obtain ⟨a, ha, -⟩ := Res.Join.assoc hO.comm hbh
  obtain ⟨h', hdh, hah'⟩ := Res.Join.assoc hdai.comm ha
  refine ⟨h', hdh, fun κ' hκ' hJ' => ?_⟩
  have hH : syncHeld g' k' h' := by
    rw [syncHeld_eq g' k' hok'.2.1.nodup hok'.2.2.1.ids_nodup]
    exact sepAll_of_joinAll hJ' hκ'.1
  exact PInvXK.exchange (K := syncGhost X) sp hk hth hst hb hok' hix hvo ha hah' hW' hH

/-- **A barrier move that hands what the thread gives to one holder** moves resources as
`Flow.give` says: the holder held nothing and holds what is handed in after, tagged with the
phase, and every other holder keeps its piece and its tag. -/
theorem sync_give_one (sp : PSpec p X (syncGhost X)) {po : POrc}
    {g g' : SyncG X Blk Loc Cell Info} {k k' : Cfg σ μ E C R} {i : Tid}
    {l : List (Ev E M)} {rS cc h : Res Blk Loc Cell Info}
    {ρ : Tid → Res Blk Loc Cell Info} {κ : SHx → Res Blk Loc Cell Info}
    (hκ : SyncOk g k κ) (hJ : JoinAll κ (syncIds g k) h)
    {d ai h' : Res Blk Loc Cell Info} (hdai : Res.Join d ai (ρ i)) (hdh : Res.Join d h h')
    (hP : ∀ κ', SyncOk g' k' κ' → JoinAll κ' (syncIds g' k') h' →
      PInvXK sp po g' k' rS cc h' (setR ρ i ai))
    (hids : syncIds g' k' = syncIds g k) {x₁ : SHx} {ph : Ph} (hm₁ : x₁ ∈ syncIds g k)
    (he₁ : κ x₁ = Res.emp) (hp₁ : syncPiece g' k' x₁ d)
    (hpc : ∀ x ∈ syncIds g k, x ≠ x₁ → syncPiece g' k' x = syncPiece g k x)
    (htg : ∀ x ∈ syncIds g k, x ≠ x₁ → syncTag g' k' x = syncTag g k x)
    (htg₁ : syncTag g' k' x₁ = some ph)
    (hdcond : d = Res.emp ∨ ∃ pe, (i, pe) ∈ l ∧ pe.SyncOf ph) :
    ∃ (g' : SyncG X Blk Loc Cell Info) (h' : Res Blk Loc Cell Info)
      (ρ' : Tid → Res Blk Loc Cell Info) (κ' : SHx → Res Blk Loc Cell Info),
      PInvXK sp po g' k' rS cc h' ρ' ∧ SyncOk g' k' κ' ∧ JoinAll κ' (syncIds g' k') h' ∧
      (∀ j, j ≠ i → ρ' j = ρ j) ∧
      (∀ hx, hx ∈ syncIds g k → hx ∉ syncIds g' k' → κ hx = Res.emp) ∧
      (∀ hx, hx ∈ syncIds g' k' → hx ∉ syncIds g k → κ' hx = Res.emp) ∧
      Flow (syncTag g k) (syncTag g' k') κ κ' (ρ i) (ρ' i) i l := by
  obtain ⟨O', hj1, hJO⟩ := hJ.pick hm₁ (syncIds_nodup _ _)
  rw [he₁, Res.Join.emp_left_iff] at hj1
  subst hj1
  have hJ₁ : JoinAll (setR κ x₁ d) (syncIds g k) h' := hJO.unpick hm₁ (syncIds_nodup _ _) hdh
  have hκ' : SyncOk g' k' (setR κ x₁ d) := by
    refine ⟨fun x hm => ?_, fun x hn => ?_⟩
    · rw [hids] at hm
      by_cases hx : x = x₁
      · subst hx; rw [setR_same]; exact hp₁
      · rw [setR_ne κ _ hx, hpc x hm hx]; exact hκ.1 x hm
    · have hne : x ≠ x₁ := fun e => hn (hids ▸ e ▸ hm₁)
      rw [setR_ne κ _ hne]; exact hκ.2 x (hids ▸ hn)
  refine ⟨g', h', setR ρ i ai, setR κ x₁ d, hP _ hκ' (hids ▸ hJ₁), hκ', hids ▸ hJ₁,
    fun j hj => setR_ne ρ _ hj, fun x hm hn' => absurd (hids ▸ hm) hn',
    fun x hm hn' => absurd (hids ▸ hm) hn', ?_⟩
  refine .give ph [x₁] d Res.emp d (by simp)
    (by rw [setR_same]; exact hdai.comm)
    ⟨Res.emp, by rw [he₁]; exact Res.Join.emp_left_iff.mpr rfl, rfl⟩
    ⟨Res.emp, by rw [setR_same]; exact (Res.Join.emp_left_iff.mpr rfl).comm, rfl⟩
    (Res.Join.emp_left_iff.mpr rfl)
    (fun x hx' => by
      have hne : x ≠ x₁ := fun e => hx' (e ▸ List.mem_singleton_self _)
      by_cases hm : x ∈ syncIds g k
      · exact .inl ⟨setR_ne κ _ hne, htg x hm hne⟩
      · exact .inr ⟨hκ.2 x hm, by rw [setR_ne κ _ hne]; exact hκ.2 x hm⟩)
    (fun x hx' => .inl (by rw [List.mem_singleton] at hx'; subst hx'; exact he₁))
    (fun x hx' => .inr (by rw [List.mem_singleton] at hx'; subst hx'; exact htg₁))
    hdcond

/-- **A barrier move that hands what the thread gives to the whole barrier** moves resources as
`Flow.give` says, with the barrier's holders as the block: what the thread hands in and what the
holders held turn into what they hold after (`hmove`), every holder of the block holding nothing
or tagged with the phase before and after, and the holders of the other objects keeping their
pieces and tags. -/
theorem sync_give_block (sp : PSpec p X (syncGhost X)) {po : POrc}
    {g g' : SyncG X Blk Loc Cell Info} {k k' : Cfg σ μ E C R} {i : Tid}
    {l : List (Ev E M)} {rS cc h : Res Blk Loc Cell Info}
    {ρ : Tid → Res Blk Loc Cell Info} {κ : SHx → Res Blk Loc Cell Info}
    (hok : SyncOkAll BarCarry.none g k) (hκ : SyncOk g k κ) (hJ : JoinAll κ (syncIds g k) h)
    {d ai h' : Res Blk Loc Cell Info} (hdai : Res.Join d ai (ρ i)) (hdh : Res.Join d h h')
    (hP : ∀ κ', SyncOk g' k' κ' → JoinAll κ' (syncIds g' k') h' →
      PInvXK sp po g' k' rS cc h' (setR ρ i ai))
    (hids : syncIds g' k' = syncIds g k) {b : Tid} {o : Bar} {ph : Ph}
    (ho : k.bar? b = some o)
    (hpc : ∀ x ∈ syncIds g k, x.obj? ≠ some b → syncPiece g' k' x = syncPiece g k x)
    (htg : ∀ x, x.obj? ≠ some b → syncTag g' k' x = syncTag g k x)
    {D : MProp Blk Loc Cell Info} (hD : D d)
    (hmove : ∀ r, (D ∗ sepAll (barHx g.2.1 k b) (syncPiece g k)) r →
      sepAll (barHx g.2.1 k b) (syncPiece g' k') r)
    (hT : ∀ x ∈ barHx g.2.1 k b, κ x = Res.emp ∨ syncTag g k x = some ph)
    (hT' : ∀ x ∈ barHx g.2.1 k b, syncTag g' k' x = some ph ∨
      ∀ r, syncPiece g' k' x r → r = Res.emp)
    (hdcond : d = Res.emp ∨ ∃ pe, (i, pe) ∈ l ∧ pe.SyncOf ph) :
    ∃ (g' : SyncG X Blk Loc Cell Info) (h' : Res Blk Loc Cell Info)
      (ρ' : Tid → Res Blk Loc Cell Info) (κ' : SHx → Res Blk Loc Cell Info),
      PInvXK sp po g' k' rS cc h' ρ' ∧ SyncOk g' k' κ' ∧ JoinAll κ' (syncIds g' k') h' ∧
      (∀ j, j ≠ i → ρ' j = ρ j) ∧
      (∀ hx, hx ∈ syncIds g k → hx ∉ syncIds g' k' → κ hx = Res.emp) ∧
      (∀ hx, hx ∈ syncIds g' k' → hx ∉ syncIds g k → κ' hx = Res.emp) ∧
      Flow (syncTag g k) (syncTag g' k') κ κ' (ρ i) (ρ' i) i l := by
  obtain ⟨P, Q, hPQ, hdisj⟩ := syncIds_block hok ho
  have hnd := syncIds_nodup g k
  rw [hPQ] at hnd
  have hTn : (barHx g.2.1 k b).Nodup := (List.nodup_append.1 (List.nodup_append.1 hnd).1).2.1
  have hin : ∀ x ∈ barHx g.2.1 k b, x ∈ syncIds g k := fun x hx => by
    rw [hPQ]; exact List.mem_append_left _ (List.mem_append_right _ hx)
  have hout : ∀ x ∈ syncIds g k, x ∉ barHx g.2.1 k b → x.obj? ≠ some b := by
    intro x hx hn
    rw [hPQ] at hx
    rcases List.mem_append.1 hx with h1 | h1
    · rcases List.mem_append.1 h1 with h2 | h2
      · exact hdisj x (List.mem_append_left _ h2)
      · exact absurd h2 hn
    · exact hdisj x (List.mem_append_right _ h1)
  have hJ0 := hJ
  rw [hPQ] at hJ0
  obtain ⟨sPT, sQ, hPT, hQ, hj1⟩ := JoinAll.append_iff.1 hJ0
  obtain ⟨sP, S, hPs, hS, hj2⟩ := JoinAll.append_iff.1 hPT
  obtain ⟨y₀, hdx, hxQ⟩ := Res.Join.assoc' hj1 hdh
  obtain ⟨S', hdS, hS'P⟩ := Res.Join.assoc' hj2.comm hdx
  have hsep : sepAll (barHx g.2.1 k b) (syncPiece g' k') S' :=
    hmove S' ⟨d, S, hdS, hD, sepAll_of_joinAll hS fun x hx => hκ.1 x (hin x hx)⟩
  obtain ⟨κb, hκb, hAb⟩ := joinAll_of_sepAll hTn hsep
  generalize hdef : blockSet (barHx g.2.1 k b) κb κ = κ'
  have hin' : ∀ x ∈ barHx g.2.1 k b, κ' x = κb x := fun x hx => by
    rw [← hdef]; simp [blockSet, hx]
  have hout' : ∀ x, x ∉ barHx g.2.1 k b → κ' x = κ x := fun x hx => by
    rw [← hdef]; simp [blockSet, hx]
  have hS' : JoinAll κ' (barHx g.2.1 k b) S' :=
    JoinAll.congr (fun x hx => (hin' x hx).symm) hκb
  have hJ' : JoinAll κ' (syncIds g' k') h' := by
    rw [hids, hPQ]
    refine JoinAll.append_iff.2
      ⟨y₀, sQ, JoinAll.append_iff.2 ⟨sP, S', ?_, hS', hS'P.comm⟩, ?_, hxQ⟩
    · exact JoinAll.congr (fun y hy => (hout' y fun hb =>
        hdisj y (List.mem_append_left _ hy) (obj?_of_mem_barHx hb)).symm) hPs
    · exact JoinAll.congr (fun y hy => (hout' y fun hb =>
        hdisj y (List.mem_append_right _ hy) (obj?_of_mem_barHx hb)).symm) hQ
  have hκ' : SyncOk g' k' κ' := by
    refine ⟨fun y hm => ?_, fun y hn => ?_⟩
    · rw [hids] at hm
      by_cases hy : y ∈ barHx g.2.1 k b
      · rw [hin' y hy]; exact hAb y hy
      · rw [hout' y hy, hpc y hm (hout y hm hy)]; exact hκ.1 y hm
    · have hn' : y ∉ syncIds g k := hids ▸ hn
      rw [hout' y (fun hy => hn' (hin y hy))]; exact hκ.2 y hn'
  refine ⟨g', h', setR ρ i ai, κ', hP _ hκ' hJ', hκ', hJ',
    fun j hj => setR_ne ρ _ hj, fun y hm hn' => absurd (hids ▸ hm) hn',
    fun y hm hn' => absurd (hids ▸ hm) hn', ?_⟩
  refine .give ph (barHx g.2.1 k b) d S S' hTn (by rw [setR_same]; exact hdai.comm) hS hS'
    hdS.comm (fun y hy => ?_) hT (fun y hy => ?_) hdcond
  · by_cases hob : y.obj? = some b
    · have hn : y ∉ syncIds g k := fun hm => hout y hm hy hob
      exact .inr ⟨hκ.2 y hn, by rw [hout' y hy]; exact hκ.2 y hn⟩
    · exact .inl ⟨hout' y hy, htg y hob⟩
  · rcases hT' y hy with h1 | h1
    · exact .inr h1
    · exact .inl (by rw [hin' y hy]; exact h1 _ (hAb y hy))

/-- Setting barrier `b`'s slot `s` leaves its other slots. -/
theorem setSlot_same_ne {bg : BarGhost Blk Loc Cell Info} {b : Tid} {s s' : Nat}
    {v : Option BarSlot} (h : s' ≠ s) : (bg.setSlot b s v).slot b s' = bg.slot b s' := by
  show (if b = b ∧ s' = s then v else bg.slot b s') = _
  simp [h]

/-- Setting barrier `b`'s slot `s` sets it. -/
theorem setSlot_same {bg : BarGhost Blk Loc Cell Info} {b : Tid} {s : Nat}
    {v : Option BarSlot} : (bg.setSlot b s v).slot b s = v := by
  show (if b = b ∧ s = s then v else bg.slot b s) = _
  simp

/-- A right of the next phase is not a right of the phase. -/
theorem rIdx_succ_ne (π : BarProtocol Blk Loc Cell Info) {m c c' : Nat} (hc : c < π.rights)
    (hc' : c' < π.rights) : π.rIdx (m + 1) c ≠ π.rIdx m c' := by
  unfold BarProtocol.rIdx
  rcases Nat.mod_two_eq_zero_or_one m with h | h
  · have h' : (m + 1) % 2 = 1 := by omega
    rw [h, h']; omega
  · have h' : (m + 1) % 2 = 0 := by omega
    rw [h, h']; omega

/-- **A right of the next phase holds nothing once its owner waits or is pending at the phase
and the phase completes**: a waiting owner's has been issued, or the phases are over; a pending
owner's is lent to its slot (`BarProtocol.lent`). -/
theorem heldR_next_emp (π : BarProtocol Blk Loc Cell Info) {o o' : Bar}
    (hph1 : o'.phase = o.phase + 1) {sl : Nat → Option BarSlot} {u : Tid} {c : Nat}
    (hx : sl (π.owner c) = some (.wait u o.phase) ∨ sl (π.owner c) = some (.pend u o.phase))
    (hnext : sl (π.owner c) = some (.wait u o.phase) →
      sl (π.rIdx (o.phase + 1) c) = π.nextRight o (sl (π.owner c))) :
    (if π.lent o' sl c then emp else π.heldR o' (sl (π.rIdx o'.phase c)) c) = emp := by
  rcases hx with hw | hp
  · rw [π.lent_of_not_pend (by rw [hw]; intro t n e; cases e), hph1, hnext hw, hw]
    by_cases hn : o.phase + 1 < π.phases
    · simp [BarProtocol.nextRight, BarProtocol.heldR, hn]
    · simp [BarProtocol.nextRight, BarProtocol.heldR, hn, hph1]
  · rw [π.lent_of_pend hp, hph1]; simp

/-- **A barrier's holders**, with their bounds. -/
theorem mem_barHx_lt {bg : BarGhost Blk Loc Cell Info} {k : Cfg σ μ E C R} {b : Tid}
    {π : BarProtocol Blk Loc Cell Info} {o : Bar} (hbp : bg.protocol b = some π)
    (ho : k.bar? b = some o) {x : SHx} (hx : x ∈ barHx bg k b) :
    (∃ s, s < π.slots ∧ x = .bar b s) ∨ ∃ c, c < π.rights ∧ x = .right b c := by
  simp only [barHx, hbp, ho] at hx
  rcases List.mem_append.1 hx with h | h
  · obtain ⟨s, hs, rfl⟩ := List.mem_map.1 h; exact .inl ⟨s, List.mem_range.1 hs, rfl⟩
  · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 h; exact .inr ⟨c, List.mem_range.1 hc, rfl⟩

/-- **A holder of another object keeps its piece and its tag** when only barrier `b`'s object and
slots change. -/
theorem piece_other {g g' : SyncG X Blk Loc Cell Info} {k k' : Cfg σ μ E C R} {b : Tid}
    (hp : ∀ b', g'.2.1.protocol b' = g.2.1.protocol b') (hrg : g'.2.2.1 = g.2.2.1)
    (hbar : ∀ b', b' ≠ b → k'.bar? b' = k.bar? b')
    (hsl : ∀ b', b' ≠ b → g'.2.1.slot b' = g.2.1.slot b') {x : SHx} (hx : x.obj? ≠ some b) :
    syncPiece g' k' x = syncPiece g k x ∧ syncTag g' k' x = syncTag g k x := by
  cases x with
  | bar b' s =>
    have hb' : b' ≠ b := fun e => hx (by rw [e]; rfl)
    simp only [syncPiece, syncTag, hp b', hbar b' hb', hsl b' hb', and_self]
  | right b' c =>
    have hb' : b' ≠ b := fun e => hx (by rw [e]; rfl)
    simp only [syncPiece, syncTag, hp b', hbar b' hb', hsl b' hb', and_self]
  | rdv r t =>
    obtain ⟨_, _, rg', _⟩ := g'
    obtain ⟨_, _, rg, _⟩ := g
    dsimp only at hrg; subst hrg; exact ⟨rfl, rfl⟩

/-- **A slot of barrier `b` keeps its piece and its tag** when its state and the phase stay. -/
theorem piece_bar_eq {g g' : SyncG X Blk Loc Cell Info} {k k' : Cfg σ μ E C R} {b : Tid}
    {π : BarProtocol Blk Loc Cell Info} {o o' : Bar} (hp : g.2.1.protocol b = some π)
    (hp' : g'.2.1.protocol b = some π) (ho : k.bar? b = some o) (ho' : k'.bar? b = some o')
    (hph : o'.phase = o.phase) {s : Nat} (hs : g'.2.1.slot b s = g.2.1.slot b s) :
    syncPiece g' k' (.bar b s) = syncPiece g k (.bar b s) ∧
      syncTag g' k' (.bar b s) = syncTag g k (.bar b s) := by
  constructor
  · simp only [syncPiece]; rw [hp, hp', ho, ho']; dsimp only; rw [hs, held_phase hph]
  · simp only [syncTag, hs]

/-- **A right of barrier `b` keeps its piece and its tag** when its entry and the phase stay. -/
theorem piece_right_eq {g g' : SyncG X Blk Loc Cell Info} {k k' : Cfg σ μ E C R} {b : Tid}
    {π : BarProtocol Blk Loc Cell Info} {o o' : Bar} (hp : g.2.1.protocol b = some π)
    (hp' : g'.2.1.protocol b = some π) (ho : k.bar? b = some o) (ho' : k'.bar? b = some o')
    (hph : o'.phase = o.phase) {c : Nat}
    (hs : g'.2.1.slot b (π.rIdx o.phase c) = g.2.1.slot b (π.rIdx o.phase c))
    (hl : π.lent o' (g'.2.1.slot b) c = π.lent o (g.2.1.slot b) c) :
    syncPiece g' k' (.right b c) = syncPiece g k (.right b c) ∧
      syncTag g' k' (.right b c) = syncTag g k (.right b c) := by
  constructor
  · simp only [syncPiece]; rw [hp, hp', ho, ho']; dsimp only
    rw [hl, hph, hs, heldR_phase hph]
  · simp only [syncTag]; rw [hp, hp', ho, ho']; dsimp only; rw [hph, hs]

/-- **A right of the open phase holds nothing or is tagged with the phase.** -/
theorem right_before {g : SyncG X Blk Loc Cell Info} {k : Cfg σ μ E C R}
    {κ : SHx → Res Blk Loc Cell Info} {b : Tid} {π : BarProtocol Blk Loc Cell Info} {o : Bar}
    (hκ : SyncOk g k κ) (hbp : g.2.1.protocol b = some π) (ho : k.bar? b = some o) (c : Nat) :
    κ (.right b c) = Res.emp ∨ syncTag g k (.right b c) = some (.bar b o.phase) := by
  by_cases hm : SHx.right b c ∈ syncIds g k
  · have hp := hκ.1 _ hm
    simp only [syncPiece] at hp
    rw [hbp, ho] at hp
    dsimp only at hp
    by_cases hl : π.lent o (g.2.1.slot b) c = true
    · simp only [hl, ↓reduceIte] at hp; exact .inl hp
    simp only [hl, Bool.false_eq_true, ↓reduceIte] at hp
    cases e : g.2.1.slot b (π.rIdx o.phase c) with
    | some sg => rw [e] at hp; exact .inl hp
    | none =>
      by_cases hph : o.phase < π.phases
      · refine .inr ?_
        simp only [syncTag]; rw [hbp, ho]; dsimp only; rw [e]; simp [hph]
      · rw [e] at hp; simp only [BarProtocol.heldR, hph, ↓reduceIte] at hp; exact .inl hp
  · exact .inl (hκ.2 _ hm)

/-- **A completion moves resources as `Flow.give` says**: the thread spends a completion right of
the open phase that it holds and hands in the right's `give` (nothing for a completion that
synchronises with nothing). If the phase stays open, the right, which held nothing, holds it,
tagged with the phase; if the completion completes the phase, every slot waits at it and every
right of it is spent, and the barrier's holders hold the slots' `post`s instead
(`BarOk.held_spend`). The other holders keep their pieces and tags, and the live holders stay. -/
theorem sync_move_spend (sp : PSpec p X (syncGhost X)) {po : POrc}
    {g : SyncG X Blk Loc Cell Info} {k k' : Cfg σ μ E C R} {i : Tid} {th : Thr σ μ E C R}
    {b : Tid} {key : BKey} {c : C} {opt : ArrOpt} {l : List (Ev E M)}
    {rS cc h : Res Blk Loc Cell Info} {ρ : Tid → Res Blk Loc Cell Info}
    {κ : SHx → Res Blk Loc Cell Info} (hk : PInvXK sp po g k rS cc h ρ) (hκ : SyncOk g k κ)
    (hJ : JoinAll κ (syncIds g k) h) (hth : k.get i = some th)
    (hst : th.status = .blocked (.bar (.arrive b key c opt))) (harv : opt.arrives = false)
    (hb : k.barMove (ε := ε) i th (.arrive b key c opt) = some (.ret l (.ok (), k'))) :
    ∃ (g' : SyncG X Blk Loc Cell Info) (h' : Res Blk Loc Cell Info)
      (ρ' : Tid → Res Blk Loc Cell Info) (κ' : SHx → Res Blk Loc Cell Info),
      PInvXK sp po g' k' rS cc h' ρ' ∧ SyncOk g' k' κ' ∧ JoinAll κ' (syncIds g' k') h' ∧
      (∀ j, j ≠ i → ρ' j = ρ j) ∧
      (∀ hx, hx ∈ syncIds g k → hx ∉ syncIds g' k' → κ hx = Res.emp) ∧
      (∀ hx, hx ∈ syncIds g' k' → hx ∉ syncIds g k → κ' hx = Res.emp) ∧
      Flow (syncTag g k) (syncTag g' k') κ κ' (ρ i) (ρ' i) i l := by
  have hok0 := hk.ok
  obtain ⟨g₀, bg, rg, kd⟩ := g
  have hMV : bg.mview = bg.view := SyncOkAll.mview_eq hk.ok
  have hi := Cfg.mem_ids_of_get hth
  have hthj : th.joined = false := joined_false hk.jd hth (by rw [hst]; intro r h; cases h)
  have hA0 := hk.ta i hi
  rw [threadAssn_of hth hthj, hst] at hA0
  rw [SyncOkAll.ghost_view hk.ok] at hA0
  obtain ⟨-, hA1⟩ := hA0
  simp only [barRequestAssn, harv] at hA1
  obtain ⟨hopt, cr, π, n, hv, hcr, htx, -, d, ai, hdai, hd, hai⟩ := hA1
  change bg.view i b (π.rIdx n cr) = some (π, n) at hv
  have hopt' : opt = { kd := opt.kd, tx := opt.tx, wait := false, arrives := false,
                       txBound := opt.txBound } := hopt
  generalize opt.kd = dk at hopt'
  generalize opt.tx = tx at hopt'
  generalize opt.txBound = tb at hopt'
  subst hopt'
  have hb₀ := hb
  simp only [Cfg.barMove] at hb
  cases ho : k.bar? b with
  | none => simp [ho] at hb
  | some o =>
  simp only [ho] at hb
  cases harr : o.arrive i { key, tx, arrives := false, txBound := tb } with
  | error why => simp [harr] at hb
  | ok o' =>
  simp only [harr, Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at hb
  obtain ⟨rfl, -, rfl⟩ := hb
  obtain ⟨hho, hbo, hmo, hko, hco, hcy, hmc⟩ := hok0
  obtain ⟨hbp, sg, hsl, hwho, hph⟩ := BarGhost.view_eq_some hv
  obtain ⟨o₀, ho₀, hok⟩ := hbo.object b π hbp
  rw [ho] at ho₀; cases ho₀
  obtain ⟨c', t, -, ⟨e1, e2, -⟩ | ⟨-, e2, -, e3⟩⟩ :=
    hok.right_entry hsl (π.slots_le_rIdx n cr) (π.rIdx_lt n hcr)
  rotate_left
  · subst e2; simp only [BarSlot.who] at hwho; rw [hwho] at e3
    have := hbo.slot_waits b _ i o.phase e3
    rw [Cfg.barWait_of_get hth, hst] at this; cases this
  subst e2
  simp only [BarSlot.who, BarSlot.entry] at hwho hph; subst hph
  have hright : bg.slot b (π.rIdx o.phase cr) = some (.idle i o.phase) := by rw [hsl, hwho]
  clear e1
  change tx = -(π.down o.phase cr : Int) at htx
  subst htx
  have hid : o'.id = b := by rw [Bar.arrive_id harr]; exact Cfg.bar?_id ho
  have hgone : i ∉ o.exited := fun hm => hok.gone i hm _ _ (π.rIdx_lt _ hcr) hright rfl
  have ho' : o' = ({ o with tx := o.tx + -(π.down o.phase cr : Int) } : Bar).settle := by
    have hfr : (o.freed = true) = False := by simp [hok.unfreed]
    rw [Bar.arrive_of_not rfl] at harr
    simp only [hfr, hgone, ↓reduceIte] at harr
    split at harr
    · cases harr
    · cases harr; rfl
  have hphs : o.phase < π.phases := by
    rcases Nat.lt_or_ge o.phase π.phases with hlt | hge
    · exact hlt
    · rw [hok.rights_over hge cr hcr] at hright; cases hright
  have hafter : ∀ a : ArrOpt, a.wait = false →
      a.after (μ := μ) (R := R) b o.phase c = .run c :=
    fun a ha => by simp [ArrOpt.after, ha]
  rw [hafter _ rfl] at hb₀ ⊢
  have hok' : BarOk π o' (fun s' => if s' = π.rIdx o.phase cr then none else bg.slot b s') := by
    rw [ho']; exact hok.spend hcr hright
  have hget : ∀ u, ((k.setBar o').upd i { th with status := .run c }).get u =
      if u = i then some { th with status := .run c } else k.get u :=
    Cfg.get_upd_status (k := k.setBar _) hth _
  have hbar : ∀ b', ((k.setBar o').upd i { th with status := .run c }).bar? b' =
      if b' = b then some o' else k.bar? b' := fun b' => by
    rw [Cfg.bar?_of_bars (Cfg.upd_bars _ _ _)]; exact Cfg.bar?_setBar_of ho hid b'
  have hviewi := BarGhost.setSlot_view bg hbp (s := π.rIdx o.phase cr) none i
  simp only [Option.bind_none] at hviewi
  have hbo' : BarsOk (bg.setSlot b (π.rIdx o.phase cr) none)
      ((k.setBar o').upd i { th with status := .run c }) := by
    refine hbo.move hth hget rfl hbar (fun o'' ho'' => ?_) (Cfg.setBar_ids _ _) hbp ho hok'
      (fun u hu => .inl (by rw [ho', Bar.settle_exited] at hu; exact hu))
      ⟨_, hright, rfl⟩ (fun sg' e => by cases e)
      (fun b'' n' h => by rw [hst] at h; cases h)
      (fun b'' n' => ⟨(fun h => by cases h), (fun ⟨_, e⟩ => by cases e)⟩)
      (fun n' e => by cases e) (fun n' e => by cases e)
      ⟨(fun _ h => by cases h), (fun _ _ h => by cases h)⟩
    rcases Cfg.mem_setBar (by simpa using ho'') with h | h
    · exact .inl h
    · exact .inr (h.trans hid)
  have hmo' : MeetsOk rg ((k.setBar o').upd i { th with status := .run c }) :=
    hmo.frame rfl
      (fun t ht => by
        rw [Cfg.has_iff] at ht ⊢; obtain ⟨u, hu⟩ := ht; rw [hget t]
        by_cases hti : t = i
        · subst hti; exact ⟨{ th with status := .run c }, by simp⟩
        · exact ⟨u, by simp [hti, hu]⟩)
      (fun t => by
        unfold Cfg.kidsOf; rw [hget t]
        by_cases hti : t = i
        · subst hti; simp [hth]
        · simp [hti])
      (fun t => by
        unfold Cfg.rdvWait; rw [hget t]
        by_cases ht : t = i
        · subst ht; simp [hth, hst, Status.rdvWait]
        · simp [ht])
      (fun r t u q π' hp hsl hah => by
        by_cases hu : u = i
        · subst hu
          exact ⟨{ th with status := .run c }, by rw [hget u]; simp, fun v e => (by cases e),
            fun _ _ e => (by cases e)⟩
        · rw [hget u]; simp only [hu, ↓reduceIte]; exact hmo.active r t u q π' hp hsl hah)
  have hko' : KidsOk kd ((k.setBar o').upd i { th with status := .run c }) := fun t th₁ ht => by
    rw [hget t] at ht
    by_cases hti : t = i
    · subst hti; simp at ht; subst ht; exact hko t th hth
    · simp only [hti, ↓reduceIte] at ht; exact hko t th₁ ht
  have hco' : CrossOk (bg.setSlot b (π.rIdx o.phase cr) none) rg := by
    refine ⟨fun b' s t n' π₁ r t' q π' hs' hp hs'' hp' => ?_,
      fun r t j v π₁ b' s n' π' hs' hp hs'' hp' hn' => ?_,
      fun r t j v π₁ b' s n' π' hs' hp hs'' hp' hn' => ?_⟩
    · simp only [BarGhost.setSlot] at hs' hp
      split at hs'
      · cases hs'
      · exact hco.bar b' s t n' π₁ r t' q π' hs' hp hs'' hp'
    · simp only [BarGhost.setSlot] at hs'' hp'
      split at hs''
      · cases hs''
      · exact hco.rdv r t j v π₁ b' s n' π' hs' hp hs'' hp' hn'
    · simp only [BarGhost.setSlot] at hs'' hp'
      split at hs''
      all_goals first
        | (cases hs''; done)
        | exact hco.rdv_pend r t j v π₁ b' s n' π' hs' hp hs'' hp' hn'
        | (cases hs''
           obtain ⟨m, -, hw⟩ := hmo.slot_waits r i j v hs'
           simp [Cfg.rdvWait, hth, hst, Status.rdvWait] at hw)
  have hsl' : (bg.setSlot b (π.rIdx o.phase cr) none).slot b =
      fun s' => if s' = π.rIdx o.phase cr then none else bg.slot b s' :=
    funext fun s' => by simp [BarGhost.setSlot]
  have hcy' : CarryOk BarCarry.none (bg.setSlot b (π.rIdx o.phase cr) none)
      ((k.setBar o').upd i { th with status := .run c }) := by
    refine hcy.arrival (o' := o') hbp ho hok (by rw [hsl']; exact hok') hphs
      (by rw [ho']; exact Bar.settle_phase _) rfl rfl rfl
      (fun b' s' hb' => by rw [BarGhost.setSlot_slot_ne _ hb']) (fun s hs => ?_) hbar
      (fun s hs => .inl ?_)
    · have : s ≠ π.rIdx o.phase cr := by have := π.rIdx_lt o.phase hcr; omega
      rw [hsl']; simp [this]
    · have : s ≠ π.rIdx o.phase cr := by have := π.slots_le_rIdx o.phase cr; omega
      rw [hsl']; simp [this]
  have hokA : SyncOkAll BarCarry.none (g₀, bg.setSlot b (π.rIdx o.phase cr) none, rg, kd)
      ((k.setBar o').upd i { th with status := .run c }) :=
    .of_six hmc hmo ⟨hho.upd hth hget rfl rfl, hbo', hmo', hko', hco', hcy'⟩
  obtain ⟨h', hdh, hP⟩ := sync_give_pinv sp hk hth hst hb₀ hokA rfl
    (fun j hj => by
      simp only [SyncG.view, hMV, hokA.bar_mview]
      rw [view_setSlot_other hbp hright rfl (fun sg' e => by cases e) hj])
    hdai (fun th' hth' => by
      rw [hget i] at hth'; simp only [ite_true, Option.some.injEq] at hth'; subst hth'
      show sp.Inv i (g₀.ix i)
        (SyncG.view (g₀, bg.setSlot b (π.rIdx o.phase cr) none, rg, kd) i)
        c (po.thr i) (k.stateOf p th) th.hist ai
      simp only [SyncG.view, hokA.bar_mview]; rw [hviewi]; exact hai)
  have hbids : ((k.setBar o').upd i { th with status := .run c }).bars.map Bar.id =
      k.bars.map Bar.id := Cfg.setBar_ids _ _
  have hbx : barHx (bg.setSlot b (π.rIdx o.phase cr) none)
      ((k.setBar o').upd i { th with status := .run c }) = barHx bg k := funext fun b' => by
    unfold barHx; rw [hbar b']
    by_cases hb' : b' = b
    · subst hb'; simp only [ite_true, ho]
      rw [show (bg.setSlot b' (π.rIdx o.phase cr) none).protocol b' = bg.protocol b' from rfl]
      cases bg.protocol b' <;> rfl
    · simp only [hb', ite_false]; rfl
  have hids : syncIds (g₀, bg.setSlot b (π.rIdx o.phase cr) none, rg, kd)
      ((k.setBar o').upd i { th with status := .run c }) = syncIds (g₀, bg, rg, kd) k := by
    unfold syncIds; dsimp only; rw [hbids, hbx]
  have hoK : ((k.setBar o').upd i { th with status := .run c }).bar? b = some o' := by
    rw [hbar, ite_eq_left rfl]
  have hpo : ∀ x : SHx, x.obj? ≠ some b →
      syncPiece (g₀, bg.setSlot b (π.rIdx o.phase cr) none, rg, kd)
        ((k.setBar o').upd i { th with status := .run c }) x = syncPiece (g₀, bg, rg, kd) k x ∧
      syncTag (g₀, bg.setSlot b (π.rIdx o.phase cr) none, rg, kd)
        ((k.setBar o').upd i { th with status := .run c }) x = syncTag (g₀, bg, rg, kd) k x :=
    fun x hx => piece_other (g := (g₀, bg, rg, kd))
      (g' := (g₀, bg.setSlot b (π.rIdx o.phase cr) none, rg, kd)) (fun _ => rfl) rfl
      (fun b' hb' => by rw [hbar, ite_eq_right hb'])
      (fun b' hb' => funext fun s => by rw [BarGhost.setSlot_slot_ne _ hb']) hx
  have hm₁ := right_mem_syncIds hk.ok hbp ho hcr
  have he₁ : κ (.right b cr) = Res.emp := by
    have := hκ.1 _ hm₁
    simp only [syncPiece] at this; rw [hbp, ho] at this; dsimp only at this
    rw [hright] at this; split at this <;> exact this
  by_cases hfull : ({ o with tx := o.tx + -(π.down o.phase cr : Int) } : Bar).full = true
  · have hph1 : o'.phase = o.phase + 1 := by rw [ho']; unfold Bar.settle; simp [hfull]
    have hall : ∀ s, s < π.slots → BarSlot.waitAt o.phase (bg.slot b s) = true := by
      intro s hs
      have := (hok.spend_pre hcr hright).wait_all hfull hphs s hs
      have hsR : s ≠ π.rIdx o.phase cr := by have := π.slots_le_rIdx o.phase cr; omega
      simpa only [hsR, ↓reduceIte] using this
    have e0 := barHeld_eq_hx (g₀, bg, rg, kd) k b
    have e1 := barHeld_eq_hx (g₀, bg.setSlot b (π.rIdx o.phase cr) none, rg, kd)
      ((k.setBar o').upd i { th with status := .run c }) b
    dsimp only at e0 e1
    rw [congrFun hbx b] at e1
    refine sync_give_block sp hk.ok hκ hJ hdai hdh hP hids (ph := .bar b o.phase) ho
      (fun x _ hx => (hpo x hx).1) (fun x hx => (hpo x hx).2) (π.giveIn_give hd) ?_ ?_ ?_ ?_
    · intro r hr
      dsimp only at hr ⊢
      rw [← e0, barHeld_of hbp ho] at hr
      rw [← e1, barHeld_setSlot hbp hoK, ho']
      exact hok.held_spend hcr hright r hr
    · intro x hx
      rcases mem_barHx_lt hbp ho hx with ⟨s, hs, rfl⟩ | ⟨c', -, rfl⟩
      · obtain ⟨u, hu⟩ := waitAt_true (hall s hs)
        exact .inr (by rcases hu with hu | hu <;> simp only [syncTag, hu])
      · exact right_before hκ hbp ho c'
    · intro x hx
      rcases mem_barHx_lt hbp ho hx with ⟨s, hs, rfl⟩ | ⟨c', hc', rfl⟩
      · obtain ⟨u, hu⟩ := waitAt_true (hall s hs)
        have hsR : s ≠ π.rIdx o.phase cr := by have := π.slots_le_rIdx o.phase cr; omega
        exact .inl (by rcases hu with hu | hu <;> simp only [syncTag, setSlot_same_ne hsR, hu])
      · refine .inr fun r hr => ?_
        simp only [syncPiece] at hr
        rw [show (bg.setSlot b (π.rIdx o.phase cr) none).protocol b = some π from hbp, hoK] at hr
        dsimp only at hr
        have hown : (bg.setSlot b (π.rIdx o.phase cr) none).slot b (π.owner c') =
            bg.slot b (π.owner c') :=
          setSlot_same_ne (by
            have := π.owner_lt c' hc'; have := π.slots_le_rIdx o.phase cr; omega)
        obtain ⟨u, hu⟩ := waitAt_true (hall _ (π.owner_lt c' hc'))
        rw [heldR_next_emp π hph1 (u := u) (by rw [hown]; exact hu) (fun _ => by
          rw [hown, setSlot_same_ne (rIdx_succ_ne π hc' hcr)]; exact hok.next c' hc')] at hr
        exact hr
    · cases dk with
      | sync => exact .inr ⟨_, List.mem_singleton_self _, ⟨_, rfl⟩⟩
      | unsync => exact .inl hd.1
  · have hset : ({ o with tx := o.tx + -(π.down o.phase cr : Int) } : Bar).settle =
        ({ o with tx := o.tx + -(π.down o.phase cr : Int) } : Bar) := by
      unfold Bar.settle; simp [hfull]
    have hph' : o'.phase = o.phase := by rw [ho', hset]
    refine sync_give_one sp hκ hJ hdai hdh hP hids (x₁ := .right b cr) (ph := .bar b o.phase)
      hm₁ he₁ ?_ ?_ ?_ ?_ ?_
    · simp only [syncPiece]
      rw [show (bg.setSlot b (π.rIdx o.phase cr) none).protocol b = some π from hbp, hoK]
      dsimp only
      have hRo : π.owner cr ≠ π.rIdx o.phase cr := by
        have := π.owner_lt cr hcr; have := π.slots_le_rIdx o.phase cr; omega
      have hnl : π.lent o' ((bg.setSlot b (π.rIdx o.phase cr) none).slot b) cr = false := by
        rw [π.lent_congr hph' (setSlot_same_ne hRo)]
        cases e : π.lent o (bg.slot b) cr
        · rfl
        · rw [hok.lent_none cr hcr e] at hright; cases hright
      rw [hnl, hph', setSlot_same]
      simp only [Bool.false_eq_true, ↓reduceIte, BarProtocol.heldR, hph', hphs]
      exact π.giveIn_give hd
    · intro x hm hne
      by_cases hob : x.obj? = some b
      · rcases x with ⟨b', s⟩ | ⟨b', c'⟩ | ⟨r, t⟩
        · simp only [SHx.obj?, Option.some.injEq] at hob; subst hob
          have hlt := bar_lt_of_mem hbp hm
          have hsR : s ≠ π.rIdx o.phase cr := by
            have := π.slots_le_rIdx o.phase cr; omega
          exact (piece_bar_eq hbp hbp ho hoK hph' (setSlot_same_ne hsR)).1
        · simp only [SHx.obj?, Option.some.injEq] at hob; subst hob
          have hc' : c' ≠ cr := fun e => hne (by rw [e])
          exact (piece_right_eq hbp hbp ho hoK hph'
            (setSlot_same_ne fun e => hc' (π.rIdx_inj e))
            (lent_eq_of_pend_iff π hph' (setSlot_pend_iff (by intro t n e; cases e)
              (by rw [hright]; intro t n e; cases e) _ _))).1
        · simp [SHx.obj?] at hob
      · exact (hpo x hob).1
    · intro x _ hne
      by_cases hob : x.obj? = some b
      · rcases x with ⟨b', s⟩ | ⟨b', c'⟩ | ⟨r, t⟩
        · simp only [SHx.obj?, Option.some.injEq] at hob; subst hob
          by_cases hsR : s = π.rIdx o.phase cr
          · subst hsR; simp only [syncTag, setSlot_same, hright]
          · exact (piece_bar_eq hbp hbp ho hoK hph' (setSlot_same_ne hsR)).2
        · simp only [SHx.obj?, Option.some.injEq] at hob; subst hob
          have hc' : c' ≠ cr := fun e => hne (by rw [e])
          exact (piece_right_eq hbp hbp ho hoK hph'
            (setSlot_same_ne fun e => hc' (π.rIdx_inj e))
            (lent_eq_of_pend_iff π hph' (setSlot_pend_iff (by intro t n e; cases e)
              (by rw [hright]; intro t n e; cases e) _ _))).2
        · simp [SHx.obj?] at hob
      · exact (hpo x hob).2
    · simp only [syncTag]
      rw [show (bg.setSlot b (π.rIdx o.phase cr) none).protocol b = some π from hbp, hoK]
      dsimp only
      rw [hph', setSlot_same]
      simp [hphs]
    · cases dk with
      | sync => exact .inr ⟨_, List.mem_singleton_self _, ⟨_, rfl⟩⟩
      | unsync => exact .inl hd.1

/-- A live right of a barrier is below the protocol's count of rights. -/
theorem right_lt_of_mem {g : SyncG X Blk Loc Cell Info} {k : Cfg σ μ E C R} {b : Tid} {c : Nat}
    {π : BarProtocol Blk Loc Cell Info} (hbp : g.2.1.protocol b = some π)
    (hm : SHx.right b c ∈ syncIds g k) : c < π.rights := by
  unfold syncIds at hm
  split at hm
  · rcases List.mem_append.1 hm with h | h
    · obtain ⟨b', -, hb⟩ := List.mem_flatMap.1 h
      unfold barHx at hb
      split at hb
      · rename_i π₂ _ hp₂ _
        rcases List.mem_append.1 hb with hb | hb
        · obtain ⟨_, -, e⟩ := List.mem_map.1 hb; cases e
        · obtain ⟨t, ht, e⟩ := List.mem_map.1 hb; cases e
          rw [hbp] at hp₂; cases hp₂; exact List.mem_range.1 ht
      · cases hb
    · obtain ⟨r, -, hr⟩ := List.mem_flatMap.1 h
      obtain ⟨_, e⟩ := mem_rdvHx hr; cases e
  · cases hm

/-- Issuing entries of barrier `b` leaves its entries not issued. -/
theorem issue_slot_of {bg : BarGhost Blk Loc Cell Info} {b i : Tid} {X : Nat → Bool} {m s : Nat}
    (h : X s = false) : (bg.issue b X i m).slot b s = bg.slot b s := by
  simp [BarGhost.issue, h]

/-- **A member's arrival moves resources as `Flow.give` says**: the thread hands in what its slot
owes at the phase (its `hand`, nothing for an arrival that synchronises with nothing). If the
phase stays open, the arriving slot, which held nothing, holds it, tagged with the phase; if the
arrival completes the phase, every slot waits at it and every right of it is spent, and the
barrier's holders hold the slots' `post`s instead, the rights of the next phase, all issued,
nothing (`BarOk.held_arrive`). The other holders keep their pieces and tags, and the live holders
stay. -/
theorem sync_move_arrive (sp : PSpec p X (syncGhost X)) {po : POrc}
    {g : SyncG X Blk Loc Cell Info} {k k' : Cfg σ μ E C R} {i : Tid} {th : Thr σ μ E C R}
    {b : Tid} {key : BKey} {c : C} {opt : ArrOpt} {l : List (Ev E M)}
    {rS cc h : Res Blk Loc Cell Info} {ρ : Tid → Res Blk Loc Cell Info}
    {κ : SHx → Res Blk Loc Cell Info} (hk : PInvXK sp po g k rS cc h ρ) (hκ : SyncOk g k κ)
    (hJ : JoinAll κ (syncIds g k) h) (hth : k.get i = some th)
    (hst : th.status = .blocked (.bar (.arrive b key c opt))) (harv : opt.arrives = true)
    (hwt : opt.wait = true)
    (hb : k.barMove (ε := ε) i th (.arrive b key c opt) = some (.ret l (.ok (), k'))) :
    ∃ (g' : SyncG X Blk Loc Cell Info) (h' : Res Blk Loc Cell Info)
      (ρ' : Tid → Res Blk Loc Cell Info) (κ' : SHx → Res Blk Loc Cell Info),
      PInvXK sp po g' k' rS cc h' ρ' ∧ SyncOk g' k' κ' ∧ JoinAll κ' (syncIds g' k') h' ∧
      (∀ j, j ≠ i → ρ' j = ρ j) ∧
      (∀ hx, hx ∈ syncIds g k → hx ∉ syncIds g' k' → κ hx = Res.emp) ∧
      (∀ hx, hx ∈ syncIds g' k' → hx ∉ syncIds g k → κ' hx = Res.emp) ∧
      Flow (syncTag g k) (syncTag g' k') κ κ' (ρ i) (ρ' i) i l := by
  have hok0 := hk.ok
  obtain ⟨g₀, bg, rg, kd⟩ := g
  have hMV : bg.mview = bg.view := SyncOkAll.mview_eq hk.ok
  have hi := Cfg.mem_ids_of_get hth
  have hthj : th.joined = false := joined_false hk.jd hth (by rw [hst]; intro r h; cases h)
  have hA0 := hk.ta i hi
  rw [threadAssn_of hth hthj, hst] at hA0
  rw [SyncOkAll.ghost_view hk.ok] at hA0
  obtain ⟨hcross, hA1⟩ := hA0
  simp only [barRequestAssn, harv, hwt] at hA1
  obtain ⟨hopt, s₁, π, n, hv, hss, hn, hkey, hlv, htx, hpoll, hasks, W, hWs, hWc, hWin, d, ai, hdai,
    hd, hai⟩ := hA1
  have hW : W = BarView.empty := hWin
  subst hW
  simp only [BarView.without_empty] at hai
  change bg.view i b s₁ = some (π, n) at hv
  have hopt' : opt = { kd := opt.kd, tx := opt.tx, txBound := opt.txBound,
                       needTested := opt.needTested, noExcess := opt.noExcess } := hopt
  generalize opt.kd = dk at hopt'
  generalize opt.tx = tx at hopt'
  generalize opt.txBound = tb at hopt'
  generalize opt.needTested = nt at hopt'
  generalize opt.noExcess = ne at hopt'
  subst hopt'
  have hb₀ := hb
  simp only [Cfg.barMove] at hb
  cases ho : k.bar? b with
  | none => simp [ho] at hb
  | some o =>
  simp only [ho] at hb
  cases harr : o.arrive i { key, tx, txBound := tb, needTested := nt, noExcess := ne } with
  | error why => simp [harr] at hb
  | ok o' =>
  simp only [harr, Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at hb
  obtain ⟨rfl, -, rfl⟩ := hb
  have hafter : ∀ a : ArrOpt, a.wait = true →
      a.after (μ := μ) (R := R) b o.phase c = .blocked (.bar (.phase b o.phase c)) :=
    fun a ha => ArrOpt.after_wait ha _ _ _
  rw [hafter _ rfl] at hb₀ ⊢
  obtain ⟨hho, hbo, hmo, hko, hco, hcy, hmc⟩ := hok0
  have hiw : k.barWait i = none := by rw [Cfg.barWait_of_get hth, hst]; rfl
  obtain ⟨hbp, sg, hsl, hwho, hph⟩ := BarGhost.view_eq_some hv
  have hidle : bg.slot b s₁ = some (.idle i n) := by
    cases sg with
    | idle t m => simp only [BarSlot.who, BarSlot.entry] at hwho hph; subst hwho hph; exact hsl
    | wait t m =>
      simp only [BarSlot.who] at hwho; subst hwho
      have := hbo.slot_waits b s₁ _ m hsl; rw [hiw] at this; cases this
    | pend t m => simp only [BarSlot.entry] at hph; omega
  obtain ⟨o₀, ho₀, hok⟩ := hbo.object b π hbp
  rw [ho] at ho₀; cases ho₀
  have hn' : n = o.phase := by
    have := hok.slot s₁ hss; rw [hidle] at this; exact this.1
  subst hn'
  change tx = (π.up o.phase s₁ : Int) at htx
  subst htx
  have hid : o'.id = b := by rw [Bar.arrive_id harr]; exact Cfg.bar?_id ho
  have ho' : o' = ({ o with
      arrived := o.arrived ++ [(i, ({ key, tx := (π.up o.phase s₁ : Int), txBound := tb,
                                      needTested := nt, noExcess := ne } : BarArr))],
      tx := o.tx + π.up o.phase s₁ } : Bar).settle := by
    rw [Bar.arrive_ok' harr, Bar.record_of_arrives o i rfl rfl]
  obtain ⟨hbo₁, -, hcy₁⟩ := hcy.handIn hbo hWs hWc (n := o.phase) (s := s₁) fun o₁ ho₁ => by
    rw [ho] at ho₁; cases ho₁; exact ⟨rfl, by rw [hidle]; rfl⟩
  obtain ⟨hokA, hvo, hviewi⟩ :=
    sync_arrive_agree (bg := bg.handIn b o.phase s₁ BarView.empty) (c := c) (tb := tb) (nt := nt)
      (ne := ne)
      (.of_six hmc hmo ⟨hho, hbo₁, hmo, hko, crossOk_handIn_empty hco _ _ _, hcy₁⟩) hth hst ho hbp
          hss hidle hn hkey hpoll (by rw [handIn_empty_view]; exact hasks.2.2.2) hlv (by
        simp only [SyncG.view, BarGhost.mview_eq_of (bg := bg.handIn b o.phase s₁ BarView.empty)
          (SyncOkAll.mtransit_none hk.ok)]
        exact hcross)
      ⟨by simp [BarGhost.handIn, BarCarry.none], fun b' s' y hy => by
        simp [BarGhost.handIn, BarView.empty] at hy⟩
  rw [← ho'] at hokA
  have hget : ∀ t, ((k.setBar o').upd i
      { th with status := .blocked (.bar (.phase b o.phase c)) }).get t =
      if t = i then some { th with status := .blocked (.bar (.phase b o.phase c)) } else k.get t :=
    Cfg.get_upd_status (k := k.setBar _) hth _
  have hbar : ∀ b', ((k.setBar o').upd i
      { th with status := .blocked (.bar (.phase b o.phase c)) }).bar? b' =
      if b' = b then some o' else k.bar? b' := fun b' => by
    rw [Cfg.bar?_of_bars (Cfg.upd_bars _ _ _)]; exact Cfg.bar?_setBar_of ho hid b'
  obtain ⟨h', hdh, hP⟩ := sync_give_pinv sp hk hth hst hb₀ hokA rfl
    (fun j hj => by simp only [SyncG.view, hMV, hokA.bar_mview]; rw [hvo j hj, handIn_empty_view])
    hdai (fun th' hth' => by
      rw [hget i] at hth'; simp only [ite_true, Option.some.injEq] at hth'; subst hth'
      show sp.Wt i (g₀.ix i) (SyncG.view (g₀, ((bg.handIn b o.phase s₁ BarView.empty).issue b
        (π.issues o.phase s₁) i (o.phase + 1)).setSlot b s₁ (some (.wait i o.phase)), rg, kd) i)
        (.bar (.phase b o.phase c)) (po.thr i) (k.stateOf p th) th.hist ai
      simp only [SyncG.view, hokA.bar_mview]; rw [hviewi, handIn_empty_view]; exact hai)
  have hbids : ((k.setBar o').upd i
      { th with status := .blocked (.bar (.phase b o.phase c)) }).bars.map Bar.id =
      k.bars.map Bar.id := Cfg.setBar_ids _ _
  have hbx : barHx
      (((bg.handIn b o.phase s₁ BarView.empty).issue b (π.issues o.phase s₁) i
          (o.phase + 1)).setSlot b s₁
      (some (.wait i o.phase)))
      ((k.setBar o').upd i { th with status := .blocked (.bar (.phase b o.phase c)) }) =
      barHx bg k := funext fun b' => by
    unfold barHx; rw [hbar b']
    by_cases hb' : b' = b
    · subst hb'; simp only [ite_true, ho]
      rw [show (((bg.handIn b' o.phase s₁ BarView.empty).issue b' (π.issues o.phase s₁) i
          (o.phase + 1)).setSlot b' s₁
        (some (.wait i o.phase))).protocol b' = bg.protocol b' from rfl]
      cases bg.protocol b' <;> rfl
    · simp only [hb', ite_false]; rfl
  have hids : syncIds
      (g₀, ((bg.handIn b o.phase s₁ BarView.empty).issue b (π.issues o.phase s₁) i
          (o.phase + 1)).setSlot b s₁
      (some (.wait i o.phase)), rg, kd)
      ((k.setBar o').upd i { th with status := .blocked (.bar (.phase b o.phase c)) }) =
      syncIds (g₀, bg, rg, kd) k := by
    unfold syncIds; dsimp only; rw [hbids, hbx]
  have hoK : ((k.setBar o').upd i
      { th with status := .blocked (.bar (.phase b o.phase c)) }).bar? b = some o' := by
    rw [hbar, ite_eq_left rfl]
  have hbp' : (((bg.handIn b o.phase s₁ BarView.empty).issue b (π.issues o.phase s₁) i
      (o.phase + 1)).setSlot b s₁
      (some (.wait i o.phase))).protocol b = some π := hbp
  have hpo : ∀ x : SHx, x.obj? ≠ some b →
      syncPiece (g₀,
          ((bg.handIn b o.phase s₁ BarView.empty).issue b (π.issues o.phase s₁) i
              (o.phase + 1)).setSlot b s₁
          (some (.wait i o.phase)),
        rg, kd) ((k.setBar o').upd i { th with status := .blocked (.bar (.phase b o.phase c)) }) x =
        syncPiece (g₀, bg, rg, kd) k x ∧
      syncTag (g₀,
          ((bg.handIn b o.phase s₁ BarView.empty).issue b (π.issues o.phase s₁) i
              (o.phase + 1)).setSlot b s₁
          (some (.wait i o.phase)),
        rg, kd) ((k.setBar o').upd i { th with status := .blocked (.bar (.phase b o.phase c)) }) x =
        syncTag (g₀, bg, rg, kd) k x :=
    fun x hx => piece_other (g := (g₀, bg, rg, kd))
      (g' := (g₀, ((bg.handIn b o.phase s₁ BarView.empty).issue b (π.issues o.phase s₁) i
          (o.phase + 1)).setSlot b s₁
          (some (.wait i o.phase)),
        rg, kd)) (fun _ => rfl) rfl
      (fun b' hb' => by rw [hbar, ite_eq_right hb'])
      (fun b' hb' => funext fun s => by
        rw [BarGhost.setSlot_slot_ne _ hb', BarGhost.issue_slot_ne _ hb', handIn_empty_slot]) hx
  have hslot :
      (((bg.handIn b o.phase s₁ BarView.empty).issue b (π.issues o.phase s₁) i
          (o.phase + 1)).setSlot b s₁
      (some (.wait i o.phase))).slot b = π.arriveSlots (bg.slot b) s₁ i o.phase := by
    funext s'
    simp [BarGhost.setSlot, BarGhost.issue, BarGhost.handIn, BarView.empty,
      BarProtocol.arriveSlots]
  have hlow : ∀ s, s < π.slots → s ≠ s₁ →
      (((bg.handIn b o.phase s₁ BarView.empty).issue b (π.issues o.phase s₁) i
          (o.phase + 1)).setSlot b s₁
          (some (.wait i o.phase))).slot b s =
        bg.slot b s := fun s hs hne => by
    rw [setSlot_same_ne hne, issue_slot_of (π.issues_lt hs), handIn_empty_slot]
  have hm₁ := bar_mem_syncIds hk.ok hbp ho hss
  have he₁ : κ (.bar b s₁) = Res.emp := by
    have := hκ.1 _ hm₁; simp only [syncPiece] at this; rw [hbp, ho, hidle] at this; exact this
  by_cases hfull : ({ o with
      arrived := o.arrived ++ [(i, ({ key, tx := (π.up o.phase s₁ : Int), txBound := tb,
                                      needTested := nt, noExcess := ne } : BarArr))],
      tx := o.tx + π.up o.phase s₁ } : Bar).full = true
  · have hph1 : o'.phase = o.phase + 1 := by rw [ho']; unfold Bar.settle; simp [hfull]
    have hpre := hok.arrive_pre (a := { key, tx := (π.up o.phase s₁ : Int), txBound := tb,
                                        needTested := nt, noExcess := ne }) hss hidle hn hkey hpoll
        (hok.obsGateAt_of_view hasks.2.2.2)
    have hall : ∀ s, s < π.slots →
        BarSlot.waitAt o.phase (π.arriveSlots (bg.slot b) s₁ i o.phase s) = true :=
      fun s hs => hpre.wait_all hfull hn s hs
    have e0 := barHeld_eq_hx (g₀, bg, rg, kd) k b
    have e1 := barHeld_eq_hx
        (g₀, ((bg.handIn b o.phase s₁ BarView.empty).issue b (π.issues o.phase s₁) i
            (o.phase + 1)).setSlot b
      s₁ (some (.wait i o.phase)), rg, kd)
      ((k.setBar o').upd i { th with status := .blocked (.bar (.phase b o.phase c)) }) b
    dsimp only at e0 e1
    rw [congrFun hbx b] at e1
    refine sync_give_block sp hk.ok hκ hJ hdai hdh hP hids (ph := .bar b o.phase) ho
      (fun x _ hx => (hpo x hx).1) (fun x hx => (hpo x hx).2) (π.handIn_hand hd) ?_ ?_ ?_ ?_
    · intro r hr
      dsimp only at hr ⊢
      rw [← e0, barHeld_of hbp ho] at hr
      rw [← e1, barHeld_of hbp' hoK, hslot, ho']
      exact hok.held_arrive (a := { key, tx := (π.up o.phase s₁ : Int), txBound := tb,
                                    needTested := nt, noExcess := ne }) hss hidle hn hkey hpoll
        (hok.obsGateAt_of_view hasks.2.2.2) r hr
    · intro x hx
      rcases mem_barHx_lt hbp ho hx with ⟨s, hs, rfl⟩ | ⟨c', -, rfl⟩
      · by_cases hs₁ : s = s₁
        · subst hs₁; exact .inl he₁
        · have := hall s hs
          rw [← hslot, hlow s hs hs₁] at this
          obtain ⟨u, hu⟩ := waitAt_true this
          exact .inr (by rcases hu with hu | hu <;> simp only [syncTag, hu])
      · exact right_before hκ hbp ho c'
    · intro x hx
      rcases mem_barHx_lt hbp ho hx with ⟨s, hs, rfl⟩ | ⟨c', hc', rfl⟩
      · have := hall s hs
        rw [← hslot] at this
        obtain ⟨u, hu⟩ := waitAt_true this
        exact .inl (by rcases hu with hu | hu <;> simp only [syncTag, hu])
      · refine .inr fun r hr => ?_
        simp only [syncPiece] at hr
        rw [hbp', hoK] at hr
        dsimp only at hr
        rw [hslot] at hr
        obtain ⟨u, hu⟩ := waitAt_true (hall _ (π.owner_lt c' hc'))
        rw [heldR_next_emp π hph1 hu (fun _ => hpre.next c' hc')] at hr
        exact hr
    · cases dk with
      | sync => exact .inr ⟨_, List.mem_singleton_self _, ⟨_, rfl⟩⟩
      | unsync => exact .inl hd.1
  · have hset : ({ o with
        arrived := o.arrived ++ [(i, ({ key, tx := (π.up o.phase s₁ : Int), txBound := tb,
                                        needTested := nt, noExcess := ne } : BarArr))],
        tx := o.tx + π.up o.phase s₁ } : Bar).settle = ({ o with
        arrived := o.arrived ++ [(i, ({ key, tx := (π.up o.phase s₁ : Int), txBound := tb,
                                        needTested := nt, noExcess := ne } : BarArr))],
        tx := o.tx + π.up o.phase s₁ } : Bar) := by
      unfold Bar.settle; simp [hfull]
    have hph' : o'.phase = o.phase := by rw [ho', hset]
    have hpt : ∀ x ∈ syncIds (g₀, bg, rg, kd) k, x ≠ .bar b s₁ →
        syncPiece (g₀,
            ((bg.handIn b o.phase s₁ BarView.empty).issue b (π.issues o.phase s₁) i
                (o.phase + 1)).setSlot b s₁
            (some (.wait i o.phase)),
          rg, kd)
          ((k.setBar o').upd i { th with status := .blocked (.bar (.phase b o.phase c)) }) x =
          syncPiece (g₀, bg, rg, kd) k x ∧
        syncTag (g₀,
            ((bg.handIn b o.phase s₁ BarView.empty).issue b (π.issues o.phase s₁) i
                (o.phase + 1)).setSlot b s₁
            (some (.wait i o.phase)),
          rg, kd)
          ((k.setBar o').upd i { th with status := .blocked (.bar (.phase b o.phase c)) }) x =
          syncTag (g₀, bg, rg, kd) k x := by
      intro x hm hne
      by_cases hob : x.obj? = some b
      · rcases x with ⟨b', s⟩ | ⟨b', c'⟩ | ⟨r, t⟩
        · simp only [SHx.obj?, Option.some.injEq] at hob; subst hob
          have hs := bar_lt_of_mem hbp hm
          have hs₁ : s ≠ s₁ := fun e => hne (by rw [e])
          exact piece_bar_eq hbp hbp' ho hoK hph' (hlow s hs hs₁)
        · simp only [SHx.obj?, Option.some.injEq] at hob; subst hob
          have hc := right_lt_of_mem hbp hm
          have hR : π.rIdx o.phase c' ≠ s₁ := by have := π.slots_le_rIdx o.phase c'; omega
          exact piece_right_eq hbp hbp' ho hoK hph'
            (by rw [setSlot_same_ne hR, issue_slot_of (π.issues_cur hc), handIn_empty_slot])
            (lent_eq_of_pend_iff π hph' fun t n => by
              by_cases ho1 : π.owner c' = s₁
              · rw [ho1, setSlot_same, hidle]
                exact ⟨fun e => (by cases e), fun e => (by cases e)⟩
              · rw [setSlot_same_ne ho1, issue_slot_of (π.issues_lt (π.owner_lt c' hc)),
                  handIn_empty_slot])
        · simp [SHx.obj?] at hob
      · exact hpo x hob
    refine sync_give_one sp hκ hJ hdai hdh hP hids (x₁ := .bar b s₁) (ph := .bar b o.phase)
      hm₁ he₁ ?_ (fun x hm hne => (hpt x hm hne).1) (fun x hm hne => (hpt x hm hne).2) ?_ ?_
    · simp only [syncPiece]
      rw [hbp', hoK]
      dsimp only
      rw [setSlot_same]
      simp only [BarProtocol.held, hph', Nat.lt_irrefl, ↓reduceIte]
      exact π.handIn_hand hd
    · simp only [syncTag, setSlot_same]
    · cases dk with
      | sync => exact .inr ⟨_, List.mem_singleton_self _, ⟨_, rfl⟩⟩
      | unsync => exact .inl hd.1

/-- **An arrival that does not wait moves resources as `Flow.give` says**, at any phase: the
thread hands in what its slot owes at the phase (its `hand`, nothing for an arrival that
synchronises with nothing) and runs on, its slot pending at the phase. If the phase stays open,
the arriving slot, which held nothing, holds it, tagged with the phase; if the arrival completes
the phase, every slot waits or is pending at it and every right of it is spent, and the barrier's
holders hold the slots' `post`s instead, the rights of the next phase issued or lent to a pending
owner, holding nothing (`BarOk.arrive_pend`). The other holders keep their pieces and tags, and
the live holders stay. -/
theorem sync_move_pend (sp : PSpec p X (syncGhost X)) {po : POrc}
    {g : SyncG X Blk Loc Cell Info} {k k' : Cfg σ μ E C R} {i : Tid} {th : Thr σ μ E C R}
    {b : Tid} {key : BKey} {c : C} {opt : ArrOpt} {l : List (Ev E M)}
    {rS cc h : Res Blk Loc Cell Info} {ρ : Tid → Res Blk Loc Cell Info}
    {κ : SHx → Res Blk Loc Cell Info} (hk : PInvXK sp po g k rS cc h ρ) (hκ : SyncOk g k κ)
    (hJ : JoinAll κ (syncIds g k) h) (hth : k.get i = some th)
    (hst : th.status = .blocked (.bar (.arrive b key c opt))) (harv : opt.arrives = true)
    (hwt : opt.wait = false)
    (hb : k.barMove (ε := ε) i th (.arrive b key c opt) = some (.ret l (.ok (), k'))) :
    ∃ (g' : SyncG X Blk Loc Cell Info) (h' : Res Blk Loc Cell Info)
      (ρ' : Tid → Res Blk Loc Cell Info) (κ' : SHx → Res Blk Loc Cell Info),
      PInvXK sp po g' k' rS cc h' ρ' ∧ SyncOk g' k' κ' ∧ JoinAll κ' (syncIds g' k') h' ∧
      (∀ j, j ≠ i → ρ' j = ρ j) ∧
      (∀ hx, hx ∈ syncIds g k → hx ∉ syncIds g' k' → κ hx = Res.emp) ∧
      (∀ hx, hx ∈ syncIds g' k' → hx ∉ syncIds g k → κ' hx = Res.emp) ∧
      Flow (syncTag g k) (syncTag g' k') κ κ' (ρ i) (ρ' i) i l := by
  have hok0 := hk.ok
  obtain ⟨g₀, bg, rg, kd⟩ := g
  have hMV : bg.mview = bg.view := SyncOkAll.mview_eq hk.ok
  have hi := Cfg.mem_ids_of_get hth
  have hthj : th.joined = false := joined_false hk.jd hth (by rw [hst]; intro r h; cases h)
  have hA0 := hk.ta i hi
  rw [threadAssn_of hth hthj, hst] at hA0
  rw [SyncOkAll.ghost_view hk.ok] at hA0
  obtain ⟨-, hA1⟩ := hA0
  simp only [barRequestAssn, harv, hwt] at hA1
  obtain ⟨hopt, s₁, π, n, hv, hss, hn, hkey, htx, hasks, W, hWs, hWc, hWin, d, ai, hdai, hd, hai⟩ :=
    hA1
  have hW : W = BarView.empty := hWin
  subst hW
  simp only [BarView.without_empty] at hai
  change bg.view i b s₁ = some (π, n) at hv
  have hopt' : opt = { kd := opt.kd, tx := opt.tx, wait := false, noComplete := opt.noComplete,
                       txBound := opt.txBound, needTested := opt.needTested,
                       noExcess := opt.noExcess } := hopt
  generalize opt.kd = dk at hopt'
  generalize opt.tx = tx at hopt'
  generalize opt.noComplete = nc at hopt'
  generalize opt.txBound = tb at hopt'
  generalize opt.needTested = nt at hopt'
  generalize opt.noExcess = ne at hopt'
  subst hopt'
  have hb₀ := hb
  simp only [Cfg.barMove] at hb
  cases ho : k.bar? b with
  | none => simp [ho] at hb
  | some o =>
  simp only [ho] at hb
  cases harr : o.arrive i
      { key, tx, noComplete := nc, txBound := tb, needTested := nt, noExcess := ne } with
  | error why => simp [harr] at hb
  | ok o' =>
  simp only [harr, Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at hb
  obtain ⟨rfl, -, rfl⟩ := hb
  have hafter : ∀ a : ArrOpt, a.wait = false →
      a.after (μ := μ) (R := R) b o.phase c = .run c :=
    fun a ha => by simp [ArrOpt.after, ha]
  rw [hafter _ rfl] at hb₀ ⊢
  obtain ⟨hho, hbo, hmo, hko, hco, hcy, hmc⟩ := hok0
  have hiw : k.barWait i = none := by rw [Cfg.barWait_of_get hth, hst]; rfl
  obtain ⟨hbp, sg, hsl, hwho, hph⟩ := BarGhost.view_eq_some hv
  have hidle : bg.slot b s₁ = some (.idle i n) := by
    cases sg with
    | idle t m => simp only [BarSlot.who, BarSlot.entry] at hwho hph; subst hwho hph; exact hsl
    | wait t m =>
      simp only [BarSlot.who] at hwho; subst hwho
      have := hbo.slot_waits b s₁ _ m hsl; rw [hiw] at this; cases this
    | pend t m => simp only [BarSlot.entry] at hph; omega
  obtain ⟨o₀, ho₀, hok⟩ := hbo.object b π hbp
  rw [ho] at ho₀; cases ho₀
  have hn' : n = o.phase := by
    have := hok.slot s₁ hss; rw [hidle] at this; exact this.1
  subst hn'
  change tx = (π.up o.phase s₁ : Int) at htx
  subst htx
  have hid : o'.id = b := by rw [Bar.arrive_id harr]; exact Cfg.bar?_id ho
  have ho' : o' = ({ o with
      arrived := o.arrived ++ [(i, ({ key, tx := (π.up o.phase s₁ : Int), noComplete := nc,
                                      txBound := tb, needTested := nt, noExcess := ne } : BarArr))],
      tx := o.tx + π.up o.phase s₁ } : Bar).settle := by
    rw [Bar.arrive_ok' harr, Bar.record_of_arrives o i rfl rfl]
  obtain ⟨hokP, hheld⟩ := hok.arrive_pend (a := { key, tx := (π.up o.phase s₁ : Int),
                                                  noComplete := nc, txBound := tb,
                                                  needTested := nt,
                                                  noExcess := ne }) hss hidle hn hkey
          (hok.obsGateAt_of_view hasks.2.2.2)
  obtain ⟨hbo₁, -, hcy₁⟩ := hcy.handIn hbo hWs hWc (n := o.phase) (s := s₁) fun o₁ ho₁ => by
    rw [ho] at ho₁; cases ho₁; exact ⟨rfl, by rw [hidle]; rfl⟩
  have hco₁ := crossOk_handIn_empty hco b o.phase s₁
  rw [← ho'] at hokP hheld
  have hget : ∀ u, ((k.setBar o').upd i { th with status := .run c }).get u =
      if u = i then some { th with status := .run c } else k.get u :=
    Cfg.get_upd_status (k := k.setBar _) hth _
  have hbar : ∀ b', ((k.setBar o').upd i { th with status := .run c }).bar? b' =
      if b' = b then some o' else k.bar? b' := fun b' => by
    rw [Cfg.bar?_of_bars (Cfg.upd_bars _ _ _)]; exact Cfg.bar?_setBar_of ho hid b'
  have hviewi := BarGhost.setSlot_view (bg.handIn b o.phase s₁ BarView.empty) hbp (s := s₁)
    (some (.pend i o.phase)) i
  simp only [Option.bind_some, BarSlot.who, BarSlot.entry, ite_true] at hviewi
  have hbo' : BarsOk ((bg.handIn b o.phase s₁ BarView.empty).setSlot b s₁ (some (.pend i o.phase)))
      ((k.setBar o').upd i { th with status := .run c }) := by
    refine hbo₁.move hth hget rfl hbar (fun o'' ho'' => ?_) (Cfg.setBar_ids _ _) hbp ho hokP
      (fun t ht => .inl (by rw [ho', Bar.settle_exited] at ht; exact ht))
      ⟨_, hidle, rfl⟩ (fun sg' e => by cases e; rfl)
      (fun b'' n' h => by rw [hst] at h; cases h)
      (fun b'' n' => ⟨(fun h => by cases h), (fun ⟨_, e⟩ => by cases e)⟩)
      (fun n' e => by cases e) (fun n' e => by cases e)
      ⟨(fun _ h => by cases h), (fun _ _ h => by cases h)⟩
    rcases Cfg.mem_setBar (by simpa using ho'') with h | h
    · exact .inl h
    · exact .inr (h.trans hid)
  have hmo' : MeetsOk rg ((k.setBar o').upd i { th with status := .run c }) :=
    hmo.frame rfl
      (fun t ht => by
        rw [Cfg.has_iff] at ht ⊢; obtain ⟨u, hu⟩ := ht; rw [hget t]
        by_cases hti : t = i
        · subst hti; exact ⟨{ th with status := .run c }, by simp⟩
        · exact ⟨u, by simp [hti, hu]⟩)
      (fun t => by
        unfold Cfg.kidsOf; rw [hget t]
        by_cases hti : t = i
        · subst hti; simp [hth]
        · simp [hti])
      (fun t => by
        unfold Cfg.rdvWait; rw [hget t]
        by_cases ht : t = i
        · subst ht; simp [hth, hst, Status.rdvWait]
        · simp [ht])
      (fun r t u q π' hp hsl hah => by
        by_cases hu : u = i
        · subst hu
          exact ⟨{ th with status := .run c }, by rw [hget u]; simp, fun v e => (by cases e),
            fun _ _ e => (by cases e)⟩
        · rw [hget u]; simp only [hu, ↓reduceIte]; exact hmo.active r t u q π' hp hsl hah)
  have hko' : KidsOk kd ((k.setBar o').upd i { th with status := .run c }) := fun t th₁ ht => by
    rw [hget t] at ht
    by_cases hti : t = i
    · subst hti; simp at ht; subst ht; exact hko t th hth
    · simp only [hti, ↓reduceIte] at ht; exact hko t th₁ ht
  have hco' : CrossOk ((bg.handIn b o.phase s₁ BarView.empty).setSlot b s₁ (some (.pend i o.phase)))
      rg := by
    refine ⟨fun b' s t n' π₁ r t' q π' hs' hp hs'' hp' => ?_,
      fun r t j v π₁ b' s n' π' hs' hp hs'' hp' hn' => ?_,
      fun r t j v π₁ b' s n' π' hs' hp hs'' hp' hn' => ?_⟩
    · simp only [BarGhost.setSlot] at hs' hp
      split at hs'
      · cases hs'
      · exact hco₁.bar b' s t n' π₁ r t' q π' hs' hp hs'' hp'
    · simp only [BarGhost.setSlot] at hs'' hp'
      split at hs''
      · cases hs''
      · exact hco₁.rdv r t j v π₁ b' s n' π' hs' hp hs'' hp' hn'
    · simp only [BarGhost.setSlot] at hs'' hp'
      split at hs''
      all_goals first
        | (cases hs''; done)
        | exact hco₁.rdv_pend r t j v π₁ b' s n' π' hs' hp hs'' hp' hn'
        | (cases hs''
           obtain ⟨m, -, hw⟩ := hmo.slot_waits r i j v hs'
           simp [Cfg.rdvWait, hth, hst, Status.rdvWait] at hw)
  have hokA : SyncOkAll BarCarry.none
      (g₀, (bg.handIn b o.phase s₁ BarView.empty).setSlot b s₁ (some (.pend i o.phase)), rg, kd)
      ((k.setBar o').upd i { th with status := .run c }) :=
    .of_six hmc hmo ⟨hho.upd hth hget rfl rfl, hbo', hmo', hko', hco', by
      refine hcy₁.arrival (o' := o') hbp ho hok
        (by
          have e : ((bg.handIn b o.phase s₁ BarView.empty).setSlot b s₁
              (some (.pend i o.phase))).slot b = fun s' => if s' = s₁ then
                some (.pend i o.phase) else (bg.handIn b o.phase s₁ BarView.empty).slot b s' :=
            funext fun s' => by simp [BarGhost.setSlot]
          rw [e]; exact hokP) hn ?_ rfl rfl rfl
        (fun b' s' hb' => by rw [BarGhost.setSlot_slot_ne _ hb'])
        (fun s' hs' => by
          have : s' ≠ s₁ := by omega
          simp [BarGhost.setSlot, this]) hbar (fun s' hs' => ?_)
      · rw [ho']; exact Bar.settle_phase _
      · by_cases e : s' = s₁
        · subst e
          exact .inr ⟨fun m => by simp [BarGhost.setSlot, BarSlot.waitAt],
            by simp [BarGhost.handIn, BarCarry.none],
            fun b' s' y hy => by simp [BarGhost.handIn, BarView.empty] at hy⟩
        · exact .inl (by simp [BarGhost.setSlot, e])⟩
  obtain ⟨h', hdh, hP⟩ := sync_give_pinv sp hk hth hst hb₀ hokA rfl
    (fun j hj => by
      simp only [SyncG.view, hMV, hokA.bar_mview]
      rw [view_setSlot_other (bg := bg.handIn b o.phase s₁ BarView.empty) hbp hidle rfl
        (fun sg' e => by cases e; rfl) hj, handIn_empty_view])
    hdai (fun th' hth' => by
      rw [hget i] at hth'; simp only [ite_true, Option.some.injEq] at hth'; subst hth'
      show sp.Inv i (g₀.ix i)
        (SyncG.view (g₀, (bg.handIn b o.phase s₁ BarView.empty).setSlot b s₁
            (some (.pend i o.phase)), rg, kd) i)
        c (po.thr i) (k.stateOf p th) th.hist ai
      simp only [SyncG.view, hokA.bar_mview]; rw [hviewi, handIn_empty_view]; exact hai)
  have hbids : ((k.setBar o').upd i { th with status := .run c }).bars.map Bar.id =
      k.bars.map Bar.id := Cfg.setBar_ids _ _
  have hbx : barHx ((bg.handIn b o.phase s₁ BarView.empty).setSlot b s₁ (some (.pend i o.phase)))
      ((k.setBar o').upd i { th with status := .run c }) = barHx bg k := funext fun b' => by
    unfold barHx; rw [hbar b']
    by_cases hb' : b' = b
    · subst hb'; simp only [ite_true, ho]
      rw [show ((bg.handIn b' o.phase s₁ BarView.empty).setSlot b' s₁
          (some (.pend i o.phase))).protocol b' = bg.protocol b' from rfl]
      cases bg.protocol b' <;> rfl
    · simp only [hb', ite_false]; rfl
  have hids : syncIds
      (g₀, (bg.handIn b o.phase s₁ BarView.empty).setSlot b s₁ (some (.pend i o.phase)), rg, kd)
      ((k.setBar o').upd i { th with status := .run c }) = syncIds (g₀, bg, rg, kd) k := by
    unfold syncIds; dsimp only; rw [hbids, hbx]
  have hoK : ((k.setBar o').upd i { th with status := .run c }).bar? b = some o' := by
    rw [hbar, ite_eq_left rfl]
  have hbp' : ((bg.handIn b o.phase s₁ BarView.empty).setSlot b s₁
      (some (.pend i o.phase))).protocol b = some π := hbp
  have hpo : ∀ x : SHx, x.obj? ≠ some b →
      syncPiece (g₀, (bg.handIn b o.phase s₁ BarView.empty).setSlot b s₁ (some (.pend i o.phase)),
          rg, kd)
        ((k.setBar o').upd i { th with status := .run c }) x = syncPiece (g₀, bg, rg, kd) k x ∧
      syncTag (g₀, (bg.handIn b o.phase s₁ BarView.empty).setSlot b s₁ (some (.pend i o.phase)), rg,
          kd)
        ((k.setBar o').upd i { th with status := .run c }) x = syncTag (g₀, bg, rg, kd) k x :=
    fun x hx => piece_other (g := (g₀, bg, rg, kd))
      (g' := (g₀, (bg.handIn b o.phase s₁ BarView.empty).setSlot b s₁ (some (.pend i o.phase)), rg,
          kd)) (fun _ => rfl) rfl
      (fun b' hb' => by rw [hbar, ite_eq_right hb'])
      (fun b' hb' => funext fun s => by rw [BarGhost.setSlot_slot_ne _ hb', handIn_empty_slot]) hx
  have hm₁ := bar_mem_syncIds hk.ok hbp ho hss
  have he₁ : κ (.bar b s₁) = Res.emp := by
    have := hκ.1 _ hm₁; simp only [syncPiece] at this; rw [hbp, ho, hidle] at this; exact this
  by_cases hfull : ({ o with
      arrived := o.arrived ++ [(i, ({ key, tx := (π.up o.phase s₁ : Int), noComplete := nc,
                                      txBound := tb, needTested := nt, noExcess := ne } : BarArr))],
      tx := o.tx + π.up o.phase s₁ } : Bar).full = true
  · have hph1 : o'.phase = o.phase + 1 := by rw [ho']; unfold Bar.settle; simp [hfull]
    have hpre := hok.arrive_pend_pre (a := { key, tx := (π.up o.phase s₁ : Int), noComplete := nc,
                                             txBound := tb, needTested := nt,
                                             noExcess := ne }) hss hidle hn hkey
          (hok.obsGateAt_of_view hasks.2.2.2)
    have hall : ∀ s, s < π.slots → s ≠ s₁ →
        BarSlot.waitAt o.phase (bg.slot b s) = true :=
      fun s hs hne => by
        have := hpre.wait_all hfull (show o.phase < π.phases by omega) s hs
        simpa [hne] using this
    have e0 := barHeld_eq_hx (g₀, bg, rg, kd) k b
    have e1 := barHeld_eq_hx
        (g₀, (bg.handIn b o.phase s₁ BarView.empty).setSlot b s₁ (some (.pend i o.phase)), rg, kd)
      ((k.setBar o').upd i { th with status := .run c }) b
    dsimp only at e0 e1
    rw [congrFun hbx b] at e1
    refine sync_give_block sp hk.ok hκ hJ hdai hdh hP hids (ph := .bar b o.phase) ho
      (fun x _ hx => (hpo x hx).1) (fun x hx => (hpo x hx).2) (π.handIn_hand hd) ?_ ?_ ?_ ?_
    · intro r hr
      dsimp only at hr ⊢
      rw [← e0, barHeld_of hbp ho] at hr
      rw [← e1, barHeld_setSlot (bg := bg.handIn b o.phase s₁ BarView.empty) hbp hoK,
        handIn_empty_slot]
      exact hheld r hr
    · intro x hx
      rcases mem_barHx_lt hbp ho hx with ⟨s, hs, rfl⟩ | ⟨c', -, rfl⟩
      · by_cases hs₁ : s = s₁
        · subst hs₁; exact .inl he₁
        · obtain ⟨u, hu⟩ := waitAt_true (hall s hs hs₁)
          exact .inr (by rcases hu with hu | hu <;> simp only [syncTag, hu])
      · exact right_before hκ hbp ho c'
    · intro x hx
      rcases mem_barHx_lt hbp ho hx with ⟨s, hs, rfl⟩ | ⟨c', hc', rfl⟩
      · by_cases hs₁ : s = s₁
        · subst hs₁; exact .inl (by simp only [syncTag, setSlot_same])
        · obtain ⟨u, hu⟩ := waitAt_true (hall s hs hs₁)
          exact .inl (by rcases hu with hu | hu <;>
            simp only [syncTag, setSlot_same_ne hs₁, handIn_empty_slot, hu])
      · refine .inr fun r hr => ?_
        simp only [syncPiece] at hr
        rw [hbp', hoK] at hr
        dsimp only at hr
        have hpp := hok.arrive_pend_pre (a := { key, tx := (π.up o.phase s₁ : Int),
                                                noComplete := nc, txBound := tb, needTested := nt,
                                                noExcess := ne }) hss hidle hn hkey
          (hok.obsGateAt_of_view hasks.2.2.2)
        have hsl' : ((bg.handIn b o.phase s₁ BarView.empty).setSlot b s₁
            (some (.pend i o.phase))).slot b =
            fun s' => if s' = s₁ then some (.pend i o.phase) else bg.slot b s' := by
          funext s'; simp [BarGhost.setSlot, BarGhost.handIn, BarView.empty]
        rw [hsl'] at hr
        have hx : ∃ u, (if π.owner c' = s₁ then some (BarSlot.pend i o.phase)
            else bg.slot b (π.owner c')) = some (.wait u o.phase) ∨
            (if π.owner c' = s₁ then some (BarSlot.pend i o.phase)
            else bg.slot b (π.owner c')) = some (.pend u o.phase) := by
          by_cases ho1 : π.owner c' = s₁
          · exact ⟨i, .inr (by simp [ho1])⟩
          · obtain ⟨u, hu⟩ := waitAt_true (hall _ (π.owner_lt c' hc') ho1)
            exact ⟨u, by simpa [ho1] using hu⟩
        obtain ⟨u, hu⟩ := hx
        rw [heldR_next_emp π hph1
          (sl := fun s' => if s' = s₁ then some (.pend i o.phase) else bg.slot b s') hu
          (fun _ => hpp.next c' hc')] at hr
        exact hr
    · cases dk with
      | sync => exact .inr ⟨_, List.mem_singleton_self _, ⟨_, rfl⟩⟩
      | unsync => exact .inl hd.1
  · have hset : ({ o with
        arrived := o.arrived ++ [(i, ({ key, tx := (π.up o.phase s₁ : Int), noComplete := nc,
                                        txBound := tb, needTested := nt,
                                        noExcess := ne } : BarArr))],
        tx := o.tx + π.up o.phase s₁ } : Bar).settle = ({ o with
        arrived := o.arrived ++ [(i, ({ key, tx := (π.up o.phase s₁ : Int), noComplete := nc,
                                        txBound := tb, needTested := nt,
                                        noExcess := ne } : BarArr))],
        tx := o.tx + π.up o.phase s₁ } : Bar) := by
      unfold Bar.settle; simp [hfull]
    have hph' : o'.phase = o.phase := by rw [ho', hset]
    have hpt : ∀ x ∈ syncIds (g₀, bg, rg, kd) k, x ≠ .bar b s₁ →
        syncPiece (g₀, (bg.handIn b o.phase s₁ BarView.empty).setSlot b s₁ (some (.pend i o.phase)),
            rg, kd)
          ((k.setBar o').upd i { th with status := .run c }) x =
          syncPiece (g₀, bg, rg, kd) k x ∧
        syncTag (g₀, (bg.handIn b o.phase s₁ BarView.empty).setSlot b s₁ (some (.pend i o.phase)),
            rg, kd)
          ((k.setBar o').upd i { th with status := .run c }) x =
          syncTag (g₀, bg, rg, kd) k x := by
      intro x hm hne
      by_cases hob : x.obj? = some b
      · rcases x with ⟨b', s⟩ | ⟨b', c'⟩ | ⟨r, t⟩
        · simp only [SHx.obj?, Option.some.injEq] at hob; subst hob
          have hs₁ : s ≠ s₁ := fun e => hne (by rw [e])
          exact piece_bar_eq hbp hbp' ho hoK hph' (setSlot_same_ne hs₁)
        · simp only [SHx.obj?, Option.some.injEq] at hob; subst hob
          have hR : π.rIdx o.phase c' ≠ s₁ := by have := π.slots_le_rIdx o.phase c'; omega
          refine piece_right_eq hbp hbp' ho hoK hph' (setSlot_same_ne hR) ?_
          by_cases ho1 : π.owner c' = s₁
          · rw [π.lent_of_pend
              (show ((bg.handIn b' o.phase s₁ BarView.empty).setSlot b' s₁
                  (some (.pend i o.phase))).slot b'
                (π.owner c') = some (.pend i o.phase) by rw [ho1, setSlot_same]),
              π.lent_of_not_pend (by rw [ho1, hidle]; intro t n e; cases e), hph']
            simp
          · exact π.lent_congr hph' (setSlot_same_ne ho1)
        · simp [SHx.obj?] at hob
      · exact hpo x hob
    refine sync_give_one sp hκ hJ hdai hdh hP hids (x₁ := .bar b s₁) (ph := .bar b o.phase)
      hm₁ he₁ ?_ (fun x hm hne => (hpt x hm hne).1) (fun x hm hne => (hpt x hm hne).2) ?_ ?_
    · simp only [syncPiece]
      rw [hbp', hoK]
      dsimp only
      rw [setSlot_same]
      simp only [BarProtocol.held, hph', Nat.lt_irrefl, ↓reduceIte]
      exact π.handIn_hand hd
    · simp only [syncTag, setSlot_same]
    · cases dk with
      | sync => exact .inr ⟨_, List.mem_singleton_self _, ⟨_, rfl⟩⟩
      | unsync => exact .inl hd.1

/-- **A test that selects a pending slot's phase names it once completed**: with the barrier at
that phase or the next, the answer is the phase when the barrier is past it, and none before. -/
theorem testDone_eq_of_selects {sel : BarSel} {n : Nat} (hs : sel.Selects n) {o : Bar}
    (ho : n = o.phase ∨ n + 1 = o.phase) :
    o.testDone sel = if n < o.phase then some n else none := by
  cases sel with
  | phase m => simp only [BarSel.Selects] at hs; subst hs; rfl
  | parity p prior =>
    simp only [BarSel.Selects] at hs; subst hs
    simp only [Bar.testDone_parity]
    rcases ho with ho | ho <;> rw [← ho] <;>
      rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h] <;> omega

/-- **A move that takes out what one holder held**, the other live holders keeping their pieces
and tags or holding nothing before and after: `Flow.take` at the holder's phase. -/
theorem sync_take_one' (sp : PSpec p X (syncGhost X)) {po : POrc}
    {g g' : SyncG X Blk Loc Cell Info} {k k' : Cfg σ μ E C R} {i : Tid} {th : Thr σ μ E C R}
    {r : BarReq C} {l : List (Ev E M)} {rS cc h : Res Blk Loc Cell Info}
    {ρ : Tid → Res Blk Loc Cell Info} {κ : SHx → Res Blk Loc Cell Info}
    (hk : PInvXK sp po g k rS cc h ρ) (hκ : SyncOk g k κ) (hJ : JoinAll κ (syncIds g k) h)
    (hth : k.get i = some th) (hst : th.status = .blocked (.bar r))
    (hb : k.barMove (ε := ε) i th r = some (.ret l (.ok (), k')))
    (hok' : SyncOkAll BarCarry.none g' k') (hix : g'.1.ix = g.1.ix)
    (hvo : ∀ j, j ≠ i → g'.view j = g.view j)
    (hids : syncIds g' k' = syncIds g k) {x₁ : SHx} {ph : Ph} (hm₁ : x₁ ∈ syncIds g k)
    (hW' : ∀ ai, Res.Join (ρ i) (κ x₁) ai →
      ∀ th' : Thr σ μ E C R, k'.get i = some th' →
      stOf (syncGhost X : PGhost X σ μ E C R Blk Loc Cell Info).Joins
        (syncGhost X : PGhost X σ μ E C R Blk Loc Cell Info).joined
        (syncGhost X : PGhost X σ μ E C R Blk Loc Cell Info).ReqA sp.Inv sp.Post sp.Wt i
        (g.1.ix i) (g'.view i) th'.status (po.thr i) (k.stateOf p th) th.hist ai)
    (hp₁ : syncPiece g' k' x₁ Res.emp)
    (hpc : ∀ x ∈ syncIds g k, x ≠ x₁ →
      (syncPiece g' k' x = syncPiece g k x ∧ syncTag g' k' x = syncTag g k x) ∨
        (κ x = Res.emp ∧ syncPiece g' k' x Res.emp))
    (htg₁ : syncTag g k x₁ = some ph)
    (hdcond : κ x₁ = Res.emp ∨ ∃ pe, (i, pe) ∈ l ∧ pe.LeaveOf ph) :
    ∃ (g' : SyncG X Blk Loc Cell Info) (h' : Res Blk Loc Cell Info)
      (ρ' : Tid → Res Blk Loc Cell Info) (κ' : SHx → Res Blk Loc Cell Info),
      PInvXK sp po g' k' rS cc h' ρ' ∧ SyncOk g' k' κ' ∧ JoinAll κ' (syncIds g' k') h' ∧
      (∀ j, j ≠ i → ρ' j = ρ j) ∧
      (∀ hx, hx ∈ syncIds g k → hx ∉ syncIds g' k' → κ hx = Res.emp) ∧
      (∀ hx, hx ∈ syncIds g' k' → hx ∉ syncIds g k → κ' hx = Res.emp) ∧
      Flow (syncTag g k) (syncTag g' k') κ κ' (ρ i) (ρ' i) i l := by
  have hi := Cfg.mem_ids_of_get hth
  obtain ⟨bt, bb, w, hbt, hbh, -, -⟩ := hk.sum
  obtain ⟨O, hO, -⟩ := hbt.pick hi hk.ids.nodup
  obtain ⟨a, ha, -⟩ := Res.Join.assoc hO.comm hbh
  obtain ⟨h', hj1, hJO⟩ := hJ.pick hm₁ (syncIds_nodup _ _)
  obtain ⟨ai, hai, hai'⟩ := Res.Join.assoc' hj1 ha
  have hκ' : SyncOk g' k' (setR κ x₁ Res.emp) := by
    refine ⟨fun x hm => ?_, fun x hn => ?_⟩
    · rw [hids] at hm
      by_cases hx : x = x₁
      · subst hx; rw [setR_same]; exact hp₁
      · rw [setR_ne κ _ hx]
        rcases hpc x hm hx with ⟨hp, -⟩ | ⟨he, hp'⟩
        · rw [hp]; exact hκ.1 x hm
        · rw [he]; exact hp'
    · by_cases hx : x = x₁
      · subst hx; rw [setR_same]
      · rw [setR_ne κ _ hx]; exact hκ.2 x (hids ▸ hn)
  have hJ' : JoinAll (setR κ x₁ Res.emp) (syncIds g' k') h' := hids ▸ hJO
  have hH : syncHeld g' k' h' := by
    rw [syncHeld_eq g' k' hok'.2.1.nodup hok'.2.2.1.ids_nodup]
    exact sepAll_of_joinAll hJ' hκ'.1
  have hP := PInvXK.exchange (K := syncGhost X) sp hk hth hst hb hok' hix hvo ha hai'
    (hW' ai hai) hH
  refine ⟨g', h', setR ρ i ai, setR κ x₁ Res.emp, hP, hκ', hJ',
    fun j hj => setR_ne ρ _ hj, fun x hm hn' => absurd (hids ▸ hm) hn',
    fun x hm hn' => absurd (hids ▸ hm) hn', ?_⟩
  refine .take ph [x₁] (κ x₁) (κ x₁) Res.emp (by simp) (by rw [setR_same]; exact hai)
    ⟨Res.emp, (Res.Join.emp_left_iff.mpr rfl).comm, rfl⟩
    ⟨Res.emp, by rw [setR_same]; exact Res.Join.emp_left_iff.mpr rfl, rfl⟩
    (Res.Join.emp_left_iff.mpr rfl) (fun x hx' => ?_)
    (fun x hx' => .inr (by rw [List.mem_singleton] at hx'; subst hx'; exact htg₁))
    (fun x hx' => .inl (by rw [List.mem_singleton] at hx'; subst hx'; exact setR_same _ _ _))
    hdcond
  have hne : x ≠ x₁ := fun e => hx' (e ▸ List.mem_singleton_self _)
  by_cases hm : x ∈ syncIds g k
  · rcases hpc x hm hne with ⟨-, ht⟩ | ⟨he, -⟩
    · exact .inl ⟨setR_ne κ _ hne, ht⟩
    · exact .inr ⟨he, by rw [setR_ne κ _ hne]; exact he⟩
  · exact .inr ⟨hκ.2 x hm, by rw [setR_ne κ _ hne]; exact hκ.2 x hm⟩


/-- **Marking a barrier tested keeps the holders**, their pieces and their tags: they read the
barrier's phase only. -/
theorem sync_tested {k₁ : Cfg σ μ E C R} {b : Tid} {o : Bar} (ho : k₁.bar? b = some o)
    (t : Bool) :
    (∀ g : SyncG X Blk Loc Cell Info,
      syncIds g (k₁.setBar { o with tested := t }) = syncIds g k₁) ∧
    (∀ g : SyncG X Blk Loc Cell Info,
      syncPiece g (k₁.setBar { o with tested := t }) = syncPiece g k₁) ∧
    (∀ g : SyncG X Blk Loc Cell Info,
      syncTag g (k₁.setBar { o with tested := t }) = syncTag g k₁) := by
  have hbar : ∀ b', (k₁.setBar { o with tested := t }).bar? b' =
      if b' = b then some { o with tested := t } else k₁.bar? b' :=
    Cfg.bar?_setBar_of ho (by have e := Cfg.bar?_id ho; exact e)
  refine ⟨fun g => ?_, fun g => ?_, fun g => ?_⟩
  · have hx : barHx g.2.1 (k₁.setBar { o with tested := t }) = barHx g.2.1 k₁ :=
      funext fun b' => by
        unfold barHx; rw [hbar]
        by_cases h : b' = b
        · subst h; rw [ite_eq_left rfl, ho]; rcases g.2.1.protocol b' with _ | π <;> rfl
        · rw [ite_eq_right h]
    unfold syncIds; rw [Cfg.setBar_ids, hx]
  · funext x
    cases x with
    | bar b' s =>
      simp only [syncPiece]; rw [hbar]
      by_cases h : b' = b
      · subst h; rw [ite_eq_left rfl, ho]; rcases g.2.1.protocol b' with _ | π <;> rfl
      · rw [ite_eq_right h]
    | right b' c =>
      simp only [syncPiece]; rw [hbar]
      by_cases h : b' = b
      · subst h; rw [ite_eq_left rfl, ho]; rcases g.2.1.protocol b' with _ | π <;> rfl
      · rw [ite_eq_right h]
    | rdv r u => rfl
  · funext x
    cases x with
    | bar b' s => rfl
    | right b' c =>
      simp only [syncTag]; rw [hbar]
      by_cases h : b' = b
      · subst h; rw [ite_eq_left rfl, ho]; rcases g.2.1.protocol b' with _ | π <;> rfl
      · rw [ite_eq_right h]
    | rdv r u => rfl

/-- A barrier object replaced keeps `MeetsOk`: it reads the threads and the rendezvous only. -/
theorem meetsOk_setBar {rg : RdvGhost Blk Loc Cell Info} {k₁ : Cfg σ μ E C R}
    (h : MeetsOk rg k₁) (o : Bar) : MeetsOk rg (k₁.setBar o) :=
  h.frame rfl (fun _ h => h) (fun _ => Nat.le_refl _) (fun _ => rfl) h.active

/-- **A test that changes no slot moves nothing** (`Flow.keep`): the barrier's `tested` is only
kept or set (`htt`), the thread resumes at its control `c'` with its assertion there, and every
holder keeps its piece and its tag. -/
theorem sync_test_keep (sp : PSpec p X (syncGhost X)) {po : POrc}
    {g : SyncG X Blk Loc Cell Info} {k : Cfg σ μ E C R} {i : Tid} {th : Thr σ μ E C R}
    {b : Tid} {sel : BarSel} {f : Bool → C} {l : List (Ev E M)}
    {rS cc h : Res Blk Loc Cell Info} {ρ : Tid → Res Blk Loc Cell Info}
    {κ : SHx → Res Blk Loc Cell Info} {o : Bar} {t : Bool} {c' : C}
    (hk : PInvXK sp po g k rS cc h ρ) (hκ : SyncOk g k κ)
    (hJ : JoinAll κ (syncIds g k) h) (hth : k.get i = some th)
    (hst : th.status = .blocked (.bar (.test b sel f))) (ho : k.bar? b = some o)
    (htt : o.tested = true → t = true)
    (hb₀ : k.barMove (ε := ε) i th (.test b sel f) =
      some (.ret l (.ok (), (k.unblock i th c').setBar { o with tested := t })))
    (hF : sp.Inv i (g.1.ix i) (SyncG.view g i) c' (po.thr i) (k.stateOf p th) th.hist (ρ i)) :
    ∃ (g' : SyncG X Blk Loc Cell Info) (h' : Res Blk Loc Cell Info)
      (ρ' : Tid → Res Blk Loc Cell Info) (κ' : SHx → Res Blk Loc Cell Info),
      PInvXK sp po g' ((k.unblock i th c').setBar { o with tested := t }) rS cc h' ρ' ∧
      SyncOk g' ((k.unblock i th c').setBar { o with tested := t }) κ' ∧
      JoinAll κ' (syncIds g' ((k.unblock i th c').setBar { o with tested := t })) h' ∧
      (∀ j, j ≠ i → ρ' j = ρ j) ∧
      (∀ hx, hx ∈ syncIds g k →
        hx ∉ syncIds g' ((k.unblock i th c').setBar { o with tested := t }) → κ hx = Res.emp) ∧
      (∀ hx, hx ∈ syncIds g' ((k.unblock i th c').setBar { o with tested := t }) →
        hx ∉ syncIds g k → κ' hx = Res.emp) ∧
      Flow (syncTag g k) (syncTag g' ((k.unblock i th c').setBar { o with tested := t })) κ κ'
        (ρ i) (ρ' i) i l := by
  have hok0 := hk.ok
  obtain ⟨g₀, bg, rg, kd⟩ := g
  obtain ⟨hho, hbo, hmo, hko, hco, hcy, hmc⟩ := hok0
  have hi := Cfg.mem_ids_of_get hth
  have hget := Cfg.get_unblock k c' hth
  obtain ⟨hhas, hkid, hbw⟩ := Cfg.upd_facts hget
  have hbo' : BarsOk bg (k.unblock i th c') := by
    refine hbo.frame rfl hhas (fun t => by rw [hkid]; split <;> simp_all [Cfg.kidsOf])
      (fun t => by rw [hbw]; split <;> simp_all [Cfg.barWait_of_get hth, Status.barWait])
      (fun b' s' t n' π' hb' hs' hn' => ?_) fun b' s' t n' π' hb' hs' hn' => ?_
    · obtain ⟨th₀, h₀, hd, hj⟩ := hbo.active b' s' t n' π' hb' hs' hn'
      by_cases hti : t = i
      · subst hti
        exact ⟨{ th with status := .run c' }, by simp [hget], (fun _ h => by cases h),
          (fun _ _ h => by cases h)⟩
      · exact ⟨th₀, by rw [hget, ite_eq_right hti, h₀], hd, hj⟩
    · obtain ⟨th₀, h₀, hd, hj⟩ := hbo.active_pend b' s' t n' π' hb' hs' hn'
      by_cases hti : t = i
      · subst hti
        exact ⟨{ th with status := .run c' }, by simp [hget], (fun _ h => by cases h),
          (fun _ _ h => by cases h)⟩
      · exact ⟨th₀, by rw [hget, ite_eq_right hti, h₀], hd, hj⟩
  have hmo' : MeetsOk rg (k.unblock i th c') := hmo.frame rfl
    (fun t ht => by
      rw [Cfg.has_iff] at ht ⊢; obtain ⟨u, hu⟩ := ht; rw [hget t]
      by_cases hti : t = i
      · subst hti; exact ⟨{ th with status := .run c' }, by simp⟩
      · exact ⟨u, by simp [hti, hu]⟩)
    (fun t => by
      unfold Cfg.kidsOf; rw [hget t]
      by_cases hti : t = i
      · subst hti; simp [hth]
      · simp [hti])
    (fun t => by
      unfold Cfg.rdvWait; rw [hget t]
      by_cases ht : t = i
      · subst ht; simp [hth, hst, Status.rdvWait]
      · simp [ht])
    (fun r t u q π' hp hsl hah => by
      by_cases hu : u = i
      · subst hu
        exact ⟨{ th with status := .run c' }, by rw [hget u]; simp,
          fun v e => (by cases e), fun _ _ e => (by cases e)⟩
      · rw [hget u]; simp only [hu, ↓reduceIte]; exact hmo.active r t u q π' hp hsl hah)
  have hko' : KidsOk kd (k.unblock i th c') := fun t th₁ ht => by
    rw [hget t] at ht
    by_cases hti : t = i
    · subst hti; simp at ht; subst ht; exact hko t th hth
    · simp only [hti, ↓reduceIte] at ht; exact hko t th₁ ht
  have ho₁ : (k.unblock i th c').bar? b = some o := ho
  have hokA : SyncOkAll BarCarry.none (g₀, bg, rg, kd)
      ((k.unblock i th c').setBar { o with tested := t }) :=
    .of_six hmc hmo ⟨hho.upd hth hget rfl rfl, hbo'.setTested ho₁ t htt,
      meetsOk_setBar hmo' _, hko', hco,
      (hcy.of_bars (k' := k.unblock i th c') rfl).setTested ho₁ t⟩
  obtain ⟨hidsT, hpcT, htgT⟩ := sync_tested ho₁ t
  have hκ' : SyncOk (g₀, bg, rg, kd) ((k.unblock i th c').setBar { o with tested := t }) κ := by
    rw [SyncOk, hidsT, hpcT]; exact hκ
  have hJ' : JoinAll κ (syncIds (g₀, bg, rg, kd)
      ((k.unblock i th c').setBar { o with tested := t })) h := by rw [hidsT]; exact hJ
  have hH : syncHeld (g₀, bg, rg, kd) ((k.unblock i th c').setBar { o with tested := t }) h := by
    rw [syncHeld_eq _ _ hokA.2.1.nodup hmo'.ids_nodup]
    exact sepAll_of_joinAll hJ' hκ'.1
  obtain ⟨bt, bb, w, hbt, hbh, -, -⟩ := hk.sum
  obtain ⟨O, hO, -⟩ := hbt.pick hi hk.ids.nodup
  obtain ⟨a, ha, -⟩ := Res.Join.assoc hO.comm hbh
  have hP := PInvXK.exchange (K := syncGhost X) sp hk hth hst hb₀ (g' := (g₀, bg, rg, kd))
    hokA rfl (fun _ _ => rfl) ha ha
    (fun th' hth' => by
      have hth'' : (k.unblock i th c').get i = some th' := hth'
      rw [hget i] at hth''; simp only [ite_true, Option.some.injEq] at hth''; subst hth''
      show sp.Inv i (g₀.ix i) (SyncG.view (g₀, bg, rg, kd) i) c' (po.thr i)
        (k.stateOf p th) th.hist (ρ i)
      exact hF) hH
  exact ⟨(g₀, bg, rg, kd), h, setR ρ i (ρ i), κ, hP, hκ', hJ',
    fun j hj => setR_ne ρ _ hj, fun _ hm hn' => absurd (by rw [hidsT]; exact hm) hn',
    fun _ hm hn' => absurd (by rw [hidsT] at hm; exact hm) hn',
    .keep (setR_same _ _ _) fun _ => .inl ⟨rfl, by rw [htgT]; rfl⟩⟩

/-- **A test by an observer whose right carries a phase, finding it completed** (`Flow.keep`): the
right moves on a phase (`BarOk.obs_step`), the barrier's `tested` is kept or set, and no holder's
piece or tag changes: an observer right is no holder, and every piece and tag reads its entry only
as an idle one. -/
theorem sync_test_obs (sp : PSpec p X (syncGhost X)) {po : POrc}
    {g₀ : Ghost X} {bg : BarGhost Blk Loc Cell Info} {rg : RdvGhost Blk Loc Cell Info}
    {kd : Tid → Nat} {k : Cfg σ μ E C R} {i : Tid} {th : Thr σ μ E C R}
    {b : Tid} {sel : BarSel} {f : Bool → C} {l : List (Ev E M)}
    {rS cc h : Res Blk Loc Cell Info} {ρ : Tid → Res Blk Loc Cell Info}
    {κ : SHx → Res Blk Loc Cell Info} {o : Bar} {t : Bool} {c' : C}
    {π : BarProtocol Blk Loc Cell Info} {c n : Nat}
    (hk : PInvXK sp po (g₀, bg, rg, kd) k rS cc h ρ) (hκ : SyncOk (g₀, bg, rg, kd) k κ)
    (hJ : JoinAll κ (syncIds (g₀, bg, rg, kd) k) h) (hth : k.get i = some th)
    (hst : th.status = .blocked (.bar (.test b sel f))) (ho : k.bar? b = some o)
    (htt : o.tested = true → t = true)
    (hb₀ : k.barMove (ε := ε) i th (.test b sel f) =
      some (.ret l (.ok (), (k.unblock i th c').setBar { o with tested := t })))
    (hbp : bg.protocol b = some π) (hc : c < π.observers)
    (hsl : bg.slot b (π.oIdx c) = some (.idle i n)) (hn : n < π.phases) (hlt : n < o.phase)
    (hT : sp.Inv i (g₀.ix i) (g₀.perms i,
      (bg.view i).set b (π.oIdx c) (some (π, π.obsAt (n + 1))), rg.view i, kd i) c' (po.thr i)
      (k.stateOf p th) th.hist (ρ i)) :
    ∃ (g' : SyncG X Blk Loc Cell Info) (h' : Res Blk Loc Cell Info)
      (ρ' : Tid → Res Blk Loc Cell Info) (κ' : SHx → Res Blk Loc Cell Info),
      PInvXK sp po g' ((k.unblock i th c').setBar { o with tested := t }) rS cc h' ρ' ∧
      SyncOk g' ((k.unblock i th c').setBar { o with tested := t }) κ' ∧
      JoinAll κ' (syncIds g' ((k.unblock i th c').setBar { o with tested := t })) h' ∧
      (∀ j, j ≠ i → ρ' j = ρ j) ∧
      (∀ hx, hx ∈ syncIds (g₀, bg, rg, kd) k →
        hx ∉ syncIds g' ((k.unblock i th c').setBar { o with tested := t }) → κ hx = Res.emp) ∧
      (∀ hx, hx ∈ syncIds g' ((k.unblock i th c').setBar { o with tested := t }) →
        hx ∉ syncIds (g₀, bg, rg, kd) k → κ' hx = Res.emp) ∧
      Flow (syncTag (g₀, bg, rg, kd) k)
        (syncTag g' ((k.unblock i th c').setBar { o with tested := t })) κ κ'
        (ρ i) (ρ' i) i l := by
  have hok0 := hk.ok
  obtain ⟨hho, hbo, hmo, hko, hco, hcy, hmc⟩ := hok0
  have hi := Cfg.mem_ids_of_get hth
  have hget := Cfg.get_unblock k c' hth
  obtain ⟨o₀, ho₀, hok⟩ := hbo.object b π hbp
  rw [ho] at ho₀; cases ho₀
  generalize hbg' : bg.setSlot b (π.oIdx c) (some (.idle i (π.obsAt (n + 1)))) = bg'
  have hs' : ∀ b' s', bg'.slot b' s' =
      if b' = b ∧ s' = π.oIdx c then some (.idle i (π.obsAt (n + 1))) else bg.slot b' s' :=
    fun _ _ => by rw [← hbg']; rfl
  have hshape : ∀ b' s', bg'.slot b' s' = bg.slot b' s' ∨
      ∃ x y, bg'.slot b' s' = some (.idle i x) ∧ bg.slot b' s' = some (.idle i y) := by
    intro b' s'; rw [hs']; split
    · next he => exact .inr ⟨_, n, rfl, by rw [he.1, he.2, hsl]⟩
    · exact .inl rfl
  have hp' : bg'.protocol = bg.protocol := by rw [← hbg']; rfl
  have hbar : ∀ b', (k.unblock i th c').bar? b' = if b' = b then some o else k.bar? b' :=
    fun b' => by
      rw [show (k.unblock i th c').bar? b' = k.bar? b' from Cfg.bar?_of_bars rfl b']
      by_cases hb : b' = b
      · rw [ite_eq_left hb, hb, ho]
      · rw [ite_eq_right hb]
  have hbo' : BarsOk bg' (k.unblock i th c') := by
    rw [← hbg']
    exact hbo.move hth hget rfl hbar (fun o'' ho'' => .inl ho'') rfl hbp ho
      (hok.obs_step hc hsl hn hlt) (fun t ht => .inl ht) ⟨_, hsl, rfl⟩
      (fun sg' e => by cases e; rfl)
      (fun b'' n' h => by rw [hst] at h; cases h)
      (fun b'' n' => ⟨(fun h => by cases h), (fun ⟨_, e⟩ => by cases e)⟩)
      (fun n' e => by cases e) (fun n' e => by cases e)
      ⟨(fun _ h => by cases h), (fun _ _ h => by cases h)⟩
  have hmo' : MeetsOk rg (k.unblock i th c') := hmo.frame rfl
    (fun t ht => by
      rw [Cfg.has_iff] at ht ⊢; obtain ⟨u, hu⟩ := ht; rw [hget t]
      by_cases hti : t = i
      · subst hti; exact ⟨{ th with status := .run c' }, by simp⟩
      · exact ⟨u, by simp [hti, hu]⟩)
    (fun t => by
      unfold Cfg.kidsOf; rw [hget t]
      by_cases hti : t = i
      · subst hti; simp [hth]
      · simp [hti])
    (fun t => by
      unfold Cfg.rdvWait; rw [hget t]
      by_cases ht : t = i
      · subst ht; simp [hth, hst, Status.rdvWait]
      · simp [ht])
    (fun r t u q π' hp hsl₁ hah => by
      by_cases hu : u = i
      · subst hu
        exact ⟨{ th with status := .run c' }, by rw [hget u]; simp,
          fun v e => (by cases e), fun _ _ e => (by cases e)⟩
      · rw [hget u]; simp only [hu, ↓reduceIte]; exact hmo.active r t u q π' hp hsl₁ hah)
  have hko' : KidsOk kd (k.unblock i th c') := fun t th₁ ht => by
    rw [hget t] at ht
    by_cases hti : t = i
    · subst hti; simp at ht; subst ht; exact hko t th hth
    · simp only [hti, ↓reduceIte] at ht; exact hko t th₁ ht
  -- the tester waits at no meeting, so its right's level is free across kinds
  have hri : ∀ r j v, rg.slot r i ≠ some (.wait j v) := fun r j v hw => by
    obtain ⟨m, -, hw'⟩ := hmo.slot_waits r i j v hw
    unfold Cfg.rdvWait at hw'; simp [hth, hst, Status.rdvWait] at hw'
  have hco' : CrossOk bg' rg := by
    refine ⟨fun b₁ s₁ t₁ n₁ π₁ r t' p π' h1 h2 h3 h4 => ?_,
      fun r t₁ j v π₁ b₁ s₁ n₁ π' h1 h2 h3 h4 h5 => ?_,
      fun r t₁ j v π₁ b₁ s₁ n₁ π' h1 h2 h3 h4 h5 => ?_⟩
    · rcases hshape b₁ s₁ with e | ⟨x, y, e1, -⟩
      · rw [e] at h1; exact hco.bar b₁ s₁ t₁ n₁ π₁ r t' p π' h1 (by rwa [hp'] at h2) h3 h4
      · rw [e1] at h1; cases h1
    · rcases hshape b₁ s₁ with e | ⟨x, y, e1, -⟩
      · rw [e] at h3; exact hco.rdv r t₁ j v π₁ b₁ s₁ n₁ π' h1 h2 h3 (by rwa [hp'] at h4) h5
      · rw [e1] at h3; cases h3; exact absurd h1 (hri r j v)
    · rcases hshape b₁ s₁ with e | ⟨x, y, e1, -⟩
      · rw [e] at h3; exact hco.rdv_pend r t₁ j v π₁ b₁ s₁ n₁ π' h1 h2 h3 (by rwa [hp'] at h4) h5
      · rw [e1] at h3; cases h3
  have ho₁ : (k.unblock i th c').bar? b = some o := ho
  have hcy' : CarryOk BarCarry.none bg' (k.unblock i th c') := by
    rw [← hbg']
    exact hcy.setObs hbp (by have := π.banks_le_oIdx c; omega) hsl _ fun b' =>
      Cfg.bar?_of_bars rfl b'
  have hokA : SyncOkAll BarCarry.none (g₀, bg', rg, kd)
      ((k.unblock i th c').setBar { o with tested := t }) := by
    rw [← hbg']
    rw [← hbg'] at hbo' hco' hcy'
    exact .of_six hmc hmo ⟨hho.upd hth hget rfl rfl, hbo'.setTested ho₁ t htt,
      meetsOk_setBar hmo' _, hko', hco', hcy'.setTested ho₁ t⟩
  obtain ⟨hidsT, hpcT, htgT⟩ := sync_tested ho₁ t
  -- ids, pieces and tags read the observer right's entry only as an idle one
  have hids' : ∀ k₁ : Cfg σ μ E C R, syncIds (g₀, bg', rg, kd) k₁ = syncIds (g₀, bg, rg, kd) k₁ :=
    fun k₁ => by unfold syncIds barHx; rw [hp']
  have hheld : ∀ (π' : BarProtocol Blk Loc Cell Info) o' b' s,
      π'.held o' (bg'.slot b' s) s = π'.held o' (bg.slot b' s) s := fun π' o' b' s => by
    rcases hshape b' s with e | ⟨x, y, e1, e2⟩
    · rw [e]
    · rw [e1, e2]; rfl
  have hheldR : ∀ (π' : BarProtocol Blk Loc Cell Info) o' b' s c₁,
      π'.heldR o' (bg'.slot b' s) c₁ = π'.heldR o' (bg.slot b' s) c₁ := fun π' o' b' s c₁ => by
    rcases hshape b' s with e | ⟨x, y, e1, e2⟩
    · rw [e]
    · rw [e1, e2]; rfl
  have hlent : ∀ (π' : BarProtocol Blk Loc Cell Info) o' b' c₁,
      π'.lent o' (bg'.slot b') c₁ = π'.lent o' (bg.slot b') c₁ := fun π' o' b' c₁ => by
    unfold BarProtocol.lent
    rcases hshape b' (π'.owner c₁) with e | ⟨x, y, e1, e2⟩
    · rw [e]
    · rw [e1, e2]
  have hpc : ∀ k₁ : Cfg σ μ E C R, syncPiece (g₀, bg', rg, kd) k₁ = syncPiece (g₀, bg, rg, kd) k₁ :=
    fun k₁ => by
      funext hx
      cases hx with
      | bar b' s => simp only [syncPiece, hp', hheld]
      | right b' c₁ => simp only [syncPiece, hp', hlent, hheldR]
      | rdv r t' => rfl
  have htg : ∀ k₁ : Cfg σ μ E C R, syncTag (g₀, bg', rg, kd) k₁ = syncTag (g₀, bg, rg, kd) k₁ :=
    fun k₁ => by
      funext hx
      cases hx with
      | bar b' s =>
        simp only [syncTag]
        rcases hshape b' s with e | ⟨x, y, e1, e2⟩
        · rw [e]
        · rw [e1, e2]
      | right b' c₁ =>
        simp only [syncTag, hp']
        cases bg.protocol b' with
        | none => rfl
        | some π' =>
          cases k₁.bar? b' with
          | none => rfl
          | some o' =>
            dsimp only
            rcases hshape b' (π'.rIdx o'.phase c₁) with e | ⟨x, y, e1, e2⟩
            · rw [e]
            · rw [e1, e2]; simp
      | rdv r t' => rfl
  have hκ' : SyncOk (g₀, bg', rg, kd) ((k.unblock i th c').setBar { o with tested := t }) κ := by
    rw [SyncOk, hids', hpc, hidsT, hpcT]; exact hκ
  have hJ' : JoinAll κ (syncIds (g₀, bg', rg, kd)
      ((k.unblock i th c').setBar { o with tested := t })) h := by rw [hids', hidsT]; exact hJ
  have hH : syncHeld (g₀, bg', rg, kd) ((k.unblock i th c').setBar { o with tested := t }) h := by
    rw [syncHeld_eq _ _ hokA.2.1.nodup hmo'.ids_nodup]
    exact sepAll_of_joinAll hJ' hκ'.1
  obtain ⟨bt, bb, w, hbt, hbh, -, -⟩ := hk.sum
  obtain ⟨O, hO, -⟩ := hbt.pick hi hk.ids.nodup
  obtain ⟨a, ha, -⟩ := Res.Join.assoc hO.comm hbh
  have hvo : ∀ j, j ≠ i → SyncG.view (g₀, bg', rg, kd) j = SyncG.view (g₀, bg, rg, kd) j :=
    fun j hj => by
      rw [SyncOkAll.view_eq hokA, SyncOkAll.view_eq hk.ok, ← hbg',
        view_setSlot_other hbp hsl rfl (fun sg' e => by cases e; rfl) hj]
  have hP := PInvXK.exchange (K := syncGhost X) sp hk hth hst hb₀ (g' := (g₀, bg', rg, kd))
    hokA rfl hvo ha ha
    (fun th' hth' => by
      have hth'' : (k.unblock i th c').get i = some th' := hth'
      rw [hget i] at hth''; simp only [ite_true, Option.some.injEq] at hth''; subst hth''
      show sp.Inv i (g₀.ix i) (SyncG.view (g₀, bg', rg, kd) i) c' (po.thr i)
        (k.stateOf p th) th.hist (ρ i)
      rw [SyncOkAll.view_eq hokA, ← hbg']
      have hvi : (bg.setSlot b (π.oIdx c) (some (.idle i (π.obsAt (n + 1))))).view i =
          (bg.view i).set b (π.oIdx c) (some (π, π.obsAt (n + 1))) := by
        rw [BarGhost.setSlot_view bg hbp]; simp [BarSlot.who, BarSlot.entry]
      rw [hvi]; exact hT) hH
  exact ⟨(g₀, bg', rg, kd), h, setR ρ i (ρ i), κ, hP, hκ', hJ',
    fun j hj => setR_ne ρ _ hj,
    fun _ hm hn' => absurd (by rw [hids', hidsT]; exact hm) hn',
    fun _ hm hn' => absurd (by rw [hids', hidsT] at hm; exact hm) hn',
    .keep (setR_same _ _ _) fun _ => .inl ⟨rfl, by rw [htg, htgT]; rfl⟩⟩

/-- **A test moves resources as `Flow.keep` or `Flow.take` says**: the thread's slot is pending at
the phase the test selects. A false answer changes nothing. A true one is the slot's leave of the
completed phase: the test marks the barrier tested first (`Bar.observe`), so the slot, idle at the
next phase, has seen its phase tested (`BarOk.polled`, `BarOk.test_leave`); the slot, tagged with
the phase, held its `post`, which goes to the thread (`barObligation`); the slot is idle after it,
and the rights of the next phase lent to it are issued, holding nothing before and after. Every
other holder keeps its piece and tag. -/
theorem sync_move_test (sp : PSpec p X (syncGhost X)) {po : POrc}
    {g : SyncG X Blk Loc Cell Info} {k k' : Cfg σ μ E C R} {i : Tid} {th : Thr σ μ E C R}
    {b : Tid} {sel : BarSel} {f : Bool → C} {l : List (Ev E M)}
    {rS cc h : Res Blk Loc Cell Info} {ρ : Tid → Res Blk Loc Cell Info}
    {κ : SHx → Res Blk Loc Cell Info} (hk : PInvXK sp po g k rS cc h ρ) (hκ : SyncOk g k κ)
    (hJ : JoinAll κ (syncIds g k) h) (hth : k.get i = some th)
    (hst : th.status = .blocked (.bar (.test b sel f)))
    (hb : k.barMove (ε := ε) i th (.test b sel f) = some (.ret l (.ok (), k'))) :
    ∃ (g' : SyncG X Blk Loc Cell Info) (h' : Res Blk Loc Cell Info)
      (ρ' : Tid → Res Blk Loc Cell Info) (κ' : SHx → Res Blk Loc Cell Info),
      PInvXK sp po g' k' rS cc h' ρ' ∧ SyncOk g' k' κ' ∧ JoinAll κ' (syncIds g' k') h' ∧
      (∀ j, j ≠ i → ρ' j = ρ j) ∧
      (∀ hx, hx ∈ syncIds g k → hx ∉ syncIds g' k' → κ hx = Res.emp) ∧
      (∀ hx, hx ∈ syncIds g' k' → hx ∉ syncIds g k → κ' hx = Res.emp) ∧
      Flow (syncTag g k) (syncTag g' k') κ κ' (ρ i) (ρ' i) i l := by
  have hok0 := hk.ok
  obtain ⟨g₀, bg, rg, kd⟩ := g
  have hMV : bg.mview = bg.view := SyncOkAll.mview_eq hk.ok
  obtain ⟨hho, hbo, hmo, hko, hco, hcy, hmc⟩ := hok0
  have hi := Cfg.mem_ids_of_get hth
  have hthj : th.joined = false := joined_false hk.jd hth (by rw [hst]; intro r h; cases h)
  have hA0 := hk.ta i hi
  rw [threadAssn_of hth hthj, hst] at hA0
  rw [SyncOkAll.ghost_view hk.ok] at hA0
  have hb₀ := hb
  simp only [Cfg.barMove] at hb
  cases ho : k.bar? b with
  | none => simp [ho] at hb
  | some o =>
  have hfr : o.freed = false := by
    have hex : ∃ s' π' e, bg.view i b s' = some (π', e) := by
      rcases hA0 with ⟨s₁, π, n, hv, -⟩ | ⟨cq, π, hvq, -⟩ | ⟨cq, π, n, hvq, -⟩
      · exact ⟨_, _, _, hv⟩
      · exact ⟨_, _, _, hvq⟩
      · exact ⟨_, _, _, hvq⟩
    obtain ⟨s', π', e, hv'⟩ := hex
    obtain ⟨hbp, -⟩ := BarGhost.view_eq_some hv'
    obtain ⟨o₀, ho₀, hok⟩ := hbo.object b π' hbp
    rw [ho] at ho₀; cases ho₀; exact hok.unfreed
  simp only [ho, hfr, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, T.ret.injEq,
    Prod.mk.injEq] at hb
  obtain ⟨rfl, -, rfl⟩ := hb
  obtain ⟨t, ht⟩ := o.observe_eq sel
  have hkt : ∀ c', (k.setBar (o.observe sel)).unblock i th c' =
      (k.unblock i th c').setBar { o with tested := t } := fun c' => by rw [ht]; rfl
  rw [hkt] at hb₀ ⊢
  -- the test keeps the barrier's `tested` or sets it
  have htt : o.tested = true → t = true := fun h0 => by
    have e := o.observe_tested sel; rw [ht] at e; exact e.trans (by rw [h0]; rfl)
  rcases hA0 with ⟨s₁, π, n, hv, hsel, hF, hT⟩ | ⟨cq, π, hvq, hcq, hF, hT⟩ |
    ⟨cq, π, n, hvq, hcq, hnq, hselq, -, hF, hT⟩
  rotate_left
  · exact sync_test_keep sp hk hκ hJ hth hst ho htt hb₀
      (by rw [SyncOkAll.view_eq hk.ok]; cases o.answer sel
          · exact hF
          · exact hT)
  · -- a test by an observer whose right carries a phase: the barrier is at its phase or the next
    change bg.view i b (π.oIdx cq) = some (π, n) at hvq
    obtain ⟨hbp, sg, hsl, hwho, hph⟩ := BarGhost.view_eq_some hvq
    obtain ⟨o₀, ho₀, hok⟩ := hbo.object b π hbp
    rw [ho] at ho₀; cases ho₀
    have hsl' : bg.slot b (π.oIdx cq) = some (.idle i n) := by
      rcases hok.obs cq hcq with e | ⟨t', m, e⟩ <;> rw [hsl] at e <;> cases e
      simp only [BarSlot.who, BarSlot.entry] at hwho hph; subst hwho; rw [hph] at hsl; exact hsl
    have hans := BarSel.answer_of_selects hselq (hok.obs_lag hcq hsl' hnq)
    by_cases hlt : n < o.phase
    · rw [hans, decide_eq_true hlt] at hb₀ ⊢
      exact sync_test_obs sp hk hκ hJ hth hst ho htt hb₀ hbp hcq hsl' hnq hlt hT
    · rw [hans, decide_eq_false hlt] at hb₀ ⊢
      exact sync_test_keep sp hk hκ hJ hth hst ho htt hb₀
        (by rw [SyncOkAll.view_eq hk.ok]; exact hF)
  change bg.view i b s₁ = some (π, π.phases + 2 + n) at hv
  obtain ⟨hbp, sg, hsl, hwho, hph⟩ := BarGhost.view_eq_some hv
  obtain ⟨o₀, ho₀, hok⟩ := hbo.object b π hbp
  rw [ho] at ho₀; cases ho₀
  have hpend : bg.slot b s₁ = some (.pend i n) := by
    cases sg with
    | idle t m =>
      simp only [BarSlot.entry] at hph; have := hok.idle_le hsl; omega
    | wait t m =>
      simp only [BarSlot.entry] at hph
      have := hok.slot s₁ (hok.wait_lt hsl); rw [hsl] at this; have := this.1; omega
    | pend t m =>
      simp only [BarSlot.who, BarSlot.entry] at hwho hph; subst hwho
      rw [show m = n by omega] at hsl; exact hsl
  have hss := hok.pend_lt hpend
  have hso := hok.slot s₁ hss
  rw [hpend] at hso
  rw [testDone_eq_of_selects hsel hso.2, BarSel.answer_of_selects hsel hso.2] at hb₀ ⊢
  have hirw : k.rdvWait i = none := by
    unfold Cfg.rdvWait; rw [hth]; simp [hst, Status.rdvWait]
  have hm₁ : SHx.bar b s₁ ∈ syncIds (g₀, bg, rg, kd) k := bar_mem_syncIds hk.ok hbp ho hss
  by_cases hn : n < o.phase
  · rw [decide_eq_true hn] at hb₀ ⊢
    simp only [hn, ↓reduceIte] at hb₀ ⊢
    have hn1 : n + 1 = o.phase := by rcases hso.2 with h1 | h1 <;> omega
    have hget := Cfg.get_unblock k (f true) hth
    have hbars : (k.unblock i th (f true)).bars = k.bars := rfl
    have hbar : ∀ b', (k.unblock i th (f true)).bar? b' = if b' = b then some o else k.bar? b' :=
        fun b' => by
      rw [Cfg.bar?_of_bars hbars]; by_cases h : b' = b
      · subst h; simp [ho]
      · simp [h]
    have hoK : (k.unblock i th (f true)).bar? b = some o := by rw [hbar]; simp
    -- the test observed the completed phase, so the barrier is tested before the slot leaves it
    have htT : t = true := by
      have e := o.observe_tested sel
      rw [ht, testDone_eq_of_selects hsel hso.2] at e
      simpa [hn, show o.phase - 1 = n by omega] using e
    obtain ⟨hok', -⟩ := (hok.tested t htt).test_leave hpend hn htT
    have hbarT : ∀ b', ((k.unblock i th (f true)).setBar { o with tested := t }).bar? b' =
        if b' = b then some { o with tested := t } else k.bar? b' := fun b' => by
      rw [Cfg.bar?_setBar_of (o' := { o with tested := t }) hoK (Cfg.bar?_id ho : o.id = b) b',
        Cfg.bar?_of_bars hbars]
    have hX : ∀ s', π.issues n s₁ s' = true → s' ≠ s₁ ∧ bg.slot b s' = none := by
      intro s' hx
      obtain ⟨-, c', hc', hown, rfl⟩ := π.issues_iff.1 hx
      refine ⟨by have := π.slots_le_rIdx (n + 1) c'; omega, ?_⟩
      rw [hn1]
      exact hok.lent_none c' hc'
        (by rw [BarProtocol.lent_of_pend (by rw [hown]; exact hpend)]; simp [hn1])
    have hviewi : ((bg.issue b (π.issues n s₁) i (n + 1)).setSlot b s₁
        (some (.idle i (n + 1)))).view i = (bg.view i).arriveSet π b s₁ n := by
      funext b' s'
      rw [BarView.arriveSet_apply]
      simp only [BarGhost.view, BarGhost.setSlot, BarGhost.issue]
      by_cases hb' : b' = b
      · subst hb'
        rw [hbp]
        by_cases e1 : s' = s₁
        · subst e1; simp [BarSlot.who, BarSlot.entry]
        · by_cases e2 : π.issues n s₁ s' = true
          · simp [e1, e2, BarSlot.who, BarSlot.entry]
          · simp [e1, e2]
      · simp [hb']
    have hs₁ : (bg.issue b (π.issues n s₁) i (n + 1)).slot b s₁ = some (.pend i n) := by
      simp [BarGhost.issue, π.issues_lt hss, hpend]
    have hsl : ∀ b' s', ((bg.issue b (π.issues n s₁) i (n + 1)).setSlot b s₁
        (some (.idle i (n + 1)))).slot b' s' =
        if b' = b ∧ s' = s₁ then some (.idle i (n + 1)) else
        if b' = b ∧ π.issues n s₁ s' = true then some (.idle i (n + 1)) else
        bg.slot b' s' := fun b' s' => rfl
    have hbo' : BarsOk ((bg.issue b (π.issues n s₁) i (n + 1)).setSlot b s₁
        (some (.idle i (n + 1)))) ((k.unblock i th (f true)).setBar { o with tested := t }) :=
      hbo.moveIssue (X := π.issues n s₁) (m := n + 1) (th' := { th with status := .run (f true) })
        hth (fun u => by rw [Cfg.get_setBar]; exact hget u) rfl hbarT
        (fun o'' ho'' => by
          rcases Cfg.mem_setBar ho'' with h | h
          · exact .inl (by rw [← hbars]; exact h)
          · exact .inr (by rw [h]; exact (Cfg.bar?_id ho : o.id = b)))
        (by rw [Cfg.setBar_ids, hbars]) hbp ho hok' (fun t ht => .inl ht) ⟨_, hpend, rfl⟩
        (fun sg' e => by cases e; rfl) hX
        (fun b'' n' h => by rw [hst] at h; cases h)
        (fun b'' n' => ⟨(fun h => by cases h), (fun ⟨_, e⟩ => by cases e)⟩)
        (fun n' e => by cases e) (fun n' e => by cases e)
        ⟨(fun _ h => by cases h), (fun _ _ h => by cases h)⟩
    have hmo' : MeetsOk rg (k.unblock i th (f true)) := hmo.frame rfl
      (fun t ht => by
        rw [Cfg.has_iff] at ht ⊢; obtain ⟨u, hu⟩ := ht; rw [hget t]
        by_cases hti : t = i
        · subst hti; exact ⟨{ th with status := .run (f true) }, by simp⟩
        · exact ⟨u, by simp [hti, hu]⟩)
      (fun t => by
        unfold Cfg.kidsOf; rw [hget t]
        by_cases hti : t = i
        · subst hti; simp [hth]
        · simp [hti])
      (fun t => by
        unfold Cfg.rdvWait; rw [hget t]
        by_cases ht : t = i
        · subst ht; simp [hth, hst, Status.rdvWait]
        · simp [ht])
      (fun r t u q π' hp hsl hah => by
        by_cases hu : u = i
        · subst hu
          exact ⟨{ th with status := .run (f true) }, by rw [hget u]; simp,
            fun v e => (by cases e), fun _ _ e => (by cases e)⟩
        · rw [hget u]; simp only [hu, ↓reduceIte]; exact hmo.active r t u q π' hp hsl hah)
    have hko' : KidsOk kd (k.unblock i th (f true)) := fun t th₁ ht => by
      rw [hget t] at ht
      by_cases hti : t = i
      · subst hti; simp at ht; subst ht; exact hko t th hth
      · simp only [hti, ↓reduceIte] at ht; exact hko t th₁ ht
    have hco' : CrossOk ((bg.issue b (π.issues n s₁) i (n + 1)).setSlot b s₁
        (some (.idle i (n + 1)))) rg := by
      refine ⟨fun b' s t n' π₁ r t' q π' hs' hp hs'' hp' => ?_,
        fun r t j v π₁ b' s n' π' hs' hp hs'' hp' hn' => ?_,
        fun r t j v π₁ b' s n' π' hs' hp hs'' hp' hn' => ?_⟩
      · rw [hsl] at hs'
        split at hs'
        · cases hs'
        · split at hs'
          · cases hs'
          · exact hco.bar b' s t n' π₁ r t' q π' hs' hp hs'' hp'
      · rw [hsl] at hs''
        split at hs''
        · cases hs''
          obtain ⟨m, -, hw⟩ := hmo.slot_waits r i j v hs'
          rw [hirw] at hw; cases hw
        · split at hs''
          · cases hs''
            obtain ⟨m, -, hw⟩ := hmo.slot_waits r i j v hs'
            rw [hirw] at hw; cases hw
          · exact hco.rdv r t j v π₁ b' s n' π' hs' hp hs'' hp' hn'
      · rw [hsl] at hs''
        split at hs''
        · cases hs''
        · split at hs''
          · cases hs''
          · exact hco.rdv_pend r t j v π₁ b' s n' π' hs' hp hs'' hp' hn'
    have ho₁ : (k.unblock i th (f true)).bar? b = some o := ho
    have hokA' : SyncOkAll BarCarry.none (g₀, (bg.issue b (π.issues n s₁) i (n + 1)).setSlot b s₁
        (some (.idle i (n + 1))), rg, kd)
        ((k.unblock i th (f true)).setBar { o with tested := t }) :=
      .of_six hmc hmo ⟨hho.upd hth hget rfl rfl, hbo', meetsOk_setBar hmo' _, hko', hco',
        CarryOk.setTested (bg := (bg.issue b (π.issues n s₁) i (n + 1)).setSlot b s₁
          (some (.idle i (n + 1)))) (hcy.leave_move (sl := s₁) hbp ho rfl rfl rfl rfl
          (fun b' s' hb' => by rw [BarGhost.setSlot_slot_ne _ hb', BarGhost.issue_slot_ne _ hb'])
          (fun s' hs' => by
            have h1 : s' ≠ s₁ := by omega
            have h2 : π.issues n s₁ s' = false := by
              cases e : π.issues n s₁ s'
              · rfl
              · obtain ⟨-, c', hc', -, rfl⟩ := π.issues_iff.1 e
                have := π.rIdx_lt (n + 1) hc'; omega
            simp [BarGhost.setSlot, BarGhost.issue, h1, h2]) hbar
          (fun s' hs' hne => by simp [BarGhost.setSlot, BarGhost.issue, hne, π.issues_lt hs'])
          (fun m => by simp [BarGhost.setSlot, BarSlot.waitAt])) ho₁ t⟩
    have hbp' : ((bg.issue b (π.issues n s₁) i (n + 1)).setSlot b s₁
        (some (.idle i (n + 1)))).protocol b = some π := hbp
    have hpo : ∀ x : SHx, x.obj? ≠ some b →
        syncPiece (g₀, (bg.issue b (π.issues n s₁) i (n + 1)).setSlot b s₁
          (some (.idle i (n + 1))), rg, kd) (k.unblock i th (f true)) x =
          syncPiece (g₀, bg, rg, kd) k x ∧
        syncTag (g₀, (bg.issue b (π.issues n s₁) i (n + 1)).setSlot b s₁
          (some (.idle i (n + 1))), rg, kd) (k.unblock i th (f true)) x =
          syncTag (g₀, bg, rg, kd) k x :=
      fun x hx => piece_other (g := (g₀, bg, rg, kd))
        (g' := (g₀, (bg.issue b (π.issues n s₁) i (n + 1)).setSlot b s₁
          (some (.idle i (n + 1))), rg, kd)) (fun _ => rfl) rfl
        (fun b' hb' => by rw [hbar, ite_eq_right hb'])
        (fun b' hb' => funext fun s => by
          rw [BarGhost.setSlot_slot_ne _ hb', BarGhost.issue_slot_ne _ hb']) hx
    obtain ⟨hidsT, hpcT, htgT⟩ := sync_tested ho₁ t
    refine sync_take_one' sp hk hκ hJ hth hst hb₀ hokA' rfl
      (fun j hj => by
        simp only [SyncG.view, hMV, hokA'.bar_mview]
        rw [view_setSlot_other (bg := bg.issue b (π.issues n s₁) i (n + 1)) hbp hs₁ rfl
          (fun sg' e => by cases e; rfl) hj,
          BarGhost.issue_view_other (fun s hx => (hX s hx).2) hj])
      (by rw [hidsT]; rfl) (x₁ := .bar b s₁) (ph := .bar b n) hm₁
      (fun ai hai th' hth' => ?_) ?_ ?_ ?_
      (.inr ⟨_, List.mem_singleton_self _, .inr ⟨o.phase, _, rfl⟩⟩)
    · have hth'' : (k.unblock i th (f true)).get i = some th' := hth'
      rw [hget i] at hth''; simp only [ite_true, Option.some.injEq] at hth''; subst hth''
      have hpost : π.post n s₁ (κ (.bar b s₁)) := by
        have := hκ.1 _ hm₁
        simp only [syncPiece] at this
        rw [hbp, ho, hpend] at this
        simpa only [BarProtocol.held, hn, ↓reduceIte] using this
      show sp.Inv i (g₀.ix i) (SyncG.view (g₀, (bg.issue b (π.issues n s₁) i (n + 1)).setSlot
        b s₁ (some (.idle i (n + 1))), rg, kd) i) (f true) (po.thr i) (k.stateOf p th) th.hist
        ai
      have hob := sp.ob.1 i (g₀.ix i)
        (SyncG.view (g₀, (bg.issue b (π.issues n s₁) i (n + 1)).setSlot b s₁
          (some (.idle i (n + 1))), rg, kd) i) b n (f true) s₁ π (po.thr i) (k.stateOf p th)
        th.hist ai ?_ (fun _ => BarView.empty) BarView.empty rfl
        (BarView.empty_carried b)
        ⟨ρ i, κ (.bar b s₁), hai, ?_, hpost⟩
      · simp only [BarView.union_empty] at hob; exact hob
      · show ((bg.issue b (π.issues n s₁) i (n + 1)).setSlot b s₁
          (some (.idle i (n + 1)))).mview i b s₁ = _
        rw [hokA'.bar_mview, hviewi]; simp [BarView.arriveSet_apply]
      · simp only [SyncG.view, hokA'.bar_mview]; rw [hviewi]; exact hT
    · rw [hpcT]; simp only [syncPiece]; rw [hbp', hoK]; dsimp only; rw [setSlot_same]; rfl
    · intro x hm hne
      rw [hpcT, htgT]
      by_cases hob : x.obj? = some b
      · rcases x with ⟨b', s⟩ | ⟨b', c'⟩ | ⟨r, t⟩
        · simp only [SHx.obj?, Option.some.injEq] at hob; subst hob
          have hs := bar_lt_of_mem hbp hm
          have hs₁' : s ≠ s₁ := fun e => hne (by rw [e])
          exact .inl (piece_bar_eq hbp hbp' ho hoK rfl
            (by rw [setSlot_same_ne hs₁', issue_slot_of (π.issues_lt hs)]))
        · simp only [SHx.obj?, Option.some.injEq] at hob; subst hob
          have hc := right_lt_of_mem hbp hm
          have hR : π.rIdx o.phase c' ≠ s₁ := by have := π.slots_le_rIdx o.phase c'; omega
          by_cases hown : π.owner c' = s₁
          · refine .inr ⟨?_, ?_⟩
            · have := hκ.1 _ hm
              simp only [syncPiece] at this; rw [hbp, ho] at this; dsimp only at this
              rw [π.lent_of_pend (by rw [hown]; exact hpend),
                show (n + 1 == o.phase) = true by simp [hn1]] at this
              exact this
            · simp only [syncPiece]; rw [hbp', hoK]; dsimp only
              rw [π.lent_of_not_pend (by rw [hown, setSlot_same]; intro t m e; cases e)]
              simp only [Bool.false_eq_true, ↓reduceIte]
              by_cases hph : o.phase < π.phases
              · have hiss : π.issues n s₁ (π.rIdx o.phase c') = true :=
                  π.issues_iff.2 ⟨by omega, c', hc, hown, by rw [hn1]⟩
                rw [setSlot_same_ne hR]
                simp only [BarGhost.issue, hiss, and_self, ↓reduceIte]
                rfl
              · rw [heldR_over π o _ c' (by omega)]; rfl
          · have hni : π.issues n s₁ (π.rIdx o.phase c') = false := by
              cases e : π.issues n s₁ (π.rIdx o.phase c')
              · rfl
              · obtain ⟨-, c'', -, hown', he⟩ := π.issues_iff.1 e
                rw [← hn1] at he
                have := π.rIdx_inj he; subst this; exact absurd hown' hown
            exact .inl (piece_right_eq hbp hbp' ho hoK rfl
              (by rw [setSlot_same_ne hR, issue_slot_of hni])
              (π.lent_congr rfl (by
                rw [setSlot_same_ne hown, issue_slot_of (π.issues_lt (π.owner_lt c' hc))])))
        · simp [SHx.obj?] at hob
      · exact .inl (hpo x hob)
    · simp only [syncTag, hpend]
  · rw [decide_eq_false hn] at hb₀ ⊢
    simp only [hn, ↓reduceIte] at hb₀ ⊢
    exact sync_test_keep sp hk hκ hJ hth hst ho htt hb₀ (by rw [SyncOkAll.view_eq hk.ok]; exact hF)

end Leave

/-! ## The rendezvous's moves at the component -/

section RdvMoves

variable {μ Blk Loc Cell Info Γ : Type} {Op : Type → Type} {Err : Type}
  [MemModel μ Blk Loc Cell Info Γ Op Err] {σ ε E C R X M : Type} {p : Prog σ μ ε E C R M}


/-- **The pieces with the holders in `T` emptied.** -/
def blankL (T : List SHx) (κ : SHx → Res Blk Loc Cell Info) : SHx → Res Blk Loc Cell Info :=
  fun x => if x ∈ T then Res.emp else κ x

/-- **The pieces with the holders in `T` reading `κb`**, the others `κ`. -/
def blockSetL (T : List SHx) (κb κ : SHx → Res Blk Loc Cell Info) :
    SHx → Res Blk Loc Cell Info :=
  fun x => if x ∈ T then κb x else κ x

/-- **An iterated join splits off a list of its items**: their join, and the join of all items
with theirs emptied. -/
theorem JoinAll.extract {κ : SHx → Res Blk Loc Cell Info} :
    ∀ {T ids : List SHx} {h : Res Blk Loc Cell Info}, T.Nodup → (∀ x ∈ T, x ∈ ids) →
      ids.Nodup → JoinAll κ ids h →
      ∃ S R, JoinAll κ T S ∧ JoinAll (blankL T κ) ids R ∧ Res.Join S R h
  | [], ids, h, _, _, _, hJ => by
    have e : blankL [] κ = κ := funext fun x => by simp [blankL]
    exact ⟨Res.emp, h, rfl, by rw [e]; exact hJ, Res.Join.emp_left_iff.mpr rfl⟩
  | t :: T, ids, h, hnd, hsub, hid, hJ => by
    obtain ⟨S', R', hS', hR', hj⟩ := JoinAll.extract (List.nodup_cons.1 hnd).2
      (fun x hx => hsub x (List.mem_cons_of_mem _ hx)) hid hJ
    have htT : t ∉ T := (List.nodup_cons.1 hnd).1
    have hti : t ∈ ids := hsub t (List.mem_cons_self ..)
    obtain ⟨o, ho, hJo⟩ := hR'.pick hti hid
    have hbt : blankL T κ t = κ t := by simp [blankL, htT]
    rw [hbt] at ho
    obtain ⟨ab, hab, habo⟩ := Res.Join.assoc' ho hj
    have e : setR (blankL T κ) t Res.emp = blankL (t :: T) κ := funext fun x => by
      by_cases hx : x = t
      · subst hx; simp [setR, blankL]
      · simp [setR, blankL, hx]
    exact ⟨ab, o, ⟨S', hab.comm, hS'⟩, by rw [← e]; exact hJo, habo⟩

/-- **Putting a list of items back into an iterated join**, with new parts of the given join. -/
theorem JoinAll.insertL {κb : SHx → Res Blk Loc Cell Info} :
    ∀ {T ids : List SHx} {κ : SHx → Res Blk Loc Cell Info} {S R h' : Res Blk Loc Cell Info},
      T.Nodup → (∀ x ∈ T, x ∈ ids) → ids.Nodup → JoinAll κb T S →
      JoinAll (blankL T κ) ids R → Res.Join S R h' → JoinAll (blockSetL T κb κ) ids h'
  | [], ids, κ, S, R, h', _, _, _, hS, hR, hj => by
    have hS0 : S = Res.emp := hS
    subst hS0
    rw [Res.Join.emp_left_iff] at hj; subst hj
    have e1 : blankL [] κ = κ := funext fun x => by simp [blankL]
    have e2 : blockSetL [] κb κ = κ := funext fun x => by simp [blockSetL]
    rw [e2]; rw [e1] at hR; exact hR
  | t :: T, ids, κ, S, R, h', hnd, hsub, hid, hS, hR, hj => by
    obtain ⟨b, hb, hbT⟩ := hS
    have htT : t ∉ T := (List.nodup_cons.1 hnd).1
    have hti : t ∈ ids := hsub t (List.mem_cons_self ..)
    obtain ⟨x, hx, hbx⟩ := Res.Join.assoc hb.comm hj
    have e1 : blankL (t :: T) κ = setR (blankL T (setR κ t (κb t))) t Res.emp :=
      funext fun y => by
        by_cases hy : y = t
        · subst hy; simp [setR, blankL]
        · by_cases hyT : y ∈ T
          · simp [setR, blankL, hy, hyT]
          · simp [setR, blankL, hy, hyT]
    have e2 : setR (blankL T (setR κ t (κb t))) t (κb t) = blankL T (setR κ t (κb t)) :=
      funext fun y => by
        by_cases hy : y = t
        · subst hy; simp [setR, blankL, htT]
        · simp [setR, hy]
    rw [e1] at hR
    have hR' := hR.unpick hti hid hx
    rw [e2] at hR'
    have ih := JoinAll.insertL (List.nodup_cons.1 hnd).2
      (fun y hy => hsub y (List.mem_cons_of_mem _ hy)) hid hbT hR' hbx
    have e3 : blockSetL T κb (setR κ t (κb t)) = blockSetL (t :: T) κb κ := funext fun y => by
      by_cases hy : y = t
      · subst hy; simp [blockSetL, setR, htT]
      · by_cases hyT : y ∈ T
        · simp [blockSetL, hyT]
        · simp [blockSetL, setR, hy, hyT]
    rw [← e3]; exact ih

/-- **A move that hands what the thread gives to a list of holders of one phase or round** moves
resources as `Flow.give` says: what the thread hands in and what the holders held turn into what
they hold after (`hmove`), every holder of the list holding nothing or tagged with the phase or
round before and after, and every other live holder keeping its piece and tag. -/
theorem sync_give_list (sp : PSpec p X (syncGhost X)) {po : POrc}
    {g g' : SyncG X Blk Loc Cell Info} {k k' : Cfg σ μ E C R} {i : Tid}
    {l : List (Ev E M)} {rS cc h : Res Blk Loc Cell Info}
    {ρ : Tid → Res Blk Loc Cell Info} {κ : SHx → Res Blk Loc Cell Info}
    (hκ : SyncOk g k κ) (hJ : JoinAll κ (syncIds g k) h)
    {d ai h' : Res Blk Loc Cell Info} (hdai : Res.Join d ai (ρ i)) (hdh : Res.Join d h h')
    (hP : ∀ κ', SyncOk g' k' κ' → JoinAll κ' (syncIds g' k') h' →
      PInvXK sp po g' k' rS cc h' (setR ρ i ai))
    (hids : syncIds g' k' = syncIds g k) {T : List SHx} {ph : Ph} (hTn : T.Nodup)
    (hTs : ∀ x ∈ T, x ∈ syncIds g k)
    (hpc : ∀ x ∈ syncIds g k, x ∉ T →
      syncPiece g' k' x = syncPiece g k x ∧ syncTag g' k' x = syncTag g k x)
    {D : MProp Blk Loc Cell Info} (hD : D d)
    (hmove : ∀ r, (D ∗ sepAll T (syncPiece g k)) r → sepAll T (syncPiece g' k') r)
    (hT : ∀ x ∈ T, κ x = Res.emp ∨ syncTag g k x = some ph)
    (hT' : ∀ x ∈ T, syncTag g' k' x = some ph ∨ ∀ r, syncPiece g' k' x r → r = Res.emp)
    (hdcond : d = Res.emp ∨ ∃ pe, (i, pe) ∈ l ∧ pe.SyncOf ph) :
    ∃ (g' : SyncG X Blk Loc Cell Info) (h' : Res Blk Loc Cell Info)
      (ρ' : Tid → Res Blk Loc Cell Info) (κ' : SHx → Res Blk Loc Cell Info),
      PInvXK sp po g' k' rS cc h' ρ' ∧ SyncOk g' k' κ' ∧ JoinAll κ' (syncIds g' k') h' ∧
      (∀ j, j ≠ i → ρ' j = ρ j) ∧
      (∀ hx, hx ∈ syncIds g k → hx ∉ syncIds g' k' → κ hx = Res.emp) ∧
      (∀ hx, hx ∈ syncIds g' k' → hx ∉ syncIds g k → κ' hx = Res.emp) ∧
      Flow (syncTag g k) (syncTag g' k') κ κ' (ρ i) (ρ' i) i l := by
  have hnd := syncIds_nodup g k
  obtain ⟨S, R, hS, hR, hj⟩ := JoinAll.extract hTn hTs hnd hJ
  obtain ⟨S', hdS, hS'R⟩ := Res.Join.assoc' hj hdh
  have hsep : sepAll T (syncPiece g' k') S' :=
    hmove S' ⟨d, S, hdS, hD, sepAll_of_joinAll hS fun x hx => hκ.1 x (hTs x hx)⟩
  obtain ⟨κb, hκb, hAb⟩ := joinAll_of_sepAll hTn hsep
  have hin' : ∀ x ∈ T, blockSetL T κb κ x = κb x := fun x hx => by simp [blockSetL, hx]
  have hout' : ∀ x, x ∉ T → blockSetL T κb κ x = κ x := fun x hx => by simp [blockSetL, hx]
  have hS' : JoinAll (blockSetL T κb κ) T S' :=
    JoinAll.congr (fun x hx => (hin' x hx).symm) hκb
  have hJ' : JoinAll (blockSetL T κb κ) (syncIds g' k') h' := by
    rw [hids]; exact JoinAll.insertL hTn hTs hnd hκb hR hS'R
  have hκ' : SyncOk g' k' (blockSetL T κb κ) := by
    refine ⟨fun y hm => ?_, fun y hn => ?_⟩
    · rw [hids] at hm
      by_cases hy : y ∈ T
      · rw [hin' y hy]; exact hAb y hy
      · rw [hout' y hy, (hpc y hm hy).1]; exact hκ.1 y hm
    · have hn' : y ∉ syncIds g k := hids ▸ hn
      rw [hout' y (fun hy => hn' (hTs y hy))]; exact hκ.2 y hn'
  refine ⟨g', h', setR ρ i ai, blockSetL T κb κ, hP _ hκ' hJ', hκ', hJ',
    fun j hj => setR_ne ρ _ hj, fun y hm hn' => absurd (hids ▸ hm) hn',
    fun y hm hn' => absurd (hids ▸ hm) hn', ?_⟩
  refine .give ph T d S S' hTn (by rw [setR_same]; exact hdai.comm) hS hS'
    hdS.comm (fun y hy => ?_) hT (fun y hy => ?_) hdcond
  · by_cases hm : y ∈ syncIds g k
    · exact .inl ⟨hout' y hy, (hpc y hm hy).2⟩
    · exact .inr ⟨hκ.2 y hm, by rw [hout' y hy]; exact hκ.2 y hm⟩
  · rcases hT' y hy with h1 | h1
    · exact .inr h1
    · exact .inl (by rw [hin' y hy]; exact h1 _ (hAb y hy))

/-- The rendezvous ghost state with rendezvous `r`'s slot states, meeting numbers, completions and
gathers set. -/
def rdvMoveAt (rg : RdvGhost Blk Loc Cell Info) (r : Tid) (sl : Tid → Option RSlot)
    (nm : Nat → Option Nat) (fin : Nat → Bool) (gat : Nat → Option Gather) :
    RdvGhost Blk Loc Cell Info :=
  { rg with
    slot := fun r' => if r' = r then sl else rg.slot r'
    num := fun r' => if r' = r then nm else rg.num r'
    fin := fun r' => if r' = r then fin else rg.fin r'
    gat := fun r' => if r' = r then gat else rg.gat r' }

/-- A rendezvous view entry names the protocol and a slot held by the viewer. -/
theorem rview_eq_some' {rg : RdvGhost Blk Loc Cell Info} {u r t : Tid}
    {y : RdvProtocol Blk Loc Cell Info × Nat} (h : rg.view u r t = some y) :
    ∃ π sg, rg.protocol r = some π ∧ rg.slot r t = some sg ∧ sg.who t = u ∧
      y = (π, sg.pos) := by
  unfold RdvGhost.view at h
  cases hp : rg.protocol r with
  | none => simp [hp] at h
  | some π =>
    cases hs : rg.slot r t with
    | none => simp [hp, hs] at h
    | some sg =>
      simp only [hp, hs] at h
      split at h
      · rename_i hw; cases h; exact ⟨π, sg, rfl, rfl, hw, rfl⟩
      · cases h

/-- A rendezvous view entry of a slot with a protocol. -/
theorem rview_of' {rg : RdvGhost Blk Loc Cell Info} {u r t : Tid}
    {π : RdvProtocol Blk Loc Cell Info} {sg : RSlot} (hp : rg.protocol r = some π)
    (hs : rg.slot r t = some sg) :
    rg.view u r t = if sg.who t = u then some (π, sg.pos) else none := by
  simp only [RdvGhost.view, hp, hs]

/-- The views after slot `t₀` of `r` is set: only that entry changes. -/
theorem rview_moveAt {rg : RdvGhost Blk Loc Cell Info} {r t₀ : Tid}
    {π : RdvProtocol Blk Loc Cell Info} (hp : rg.protocol r = some π) (v : Option RSlot)
    (nm : Nat → Option Nat) (fin : Nat → Bool) (gat : Nat → Option Gather) (u : Tid) :
    (rdvMoveAt rg r (RSlot.upd (rg.slot r) t₀ v) nm fin gat).view u =
      (rg.view u).set r t₀
        (v.bind fun sg => if sg.who t₀ = u then some (π, sg.pos) else none) := by
  funext r' t
  unfold RdvView.set
  by_cases e : r' = r ∧ t = t₀
  · rw [ite_eq_left e, e.1, e.2]
    cases v <;> simp [RdvGhost.view, rdvMoveAt, hp]
  · rw [ite_eq_right e]
    by_cases e1 : r' = r
    · have e2 : t ≠ t₀ := fun e2 => e ⟨e1, e2⟩
      rw [e1]
      simp [RdvGhost.view, rdvMoveAt, RSlot.upd_ne _ _ e2]
    · simp [RdvGhost.view, rdvMoveAt, e1]

/-- Another thread's view is kept when slot `t₀` of `r` changes and is neither its before nor
after. -/
theorem rview_moveAt_other {rg : RdvGhost Blk Loc Cell Info} {r t₀ u : Tid}
    {π : RdvProtocol Blk Loc Cell Info} (hp : rg.protocol r = some π) {sg₀ : RSlot}
    (hs : rg.slot r t₀ = some sg₀) (hw : sg₀.who t₀ ≠ u) {v : Option RSlot}
    (hv : ∀ sg, v = some sg → sg.who t₀ ≠ u) (nm : Nat → Option Nat)
    (fin : Nat → Bool) (gat : Nat → Option Gather) :
    (rdvMoveAt rg r (RSlot.upd (rg.slot r) t₀ v) nm fin gat).view u = rg.view u := by
  rw [rview_moveAt hp]
  have e1 : (v.bind fun sg => if sg.who t₀ = u then some (π, sg.pos) else none) = none := by
    cases v with
    | none => rfl
    | some sg => simp [hv sg rfl]
  rw [e1]
  funext r' t
  unfold RdvView.set
  by_cases e : r' = r ∧ t = t₀
  · rw [ite_eq_left e, e.1, e.2, rview_of' hp hs, ite_eq_right hw]
  · rw [ite_eq_right e]

/-- **The rendezvous's agreement after a move of rendezvous `r`** by thread `i`, whose slot of `r`
becomes `v` (as `MeetsOk` after the meeting rule's moves). -/
theorem meetsOk_moveAt {rg : RdvGhost Blk Loc Cell Info} {k k' : Cfg σ μ E C R}
    (h : MeetsOk rg k) {i r : Tid} {th th' : Thr σ μ E C R} {π : RdvProtocol Blk Loc Cell Info}
    {o o' : Rdv} {v : Option RSlot} {nm : Nat → Option Nat} {fin : Nat → Bool}
    {gat : Nat → Option Gather}
    (hth : k.get i = some th) (hget : ∀ t, k'.get t = if t = i then some th' else k.get t)
    (hkids : th'.kids = th.kids)
    (hrdv : ∀ r', k'.rdv? r' = if r' = r then some o' else k.rdv? r')
    (hrdvs : ∀ o'' ∈ k'.rdvs, o'' ∈ k.rdvs ∨ o''.id = r)
    (hids : k'.rdvs.map Rdv.id = k.rdvs.map Rdv.id) (hp : rg.protocol r = some π)
    (ho : k.rdv? r = some o) (hok : MeetOk π o' (RSlot.upd (rg.slot r) i v) nm fin gat)
    (hnm : ∀ j n, rg.num r j = some n → nm j = some n)
    (hvi : ∀ sg, v = some sg → sg.who i = i)
    (hw : ∀ r'' n w, th.status.rdvWait = some (r'', n, w) → r'' = r)
    (hw' : ∀ r'' n w, th'.status.rdvWait = some (r'', n, w) ↔
      (r'' = r ∧ ∃ j, v = some (.wait j w) ∧ nm j = some n))
    (hlv : ∀ j w, v = some (.wait j w) → ∀ r' t' p π', ¬ (r' = r ∧ t' = i) →
      rg.slot r' t' = some (.idle i p) → rg.protocol r' = some π' →
        π'.above t' p (π.level j))
    (hst' : (∀ x, th'.status ≠ .done x) ∧ ∀ u f, th'.status ≠ .blocked (.join u f)) :
    MeetsOk (rdvMoveAt rg r (RSlot.upd (rg.slot r) i v) nm fin gat) k' := by
  have hsl : ∀ r' t, (rdvMoveAt rg r (RSlot.upd (rg.slot r) i v) nm fin gat).slot r' t =
      if r' = r ∧ t = i then v else rg.slot r' t := by
    intro r' t
    simp only [rdvMoveAt]
    by_cases e1 : r' = r <;> by_cases e2 : t = i <;> simp [e1, e2, RSlot.upd]
  have hnum : ∀ r', (rdvMoveAt rg r (RSlot.upd (rg.slot r) i v) nm fin gat).num r' =
      if r' = r then nm else rg.num r' := fun _ => rfl
  have hpr : ∀ r', (rdvMoveAt rg r (RSlot.upd (rg.slot r) i v) nm fin gat).protocol r' =
      rg.protocol r' := fun _ => rfl
  have hkid : ∀ t, k'.kidsOf t = k.kidsOf t := fun t => by
    unfold Cfg.kidsOf; rw [hget]
    by_cases ht : t = i
    · rw [ite_eq_left ht, ht, hth]; simp [hkids]
    · rw [ite_eq_right ht]
  have hhas : ∀ t, k.has t = true → k'.has t = true := fun t ht => by
    unfold Cfg.has at ht ⊢; rw [hget]; by_cases hti : t = i <;> simp [hti, ht]
  have hrw : ∀ t, k'.rdvWait t = if t = i then th'.status.rdvWait else k.rdvWait t :=
    fun t => by unfold Cfg.rdvWait; rw [hget]; by_cases ht : t = i <;> simp [ht]
  have hthw : k.rdvWait i = th.status.rdvWait := by simp [Cfg.rdvWait, hth]
  have hnoti : ∀ r' t j w, rg.slot r' t = some (.wait j w) → ¬ (r' = r ∧ t = i) →
      t ≠ i := by
    intro r' t j w hs hne e
    obtain ⟨n, -, hwt⟩ := h.slot_waits r' t j w hs
    rw [e, hthw] at hwt
    exact hne ⟨hw r' n w hwt, e⟩
  have hnum' : ∀ r' j n, rg.num r' j = some n →
      (rdvMoveAt rg r (RSlot.upd (rg.slot r) i v) nm fin gat).num r' j = some n := by
    intro r' j n hn
    rw [hnum]
    by_cases e : r' = r
    · rw [ite_eq_left e]; rw [e] at hn; exact hnm j n hn
    · rw [ite_eq_right e]; exact hn
  exact
    { ids := h.ids
      ids_nodup := h.ids_nodup
      object := fun r' π' hr' => by
        rw [hpr] at hr'
        by_cases e : r' = r
        · rw [e, hp] at hr'; cases hr'
          refine ⟨o', by rw [hrdv, ite_eq_left e], ?_⟩
          rw [e]; simpa [rdvMoveAt] using hok
        · obtain ⟨o₁, ho₁, hok₁⟩ := h.object r' π' hr'
          refine ⟨o₁, by rw [hrdv, ite_eq_right e]; exact ho₁, ?_⟩
          simpa [rdvMoveAt, e] using hok₁
      slot_protocol := fun r' t sg hs => by
        rw [hsl] at hs; rw [hpr]
        by_cases e : r' = r ∧ t = i
        · simp [e.1, hp]
        · rw [ite_eq_right e] at hs; exact h.slot_protocol r' t sg hs
      nodup := by rw [hids]; exact h.nodup
      made := fun o'' ho'' => by
        rcases hrdvs o'' ho'' with hm | hid
        · obtain ⟨t, j, hj, e⟩ := h.made o'' hm; exact ⟨t, j, by rw [hkid]; exact hj, e⟩
        · obtain ⟨t, j, hj, e⟩ := h.made o (Cfg.rdv?_mem ho)
          exact ⟨t, j, by rw [hkid]; exact hj, by rw [hid, ← e, Cfg.rdv?_id ho]⟩
      has := fun r' t sg hs => by
        rw [hsl] at hs
        by_cases e : r' = r ∧ t = i
        · rw [ite_eq_left e] at hs; rw [e.2, hvi sg hs]; simp [Cfg.has, hget]
        · rw [ite_eq_right e] at hs; exact hhas _ (h.has r' t sg hs)
      waits := fun t r' n w hwt => by
        rw [hrw] at hwt
        by_cases hti : t = i
        · rw [ite_eq_left hti] at hwt
          obtain ⟨e1, j, hv, hn⟩ := (hw' r' n w).1 hwt
          refine ⟨j, by rw [hsl, ite_eq_left (And.intro e1 hti), hv], ?_⟩
          rw [hnum, ite_eq_left e1]; exact hn
        · rw [ite_eq_right hti] at hwt
          obtain ⟨j, hs, hn⟩ := h.waits t r' n w hwt
          exact ⟨j, by rw [hsl, ite_eq_right (fun e => hti e.2)]; exact hs, hnum' r' j n hn⟩
      slot_waits := fun r' t j w hs => by
        rw [hsl] at hs
        by_cases e : r' = r ∧ t = i
        · rw [ite_eq_left e] at hs
          obtain ⟨n, hn, -⟩ := hok.waitAt i j w (by rw [RSlot.upd_same]; exact hs)
          refine ⟨n, by rw [hnum, ite_eq_left e.1]; exact hn, ?_⟩
          rw [hrw, ite_eq_left e.2, e.1]; exact (hw' r n w).2 ⟨rfl, j, hs, hn⟩
        · rw [ite_eq_right e] at hs
          obtain ⟨n, hn, hwt⟩ := h.slot_waits r' t j w hs
          exact ⟨n, hnum' r' j n hn, by rw [hrw, ite_eq_right (hnoti r' t j w hs e)]; exact hwt⟩
      level := fun r₁ t j w π₁ r₂ t₂ p π₂ h₁ hp₁ h₂ hp₂ => by
        rw [hpr] at hp₁ hp₂
        rw [hsl] at h₁ h₂
        by_cases e₁ : r₁ = r ∧ t = i
        · rw [ite_eq_left e₁] at h₁
          rw [e₁.1, hp] at hp₁; cases hp₁
          by_cases e₂ : r₂ = r ∧ t₂ = i
          · rw [ite_eq_left e₂, h₁] at h₂; cases h₂
          · rw [ite_eq_right e₂, e₁.2] at h₂
            exact hlv j w h₁ r₂ t₂ p π₂ e₂ h₂ hp₂
        · rw [ite_eq_right e₁] at h₁
          have hti := hnoti r₁ t j w h₁ e₁
          by_cases e₂ : r₂ = r ∧ t₂ = i
          · rw [ite_eq_left e₂] at h₂
            have := hvi _ h₂; simp only [RSlot.who] at this; exact absurd this hti
          · rw [ite_eq_right e₂] at h₂
            exact h.level r₁ t j w π₁ r₂ t₂ p π₂ h₁ hp₁ h₂ hp₂
      active := fun r' t u p π' hp' hs ha => by
        rw [hpr] at hp'
        rw [hsl] at hs
        by_cases e : r' = r ∧ t = i
        · rw [ite_eq_left e] at hs
          have := hvi _ hs; simp only [RSlot.who] at this
          rw [this]; exact ⟨th', by rw [hget, ite_eq_left rfl], hst'⟩
        · rw [ite_eq_right e] at hs
          obtain ⟨th₀, h₀, hd, hj⟩ := h.active r' t u p π' hp' hs ha
          by_cases hui : u = i
          · rw [hui]; exact ⟨th', by rw [hget, ite_eq_left rfl], hst'⟩
          · exact ⟨th₀, by rw [hget, ite_eq_right hui]; exact h₀, hd, hj⟩ }

/-- A thread waits for at most one of a phase and a meeting. -/
theorem barWait_rdvWait_excl {k : Cfg σ μ E C R} {t : Tid} {x : Tid × Nat}
    {y : Tid × Nat × List Nat} (hb : k.barWait t = some x) (hr : k.rdvWait t = some y) :
    False := by
  unfold Cfg.barWait at hb
  unfold Cfg.rdvWait at hr
  cases hg : k.get t with
  | none => rw [hg] at hb; cases hb
  | some th =>
    rw [hg] at hb hr
    simp only [Option.bind_some] at hb hr
    unfold Status.barWait at hb
    split at hb
    · rename_i b n c hs
      rw [hs] at hr; simp [Status.rdvWait] at hr
    · cases hb

/-- **A rendezvous move keeps the barriers' agreement and the level rule across kinds**, at the
rendezvous ghost state after it (the combined rule's frame for rendezvous moves). -/
theorem sync_rdv_frame' {bg : BarGhost Blk Loc Cell Info}
    {rg rg' : RdvGhost Blk Loc Cell Info} {k k' : Cfg σ μ E C R} {i : Tid}
    {th th' : Thr σ μ E C R} (hbo : BarsOk bg k) (hmo : MeetsOk rg k) (hco : CrossOk bg rg)
    (hth : k.get i = some th) (hiw : th.status.barWait = none) (hth' : k'.get i = some th')
    (hiw' : th'.status.barWait = none) (hd' : ∀ v, th'.status ≠ .done v)
    (hj' : ∀ u f, th'.status ≠ .blocked (.join u f))
    (hne : ∀ t, t ≠ i → k'.get t = k.get t)
    (hbars : k'.bars = k.bars) (hkids : ∀ t, k.kidsOf t ≤ k'.kidsOf t) (hmo' : MeetsOk rg' k')
    (hview : ∀ t, t ≠ i → rg'.view t = rg.view t)
    (hci : ∀ r j v (π : RdvProtocol Blk Loc Cell Info), rg'.slot r i = some (.wait j v) →
      rg'.protocol r = some π → ∀ b s n (π' : BarProtocol Blk Loc Cell Info),
        bg.slot b s = some (.idle i n) → bg.protocol b = some π' → n < π'.phases →
          π.level j < π'.level n)
    (hcip : ∀ r j v (π : RdvProtocol Blk Loc Cell Info), rg'.slot r i = some (.wait j v) →
      rg'.protocol r = some π → ∀ b s n (π' : BarProtocol Blk Loc Cell Info),
        bg.slot b s = some (.pend i n) → bg.protocol b = some π' → n + 1 < π'.phases →
          π.level j < π'.level (n + 1)) :
    BarsOk bg k' ∧ CrossOk bg rg' := by
  have hrw : ∀ t, t ≠ i → k'.rdvWait t = k.rdvWait t := fun t ht => by
    unfold Cfg.rdvWait; rw [hne t ht]
  have hbw : ∀ t, k'.barWait t = k.barWait t := fun t => by
    by_cases ht : t = i
    · subst ht; unfold Cfg.barWait; rw [hth, hth']; simp [hiw, hiw']
    · unfold Cfg.barWait; rw [hne t ht]
  refine ⟨hbo.frame hbars (fun t ht => ?_) hkids hbw (fun b s u n π hp hs hn => ?_)
    (fun b s u n π hp hs hn => ?_), ⟨?_, ?_, ?_⟩⟩
  · by_cases hti : t = i
    · subst hti; exact Cfg.has_of_get hth'
    · unfold Cfg.has at ht ⊢; rw [hne t hti]; exact ht
  · by_cases hu : u = i
    · subst hu; exact ⟨th', hth', hd', hj'⟩
    · rw [hne u hu]; exact hbo.active b s u n π hp hs hn
  · by_cases hu : u = i
    · subst hu; exact ⟨th', hth', hd', hj'⟩
    · rw [hne u hu]; exact hbo.active_pend b s u n π hp hs hn
  · intro b s t n π r t' p π' hs hp hs' hp'
    have hw := hbo.slot_waits b s t n hs
    have hti : t ≠ i := by
      rintro rfl; rw [Cfg.barWait_of_get hth, hiw] at hw; cases hw
    have hv : rg'.view t r t' = some (π', p) := by
      rw [rview_of' hp' hs']; simp [RSlot.who, RSlot.pos]
    rw [hview t hti] at hv
    obtain ⟨π₁, sg, hrp, hsl, hwho, hy⟩ := rview_eq_some' hv
    simp only [Prod.mk.injEq] at hy
    obtain ⟨rfl, hpos⟩ := hy
    cases sg with
    | idle u p₁ =>
      simp only [RSlot.who, RSlot.pos] at hwho hpos; subst hwho hpos
      exact hco.bar b s _ n π r t' _ π' hs hp hsl hrp
    | wait j w =>
      simp only [RSlot.who] at hwho; subst hwho
      obtain ⟨m, -, hw'⟩ := hmo.slot_waits r _ j w hsl
      exact (barWait_rdvWait_excl hw hw').elim
  · intro r t j v π b s n π' hs hp hs' hp' hn
    by_cases hti : t = i
    · subst hti; exact hci r j v π hs hp b s n π' hs' hp' hn
    · obtain ⟨m, -, hw⟩ := hmo'.slot_waits r t j v hs
      rw [hrw t hti] at hw
      obtain ⟨j₀, hs₀, -⟩ := hmo.waits t r m v hw
      have hv : rg'.view t r t = some (π, j + 1) := by
        rw [rview_of' hp hs]; simp [RSlot.who, RSlot.pos]
      rw [hview t hti] at hv
      obtain ⟨π₁, sg, hrp, hsl, -, hy⟩ := rview_eq_some' hv
      simp only [Prod.mk.injEq] at hy
      obtain ⟨rfl, hpos⟩ := hy
      rw [hs₀] at hsl; cases hsl
      simp only [RSlot.pos, Nat.add_right_cancel_iff] at hpos
      subst hpos
      exact hco.rdv r t _ v π b s n π' hs₀ hrp hs' hp' hn
  · intro r t j v π b s n π' hs hp hs' hp' hn
    by_cases hti : t = i
    · subst hti; exact hcip r j v π hs hp b s n π' hs' hp' hn
    · obtain ⟨m, -, hw⟩ := hmo'.slot_waits r t j v hs
      rw [hrw t hti] at hw
      obtain ⟨j₀, hs₀, -⟩ := hmo.waits t r m v hw
      have hv : rg'.view t r t = some (π, j + 1) := by
        rw [rview_of' hp hs]; simp [RSlot.who, RSlot.pos]
      rw [hview t hti] at hv
      obtain ⟨π₁, sg, hrp, hsl, -, hy⟩ := rview_eq_some' hv
      simp only [Prod.mk.injEq] at hy
      obtain ⟨rfl, hpos⟩ := hy
      rw [hs₀] at hsl; cases hsl
      simp only [RSlot.pos, Nat.add_right_cancel_iff] at hpos
      subst hpos
      exact hco.rdv_pend r t _ v π b s n π' hs₀ hrp hs' hp' hn

/-- **A move that takes out what one holder held** moves resources as `Flow.take` says: the
holder, tagged with the phase or round it leaves, holds nothing after, its piece goes to the
thread, and every other live holder keeps its piece and its tag. -/
theorem sync_take_one (sp : PSpec p X (syncGhost X)) {po : POrc}
    {g g' : SyncG X Blk Loc Cell Info} {k k' : Cfg σ μ E C R} {i : Tid} {th : Thr σ μ E C R}
    {r : BarReq C} {l : List (Ev E M)} {rS cc h : Res Blk Loc Cell Info}
    {ρ : Tid → Res Blk Loc Cell Info} {κ : SHx → Res Blk Loc Cell Info}
    (hk : PInvXK sp po g k rS cc h ρ) (hκ : SyncOk g k κ) (hJ : JoinAll κ (syncIds g k) h)
    (hth : k.get i = some th) (hst : th.status = .blocked (.bar r))
    (hb : k.barMove (ε := ε) i th r = some (.ret l (.ok (), k')))
    (hok' : SyncOkAll BarCarry.none g' k') (hix : g'.1.ix = g.1.ix)
    (hvo : ∀ j, j ≠ i → g'.view j = g.view j)
    (hids : syncIds g' k' = syncIds g k) {x₁ : SHx} {ph : Ph} (hm₁ : x₁ ∈ syncIds g k)
    (hW' : ∀ ai, Res.Join (ρ i) (κ x₁) ai →
      ∀ th' : Thr σ μ E C R, k'.get i = some th' →
      stOf (syncGhost X : PGhost X σ μ E C R Blk Loc Cell Info).Joins
        (syncGhost X : PGhost X σ μ E C R Blk Loc Cell Info).joined
        (syncGhost X : PGhost X σ μ E C R Blk Loc Cell Info).ReqA sp.Inv sp.Post sp.Wt i
        (g.1.ix i) (g'.view i) th'.status (po.thr i) (k.stateOf p th) th.hist ai)
    (hp₁ : syncPiece g' k' x₁ Res.emp)
    (hpc : ∀ x ∈ syncIds g k, x ≠ x₁ →
      syncPiece g' k' x = syncPiece g k x ∧ syncTag g' k' x = syncTag g k x)
    (htg₁ : syncTag g k x₁ = some ph)
    (hdcond : κ x₁ = Res.emp ∨ ∃ pe, (i, pe) ∈ l ∧ pe.LeaveOf ph) :
    ∃ (g' : SyncG X Blk Loc Cell Info) (h' : Res Blk Loc Cell Info)
      (ρ' : Tid → Res Blk Loc Cell Info) (κ' : SHx → Res Blk Loc Cell Info),
      PInvXK sp po g' k' rS cc h' ρ' ∧ SyncOk g' k' κ' ∧ JoinAll κ' (syncIds g' k') h' ∧
      (∀ j, j ≠ i → ρ' j = ρ j) ∧
      (∀ hx, hx ∈ syncIds g k → hx ∉ syncIds g' k' → κ hx = Res.emp) ∧
      (∀ hx, hx ∈ syncIds g' k' → hx ∉ syncIds g k → κ' hx = Res.emp) ∧
      Flow (syncTag g k) (syncTag g' k') κ κ' (ρ i) (ρ' i) i l := by
  have hi := Cfg.mem_ids_of_get hth
  obtain ⟨bt, bb, w, hbt, hbh, -, -⟩ := hk.sum
  obtain ⟨O, hO, -⟩ := hbt.pick hi hk.ids.nodup
  obtain ⟨a, ha, -⟩ := Res.Join.assoc hO.comm hbh
  obtain ⟨h', hj1, hJO⟩ := hJ.pick hm₁ (syncIds_nodup _ _)
  obtain ⟨ai, hai, hai'⟩ := Res.Join.assoc' hj1 ha
  have hκ' : SyncOk g' k' (setR κ x₁ Res.emp) := by
    refine ⟨fun x hm => ?_, fun x hn => ?_⟩
    · rw [hids] at hm
      by_cases hx : x = x₁
      · subst hx; rw [setR_same]; exact hp₁
      · rw [setR_ne κ _ hx, (hpc x hm hx).1]; exact hκ.1 x hm
    · by_cases hx : x = x₁
      · subst hx; rw [setR_same]
      · rw [setR_ne κ _ hx]; exact hκ.2 x (hids ▸ hn)
  have hJ' : JoinAll (setR κ x₁ Res.emp) (syncIds g' k') h' := hids ▸ hJO
  have hH : syncHeld g' k' h' := by
    rw [syncHeld_eq g' k' hok'.2.1.nodup hok'.2.2.1.ids_nodup]
    exact sepAll_of_joinAll hJ' hκ'.1
  have hP := PInvXK.exchange (K := syncGhost X) sp hk hth hst hb hok' hix hvo ha hai'
    (hW' ai hai) hH
  refine ⟨g', h', setR ρ i ai, setR κ x₁ Res.emp, hP, hκ', hJ',
    fun j hj => setR_ne ρ _ hj, fun x hm hn' => absurd (hids ▸ hm) hn',
    fun x hm hn' => absurd (hids ▸ hm) hn', ?_⟩
  refine .take ph [x₁] (κ x₁) (κ x₁) Res.emp (by simp) (by rw [setR_same]; exact hai)
    ⟨Res.emp, (Res.Join.emp_left_iff.mpr rfl).comm, rfl⟩
    ⟨Res.emp, by rw [setR_same]; exact Res.Join.emp_left_iff.mpr rfl, rfl⟩
    (Res.Join.emp_left_iff.mpr rfl) (fun x hx' => ?_)
    (fun x hx' => .inr (by rw [List.mem_singleton] at hx'; subst hx'; exact htg₁))
    (fun x hx' => .inl (by rw [List.mem_singleton] at hx'; subst hx'; exact setR_same _ _ _))
    hdcond
  have hne : x ≠ x₁ := fun e => hx' (e ▸ List.mem_singleton_self _)
  by_cases hm : x ∈ syncIds g k
  · exact .inl ⟨setR_ne κ _ hne, (hpc x hm hne).2⟩
  · exact .inr ⟨hκ.2 x hm, by rw [setR_ne κ _ hne]; exact hκ.2 x hm⟩

/-- **A gathering moves resources as `Flow.take` says**: the thread's slot, waiting at a completed
meeting, held its `post` at the meeting's gather, which goes to the thread (the round's leave,
`rdvObligation`); its slot is idle after the meeting, and every other holder keeps its piece and
its tag. -/
theorem sync_move_gathered (sp : PSpec p X (syncGhost X)) {po : POrc}
    {g : SyncG X Blk Loc Cell Info} {k k' : Cfg σ μ E C R} {i : Tid} {th : Thr σ μ E C R}
    {r : Tid} {n : Nat} {val : List Nat} {f : Gather → C} {l : List (Ev E M)}
    {rS cc h : Res Blk Loc Cell Info} {ρ : Tid → Res Blk Loc Cell Info}
    {κ : SHx → Res Blk Loc Cell Info} (hk : PInvXK sp po g k rS cc h ρ) (hκ : SyncOk g k κ)
    (hJ : JoinAll κ (syncIds g k) h) (hth : k.get i = some th)
    (hst : th.status = .blocked (.bar (.rdv (.gathered r n val f))))
    (hb : k.barMove (ε := ε) i th (.rdv (.gathered r n val f)) = some (.ret l (.ok (), k'))) :
    ∃ (g' : SyncG X Blk Loc Cell Info) (h' : Res Blk Loc Cell Info)
      (ρ' : Tid → Res Blk Loc Cell Info) (κ' : SHx → Res Blk Loc Cell Info),
      PInvXK sp po g' k' rS cc h' ρ' ∧ SyncOk g' k' κ' ∧ JoinAll κ' (syncIds g' k') h' ∧
      (∀ j, j ≠ i → ρ' j = ρ j) ∧
      (∀ hx, hx ∈ syncIds g k → hx ∉ syncIds g' k' → κ hx = Res.emp) ∧
      (∀ hx, hx ∈ syncIds g' k' → hx ∉ syncIds g k → κ' hx = Res.emp) ∧
      Flow (syncTag g k) (syncTag g' k') κ κ' (ρ i) (ρ' i) i l := by
  have hok0 := hk.ok
  obtain ⟨g₀, bg, rg, kd⟩ := g
  obtain ⟨hho, hbo, hmo, hko, hco, hcy, hmc⟩ := hok0
  have hb₀ := hb
  simp only [Cfg.barMove, Cfg.rdvMove] at hb
  cases ho : k.rdv? r with
  | none => simp [ho] at hb
  | some o =>
  simp only [ho] at hb
  cases hres : o.result n with
  | none => simp only [hres] at hb; split at hb <;> simp at hb
  | some gr =>
  simp only [hres, Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at hb
  obtain ⟨rfl, -, rfl⟩ := hb
  have hthw : k.rdvWait i = some (r, n, val) := by
    simp [Cfg.rdvWait, hth, hst, Status.rdvWait]
  obtain ⟨j, hs, hn⟩ := hmo.waits i r n val hthw
  obtain ⟨π, hp⟩ := Option.isSome_iff_exists.1 (hmo.slot_protocol r i _ hs)
  obtain ⟨o₀, ho₀, hmok⟩ := hmo.object r π hp
  rw [ho] at ho₀; cases ho₀
  have hf : rg.fin r j = true := by
    cases e : rg.fin r j with
    | true => rfl
    | false => rw [hmok.openRes j n hn e] at hres; cases hres
  obtain ⟨n', gr', hn', hgat, hres', hmok', -⟩ := hmok.leave hs hf
  rw [hn] at hn'; cases hn'
  rw [hres] at hres'; cases hres'
  obtain ⟨vals, hgv, hvals⟩ := hmok.gatOf j gr hgat
  have hget := Cfg.get_unblock k (f gr) hth
  have hmo' : MeetsOk (rdvMoveAt rg r (RSlot.upd (rg.slot r) i (some (.idle i (j + 1))))
      (rg.num r) (rg.fin r) (rg.gat r)) (k.unblock i th (f gr)) := by
    refine meetsOk_moveAt hmo hth hget rfl (fun r' => ?_) (fun o'' h'' => .inl h'') rfl hp ho
      hmok' (fun _ _ e => e) (fun sg e => by cases e; rfl)
      (fun r'' n'' w'' e => by rw [hst] at e; cases e; rfl)
      (fun r'' n'' w'' => ⟨fun e => (by cases e), fun ⟨_, _, e, _⟩ => (by cases e)⟩)
      (fun _ _ e => by cases e) ⟨fun _ e => (by cases e), fun _ _ e => (by cases e)⟩
    show k.rdv? r' = _
    by_cases e : r' = r
    · rw [ite_eq_left e, e, ho]
    · rw [ite_eq_right e]
  have hvo : ∀ u, u ≠ i → (rdvMoveAt rg r (RSlot.upd (rg.slot r) i (some (.idle i (j + 1))))
      (rg.num r) (rg.fin r) (rg.gat r)).view u = rg.view u := fun u hu =>
    rview_moveAt_other hp hs (by simp [RSlot.who, Ne.symm hu])
      (fun sg e => by cases e; simp [RSlot.who, Ne.symm hu]) _ _ _
  have hvi : (rdvMoveAt rg r (RSlot.upd (rg.slot r) i (some (.idle i (j + 1))))
      (rg.num r) (rg.fin r) (rg.gat r)).view i = rg.view i := by
    rw [rview_moveAt hp]
    funext r' t
    unfold RdvView.set
    by_cases e : r' = r ∧ t = i
    · rw [ite_eq_left e, e.1, e.2, rview_of' hp hs]; simp [RSlot.who, RSlot.pos]
    · rw [ite_eq_right e]
  have hth' : (k.unblock i th (f gr)).get i = some { th with status := .run (f gr) } := by
    rw [hget]; simp
  have hfr := sync_rdv_frame' hbo hmo hco hth (by rw [hst]; rfl) hth' rfl
    (fun _ e => by cases e) (fun _ _ e => by cases e)
    (fun t ht => by rw [hget, ite_eq_right ht]) rfl
    (fun t => by
      unfold Cfg.kidsOf; rw [hget t]
      by_cases hti : t = i
      · subst hti; simp [hth]
      · simp [hti]) hmo' hvo
    (fun r' j' v' π' hs' _ => by
      simp only [rdvMoveAt] at hs'
      by_cases e : r' = r
      · rw [ite_eq_left e] at hs'; simp [RSlot.upd] at hs'
      · rw [ite_eq_right e] at hs'
        obtain ⟨m, -, hw⟩ := hmo.slot_waits r' i j' v' hs'
        rw [hthw] at hw; cases hw; exact absurd rfl e)
    (fun r' j' v' π' hs' _ => by
      simp only [rdvMoveAt] at hs'
      by_cases e : r' = r
      · rw [ite_eq_left e] at hs'; simp [RSlot.upd] at hs'
      · rw [ite_eq_right e] at hs'
        obtain ⟨m, -, hw⟩ := hmo.slot_waits r' i j' v' hs'
        rw [hthw] at hw; cases hw; exact absurd rfl e)
  have hokA : SyncOkAll BarCarry.none
      (g₀, bg, rdvMoveAt rg r (RSlot.upd (rg.slot r) i (some (.idle i (j + 1))))
      (rg.num r) (rg.fin r) (rg.gat r), kd) (k.unblock i th (f gr)) :=
    .of_six hmc hmo ⟨hho.upd hth hget rfl rfl, hfr.1, hmo', fun t th₁ ht => by
      rw [hget] at ht
      by_cases hti : t = i
      · subst hti; simp at ht; subst ht; exact hko t th hth
      · simp only [hti, ↓reduceIte] at ht; exact hko t th₁ ht, hfr.2, hcy.of_bars rfl⟩
  have hids : syncIds (g₀, bg, rdvMoveAt rg r (RSlot.upd (rg.slot r) i
      (some (.idle i (j + 1)))) (rg.num r) (rg.fin r) (rg.gat r), kd) (k.unblock i th (f gr)) =
      syncIds (g₀, bg, rg, kd) k := rfl
  have hm₁ : SHx.rdv r i ∈ syncIds (g₀, bg, rg, kd) k := by
    have hr : r ∈ rg.ids := (hmo.ids r).2 (by rw [hp]; rfl)
    have hi : i ∈ π.slots := Classical.byContradiction fun hn => by
      rw [hmok.out i hn] at hs; cases hs
    unfold syncIds
    simp only [hbo.nodup, hmo.ids_nodup, and_self, ↓reduceIte]
    refine List.mem_append_right _ (List.mem_flatMap.2 ⟨r, hr, ?_⟩)
    simp only [rdvHx]; rw [hp]; exact List.mem_map.2 ⟨i, hi, rfl⟩
  refine sync_take_one sp hk hκ hJ hth hst hb₀ hokA rfl
    (fun u hu => by simp only [SyncG.view]; rw [hvo u hu]) hids (x₁ := .rdv r i)
    (ph := .rdv r n) hm₁ (fun ai hai th' hth'' => ?_) ?_ ?_ ?_ ?_
  · rw [hth'] at hth''; cases hth''
    show sp.Inv i (g₀.ix i) (SyncG.view (g₀, bg, rdvMoveAt rg r (RSlot.upd (rg.slot r) i
      (some (.idle i (j + 1)))) (rg.num r) (rg.fin r) (rg.gat r), kd) i) (f gr) (po.thr i)
      (k.stateOf p th) th.hist ai
    have hthj : th.joined = false := joined_false hk.jd hth (by rw [hst]; intro r h; cases h)
    have hWt : sp.Wt i (g₀.ix i) (SyncG.view (g₀, bg, rg, kd) i)
        (.bar (.rdv (.gathered r n val f))) (po.thr i) (k.stateOf p th) th.hist (ρ i) := by
      have := hk.ta i (Cfg.mem_ids_of_get hth)
      rw [threadAssn_of hth hthj, hst] at this; exact this
    have hpost : π.post j i gr (κ (.rdv r i)) := by
      have := hκ.1 _ hm₁
      simp only [syncPiece] at this; rw [hp] at this; dsimp only at this
      rw [hs] at this; simp only [RdvProtocol.held] at this; rw [hgat] at this; exact this
    simp only [SyncG.view]; rw [hvi]
    have hob := sp.ob.2 i (g₀.ix i) (SyncG.view (g₀, bg, rg, kd) i) r n val f π j gr (po.thr i)
      (k.stateOf p th) th.hist ai
      (by show rg.view i r i = _; rw [rview_of' hp hs]; simp [RSlot.who, RSlot.pos])
      ⟨vals, hgv, hvals i val hs⟩ (fun _ => BarView.empty) BarView.empty rfl
      BarView.empty_mcarried ⟨ρ i, κ (.rdv r i), hai, hWt, hpost⟩
    rw [BarView.union_empty] at hob; exact hob
  · simp only [syncPiece]; rw [show (rdvMoveAt rg r (RSlot.upd (rg.slot r) i
      (some (.idle i (j + 1)))) (rg.num r) (rg.fin r) (rg.gat r)).protocol r = some π from hp]
    dsimp only
    simp [rdvMoveAt, RSlot.upd, RdvProtocol.held]
    rfl
  · intro x hm hne
    cases x with
    | bar b s => exact ⟨rfl, rfl⟩
    | right b c => exact ⟨rfl, rfl⟩
    | rdv r' t =>
      have hne' : ¬ (r' = r ∧ t = i) := fun e => hne (by rw [e.1, e.2])
      have hsl : (rdvMoveAt rg r (RSlot.upd (rg.slot r) i (some (.idle i (j + 1))))
          (rg.num r) (rg.fin r) (rg.gat r)).slot r' t = rg.slot r' t := by
        simp only [rdvMoveAt]
        by_cases e : r' = r
        · subst e; have : t ≠ i := fun e => hne' ⟨rfl, e⟩; simp [RSlot.upd, this]
        · simp [e]
      have hng : (rdvMoveAt rg r (RSlot.upd (rg.slot r) i (some (.idle i (j + 1))))
          (rg.num r) (rg.fin r) (rg.gat r)).gat r' = rg.gat r' := by
        simp only [rdvMoveAt]; split <;> simp_all
      have hnn : (rdvMoveAt rg r (RSlot.upd (rg.slot r) i (some (.idle i (j + 1))))
          (rg.num r) (rg.fin r) (rg.gat r)).num r' = rg.num r' := by
        simp only [rdvMoveAt]; split <;> simp_all
      exact ⟨by simp only [syncPiece]; rw [hsl, hng]; rfl,
        by simp only [syncTag]; rw [hsl, hnn]⟩
  · simp only [syncTag]; rw [hs]; dsimp only; rw [hn]; rfl
  · exact .inr ⟨_, List.mem_singleton_self _, rfl⟩

/-- The views after a rendezvous's creation: its creator also holds the new rendezvous's slots. -/
theorem rview_create {rg : RdvGhost Blk Loc Cell Info} {r : Tid}
    (hp : rg.protocol r = none) (π : RdvProtocol Blk Loc Cell Info) (i u : Tid) :
    (rg.create r π i).view u = if u = i then (rg.view u).add r π else rg.view u := by
  funext r' t
  by_cases e : r' = r
  · subst e
    by_cases ht : t ∈ π.slots
    · by_cases hu : u = i
      · subst hu; simp [RdvGhost.view, RdvGhost.create, RdvView.add, ht, RSlot.who, RSlot.pos]
      · simp [RdvGhost.view, RdvGhost.create, ht, hu, hp, RSlot.who, Ne.symm hu]
    · by_cases hu : u = i
      · subst hu; simp [RdvGhost.view, RdvGhost.create, RdvView.add, ht]
      · simp [RdvGhost.view, RdvGhost.create, ht, hu, hp]
  · by_cases hu : u = i
    · subst hu; simp [RdvGhost.view, RdvGhost.create, RdvView.add, e]
    · simp [RdvGhost.view, RdvGhost.create, hu, e]

/-- The next creation's id is no rendezvous's yet (`MeetsOk.made`). -/
theorem meetsOk_fresh {rg : RdvGhost Blk Loc Cell Info} {k : Cfg σ μ E C R}
    (h : MeetsOk rg k) {i : Tid} {th : Thr σ μ E C R} (hth : k.get i = some th) :
    (∀ o ∈ k.rdvs, o.id ≠ th.next) ∧ k.rdv? th.next = none ∧
      rg.protocol th.next = none ∧
      (∀ t, rg.slot th.next t = none) ∧ th.next ∉ rg.ids := by
  have hid : th.id = i := Cfg.get_id hth
  have hkid0 : k.kidsOf i = th.kids := by simp [Cfg.kidsOf, hth]
  have hfresh : ∀ o ∈ k.rdvs, o.id ≠ th.next := by
    intro o ho e
    obtain ⟨t, j, hj, e'⟩ := h.made o ho
    rw [e, Thr.next, hid, Tid.child_inj] at e'
    obtain ⟨rfl, rfl⟩ := e'
    rw [hkid0] at hj; exact Nat.lt_irrefl _ hj
  have hnone : k.rdv? th.next = none := by
    unfold Cfg.rdv?; rw [List.find?_eq_none]; intro o ho; simpa using hfresh o ho
  have hp : rg.protocol th.next = none := by
    cases e : rg.protocol th.next with
    | none => rfl
    | some π' => obtain ⟨o, ho, -⟩ := h.object _ π' e; rw [hnone] at ho; cases ho
  refine ⟨hfresh, hnone, hp, fun t => ?_, fun hm => ?_⟩
  · cases e : rg.slot th.next t with
    | none => rfl
    | some sg => have := h.slot_protocol _ t sg e; rw [hp] at this; cases this
  · have := (h.ids _).1 hm; rw [hp] at this; cases this

/-- **A rendezvous's creation** keeps the agreement: its id, the creator's next one, has nothing
in the ghost state yet; its creator holds all its slots, idle at position `0`, and resumes. -/
theorem meetsOk_create {rg : RdvGhost Blk Loc Cell Info} {k : Cfg σ μ E C R}
    (h : MeetsOk rg k) {i : Tid} {th : Thr σ μ E C R} (hth : k.get i = some th)
    (hiw : th.status.rdvWait = none) (π : RdvProtocol Blk Loc Cell Info) (c : C) :
    MeetsOk (rg.create th.next π i) (k.createRdv i th π.strict c π.exitOrd) := by
  have hid : th.id = i := Cfg.get_id hth
  obtain ⟨hfresh, hnone, hp0, hsl0, hnids⟩ := meetsOk_fresh h hth
  obtain ⟨th', hth'⟩ : ∃ th' : Thr σ μ E C R,
      th' = { th with kids := th.kids + 1, status := .run c } := ⟨_, rfl⟩
  obtain ⟨k', hk'⟩ : ∃ k' : Cfg σ μ E C R, k' = k.createRdv i th π.strict c π.exitOrd :=
    ⟨_, rfl⟩
  rw [← hk']
  have hget : ∀ t, k'.get t = if t = i then some th' else k.get t := by
    intro t; rw [hk', hth']
    exact Cfg.get_upd_of (k := k) (th' := { th with kids := th.kids + 1, status := .run c }) hth
      rfl t
  have hrdv : ∀ r, k'.rdv? r =
      if r = th.next then some (Rdv.mk' th.next π.strict π.exitOrd) else k.rdv? r := by
    intro r
    rw [hk', Cfg.rdv?_createRdv]
    by_cases e : r = th.next
    · subst e; simp [hnone, Rdv.mk']
    · have e' : th.next ≠ r := Ne.symm e
      simp [e, e', Rdv.mk']
  have hkid : ∀ t, k.kidsOf t ≤ k'.kidsOf t := fun t => by
    simp only [Cfg.kidsOf, hget]; by_cases ht : t = i <;> simp [ht, hth, hth']
  have hhas : ∀ t, k.has t = true → k'.has t = true := fun t ht => by
    unfold Cfg.has at ht ⊢; rw [hget]; by_cases hti : t = i <;> simp [hti, ht]
  have hrw : ∀ t, k'.rdvWait t = k.rdvWait t := fun t => by
    by_cases ht : t = i
    · have e1 : k'.rdvWait t = none := by
        unfold Cfg.rdvWait; rw [hget, ite_eq_left ht, hth']; rfl
      have e2 : k.rdvWait t = none := by rw [ht]; simp [Cfg.rdvWait, hth, hiw]
      rw [e1, e2]
    · unfold Cfg.rdvWait; rw [hget, ite_eq_right ht]
  have hst' : (∀ v, th'.status ≠ .done v) ∧ ∀ u f, th'.status ≠ .blocked (.join u f) :=
    ⟨fun v e => (by rw [hth'] at e; cases e), fun u f e => (by rw [hth'] at e; cases e)⟩
  have hsl : ∀ r t, (rg.create th.next π i).slot r t =
      if r = th.next then (if t ∈ π.slots then some (.idle i 0) else none) else rg.slot r t :=
    fun _ _ => rfl
  have hpr : ∀ r,
      (rg.create th.next π i).protocol r = if r = th.next then some π else rg.protocol r :=
    fun _ => rfl
  have hnum : ∀ r j n, r ≠ th.next → rg.num r j = some n →
      (rg.create th.next π i).num r j = some n := fun r j n e hn => by
    simp [RdvGhost.create, e, hn]
  exact
    { ids := fun r => by
        show r ∈ rg.ids ++ [th.next] ↔ (if r = th.next then some π else rg.protocol r).isSome
        by_cases e : r = th.next
        · simp [e]
        · simp [e, h.ids r]
      ids_nodup := by
        show (rg.ids ++ [th.next]).Nodup
        rw [List.nodup_append]
        refine ⟨h.ids_nodup, by simp, ?_⟩
        intro a ha b hb e
        simp only [List.mem_singleton] at hb
        exact hnids (by rw [← hb, ← e]; exact ha)
      object := fun r π' hr => by
        rw [hpr] at hr
        by_cases e : r = th.next
        · rw [ite_eq_left e] at hr; cases hr
          refine ⟨Rdv.mk' th.next π.strict π.exitOrd, by rw [hrdv, ite_eq_left e], ?_⟩
          have e1 : (rg.create th.next π i).slot r = π.startSlots i := by
            funext t; simp [RdvGhost.create, RdvProtocol.startSlots, e]
          have e2 : (rg.create th.next π i).num r = fun _ => none := by
            funext j; simp [RdvGhost.create, e]
          have e3 : (rg.create th.next π i).fin r = fun _ => false := by
            funext j; simp [RdvGhost.create, e]
          have e4 : (rg.create th.next π i).gat r = fun _ => none := by
            funext j; simp [RdvGhost.create, e]
          rw [e1, e2, e3, e4]; exact MeetOk.create π th.next i
        · rw [ite_eq_right e] at hr
          obtain ⟨o, ho, hok⟩ := h.object r π' hr
          refine ⟨o, by rw [hrdv, ite_eq_right e]; exact ho, ?_⟩
          have e1 : (rg.create th.next π i).slot r = rg.slot r := by
            funext t; simp [RdvGhost.create, e]
          have e2 : (rg.create th.next π i).num r = rg.num r := by
            funext j; simp [RdvGhost.create, e]
          have e3 : (rg.create th.next π i).fin r = rg.fin r := by
            funext j; simp [RdvGhost.create, e]
          have e4 : (rg.create th.next π i).gat r = rg.gat r := by
            funext j; simp [RdvGhost.create, e]
          rw [e1, e2, e3, e4]; exact hok
      slot_protocol := fun r t sg hs => by
        rw [hsl] at hs; rw [hpr]
        by_cases e : r = th.next
        · simp [e]
        · rw [ite_eq_right e] at hs ⊢; exact h.slot_protocol r t sg hs
      nodup := by
        rw [hk']
        show ((k.rdvs ++ [Rdv.mk' th.next π.strict π.exitOrd]).map Rdv.id).Nodup
        rw [List.map_append, List.nodup_append]
        refine ⟨h.nodup, by simp, ?_⟩
        simp only [List.map_cons, List.map_nil, List.mem_singleton]
        intro a ha b hb e
        obtain ⟨o, ho, rfl⟩ := List.mem_map.1 ha
        exact hfresh o ho (by rw [e, hb]; rfl)
      made := fun o ho => by
        rw [hk'] at ho
        rcases List.mem_append.1 ho with ho | ho
        · obtain ⟨t, j, hj, e⟩ := h.made o ho
          exact ⟨t, j, Nat.lt_of_lt_of_le hj (hkid t), e⟩
        · simp only [List.mem_singleton] at ho; subst ho
          refine ⟨i, th.kids, ?_, by simp [Rdv.mk', Thr.next, hid]⟩
          simp [Cfg.kidsOf, hget, hth']
      has := fun r t sg hs => by
        rw [hsl] at hs
        by_cases e : r = th.next
        · rw [ite_eq_left e] at hs
          split at hs
          · cases hs; simp [Cfg.has, hget, RSlot.who]
          · cases hs
        · rw [ite_eq_right e] at hs; exact hhas _ (h.has r t sg hs)
      waits := fun t r n v hw => by
        rw [hrw] at hw
        obtain ⟨j, hs, hn⟩ := h.waits t r n v hw
        have e : r ≠ th.next := fun e => by rw [e, hsl0] at hs; cases hs
        exact ⟨j, by rw [hsl, ite_eq_right e]; exact hs, hnum r j n e hn⟩
      slot_waits := fun r t j v hs => by
        rw [hsl] at hs
        by_cases e : r = th.next
        · rw [ite_eq_left e] at hs; split at hs <;> cases hs
        · rw [ite_eq_right e] at hs
          obtain ⟨n, hn, hw⟩ := h.slot_waits r t j v hs
          exact ⟨n, hnum r j n e hn, by rw [hrw]; exact hw⟩
      level := fun r t j v π₁ r' t' p π' h₁ hp₁ h₂ hp₂ => by
        rw [hsl] at h₁ h₂; rw [hpr] at hp₁ hp₂
        by_cases e : r = th.next
        · rw [ite_eq_left e] at h₁; split at h₁ <;> cases h₁
        rw [ite_eq_right e] at h₁ hp₁
        by_cases e' : r' = th.next
        · rw [ite_eq_left e'] at h₂
          split at h₂
          · cases h₂
            obtain ⟨n, -, hw⟩ := h.slot_waits r i j v h₁
            simp [Cfg.rdvWait, hth, hiw] at hw
          · cases h₂
        · rw [ite_eq_right e'] at h₂ hp₂
          exact h.level r t j v π₁ r' t' p π' h₁ hp₁ h₂ hp₂
      active := fun r t u p π' hp hs ha => by
        rw [hsl] at hs; rw [hpr] at hp
        by_cases e : r = th.next
        · rw [ite_eq_left e] at hs
          split at hs
          · cases hs; exact ⟨th', by rw [hget, ite_eq_left rfl], hst'⟩
          · cases hs
        · rw [ite_eq_right e] at hs hp
          obtain ⟨th₀, h₀, hd, hj⟩ := h.active r t u p π' hp hs ha
          by_cases hui : u = i
          · rw [hui]; exact ⟨th', by rw [hget, ite_eq_left rfl], hst'⟩
          · exact ⟨th₀, by rw [hget, ite_eq_right hui]; exact h₀, hd, hj⟩ }

/-- **A rendezvous's creation moves nothing** (`Flow.keep`): its creator holds every slot of the
new rendezvous, idle, so the new holders hold nothing, and every other holder keeps its piece and
its tag. -/
theorem sync_move_rdv_new (sp : PSpec p X (syncGhost X)) {po : POrc}
    {g : SyncG X Blk Loc Cell Info} {k k' : Cfg σ μ E C R} {i : Tid} {th : Thr σ μ E C R}
    {st eo : Bool} {f : Tid → C} {l : List (Ev E M)}
    {rS cc h : Res Blk Loc Cell Info} {ρ : Tid → Res Blk Loc Cell Info}
    {κ : SHx → Res Blk Loc Cell Info} (hk : PInvXK sp po g k rS cc h ρ) (hκ : SyncOk g k κ)
    (hJ : JoinAll κ (syncIds g k) h) (hth : k.get i = some th)
    (hst : th.status = .blocked (.bar (.rdv (.new st f eo))))
    (hb : k.barMove (ε := ε) i th (.rdv (.new st f eo)) = some (.ret l (.ok (), k'))) :
    ∃ (g' : SyncG X Blk Loc Cell Info) (h' : Res Blk Loc Cell Info)
      (ρ' : Tid → Res Blk Loc Cell Info) (κ' : SHx → Res Blk Loc Cell Info),
      PInvXK sp po g' k' rS cc h' ρ' ∧ SyncOk g' k' κ' ∧ JoinAll κ' (syncIds g' k') h' ∧
      (∀ j, j ≠ i → ρ' j = ρ j) ∧
      (∀ hx, hx ∈ syncIds g k → hx ∉ syncIds g' k' → κ hx = Res.emp) ∧
      (∀ hx, hx ∈ syncIds g' k' → hx ∉ syncIds g k → κ' hx = Res.emp) ∧
      Flow (syncTag g k) (syncTag g' k') κ κ' (ρ i) (ρ' i) i l := by
  have hok := hk.ok
  obtain ⟨g₀, bg, rg, kd⟩ := g
  obtain ⟨hho, hbo, hmo, hko, hco, hcy, hmc⟩ := hok
  have hb₀ := hb
  simp only [Cfg.barMove, Cfg.rdvMove, Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at hb
  obtain ⟨-, -, rfl⟩ := hb
  have hi := Cfg.mem_ids_of_get hth
  have hthj : th.joined = false := joined_false hk.jd hth (by rw [hst]; intro r h; cases h)
  have hA0 := hk.ta i hi
  rw [threadAssn_of hth hthj, hst] at hA0
  rw [SyncOkAll.ghost_view hk.ok] at hA0
  obtain ⟨π, rfl, rfl, hπ⟩ := hA0
  have hiw : th.status.rdvWait = none := by rw [hst]; rfl
  obtain ⟨-, -, hp0, -, hnids⟩ := meetsOk_fresh hmo hth
  have hid : th.id = i := Cfg.get_id hth
  have hkd : kd i = th.kids := hko i th hth
  have hnext : i.child (kd i) = th.next := by rw [hkd, Thr.next, hid]
  have hget : ∀ t, (k.createRdv i th π.strict (f th.next) π.exitOrd).get t = if t = i then
      some { th with kids := th.kids + 1, status := .run (f th.next) } else k.get t :=
    Cfg.get_upd_of (k := k) hth rfl
  have hmo' := meetsOk_create hmo hth hiw π (f th.next)
  have hth' : (k.createRdv i th π.strict (f th.next) π.exitOrd).get i =
      some { th with kids := th.kids + 1, status := .run (f th.next) } := by rw [hget]; simp
  have hvo : ∀ t, t ≠ i → (rg.create th.next π i).view t = rg.view t := fun t ht => by
    rw [rview_create hp0, ite_eq_right ht]
  have hfr := sync_rdv_frame' hbo hmo hco hth (by rw [hst]; rfl) hth' rfl
    (fun _ e => by cases e) (fun _ _ e => by cases e)
    (fun t ht => by rw [hget, ite_eq_right ht]) rfl
    (fun t => by
      unfold Cfg.kidsOf; rw [hget t]
      by_cases hti : t = i
      · subst hti; simp [hth]
      · simp [hti]) hmo' hvo
    (fun r j v π' hs _ => by
      simp only [RdvGhost.create] at hs
      split at hs
      · split at hs <;> cases hs
      · obtain ⟨m, -, hw⟩ := hmo.slot_waits r i j v hs
        simp [Cfg.rdvWait, hth, hst, Status.rdvWait] at hw)
    (fun r j v π' hs _ => by
      simp only [RdvGhost.create] at hs
      split at hs
      · split at hs <;> cases hs
      · obtain ⟨m, -, hw⟩ := hmo.slot_waits r i j v hs
        simp [Cfg.rdvWait, hth, hst, Status.rdvWait] at hw)
  have hko' : KidsOk (kidsBump kd i) (k.createRdv i th π.strict (f th.next) π.exitOrd) :=
      fun t th₁ ht => by
    rw [hget t] at ht
    by_cases hti : t = i
    · subst hti; simp at ht; subst ht
      simp only [kidsBump, ↓reduceIte]; exact congrArg (· + 1) (hko t th hth)
    · simp only [hti, ↓reduceIte] at ht
      simp only [kidsBump, hti, ↓reduceIte]; exact hko t th₁ ht
  have hokA : SyncOkAll BarCarry.none (g₀, bg, rg.create th.next π i, kidsBump kd i)
      (k.createRdv i th π.strict (f th.next) π.exitOrd) :=
    .of_six hmc hmo ⟨hho.upd hth hget rfl rfl, hfr.1, hmo', hko', hfr.2, hcy.of_bars rfl⟩
  -- the holders: the new rendezvous's slots join, holding nothing
  have hold : ∀ r ∈ rg.ids, r ≠ th.next := fun r hr e => hnids (e ▸ hr)
  have hrx : ∀ r ∈ rg.ids, rdvHx (rg.create th.next π i) r = rdvHx rg r := by
    intro r hr
    unfold rdvHx; simp [RdvGhost.create, hold r hr]
  have hids : syncIds (g₀, bg, rg, kd) k =
      (k.bars.map Bar.id).flatMap (barHx bg k) ++ rg.ids.flatMap (rdvHx rg) := by
    unfold syncIds; simp only [hbo.nodup, hmo.ids_nodup, and_self, ↓reduceIte]
  have hids' : syncIds (g₀, bg, rg.create th.next π i, kidsBump kd i)
      (k.createRdv i th π.strict (f th.next) π.exitOrd) =
      (k.bars.map Bar.id).flatMap (barHx bg k) ++ rg.ids.flatMap (rdvHx rg) ++
        rdvHx (rg.create th.next π i) th.next := by
    unfold syncIds; simp only [hfr.1.nodup, hmo'.ids_nodup, and_self, ↓reduceIte]
    rw [show (rg.create th.next π i).ids = rg.ids ++ [th.next] from rfl, List.flatMap_append,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, flatMap_congr_mem hrx,
      List.append_assoc]
    rfl
  have hnew : ∀ x ∈ rdvHx (rg.create th.next π i) th.next, ∃ t, x = .rdv th.next t := by
    intro x hx; exact mem_rdvHx hx
  have hnotold : ∀ t, SHx.rdv th.next t ∉ syncIds (g₀, bg, rg, kd) k := by
    intro t hm
    rw [hids] at hm
    rcases List.mem_append.1 hm with h' | h'
    · obtain ⟨b', -, hx⟩ := List.mem_flatMap.1 h'
      have := obj?_of_mem_barHx hx; simp [SHx.obj?] at this
    · obtain ⟨r, hr, hx⟩ := List.mem_flatMap.1 h'
      obtain ⟨_, e⟩ := mem_rdvHx hx
      cases e; exact hold _ hr rfl
  have hsame : ∀ x, (∀ t, x ≠ .rdv th.next t) →
      syncPiece (g₀, bg, rg.create th.next π i, kidsBump kd i)
        (k.createRdv i th π.strict (f th.next) π.exitOrd) x = syncPiece (g₀, bg, rg, kd) k x ∧
      syncTag (g₀, bg, rg.create th.next π i, kidsBump kd i)
        (k.createRdv i th π.strict (f th.next) π.exitOrd) x = syncTag (g₀, bg, rg, kd) k x := by
    intro x hx
    cases x with
    | bar b s => exact ⟨rfl, rfl⟩
    | right b c => exact ⟨rfl, rfl⟩
    | rdv r t =>
      have hr : r ≠ th.next := fun e => hx t (by rw [e])
      exact ⟨by simp [syncPiece, RdvGhost.create, hr], by simp [syncTag, RdvGhost.create, hr]⟩
  have hκ' : SyncOk (g₀, bg, rg.create th.next π i, kidsBump kd i)
      (k.createRdv i th π.strict (f th.next) π.exitOrd) κ := by
    refine ⟨fun x hm => ?_, fun x hn => ?_⟩
    · by_cases hx : ∃ t, x = .rdv th.next t
      · obtain ⟨t, rfl⟩ := hx
        rw [hκ.2 _ (hnotold t)]
        simp only [syncPiece, RdvGhost.create, ↓reduceIte]
        by_cases ht : t ∈ π.slots
        · simp only [ht, ↓reduceIte]; rfl
        · simp only [ht, ↓reduceIte]; rfl
      · have hx' : ∀ t, x ≠ .rdv th.next t := fun t e => hx ⟨t, e⟩
        rw [(hsame x hx').1]
        rw [hids', List.mem_append] at hm
        rcases hm with hm | hm
        · exact hκ.1 x (by rw [hids]; exact hm)
        · obtain ⟨t, e⟩ := hnew x hm; exact absurd e (hx' t)
    · apply hκ.2 x
      intro hm; apply hn
      rw [hids']; rw [hids] at hm; exact List.mem_append_left _ hm
  have hJ' : JoinAll κ (syncIds (g₀, bg, rg.create th.next π i, kidsBump kd i)
      (k.createRdv i th π.strict (f th.next) π.exitOrd)) h := by
    rw [hids']
    have := JoinAll.insert_emp (A := syncIds (g₀, bg, rg, kd) k) (B := [])
      (N := rdvHx (rg.create th.next π i) th.next) (by rw [List.append_nil]; exact hJ)
      (fun x hx => by obtain ⟨t, rfl⟩ := hnew x hx; exact hκ.2 _ (hnotold t))
    rw [List.append_nil, hids] at this; exact this
  have hH : syncHeld (g₀, bg, rg.create th.next π i, kidsBump kd i)
      (k.createRdv i th π.strict (f th.next) π.exitOrd) h := by
    rw [syncHeld_eq _ _ hfr.1.nodup hmo'.ids_nodup]
    exact sepAll_of_joinAll hJ' hκ'.1
  obtain ⟨bt, bb, w, hbt, hbh, -, -⟩ := hk.sum
  obtain ⟨O, hO, -⟩ := hbt.pick hi hk.ids.nodup
  obtain ⟨a, ha, -⟩ := Res.Join.assoc hO.comm hbh
  have hP := PInvXK.exchange (K := syncGhost X) sp hk hth hst hb₀
    (g' := (g₀, bg, rg.create th.next π i, kidsBump kd i)) hokA rfl
    (fun j hj => by simp only [syncGhost, SyncG.view, hvo j hj, kidsBump, hj, ↓reduceIte])
    ha ha
    (fun th' hth'' => by
      rw [hth'] at hth''; cases hth''
      show sp.Inv i (g₀.ix i) (SyncG.view (g₀, bg, rg.create th.next π i, kidsBump kd i) i)
        (f th.next) (po.thr i) (k.stateOf p th) th.hist (ρ i)
      simp only [SyncG.view, SyncOkAll.bar_mview hk.ok, rview_create hp0, ↓reduceIte, kidsBump]
      rw [← hnext]; exact hπ) hH
  refine ⟨(g₀, bg, rg.create th.next π i, kidsBump kd i), h, setR ρ i (ρ i), κ, hP, hκ', hJ',
    fun j hj => setR_ne ρ _ hj, fun x hm hn' => ?_, fun x _ hn' => hκ.2 x hn',
    .keep (setR_same _ _ _) fun x => ?_⟩
  · exact absurd (by rw [hids']; rw [hids] at hm; exact List.mem_append_left _ hm) hn'
  · by_cases hx : ∃ t, x = .rdv th.next t
    · obtain ⟨t, rfl⟩ := hx; exact .inr ⟨hκ.2 _ (hnotold t), hκ.2 _ (hnotold t)⟩
    · exact .inl ⟨rfl, (hsame x fun t e => hx ⟨t, e⟩).2⟩

/-- The rendezvous objects after one is set: that one, the others kept. -/
theorem rdv?_setRdv_of' {k : Cfg σ μ E C R} {r : Tid} {o o' : Rdv}
    (ho : k.rdv? r = some o) (hid : o'.id = r) (r' : Tid) :
    (k.setRdv o').rdv? r' = if r' = r then some o' else k.rdv? r' := by
  rw [Cfg.rdv?_setRdv, hid]
  by_cases e : r' = r
  · subst e; simp [ho]
  · simp [e]

/-- Setting a rendezvous object keeps the objects' ids. -/
theorem setRdv_ids' (k : Cfg σ μ E C R) (o : Rdv) :
    (k.setRdv o).rdvs.map Rdv.id = k.rdvs.map Rdv.id := by
  simp only [Cfg.setRdv, List.map_map]
  exact List.map_congr_left fun u _ => by by_cases h : u.id = o.id <;> simp [h]

/-- An object after one is set is an old one or the one set. -/
theorem mem_setRdv' {k : Cfg σ μ E C R} {o o' : Rdv} (h : o' ∈ (k.setRdv o).rdvs) :
    o' ∈ k.rdvs ∨ o'.id = o.id := by
  simp only [Cfg.setRdv, List.mem_map] at h
  obtain ⟨u, hu, e⟩ := h
  by_cases hu' : u.id = o.id
  · simp only [hu', ite_true] at e; subst e; exact .inr rfl
  · simp only [hu', ite_false] at e; subst e; exact .inl hu


/-- A rendezvous's holders over distinct members are distinct. -/
theorem nodup_map_rdv {r : Tid} : ∀ {l : List Tid}, l.Nodup → (l.map (SHx.rdv r)).Nodup
  | [], _ => List.nodup_nil
  | t :: l, h => by
    rw [List.map_cons, List.nodup_cons]
    refine ⟨fun hm => (List.nodup_cons.1 h).1 ?_, nodup_map_rdv (List.nodup_cons.1 h).2⟩
    obtain ⟨u, hu, e⟩ := List.mem_map.1 hm; cases e; exact hu

/-- **A meeting arrival moves resources as `Flow.give` says**: the thread hands in its slot's
`pre` with the payload it brings (nothing for an arrival that synchronises with nothing), tagged
with the meeting's pool number. If the meeting stays open, the arriving slot, which held nothing,
holds it; if the arrival completes the meeting, every attending member waits at it, and their
`pre`s turn into their `post`s at the meeting's gather (the meeting rule). The other holders keep
their pieces and tags. -/
theorem sync_move_meet (sp : PSpec p X (syncGhost X)) {po : POrc}
    {g : SyncG X Blk Loc Cell Info} {k k' : Cfg σ μ E C R} {i : Tid} {th : Thr σ μ E C R}
    {r : Tid} {key : BKey} {ms : List Tid} {val : List Nat} {dk : DropKind} {f : Gather → C}
    {l : List (Ev E M)} {rS cc h : Res Blk Loc Cell Info} {ρ : Tid → Res Blk Loc Cell Info}
    {κ : SHx → Res Blk Loc Cell Info} (hk : PInvXK sp po g k rS cc h ρ) (hκ : SyncOk g k κ)
    (hJ : JoinAll κ (syncIds g k) h) (hth : k.get i = some th)
    (hst : th.status = .blocked (.bar (.rdv (.meet r key ms val dk f))))
    (hb : k.barMove (ε := ε) i th (.rdv (.meet r key ms val dk f)) =
      some (.ret l (.ok (), k'))) :
    ∃ (g' : SyncG X Blk Loc Cell Info) (h' : Res Blk Loc Cell Info)
      (ρ' : Tid → Res Blk Loc Cell Info) (κ' : SHx → Res Blk Loc Cell Info),
      PInvXK sp po g' k' rS cc h' ρ' ∧ SyncOk g' k' κ' ∧ JoinAll κ' (syncIds g' k') h' ∧
      (∀ j, j ≠ i → ρ' j = ρ j) ∧
      (∀ hx, hx ∈ syncIds g k → hx ∉ syncIds g' k' → κ hx = Res.emp) ∧
      (∀ hx, hx ∈ syncIds g' k' → hx ∉ syncIds g k → κ' hx = Res.emp) ∧
      Flow (syncTag g k) (syncTag g' k') κ κ' (ρ i) (ρ' i) i l := by
  have hok0 := hk.ok
  obtain ⟨g₀, bg, rg, kd⟩ := g
  obtain ⟨hho, hbo, hmo, hko, hco, hcy, hmc⟩ := hok0
  have hi := Cfg.mem_ids_of_get hth
  have hthj : th.joined = false := joined_false hk.jd hth (by rw [hst]; intro r h; cases h)
  have hA0 := hk.ta i hi
  rw [threadAssn_of hth hthj, hst] at hA0
  rw [SyncOkAll.ghost_view hk.ok] at hA0
  obtain ⟨hcross, W, -, -, hWin, π, p₀, j, hv, hpj, hj, hij, hskip, rfl, rfl, hlv, d, ai, hdai, hd,
    hai⟩ := hA0
  obtain rfl : W = BarView.empty := (hWin π p₀ j hv hpj hj (π.mem_of_live hj hij) hskip).1
  rw [BarView.without_empty] at hai
  change rg.view i r i = some (π, p₀) at hv
  have hirw : k.rdvWait i = none := by simp [Cfg.rdvWait, hth, hst, Status.rdvWait]
  obtain ⟨π₀, sg, hp, hs0, hwho, hy⟩ := rview_eq_some' hv
  simp only [Prod.mk.injEq] at hy
  rw [← hy.1] at hp
  have hs : rg.slot r i = some (.idle i p₀) := by
    cases sg with
    | idle u p' =>
      simp only [RSlot.who] at hwho; simp only [RSlot.pos] at hy
      rw [hs0, hwho, hy.2]
    | wait j' v' =>
      obtain ⟨m, -, hw⟩ := hmo.slot_waits r i j' v' hs0
      rw [hirw] at hw; cases hw
  obtain ⟨o₀, ho₀, hmok⟩ := hmo.object r π hp
  obtain ⟨o', n, nm', fin', gat', hm', hnj, hnm, hnmne, -, hgatne, hmok', -⟩ :=
    hmok.meet val hs hpj hj hij hskip
  have hb₀ := hb
  simp only [Cfg.barMove, Cfg.rdvMove, ho₀, hm', Option.some.injEq, T.ret.injEq,
    Prod.mk.injEq] at hb
  obtain ⟨rfl, -, rfl⟩ := hb
  have hor : o'.id = r := by rw [Rdv.meet_id hm', Cfg.rdv?_id ho₀]
  have hget : ∀ t, ((k.setRdv o').upd i
      { th with status := .blocked (.bar (.rdv (.gathered r n val f))) }).get t =
      if t = i then some { th with status := .blocked (.bar (.rdv (.gathered r n val f))) }
      else k.get t :=
    Cfg.get_upd_status (k := k.setRdv o') hth _
  have hfj : rg.fin r j = false := by
    cases e : rg.fin r j
    · rfl
    · have := hmok.finAll j e i (π.mem_of_live hj hij)
      rw [hs] at this; simp only [RSlot.reached] at this; omega
  have hgj : rg.gat r j = none := by
    have := hmok.gatFin j; rw [hfj] at this
    cases e : rg.gat r j
    · rfl
    · rw [e] at this; cases this
  have hmo' : MeetsOk (rdvMoveAt rg r (RSlot.upd (rg.slot r) i (some (.wait j val))) nm' fin'
      gat') ((k.setRdv o').upd i
        { th with status := .blocked (.bar (.rdv (.gathered r n val f))) }) := by
    refine meetsOk_moveAt hmo hth hget rfl (rdv?_setRdv_of' ho₀ hor)
      (fun o₁ h₁ => (mem_setRdv' (k := k) (o := o') h₁).imp id fun e => e.trans hor)
      (setRdv_ids' k o') hp ho₀ hmok' hnm (fun sg e => by cases e; rfl)
      (fun r'' n'' w'' e => by rw [hst] at e; cases e)
      (fun r'' n'' w'' => ⟨fun e => ?_, fun ⟨e1, j', e2, e3⟩ => ?_⟩)
      (fun _ _ e r' t' p' π' hne hs' hp' => by
        cases e
        exact hlv r' t' π' p' hne
          (by show rg.view i r' t' = _; rw [rview_of' hp' hs']; simp [RSlot.who, RSlot.pos]))
      ⟨fun _ e => (by cases e), fun _ _ e => (by cases e)⟩
    · simp only [Status.rdvWait, Option.some.injEq, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl, rfl⟩ := e
      exact ⟨rfl, j, rfl, hnj⟩
    · simp only [Option.some.injEq, RSlot.wait.injEq] at e2
      rw [← e2.1, hnj] at e3
      cases e3; rw [e1, ← e2.2]; rfl
  have hth' : ((k.setRdv o').upd i
      { th with status := .blocked (.bar (.rdv (.gathered r n val f))) }).get i =
      some { th with status := .blocked (.bar (.rdv (.gathered r n val f))) } := by
    rw [hget]; simp
  have hvo : ∀ u, u ≠ i → (rdvMoveAt rg r (RSlot.upd (rg.slot r) i (some (.wait j val))) nm'
      fin' gat').view u = rg.view u := fun u hu =>
    rview_moveAt_other hp hs (by simp [RSlot.who, Ne.symm hu])
      (fun sg e => by cases e; simp [RSlot.who, Ne.symm hu]) _ _ _
  have hlvl : ∀ b s (π' : BarProtocol Blk Loc Cell Info) e, bg.view i b s = some (π', e) →
      π'.nextAt e < π'.phases → π.level j < π'.level (π'.nextAt e) :=
    fun b s π' e he hn => hcross π p₀ j hv hpj hj (π.mem_of_live hj hij) hskip b s π' e he hn
  have hci : ∀ r' j' w (π₁ : RdvProtocol Blk Loc Cell Info),
      (rdvMoveAt rg r (RSlot.upd (rg.slot r) i (some (.wait j val))) nm' fin' gat').slot r' i =
        some (.wait j' w) → rg.protocol r' = some π₁ → r' = r ∧ j' = j ∧ π₁ = π := by
    intro r' j' w π₁ hs' hp'
    simp only [rdvMoveAt] at hs'
    by_cases e : r' = r
    · rw [ite_eq_left e, RSlot.upd_same] at hs'
      simp only [Option.some.injEq, RSlot.wait.injEq] at hs'
      rw [e, hp] at hp'; cases hp'
      exact ⟨e, hs'.1.symm, rfl⟩
    · rw [ite_eq_right e] at hs'
      obtain ⟨m, -, hw⟩ := hmo.slot_waits r' i j' w hs'
      rw [hirw] at hw; cases hw
  have hfr := sync_rdv_frame' hbo hmo hco hth (by rw [hst]; rfl) hth' rfl
    (fun _ e => by cases e) (fun _ _ e => by cases e)
    (fun t ht => by rw [hget, ite_eq_right ht]) rfl
    (fun t => by
      unfold Cfg.kidsOf; rw [hget t]
      by_cases hti : t = i
      · subst hti; simp [hth]
      · simp [hti]) hmo' hvo
    (fun r' j' w π₁ hs' hp' b s n' π' hbs hbp hn' => by
      obtain ⟨-, rfl, rfl⟩ := hci r' j' w π₁ hs' hp'
      have := hlvl b s π' n' (by rw [BarGhost.view_of hbp hbs]; simp [BarSlot.who, BarSlot.entry])
        (by rw [BarProtocol.nextAt_of_lt (by omega)]; exact hn')
      rwa [BarProtocol.nextAt_of_lt (by omega)] at this)
    (fun r' j' w π₁ hs' hp' b s n' π' hbs hbp hn' => by
      obtain ⟨-, rfl, rfl⟩ := hci r' j' w π₁ hs' hp'
      have := hlvl b s π' (π'.phases + 2 + n')
        (by rw [BarGhost.view_of hbp hbs]; simp [BarSlot.who, BarSlot.entry])
        (by rw [BarProtocol.nextAt_pend]; exact hn')
      rwa [BarProtocol.nextAt_pend] at this)
  have hko' : KidsOk kd ((k.setRdv o').upd i
      { th with status := .blocked (.bar (.rdv (.gathered r n val f))) }) := fun t th₁ ht => by
    rw [hget t] at ht
    by_cases hti : t = i
    · subst hti; simp at ht; subst ht; exact hko t th hth
    · simp only [hti, ↓reduceIte] at ht; exact hko t th₁ ht
  have hokA : SyncOkAll BarCarry.none
      (g₀, bg, rdvMoveAt rg r (RSlot.upd (rg.slot r) i (some (.wait j val)))
      nm' fin' gat', kd) ((k.setRdv o').upd i
        { th with status := .blocked (.bar (.rdv (.gathered r n val f))) }) :=
    .of_six hmc hmo ⟨hho.upd hth hget rfl rfl, hfr.1, hmo', hko', hfr.2, hcy.of_bars rfl⟩
  obtain ⟨h', hdh, hP⟩ := sync_give_pinv sp hk hth hst hb₀ hokA rfl
    (fun u hu => by simp only [SyncG.view]; rw [hvo u hu]) hdai
    (fun th' hth'' => by
      rw [hth'] at hth''; cases hth''
      show sp.Wt i (g₀.ix i) (SyncG.view (g₀, bg, rdvMoveAt rg r (RSlot.upd (rg.slot r) i (some
          (.wait j val))) nm' fin' gat', kd) i)
        (.bar (.rdv (.gathered r n val f))) (po.thr i) (k.stateOf p th) th.hist ai
      have hviewi : (rdvMoveAt rg r (RSlot.upd (rg.slot r) i (some (.wait j val))) nm' fin'
          gat').view i =
          (rg.view i).set r i (some (π, j + 1)) := by
        rw [rview_moveAt hp]; simp [RSlot.who, RSlot.pos]
      simp only [SyncG.view, SyncOkAll.bar_mview hk.ok]; rw [hviewi]; exact hai n)
  have hids : syncIds (g₀, bg, rdvMoveAt rg r (RSlot.upd (rg.slot r) i (some (.wait j val))) nm'
      fin' gat', kd)
      ((k.setRdv o').upd i { th with status := .blocked (.bar (.rdv (.gathered r n val f))) }) =
      syncIds (g₀, bg, rg, kd) k := rfl
  have hiS : i ∈ π.slots := Classical.byContradiction fun hn => by
    rw [hmok.out i hn] at hs; cases hs
  have hmemr : ∀ t ∈ π.slots, SHx.rdv r t ∈ syncIds (g₀, bg, rg, kd) k := by
    intro t ht
    have hr : r ∈ rg.ids := (hmo.ids r).2 (by rw [hp]; rfl)
    unfold syncIds
    simp only [hbo.nodup, hmo.ids_nodup, and_self, ↓reduceIte]
    refine List.mem_append_right _ (List.mem_flatMap.2 ⟨r, hr, ?_⟩)
    simp only [rdvHx]; rw [hp]; exact List.mem_map.2 ⟨t, ht, rfl⟩
  have hm₁ := hmemr i hiS
  have he₁ : κ (.rdv r i) = Res.emp := by
    have := hκ.1 _ hm₁; simp only [syncPiece] at this; rw [hp] at this; dsimp only at this
    rw [hs] at this; exact this
  have hfro : ∀ x, (∀ t, x ≠ .rdv r t) →
      syncPiece (g₀, bg, rdvMoveAt rg r (RSlot.upd (rg.slot r) i (some (.wait j val))) nm' fin'
          gat', kd)
        ((k.setRdv o').upd i { th with status := .blocked (.bar (.rdv (.gathered r n val f))) })
        x = syncPiece (g₀, bg, rg, kd) k x ∧
      syncTag (g₀, bg, rdvMoveAt rg r (RSlot.upd (rg.slot r) i (some (.wait j val))) nm' fin' gat',
          kd)
        ((k.setRdv o').upd i { th with status := .blocked (.bar (.rdv (.gathered r n val f))) })
        x = syncTag (g₀, bg, rg, kd) k x := by
    intro x hx
    cases x with
    | bar b s => exact ⟨rfl, rfl⟩
    | right b c => exact ⟨rfl, rfl⟩
    | rdv r' t =>
      have hr : r' ≠ r := fun e => hx t (by rw [e])
      exact ⟨by simp [syncPiece, rdvMoveAt, hr], by simp [syncTag, rdvMoveAt, hr]⟩
  have htagr : ∀ t, t ≠ i →
      syncTag (g₀, bg, rdvMoveAt rg r (RSlot.upd (rg.slot r) i (some (.wait j val))) nm' fin' gat',
          kd)
        ((k.setRdv o').upd i { th with status := .blocked (.bar (.rdv (.gathered r n val f))) })
        (.rdv r t) = syncTag (g₀, bg, rg, kd) k (.rdv r t) := by
    intro t ht
    simp only [syncTag, rdvMoveAt, ite_true, RSlot.upd_ne _ _ ht]
    cases e : rg.slot r t with
    | none => rfl
    | some sg =>
      cases sg with
      | idle u q => rfl
      | wait j'' v =>
        obtain ⟨m, hm, -⟩ := hmok.waitAt t j'' v e
        dsimp only at hm
        simp only [hnm j'' m hm, hm]
  have hpiecer : ∀ t, t ≠ i → (∀ v, rg.slot r t = some (.wait j v) → gat' j = rg.gat r j) →
      syncPiece (g₀, bg, rdvMoveAt rg r (RSlot.upd (rg.slot r) i (some (.wait j val))) nm' fin'
          gat', kd)
        ((k.setRdv o').upd i { th with status := .blocked (.bar (.rdv (.gathered r n val f))) })
        (.rdv r t) = syncPiece (g₀, bg, rg, kd) k (.rdv r t) := by
    intro t ht hgj'
    simp only [syncPiece, rdvMoveAt, ite_true, RSlot.upd_ne _ _ ht]
    rw [hp]; dsimp only
    cases e : rg.slot r t with
    | none => rfl
    | some sg =>
      cases sg with
      | idle u q => rfl
      | wait j'' v =>
        simp only [RdvProtocol.held]
        by_cases hjj : j'' = j
        · subst hjj; rw [hgj' v e]
        · rw [hgatne j'' hjj]
  by_cases hfin : fin' j = true
  · obtain ⟨gg, hgg⟩ : ∃ gg, gat' j = some gg := by
      have := hmok'.gatFin j; rw [hfin] at this; exact Option.isSome_iff_exists.1 this
    obtain ⟨vals, hgv, hvals⟩ := hmok'.gatOf j gg hgg
    have hw : ∀ t ∈ π.live j,
        RSlot.upd (rg.slot r) i (some (.wait j val)) t = some (.wait j (vals t)) := by
      intro t ht
      have htm := π.mem_of_live hj ht
      by_cases hti : t = i
      · subst hti; rw [RSlot.upd_same, hvals t val (by rw [RSlot.upd_same])]
      · have hreach := hmok'.finAll j hfin t htm
        rw [RSlot.upd_ne _ _ hti] at hreach ⊢
        cases e : rg.slot r t with
        | none =>
          rcases hmok.over t e j hj htm with h1 | ⟨h1, -⟩
          · rw [hfj] at h1; cases h1
          · exact absurd ht h1
        | some sg =>
          cases sg with
          | idle u q =>
            rw [e] at hreach; simp only [RSlot.reached] at hreach
            have := hmok.passed t j hj htm (by rw [e]; simp only [RSlot.past]; omega)
            rw [hfj] at this; cases this
          | wait j' v =>
            rw [e] at hreach; simp only [RSlot.reached] at hreach
            have hjj : j' = j := Classical.byContradiction fun hne => by
              have := hmok.passed t j hj htm (by rw [e]; simp only [RSlot.past]; omega)
              rw [hfj] at this; cases this
            subst hjj
            rw [hvals t v (by rw [RSlot.upd_ne _ _ hti, e])]
    have hTn : ((π.live j).map (SHx.rdv r)).Nodup :=
      nodup_map_rdv (π.live_nodup hj)
    have hTs : ∀ x ∈ (π.live j).map (SHx.rdv r), x ∈ syncIds (g₀, bg, rg, kd) k := by
      intro x hx; obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hx
      exact hmemr t (π.mem_slots j hj t (π.mem_of_live hj ht))
    refine sync_give_list sp hκ hJ hdai hdh hP hids hTn hTs (ph := .rdv r n) ?_
      (π.handIn_pre hd) ?_ ?_ ?_ ?_
    · intro x hm hx
      by_cases hr : ∃ t, x = .rdv r t
      · obtain ⟨t, rfl⟩ := hr
        have htl : t ∉ π.live j := fun ht => hx (List.mem_map.2 ⟨t, ht, rfl⟩)
        have ht : t ≠ i := fun e => htl (e ▸ hij)
        exact ⟨hpiecer t ht (fun v e => absurd (hmok.waitLive t j v e) htl), htagr t ht⟩
      · exact hfro x fun t e => hr ⟨t, e⟩
    · intro a ha
      rw [sepAll_map] at ha ⊢
      have hA : ∀ t ∈ π.live j, syncPiece (g₀, bg, rg, kd) k (.rdv r t) =
          if t = i then emp else π.pre j t (vals t) := by
        intro t ht
        simp only [syncPiece]; rw [hp]; dsimp only
        by_cases hti : t = i
        · subst hti; rw [hs]; simp [RdvProtocol.held]
        · have := hw t ht; rw [RSlot.upd_ne _ _ hti] at this
          rw [this]; simp [RdvProtocol.held, hgj, hti]
      have hB : ∀ t ∈ π.live j, syncPiece (g₀, bg, rdvMoveAt rg r (RSlot.upd (rg.slot r) i (some
          (.wait j val))) nm' fin' gat', kd)
          ((k.setRdv o').upd i
            { th with status := .blocked (.bar (.rdv (.gathered r n val f))) }) (.rdv r t) =
          π.post j t (π.gatherOf j vals) := by
        intro t ht
        simp only [syncPiece, rdvMoveAt, ite_true]; rw [hp]; dsimp only
        rw [hw t ht]; simp [RdvProtocol.held, hgg, hgv]
      rw [sepAll_congr hB]
      refine π.rule j hj vals a ?_
      rw [sepAll_congr hA] at ha
      rw [sepAll_pick _ hij (π.live_nodup hj)] at ha ⊢
      obtain ⟨a₁, a₂, h12, hpre, a₃, a₄, h34, hemp, hrest⟩ := ha
      have ha₃ : a₃ = Res.emp := by simp only [↓reduceIte] at hemp; exact hemp
      subst ha₃
      rw [Res.Join.emp_left_iff] at h34; subst h34
      have hvi : vals i = val := hvals i val (by rw [RSlot.upd_same])
      refine ⟨a₁, a₂, h12, by rw [hvi]; exact hpre, ?_⟩
      rw [sepAll_congr (B := upd (fun t => if t = i then emp else π.pre j t (vals t)) i emp)
        fun t _ => by
          by_cases hti : t = i
          · subst hti; simp [upd]
          · simp [upd, hti]]
      exact hrest
    · intro x hx
      obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hx
      by_cases hti : t = i
      · subst hti; exact .inl he₁
      · refine .inr ?_
        have := hw t ht; rw [RSlot.upd_ne _ _ hti] at this
        obtain ⟨m, hm, -⟩ := hmok.waitAt t j (vals t) this
        dsimp only at hm
        have hmn : m = n := by have := hnm j m hm; rw [hnj] at this; cases this; rfl
        simp only [syncTag]; rw [this]; dsimp only; rw [hm, hmn]; rfl
    · intro x hx
      obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hx
      refine .inl ?_
      simp only [syncTag, rdvMoveAt, ite_true]; rw [hw t ht]; dsimp only
      rw [hnj]; rfl
    · cases dk with
      | sync => exact .inr ⟨_, List.mem_singleton_self _, rfl⟩
      | unsync => exact .inl hd.1
  · have hg'j : gat' j = none := by
      have := hmok'.gatFin j
      rw [Bool.not_eq_true] at hfin; rw [hfin] at this
      cases e : gat' j
      · rfl
      · rw [e] at this; cases this
    refine sync_give_one sp hκ hJ hdai hdh hP hids (x₁ := .rdv r i) (ph := .rdv r n) hm₁ he₁
      ?_ ?_ ?_ ?_ ?_
    · simp only [syncPiece, rdvMoveAt, ite_true, RSlot.upd_same]
      rw [hp]; dsimp only
      simp only [RdvProtocol.held]; rw [hg'j]; exact π.handIn_pre hd
    · intro x hm hne
      by_cases hr : ∃ t, x = .rdv r t
      · obtain ⟨t, rfl⟩ := hr
        have ht : t ≠ i := fun e => hne (by rw [e])
        exact hpiecer t ht (fun v e => by rw [hg'j, hgj])
      · exact (hfro x fun t e => hr ⟨t, e⟩).1
    · intro x hm hne
      by_cases hr : ∃ t, x = .rdv r t
      · obtain ⟨t, rfl⟩ := hr
        exact htagr t (fun e => hne (by rw [e]))
      · exact (hfro x fun t e => hr ⟨t, e⟩).2
    · simp only [syncTag, rdvMoveAt, ite_true, RSlot.upd_same]; rw [hnj]; rfl
    · cases dk with
      | sync => exact .inr ⟨_, List.mem_singleton_self _, rfl⟩
      | unsync => exact .inl hd.1

/-- A flattened list of lists is distinct when each list is and lists of distinct entries share
no item. -/
theorem nodup_flatMap_on {α β : Type} {f : α → List β} :
    ∀ {l : List α}, l.Nodup → (∀ a ∈ l, (f a).Nodup) →
      (∀ a ∈ l, ∀ b ∈ l, ∀ x, x ∈ f a → x ∈ f b → a = b) → (l.flatMap f).Nodup
  | [], _, _, _ => List.nodup_nil
  | a :: l, hl, hf, hd => by
    rw [List.nodup_cons] at hl
    rw [List.flatMap_cons]
    refine List.nodup_append.2 ⟨hf a (List.mem_cons_self ..),
      nodup_flatMap_on hl.2 (fun b hb => hf b (List.mem_cons_of_mem _ hb))
        (fun a' ha b hb => hd a' (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb)),
      fun x hx y hy hxy => ?_⟩
    subst hxy
    obtain ⟨b, hb, hxb⟩ := List.mem_flatMap.1 hy
    exact hl.1 (hd a (List.mem_cons_self ..) b (List.mem_cons_of_mem _ hb) x hx hxb ▸ hb)

/-- **Re-splitting disjoint lists of live holders, each within its own total**: when what each
list's holders hold before turns into what they hold after (`hre`), new pieces join to the same
resource, keep the pieces outside the lists, hold what the holders hold after, and keep each
list's total. -/
theorem regroup_core {g g' : SyncG X Blk Loc Cell Info} {k k' : Cfg σ μ E C R}
    {κ : SHx → Res Blk Loc Cell Info} {h : Res Blk Loc Cell Info}
    (hκ : SyncOk g k κ) {blk : Nat → List SHx} :
    ∀ {Js : List Nat}, JoinAll κ (syncIds g k) h → (Js.flatMap blk).Nodup →
      (∀ x ∈ Js.flatMap blk, x ∈ syncIds g k) →
      (∀ j ∈ Js, ∀ a, sepAll (blk j) (syncPiece g k) a → sepAll (blk j) (syncPiece g' k') a) →
      ∃ κ', JoinAll κ' (syncIds g k) h ∧ (∀ x, x ∉ Js.flatMap blk → κ' x = κ x) ∧
        (∀ x ∈ Js.flatMap blk, syncPiece g' k' x (κ' x)) ∧
        ∀ j ∈ Js, ∃ S, JoinAll κ (blk j) S ∧ JoinAll κ' (blk j) S
  | [], hJ, _, _, _ =>
    ⟨κ, hJ, fun _ _ => rfl, fun x hx => by simp at hx, fun j hj => by simp at hj⟩
  | j :: Js, hJ, hnd, hsub, hre => by
    simp only [List.flatMap_cons] at hnd hsub
    have hnd' := List.nodup_append.1 hnd
    obtain ⟨κ₁, hJ₁, hout₁, hA₁, hS₁⟩ := regroup_core hκ (Js := Js) hJ hnd'.2.1
      (fun x hx => hsub x (List.mem_append_right _ hx))
      (fun j' hj' => hre j' (List.mem_cons_of_mem _ hj'))
    have hdisj : ∀ x ∈ blk j, x ∉ Js.flatMap blk := fun x hx hx' => hnd'.2.2 x hx x hx' rfl
    have heq : ∀ x ∈ blk j, κ₁ x = κ x := fun x hx => hout₁ x (hdisj x hx)
    have hTs : ∀ x ∈ blk j, x ∈ syncIds g k := fun x hx => hsub x (List.mem_append_left _ hx)
    obtain ⟨S, R, hS, hR, hjn⟩ := JoinAll.extract hnd'.1 hTs (syncIds_nodup g k) hJ₁
    have hSκ : JoinAll κ (blk j) S := JoinAll.congr (fun x hx => heq x hx) hS
    have hsep : sepAll (blk j) (syncPiece g' k') S :=
      hre j (List.mem_cons_self ..) S (sepAll_of_joinAll hSκ fun x hx => hκ.1 x (hTs x hx))
    obtain ⟨κb, hκb, hAb⟩ := joinAll_of_sepAll hnd'.1 hsep
    refine ⟨blockSetL (blk j) κb κ₁, JoinAll.insertL hnd'.1 hTs (syncIds_nodup g k) hκb hR hjn,
      fun x hx => ?_, fun x hx => ?_, fun j' hj' => ?_⟩
    · simp only [List.flatMap_cons, List.mem_append, not_or] at hx
      simp only [blockSetL, hx.1, ↓reduceIte]; exact hout₁ x hx.2
    · simp only [List.flatMap_cons, List.mem_append] at hx
      rcases hx with h1 | h1
      · simp only [blockSetL, h1, ↓reduceIte]; exact hAb x h1
      · have : x ∉ blk j := fun h => hdisj x h h1
        simp only [blockSetL, this, ↓reduceIte]; exact hA₁ x h1
    · rcases List.mem_cons.1 hj' with rfl | hj''
      · exact ⟨S, hSκ, JoinAll.congr (fun x hx => by simp [blockSetL, hx]) hκb⟩
      · obtain ⟨S', h1, h2⟩ := hS₁ j' hj''
        refine ⟨S', h1, JoinAll.congr (fun x hx => ?_) h2⟩
        have : x ∉ blk j := fun h => hdisj x h (List.mem_flatMap.2 ⟨j', hj'', hx⟩)
        simp [blockSetL, this]

/-- **A quit moves resources as `Flow.regroup` says**: the thread gives up its slot, which held
nothing, and keeps its part; every meeting the quit completes, each of whose attending members
waits at it, has its members' `pre`s turn into their `post`s at its gather (the meeting rule),
each meeting's total kept. Every other holder keeps its piece and its tag. -/
theorem sync_move_quit (sp : PSpec p X (syncGhost X)) {po : POrc}
    {g : SyncG X Blk Loc Cell Info} {k k' : Cfg σ μ E C R} {i : Tid} {th : Thr σ μ E C R}
    {r : Tid} {dk : DropKind} {c : C} {l : List (Ev E M)}
    {rS cc h : Res Blk Loc Cell Info} {ρ : Tid → Res Blk Loc Cell Info}
    {κ : SHx → Res Blk Loc Cell Info} (hk : PInvXK sp po g k rS cc h ρ) (hκ : SyncOk g k κ)
    (hJ : JoinAll κ (syncIds g k) h) (hth : k.get i = some th)
    (hst : th.status = .blocked (.bar (.rdv (.quit r dk c))))
    (hb : k.barMove (ε := ε) i th (.rdv (.quit r dk c)) = some (.ret l (.ok (), k'))) :
    ∃ (g' : SyncG X Blk Loc Cell Info) (h' : Res Blk Loc Cell Info)
      (ρ' : Tid → Res Blk Loc Cell Info) (κ' : SHx → Res Blk Loc Cell Info),
      PInvXK sp po g' k' rS cc h' ρ' ∧ SyncOk g' k' κ' ∧ JoinAll κ' (syncIds g' k') h' ∧
      (∀ j, j ≠ i → ρ' j = ρ j) ∧
      (∀ hx, hx ∈ syncIds g k → hx ∉ syncIds g' k' → κ hx = Res.emp) ∧
      (∀ hx, hx ∈ syncIds g' k' → hx ∉ syncIds g k → κ' hx = Res.emp) ∧
      Flow (syncTag g k) (syncTag g' k') κ κ' (ρ i) (ρ' i) i l := by
  have hok0 := hk.ok
  obtain ⟨g₀, bg, rg, kd⟩ := g
  obtain ⟨hho, hbo, hmo, hko, hco, hcy, hmc⟩ := hok0
  have hi := Cfg.mem_ids_of_get hth
  have hthj : th.joined = false := joined_false hk.jd hth (by rw [hst]; intro r h; cases h)
  have hA0 := hk.ta i hi
  rw [threadAssn_of hth hthj, hst] at hA0
  rw [SyncOkAll.ghost_view hk.ok] at hA0
  obtain ⟨π, p₀, hv, hna, hI⟩ := hA0
  change rg.view i r i = some (π, p₀) at hv
  have hirw : k.rdvWait i = none := by simp [Cfg.rdvWait, hth, hst, Status.rdvWait]
  obtain ⟨π₀, sg, hp, hs0, hwho, hy⟩ := rview_eq_some' hv
  simp only [Prod.mk.injEq] at hy
  rw [← hy.1] at hp
  have hs : rg.slot r i = some (.idle i p₀) := by
    cases sg with
    | idle u p' =>
      simp only [RSlot.who] at hwho; simp only [RSlot.pos] at hy
      rw [hs0, hwho, hy.2]
    | wait j' v' =>
      obtain ⟨m, -, hw⟩ := hmo.slot_waits r i j' v' hs0
      rw [hirw] at hw; cases hw
  obtain ⟨o₀, ho₀, hmok⟩ := hmo.object r π hp
  obtain ⟨o', fin', gat', hq', hid', hmok', -⟩ := hmok.quit hs hna
  have hb₀ := hb
  simp only [Cfg.barMove, Cfg.rdvMove, ho₀, hq', Option.some.injEq, T.ret.injEq,
    Prod.mk.injEq] at hb
  obtain ⟨rfl, -, rfl⟩ := hb
  have hor : o'.id = r := by rw [hid', Cfg.rdv?_id ho₀]
  have hget : ∀ t, ((k.setRdv o').unblock i th c).get t =
      if t = i then some { th with status := .run c } else k.get t :=
    Cfg.get_upd_status (k := k.setRdv o') hth _
  have hmo' : MeetsOk (rdvMoveAt rg r (RSlot.upd (rg.slot r) i none) (rg.num r) fin' gat')
      ((k.setRdv o').unblock i th c) :=
    meetsOk_moveAt hmo hth hget rfl (rdv?_setRdv_of' ho₀ hor)
      (fun o₁ h₁ => (mem_setRdv' (k := k) (o := o') h₁).imp id fun e => e.trans hor)
      (setRdv_ids' k o') hp ho₀ hmok' (fun _ _ e => e) (fun sg e => by cases e)
      (fun r'' n'' w'' e => by rw [hst] at e; cases e)
      (fun r'' n'' w'' => ⟨fun e => (by cases e), fun ⟨_, _, e, _⟩ => (by cases e)⟩)
      (fun _ _ e => by cases e) ⟨fun _ e => (by cases e), fun _ _ e => (by cases e)⟩
  have hth' : ((k.setRdv o').unblock i th c).get i = some { th with status := .run c } := by
    rw [hget]; simp
  have hvo : ∀ u, u ≠ i → (rdvMoveAt rg r (RSlot.upd (rg.slot r) i none) (rg.num r) fin'
      gat').view u = rg.view u := fun u hu =>
    rview_moveAt_other hp hs (by simp [RSlot.who, Ne.symm hu]) (fun sg e => by cases e) _ _ _
  have hnw : ∀ r' j' w, (rdvMoveAt rg r (RSlot.upd (rg.slot r) i none) (rg.num r) fin'
      gat').slot r' i ≠ some (.wait j' w) := by
    intro r' j' w hs'
    simp only [rdvMoveAt] at hs'
    by_cases e : r' = r
    · rw [ite_eq_left e, RSlot.upd_same] at hs'; cases hs'
    · rw [ite_eq_right e] at hs'
      obtain ⟨m, -, hw⟩ := hmo.slot_waits r' i j' w hs'
      rw [hirw] at hw; cases hw
  have hfr := sync_rdv_frame' hbo hmo hco hth (by rw [hst]; rfl) hth' rfl
    (fun _ e => by cases e) (fun _ _ e => by cases e)
    (fun t ht => by rw [hget, ite_eq_right ht]) rfl
    (fun t => by
      unfold Cfg.kidsOf; rw [hget t]
      by_cases hti : t = i
      · subst hti; simp [hth]
      · simp [hti]) hmo' hvo
    (fun r' j' w _ hs' => absurd hs' (hnw r' j' w))
    (fun r' j' w _ hs' => absurd hs' (hnw r' j' w))
  have hko' : KidsOk kd ((k.setRdv o').unblock i th c) := fun t th₁ ht => by
    rw [hget t] at ht
    by_cases hti : t = i
    · subst hti; simp at ht; subst ht; exact hko t th hth
    · simp only [hti, ↓reduceIte] at ht; exact hko t th₁ ht
  have hokA : SyncOkAll BarCarry.none
      (g₀, bg, rdvMoveAt rg r (RSlot.upd (rg.slot r) i none) (rg.num r) fin'
      gat', kd) ((k.setRdv o').unblock i th c) :=
    .of_six hmc hmo ⟨hho.upd hth hget rfl rfl, hfr.1, hmo', hko', hfr.2, hcy.of_bars rfl⟩
  have hids : syncIds (g₀, bg, rdvMoveAt rg r (RSlot.upd (rg.slot r) i none) (rg.num r) fin'
      gat', kd) ((k.setRdv o').unblock i th c) = syncIds (g₀, bg, rg, kd) k := rfl
  have hiS : i ∈ π.slots := Classical.byContradiction fun hn => by
    rw [hmok.out i hn] at hs; cases hs
  have hmemr : ∀ t ∈ π.slots, SHx.rdv r t ∈ syncIds (g₀, bg, rg, kd) k := by
    intro t ht
    have hr : r ∈ rg.ids := (hmo.ids r).2 (by rw [hp]; rfl)
    unfold syncIds
    simp only [hbo.nodup, hmo.ids_nodup, and_self, ↓reduceIte]
    refine List.mem_append_right _ (List.mem_flatMap.2 ⟨r, hr, ?_⟩)
    simp only [rdvHx]; rw [hp]; exact List.mem_map.2 ⟨t, ht, rfl⟩
  -- completed meetings stay completed, with their gathers
  have hdone : ∀ j, rg.fin r j = true → fin' j = true ∧ gat' j = rg.gat r j := by
    intro j hf
    obtain ⟨gj, hgj⟩ : ∃ gj, rg.gat r j = some gj := by
      have := hmok.gatFin j; rw [hf] at this; exact Option.isSome_iff_exists.1 this
    obtain ⟨nj, hnj⟩ : ∃ nj, rg.num r j = some nj := by
      have := hmok.finNum j hf; exact Option.isSome_iff_exists.1 this
    have hres := hmok.finRes j nj gj hnj hgj
    obtain ⟨dl, hdl⟩ := Rdv.quit_done hq'
    have hres' := Rdv.result_of_append dl hdl hres
    have hf' : fin' j = true := by
      cases e : fin' j
      · rw [hmok'.openRes j nj hnj e] at hres'; cases hres'
      · rfl
    refine ⟨hf', ?_⟩
    obtain ⟨g', hg'⟩ : ∃ g', gat' j = some g' := by
      have := hmok'.gatFin j; rw [hf'] at this; exact Option.isSome_iff_exists.1 this
    have := hmok'.finRes j nj g' hnj hg'
    rw [hres'] at this; cases this; rw [hg', hgj]
  -- the meetings the quit completes, each of whose attending members waits at it
  have hclose : ∀ j, j < π.meetings → rg.fin r j = false → fin' j = true →
      ∃ vals, gat' j = some (π.gatherOf j vals) ∧
        ∀ t ∈ π.live j, t ≠ i ∧ rg.slot r t = some (.wait j (vals t)) := by
    intro j hj hf hf'
    obtain ⟨gg, hgg⟩ : ∃ gg, gat' j = some gg := by
      have := hmok'.gatFin j; rw [hf'] at this; exact Option.isSome_iff_exists.1 this
    obtain ⟨vals, hgv, hvals⟩ := hmok'.gatOf j gg hgg
    refine ⟨vals, by rw [hgg, hgv], fun t ht => ?_⟩
    have htm := π.mem_of_live hj ht
    have hti : t ≠ i := by
      rintro rfl
      have hpj : p₀ ≤ j := Nat.le_of_not_lt fun hlt => by
        have := hmok.passed t j hj htm (by rw [hs]; exact hlt)
        rw [hf] at this; cases this
      exact (hna j hpj hj htm).1 ht
    refine ⟨hti, ?_⟩
    have hreach := hmok'.finAll j hf' t htm
    rw [RSlot.upd_ne _ _ hti] at hreach
    cases e : rg.slot r t with
    | none =>
      rcases hmok.over t e j hj htm with h1 | ⟨h1, -⟩
      · rw [hf] at h1; cases h1
      · exact absurd ht h1
    | some sg =>
      cases sg with
      | idle u q =>
        rw [e] at hreach; simp only [RSlot.reached] at hreach
        have := hmok.passed t j hj htm (by rw [e]; simp only [RSlot.past]; omega)
        rw [hf] at this; cases this
      | wait j' v =>
        rw [e] at hreach; simp only [RSlot.reached] at hreach
        have hjj : j' = j := Classical.byContradiction fun hne => by
          have := hmok.passed t j hj htm (by rw [e]; simp only [RSlot.past]; omega)
          rw [hf] at this; cases this
        subst hjj
        rw [hvals t v (by rw [RSlot.upd_ne _ _ hti, e])]
  obtain ⟨Js, hJs⟩ : ∃ Js : List Nat,
      Js = (List.range π.meetings).filter (fun j => !rg.fin r j && fin' j) := ⟨_, rfl⟩
  have hmJ : ∀ j, j ∈ Js ↔ j < π.meetings ∧ rg.fin r j = false ∧ fin' j = true := by
    intro j; rw [hJs]; simp [List.mem_filter, List.mem_range]
  have hJsnd : Js.Nodup := by rw [hJs]; exact List.nodup_range.filter _
  have hnd : (Js.flatMap fun j => (π.live j).map (SHx.rdv r)).Nodup := by
    refine nodup_flatMap_on hJsnd (fun j hj => nodup_map_rdv (π.live_nodup ((hmJ j).1 hj).1))
      (fun a ha b hb x hxa hxb => ?_)
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hxa
    obtain ⟨t', ht', e⟩ := List.mem_map.1 hxb
    cases e
    obtain ⟨ja, fa, fa'⟩ := (hmJ a).1 ha
    obtain ⟨jb, fb, fb'⟩ := (hmJ b).1 hb
    obtain ⟨va, -, hwa⟩ := hclose a ja fa fa'
    obtain ⟨vb, -, hwb⟩ := hclose b jb fb fb'
    have := (hwa t ht).2; rw [(hwb t ht').2] at this
    simp only [Option.some.injEq, RSlot.wait.injEq] at this
    exact this.1.symm
  have hsub : ∀ x ∈ Js.flatMap (fun j => (π.live j).map (SHx.rdv r)),
      x ∈ syncIds (g₀, bg, rg, kd) k := by
    intro x hx
    obtain ⟨j, hj, hx⟩ := List.mem_flatMap.1 hx
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hx
    have hj' := ((hmJ j).1 hj).1
    exact hmemr t (π.mem_slots j hj' t (π.mem_of_live hj' ht))
  have hre : ∀ j ∈ Js, ∀ a, sepAll ((π.live j).map (SHx.rdv r)) (syncPiece (g₀, bg, rg, kd) k) a →
      sepAll ((π.live j).map (SHx.rdv r)) (syncPiece (g₀, bg, rdvMoveAt rg r (RSlot.upd (rg.slot r)
          i none) (rg.num r) fin' gat', kd) ((k.setRdv o').unblock i th c)) a := by
    intro j hjJ a ha
    obtain ⟨hj, hf, hf'⟩ := (hmJ j).1 hjJ
    obtain ⟨vals, hgv, hw⟩ := hclose j hj hf hf'
    have hgjn : rg.gat r j = none := by
      have := hmok.gatFin j; rw [hf] at this
      cases e : rg.gat r j
      · rfl
      · rw [e] at this; cases this
    rw [sepAll_map] at ha ⊢
    rw [sepAll_congr (B := fun t => π.pre j t (vals t)) (fun t ht => by
      simp only [syncPiece]; rw [hp]; dsimp only; rw [(hw t ht).2]
      simp [RdvProtocol.held, hgjn])] at ha
    rw [sepAll_congr (B := fun t => π.post j t (π.gatherOf j vals)) (fun t ht => by
      simp only [syncPiece, rdvMoveAt, ite_true, RSlot.upd_ne _ _ (hw t ht).1]
      rw [hp]; dsimp only; rw [(hw t ht).2]
      simp [RdvProtocol.held, hgv])]
    exact π.rule j hj vals a ha
  obtain ⟨κ', hJ', hout', hA', hblk'⟩ := regroup_core hκ hJ hnd hsub hre
  have hfro : ∀ x, (∀ t, x ≠ .rdv r t) →
      syncPiece (g₀, bg, rdvMoveAt rg r (RSlot.upd (rg.slot r) i none) (rg.num r) fin' gat',
          kd) ((k.setRdv o').unblock i th c) x = syncPiece (g₀, bg, rg, kd) k x ∧
      syncTag (g₀, bg, rdvMoveAt rg r (RSlot.upd (rg.slot r) i none) (rg.num r) fin' gat',
          kd) ((k.setRdv o').unblock i th c) x = syncTag (g₀, bg, rg, kd) k x := by
    intro x hx
    cases x with
    | bar b s => exact ⟨rfl, rfl⟩
    | right b c => exact ⟨rfl, rfl⟩
    | rdv r' t =>
      have hr : r' ≠ r := fun e => hx t (by rw [e])
      exact ⟨by simp [syncPiece, rdvMoveAt, hr], by simp [syncTag, rdvMoveAt, hr]⟩
  have htagr : ∀ t, syncTag (g₀, bg, rdvMoveAt rg r (RSlot.upd (rg.slot r) i none) (rg.num r) fin'
      gat', kd) ((k.setRdv o').unblock i th c) (.rdv r t) =
      syncTag (g₀, bg, rg, kd) k (.rdv r t) := by
    intro t
    by_cases hti : t = i
    · subst hti; simp only [syncTag, rdvMoveAt, ite_true, RSlot.upd_same, hs]
    · simp only [syncTag, rdvMoveAt, ite_true, RSlot.upd_ne _ _ hti]
  have htag : ∀ x, syncTag (g₀, bg, rdvMoveAt rg r (RSlot.upd (rg.slot r) i none) (rg.num r) fin'
      gat', kd) ((k.setRdv o').unblock i th c) x = syncTag (g₀, bg, rg, kd) k x := by
    intro x
    by_cases hr : ∃ t, x = .rdv r t
    · obtain ⟨t, rfl⟩ := hr; exact htagr t
    · exact (hfro x fun t e => hr ⟨t, e⟩).2
  have hpiecer : ∀ t, (∀ j v, rg.slot r t = some (.wait j v) → t ∉ π.live j ∨ ¬ (j < π.meetings ∧
      rg.fin r j = false ∧ fin' j = true)) →
      syncPiece (g₀, bg, rdvMoveAt rg r (RSlot.upd (rg.slot r) i none) (rg.num r) fin' gat',
          kd) ((k.setRdv o').unblock i th c) (.rdv r t) =
        syncPiece (g₀, bg, rg, kd) k (.rdv r t) := by
    intro t hnot
    by_cases hti : t = i
    · subst hti
      simp only [syncPiece, rdvMoveAt, ite_true, RSlot.upd_same]; rw [hp]; dsimp only
      rw [hs]; rfl
    · simp only [syncPiece, rdvMoveAt, ite_true, RSlot.upd_ne _ _ hti]
      rw [hp]; dsimp only
      cases e : rg.slot r t with
      | none => rfl
      | some sg =>
        cases sg with
        | idle u q => rfl
        | wait j v =>
          simp only [RdvProtocol.held]
          have hj := (hmok.waitMem t j v e).1
          have htl := hmok.waitLive t j v e
          cases hf : rg.fin r j with
          | true => rw [(hdone j hf).2]
          | false =>
            have hf' : fin' j = false := by
              cases e' : fin' j
              · rfl
              · rcases hnot j v e with h1 | h1
                · exact absurd htl h1
                · exact absurd ⟨hj, hf, e'⟩ h1
            have h1 : gat' j = none := by
              have := hmok'.gatFin j; rw [hf'] at this
              cases e'' : gat' j
              · rfl
              · rw [e''] at this; cases this
            have h2 : rg.gat r j = none := by
              have := hmok.gatFin j; rw [hf] at this
              cases e'' : rg.gat r j
              · rfl
              · rw [e''] at this; cases this
            rw [h1, h2]
  have hκ' : SyncOk (g₀, bg, rdvMoveAt rg r (RSlot.upd (rg.slot r) i none) (rg.num r) fin' gat',
      kd) ((k.setRdv o').unblock i th c) κ' := by
    refine ⟨fun x hm => ?_, fun x hn => ?_⟩
    · rw [hids] at hm
      by_cases hx : x ∈ Js.flatMap (fun j => (π.live j).map (SHx.rdv r))
      · exact hA' x hx
      · rw [hout' x hx]
        by_cases hr : ∃ t, x = .rdv r t
        · obtain ⟨t, rfl⟩ := hr
          rw [hpiecer t (fun j v e => by
            by_cases htl : t ∈ π.live j
            · refine .inr fun hc => hx (List.mem_flatMap.2 ⟨j, (hmJ j).2 hc,
                List.mem_map.2 ⟨t, htl, rfl⟩⟩)
            · exact .inl htl)]
          exact hκ.1 _ hm
        · rw [(hfro x fun t e => hr ⟨t, e⟩).1]; exact hκ.1 x hm
    · have hn' : x ∉ syncIds (g₀, bg, rg, kd) k := hids ▸ hn
      rw [hout' x (fun hx => hn' (hsub x hx))]; exact hκ.2 x hn'
  have hH : syncHeld (g₀, bg, rdvMoveAt rg r (RSlot.upd (rg.slot r) i none) (rg.num r) fin' gat',
      kd) ((k.setRdv o').unblock i th c) h := by
    rw [syncHeld_eq _ _ hfr.1.nodup hmo'.ids_nodup]
    exact sepAll_of_joinAll (hids ▸ hJ') hκ'.1
  obtain ⟨bt, bb, w, hbt, hbh, -, -⟩ := hk.sum
  obtain ⟨O, hO, -⟩ := hbt.pick hi hk.ids.nodup
  obtain ⟨a, ha, -⟩ := Res.Join.assoc hO.comm hbh
  have hP := PInvXK.exchange (K := syncGhost X) sp hk hth hst hb₀
    (g' := (g₀, bg, rdvMoveAt rg r (RSlot.upd (rg.slot r) i none) (rg.num r) fin' gat',
        kd)) hokA rfl
    (fun u hu => by simp only [syncGhost, SyncG.view, hvo u hu]) ha ha
    (fun th' hth'' => by
      rw [hth'] at hth''; cases hth''
      show sp.Inv i (g₀.ix i) (SyncG.view (g₀, bg, rdvMoveAt rg r (RSlot.upd (rg.slot r) i none)
          (rg.num r) fin' gat', kd) i) c (po.thr i)
        (k.stateOf p th) th.hist (ρ i)
      have hviewi : (rdvMoveAt rg r (RSlot.upd (rg.slot r) i none) (rg.num r) fin'
          gat').view i = (rg.view i).set r i none := by
        rw [rview_moveAt hp]; rfl
      simp only [SyncG.view, SyncOkAll.bar_mview hk.ok]; rw [hviewi]; exact hI) hH
  have hBs : (Js.map fun j => (Ph.rdv r ((rg.num r j).getD j),
      (π.live j).map (SHx.rdv r))).flatMap Prod.snd =
      Js.flatMap (fun j => (π.live j).map (SHx.rdv r)) := by
    rw [List.flatMap_map]
  refine ⟨(g₀, bg, rdvMoveAt rg r (RSlot.upd (rg.slot r) i none) (rg.num r) fin' gat', kd), h, setR
      ρ i (ρ i), κ', hP, hκ', hids ▸ hJ',
    fun j hj => setR_ne ρ _ hj, fun x hm hn' => absurd (hids ▸ hm) hn',
    fun x hm hn' => absurd (hids ▸ hm) hn',
    .regroup (Js.map fun j => (Ph.rdv r ((rg.num r j).getD j), (π.live j).map (SHx.rdv r)))
      (setR_same _ _ _) (by rw [hBs]; exact hnd) (fun B hB => ?_) (fun x hx => ?_)
      (fun B hB x hx => ?_) (fun B hB x hx => ?_)⟩
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hB
    exact hblk' j hj
  · rw [hBs] at hx
    exact .inl ⟨hout' x hx, htag x⟩
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hB
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hx
    obtain ⟨hj', hf, hf'⟩ := (hmJ j).1 hj
    obtain ⟨vals, -, hw⟩ := hclose j hj' hf hf'
    refine .inr ?_
    simp only [syncTag]; rw [(hw t ht).2]
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hB
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hx
    obtain ⟨hj', hf, hf'⟩ := (hmJ j).1 hj
    obtain ⟨vals, -, hw⟩ := hclose j hj' hf hf'
    refine .inr ?_
    rw [htagr t]; simp only [syncTag]; rw [(hw t ht).2]

/-- Freeing barrier `b` keeps the protocols of the other barriers. -/
theorem free_protocol_ne {Blk Loc Cell Info : Type} (bg : BarGhost Blk Loc Cell Info)
    {b b' : Tid} (h : b' ≠ b) : (bg.free b).protocol b' = bg.protocol b' := by
  simp [BarGhost.free, h]

/-- Freeing barrier `b` keeps the slots of the other barriers. -/
theorem free_slot_ne {Blk Loc Cell Info : Type} (bg : BarGhost Blk Loc Cell Info)
    {b b' : Tid} (h : b' ≠ b) : (bg.free b).slot b' = bg.slot b' := by
  funext s; simp [BarGhost.free, h]

/-- **Freeing a barrier keeps the level rule across kinds**: it only drops the barrier's slots
and protocol. -/
theorem crossOk_free {Blk Loc Cell Info : Type} {bg : BarGhost Blk Loc Cell Info}
    {rg : RdvGhost Blk Loc Cell Info} (h : CrossOk bg rg) (b : Tid) :
    CrossOk (bg.free b) rg := by
  have hs : ∀ b' s y, (bg.free b).slot b' s = some y → bg.slot b' s = some y :=
    fun b' s y e => by
      by_cases hb : b' = b
      · subst hb; simp [BarGhost.free] at e
      · rwa [free_slot_ne bg hb] at e
  have hp : ∀ b' π, (bg.free b).protocol b' = some π → bg.protocol b' = some π :=
    fun b' π e => by
      by_cases hb : b' = b
      · subst hb; simp [BarGhost.free] at e
      · rwa [free_protocol_ne bg hb] at e
  exact ⟨fun b' s t n π r t' q π' h1 h2 h3 h4 =>
      h.bar b' s t n π r t' q π' (hs _ _ _ h1) (hp _ _ h2) h3 h4,
    fun r t j v π b' s n π' h1 h2 h3 h4 h5 =>
      h.rdv r t j v π b' s n π' h1 h2 (hs _ _ _ h3) (hp _ _ h4) h5,
    fun r t j v π b' s n π' h1 h2 h3 h4 h5 =>
      h.rdv_pend r t j v π b' s n π' h1 h2 (hs _ _ _ h3) (hp _ _ h4) h5⟩

/-- **A free moves no resource** (`Flow.keep`): the freeing thread holds every entry of the
barrier there is, its phases over (`BarView.HoldsAll`), so that its slots and rights hold nothing;
the ghost state drops the barrier (`BarGhost.free`), whose holders leave the live ones, and every
other holder keeps its piece and tag. -/
theorem sync_move_free (sp : PSpec p X (syncGhost X)) {po : POrc}
    {g : SyncG X Blk Loc Cell Info} {k k' : Cfg σ μ E C R} {i : Tid} {th : Thr σ μ E C R}
    {b : Tid} {c : C} {l : List (Ev E M)} {rS cc h : Res Blk Loc Cell Info}
    {ρ : Tid → Res Blk Loc Cell Info} {κ : SHx → Res Blk Loc Cell Info}
    (hk : PInvXK sp po g k rS cc h ρ) (hκ : SyncOk g k κ)
    (hJ : JoinAll κ (syncIds g k) h) (hth : k.get i = some th)
    (hst : th.status = .blocked (.bar (.free b c)))
    (hb : k.barMove (ε := ε) i th (.free b c) = some (.ret l (.ok (), k'))) :
    ∃ (g' : SyncG X Blk Loc Cell Info) (h' : Res Blk Loc Cell Info)
      (ρ' : Tid → Res Blk Loc Cell Info) (κ' : SHx → Res Blk Loc Cell Info),
      PInvXK sp po g' k' rS cc h' ρ' ∧ SyncOk g' k' κ' ∧ JoinAll κ' (syncIds g' k') h' ∧
      (∀ j, j ≠ i → ρ' j = ρ j) ∧
      (∀ hx, hx ∈ syncIds g k → hx ∉ syncIds g' k' → κ hx = Res.emp) ∧
      (∀ hx, hx ∈ syncIds g' k' → hx ∉ syncIds g k → κ' hx = Res.emp) ∧
      Flow (syncTag g k) (syncTag g' k') κ κ' (ρ i) (ρ' i) i l := by
  have hok := hk.ok
  obtain ⟨g₀, bg, rg, kd⟩ := g
  obtain ⟨hho, hbo, hmo, hko, hco, hcy, hmc⟩ := hok
  have hb₀ := hb
  simp only [Cfg.barMove] at hb
  cases ho : k.bar? b with
  | none => simp [ho] at hb
  | some o =>
  cases hfr : o.freed with
  | true => simp [ho, hfr] at hb
  | false =>
  simp only [ho, hfr, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, T.ret.injEq,
    Prod.mk.injEq] at hb
  obtain ⟨-, -, rfl⟩ := hb
  have hi := Cfg.mem_ids_of_get hth
  have hthj : th.joined = false := joined_false hk.jd hth (by rw [hst]; intro r h; cases h)
  have hA0 := hk.ta i hi
  rw [threadAssn_of hth hthj, hst] at hA0
  rw [SyncOkAll.ghost_view hk.ok] at hA0
  obtain ⟨⟨π, hpos, hmem, hobs⟩, hA⟩ := hA0
  change ∀ s, s < π.slots → bg.view i b s = some (π, π.phases) at hmem
  change ∀ c, c < π.observers → bg.view i b (π.oIdx c) = some (π, π.phases + 1) at hobs
  have hiw : k.barWait i = none := by rw [Cfg.barWait_of_get hth, hst]; rfl
  obtain ⟨hbp, -⟩ := BarGhost.view_eq_some (hmem 0 hpos)
  obtain ⟨o₀, ho₀, hok⟩ := hbo.object b π hbp
  rw [ho] at ho₀; cases ho₀
  -- each member slot is the thread's, idle at the end of the phases
  have hidle : ∀ s, s < π.slots → bg.slot b s = some (.idle i π.phases) := fun s hs => by
    obtain ⟨-, sg, hsl, hwho, he⟩ := BarGhost.view_eq_some (hmem s hs)
    cases sg with
    | idle t m => simp only [BarSlot.who, BarSlot.entry] at hwho he; subst hwho he; exact hsl
    | wait t m =>
      simp only [BarSlot.who] at hwho; subst hwho
      have := hbo.slot_waits b s _ m hsl; rw [hiw] at this; cases this
    | pend t m => simp only [BarSlot.entry] at he; omega
  have hph : o.phase = π.phases := by
    have := hok.slot 0 hpos; rw [hidle 0 hpos] at this; exact this.1.symm
  -- an observer right's entry, past the banks
  have hoIdx : ∀ s, π.slots + 2 * π.rights ≤ s → s < π.slots + 2 * π.rights + π.observers →
      ∃ sg, bg.slot b s = some sg ∧ sg.who = i := fun s h1 h2 => by
    have e : s = π.oIdx (s - (π.slots + 2 * π.rights)) := by unfold BarProtocol.oIdx; omega
    have hv := hobs (s - (π.slots + 2 * π.rights)) (by omega)
    rw [← e] at hv
    obtain ⟨-, sg, hsl, hwho, -⟩ := BarGhost.view_eq_some hv
    exact ⟨sg, hsl, hwho⟩
  -- every entry of `b` there is is the thread's
  have hmine : ∀ s sg, bg.slot b s = some sg → sg.who = i := fun s sg hs => by
    rcases Nat.lt_or_ge s π.slots with h1 | h1
    · rw [hidle s h1] at hs; cases hs; rfl
    rcases Nat.lt_or_ge s (π.slots + 2 * π.rights) with h2 | h2
    · obtain ⟨c', hc', e | e⟩ := π.rIdx_cases o.phase h1 h2 <;>
        rw [e, hok.rights_none (by omega) _ hc'] at hs <;> cases hs
    rcases Nat.lt_or_ge s (π.slots + 2 * π.rights + π.observers) with h3 | h3
    · obtain ⟨sg', hsl, hwho⟩ := hoIdx s h2 h3
      rw [hsl] at hs; cases hs; exact hwho
    · rw [hok.out s h3] at hs; cases hs
  -- nothing of `b` is in transit: the thread holds its observer rights
  have htr : ∀ s, bg.transit b s = none := fun s => by
    cases e : bg.transit b s with
    | none => rfl
    | some q =>
      obtain ⟨b₀, n₀⟩ := q
      obtain ⟨hnone, π', hp', h1, h2⟩ := hcy.transit b s b₀ n₀ e
      rw [hbp] at hp'; cases hp'
      obtain ⟨sg', hsl, -⟩ := hoIdx s h1 h2
      rw [hsl] at hnone; cases hnone
  have hget : ∀ t, ((k.setBar { o with freed := true }).unblock i th c).get t =
      if t = i then some { th with status := .run c } else k.get t :=
    Cfg.get_upd_status (k := k.setBar _) hth _
  have hid : ({ o with freed := true } : Bar).id = b := by show o.id = b; exact Cfg.bar?_id ho
  have hbar : ∀ b', ((k.setBar { o with freed := true }).unblock i th c).bar? b' =
      if b' = b then some { o with freed := true } else k.bar? b' := fun b' => by
    rw [Cfg.bar?_of_bars rfl b']; exact Cfg.bar?_setBar_of ho hid b'
  have hbmem : b ∈ k.bars.map Bar.id := List.mem_map.2 ⟨o, Cfg.bar?_mem ho, Cfg.bar?_id ho⟩
  have hvo : ∀ j, j ≠ i → (bg.free b).view j = bg.view j := fun j hj => by
    rw [BarGhost.free_view]
    refine BarView.clear_of fun s => ?_
    cases e : bg.slot b s with
    | none => exact BarGhost.view_none e
    | some sg =>
      rw [BarGhost.view_of hbp e, ite_eq_right (by rw [hmine s sg e]; exact Ne.symm hj)]
  have hbo' : BarsOk (bg.free b) ((k.setBar { o with freed := true }).unblock i th c) :=
    hbo.free c hth (by rw [hst]; rfl) ho hmine
  have hrw : ∀ t, ((k.setBar { o with freed := true }).unblock i th c).rdvWait t =
      k.rdvWait t := fun t => by
    unfold Cfg.rdvWait; rw [hget t]
    by_cases ht : t = i
    · subst ht; simp [hth, hst, Status.rdvWait]
    · simp [ht]
  have hmo' : MeetsOk rg ((k.setBar { o with freed := true }).unblock i th c) := hmo.frame rfl
    (fun t ht => by
      rw [Cfg.has_iff] at ht ⊢; obtain ⟨u, hu⟩ := ht; rw [hget t]
      by_cases hti : t = i
      · subst hti; exact ⟨{ th with status := .run c }, by simp⟩
      · exact ⟨u, by simp [hti, hu]⟩)
    (fun t => by
      unfold Cfg.kidsOf; rw [hget t]
      by_cases hti : t = i
      · subst hti; simp [hth]
      · simp [hti])
    hrw
    (fun r t u q π' hp hsl hah => by
      by_cases hu : u = i
      · subst hu
        exact ⟨{ th with status := .run c }, by rw [hget u]; simp, fun v e => (by cases e),
          fun _ _ e => (by cases e)⟩
      · rw [hget u]; simp only [hu, ↓reduceIte]; exact hmo.active r t u q π' hp hsl hah)
  have hko' : KidsOk kd ((k.setBar { o with freed := true }).unblock i th c) :=
      fun t th₁ ht => by
    rw [hget t] at ht
    by_cases hti : t = i
    · subst hti; simp at ht; subst ht; exact hko t th hth
    · simp only [hti, ↓reduceIte] at ht; exact hko t th₁ ht
  have hok' : SyncOkAll BarCarry.none (g₀, bg.free b, rg, kd)
      ((k.setBar { o with freed := true }).unblock i th c) :=
    .of_six hmc hmo ⟨hho.upd hth hget rfl rfl, hbo', hmo', hko', crossOk_free hco b,
      hcy.free htr (fun b' hb' => by rw [hbar, ite_eq_right hb'])
        (by rw [hbar, ite_eq_left rfl]; rfl)⟩
  -- the holders: `b`'s leave the live ones, holding nothing; the others stay
  obtain ⟨L₁, L₂, hL⟩ := List.append_of_mem hbmem
  have hnd := hbo.nodup
  rw [hL, List.nodup_append] at hnd
  have hb₁ : b ∉ L₁ := fun h => hnd.2.2 b h b (List.mem_cons_self ..) rfl
  have hb₂ : b ∉ L₂ := (List.nodup_cons.1 hnd.2.1).1
  have hbx : ∀ b', b' ≠ b →
      barHx (bg.free b) ((k.setBar { o with freed := true }).unblock i th c) b' =
        barHx bg k b' := fun b' hb' => by
    unfold barHx; rw [hbar b', ite_eq_right hb', free_protocol_ne bg hb']
  have hbxL : ∀ L : List Tid, b ∉ L →
      L.flatMap (barHx (bg.free b) ((k.setBar { o with freed := true }).unblock i th c)) =
        L.flatMap (barHx bg k) := fun L hL =>
    flatMap_congr_mem fun b' hb' => hbx b' fun e => hL (e ▸ hb')
  have hbx₀ : barHx (bg.free b) ((k.setBar { o with freed := true }).unblock i th c) b = [] := by
    unfold barHx; rw [show (bg.free b).protocol b = none by simp [BarGhost.free]]
  have hbids : ((k.setBar { o with freed := true }).unblock i th c).bars.map Bar.id =
      k.bars.map Bar.id := Cfg.setBar_ids _ _
  have hids : syncIds (g₀, bg, rg, kd) k = L₁.flatMap (barHx bg k) ++ barHx bg k b ++
      (L₂.flatMap (barHx bg k) ++ rg.ids.flatMap (rdvHx rg)) := by
    unfold syncIds; simp only [hbo.nodup, hmo.ids_nodup, and_self, ↓reduceIte]
    rw [hL]; simp only [List.flatMap_append, List.flatMap_cons, List.append_assoc]
  have hids' : syncIds (g₀, bg.free b, rg, kd)
      ((k.setBar { o with freed := true }).unblock i th c) =
      L₁.flatMap (barHx bg k) ++ (L₂.flatMap (barHx bg k) ++ rg.ids.flatMap (rdvHx rg)) := by
    unfold syncIds; dsimp only
    rw [hbids]; simp only [hbo.nodup, hmo.ids_nodup, and_self, ↓reduceIte]
    rw [hL]
    simp only [List.flatMap_append, List.flatMap_cons, hbx₀, List.nil_append, List.append_assoc]
    rw [hbxL L₁ hb₁, hbxL L₂ hb₂]
  have hbxb : barHx bg k b = (List.range π.slots).map (SHx.bar b) ++
      (List.range π.rights).map (SHx.right b) := by
    unfold barHx; rw [hbp, ho]
  have hemp : ∀ x ∈ barHx bg k b, κ x = Res.emp := fun x hx => by
    have hm : x ∈ syncIds (g₀, bg, rg, kd) k := by
      rw [hids]; exact List.mem_append_left _ (List.mem_append_right _ hx)
    have hp := hκ.1 x hm
    rw [hbxb] at hx
    rcases List.mem_append.1 hx with hx | hx
    · obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hx
      have hsl : bg.slot b s = some (.idle i o.phase) := by
        rw [hph]; exact hidle s (List.mem_range.1 hs)
      simp only [syncPiece] at hp
      rw [hbp, ho, hsl] at hp
      exact hp
    · obtain ⟨c', -, rfl⟩ := List.mem_map.1 hx
      simp only [syncPiece] at hp
      rw [hbp, ho] at hp
      dsimp only at hp
      split at hp <;> (try rw [heldR_over _ _ _ _ (Nat.le_of_eq hph.symm)] at hp) <;> exact hp
  have hout : ∀ x ∈ L₁.flatMap (barHx bg k) ++ (L₂.flatMap (barHx bg k) ++
      rg.ids.flatMap (rdvHx rg)), x.obj? ≠ some b := fun x hx e => by
    rcases List.mem_append.1 hx with h | h
    · obtain ⟨b', hb', hx'⟩ := List.mem_flatMap.1 h
      rw [obj?_of_mem_barHx hx'] at e; cases e; exact hb₁ hb'
    · rcases List.mem_append.1 h with h | h
      · obtain ⟨b', hb', hx'⟩ := List.mem_flatMap.1 h
        rw [obj?_of_mem_barHx hx'] at e; cases e; exact hb₂ hb'
      · obtain ⟨r, -, hx'⟩ := List.mem_flatMap.1 h
        obtain ⟨_, e'⟩ := mem_rdvHx hx'; subst e'; simp [SHx.obj?] at e
  have hκb : ∀ x : SHx, x.obj? = some b → κ x = Res.emp := fun x hxb => by
    by_cases hm : x ∈ syncIds (g₀, bg, rg, kd) k
    · rw [hids] at hm
      rcases List.mem_append.1 hm with h1 | h1
      · rcases List.mem_append.1 h1 with h2 | h2
        · exact absurd hxb (hout x (List.mem_append_left _ h2))
        · exact hemp x h2
      · exact absurd hxb (hout x (List.mem_append_right _ h1))
    · exact hκ.2 x hm
  have hsub : ∀ x, x ∈ syncIds (g₀, bg, rg, kd) k → x.obj? ≠ some b →
      x ∈ syncIds (g₀, bg.free b, rg, kd) ((k.setBar { o with freed := true }).unblock i th c) :=
      fun x hm hxb => by
    rw [hids] at hm; rw [hids']
    rcases List.mem_append.1 hm with h1 | h1
    · rcases List.mem_append.1 h1 with h2 | h2
      · exact List.mem_append_left _ h2
      · exact absurd (obj?_of_mem_barHx h2) hxb
    · exact List.mem_append_right _ h1
  have hsub' : ∀ x, x ∈ syncIds (g₀, bg.free b, rg, kd)
      ((k.setBar { o with freed := true }).unblock i th c) →
      x ∈ syncIds (g₀, bg, rg, kd) k ∧ x.obj? ≠ some b := fun x hm => by
    rw [hids'] at hm
    refine ⟨?_, hout x hm⟩
    rw [hids]
    rcases List.mem_append.1 hm with h1 | h1
    · exact List.mem_append_left _ (List.mem_append_left _ h1)
    · exact List.mem_append_right _ h1
  -- the other holders keep their pieces and tags
  have hpc : ∀ x : SHx, x.obj? ≠ some b →
      syncPiece (g₀, bg.free b, rg, kd) ((k.setBar { o with freed := true }).unblock i th c) x =
        syncPiece (g₀, bg, rg, kd) k x := fun x hxb => by
    cases x with
    | bar b' s =>
      have hb' : b' ≠ b := fun e => hxb (by subst e; rfl)
      simp only [syncPiece]
      rw [free_protocol_ne bg hb', free_slot_ne bg hb', hbar b', ite_eq_right hb']
    | right b' c' =>
      have hb' : b' ≠ b := fun e => hxb (by subst e; rfl)
      simp only [syncPiece]
      rw [free_protocol_ne bg hb', free_slot_ne bg hb', hbar b', ite_eq_right hb']
    | rdv r t => rfl
  have htg : ∀ x : SHx, x.obj? ≠ some b →
      syncTag (g₀, bg.free b, rg, kd) ((k.setBar { o with freed := true }).unblock i th c) x =
        syncTag (g₀, bg, rg, kd) k x := fun x hxb => by
    cases x with
    | bar b' s =>
      have hb' : b' ≠ b := fun e => hxb (by subst e; rfl)
      simp only [syncTag]; rw [free_slot_ne bg hb']
    | right b' c' =>
      have hb' : b' ≠ b := fun e => hxb (by subst e; rfl)
      simp only [syncTag]
      rw [free_protocol_ne bg hb', free_slot_ne bg hb', hbar b', ite_eq_right hb']
    | rdv r t => rfl
  have hJ' : JoinAll κ (syncIds (g₀, bg.free b, rg, kd)
      ((k.setBar { o with freed := true }).unblock i th c)) h := by
    rw [hids']; rw [hids] at hJ; exact JoinAll.erase_emp hJ hemp
  have hκ' : SyncOk (g₀, bg.free b, rg, kd)
      ((k.setBar { o with freed := true }).unblock i th c) κ := by
    refine ⟨fun x hm => ?_, fun x hn => ?_⟩
    · obtain ⟨hm₀, hxb⟩ := hsub' x hm
      rw [hpc x hxb]; exact hκ.1 x hm₀
    · by_cases hxb : x.obj? = some b
      · exact hκb x hxb
      · exact hκ.2 x fun hm => hn (hsub x hm hxb)
  have hH' : syncHeld (g₀, bg.free b, rg, kd)
      ((k.setBar { o with freed := true }).unblock i th c) h := by
    rw [syncHeld_eq _ _ hbo'.nodup hmo'.ids_nodup]
    exact sepAll_of_joinAll hJ' hκ'.1
  obtain ⟨bt, bb, w, hbt, hbh, -, -⟩ := hk.sum
  obtain ⟨O, hO, -⟩ := hbt.pick hi hk.ids.nodup
  obtain ⟨a, ha, -⟩ := Res.Join.assoc hO.comm hbh
  have hP := PInvXK.exchange (K := syncGhost X) sp hk hth hst hb₀
    (g' := (g₀, bg.free b, rg, kd)) hok' rfl
    (fun j hj => by
      simp only [syncGhost, SyncG.view, SyncOkAll.bar_mview hk.ok, hok'.bar_mview, hvo j hj])
    ha ha
    (fun th' hth' => by
      rw [hget i] at hth'; simp only [ite_true, Option.some.injEq] at hth'; subst hth'
      show sp.Inv i (g₀.ix i) (SyncG.view (g₀, bg.free b, rg, kd) i) c (po.thr i)
        (k.stateOf p th) th.hist (ρ i)
      simp only [SyncG.view, hok'.bar_mview]; rw [BarGhost.free_view]; exact hA) hH'
  refine ⟨(g₀, bg.free b, rg, kd), h, setR ρ i (ρ i), κ, hP, hκ', hJ',
    fun j hj => setR_ne ρ _ hj, fun x hm hn => ?_, fun x hm hn => absurd (hsub' x hm).1 hn,
    .keep (setR_same _ _ _) fun x => ?_⟩
  · by_cases hxb : x.obj? = some b
    · exact hκb x hxb
    · exact absurd (hsub x hm hxb) hn
  · by_cases hxb : x.obj? = some b
    · exact .inr ⟨hκb x hxb, hκb x hxb⟩
    · exact .inl ⟨rfl, htg x hxb⟩

end RdvMoves


/-! ## The holders of the barriers' and rendezvous's component -/

section Split

variable {μ Blk Loc Cell Info Γ : Type} {Op : Type → Type} {Err : Type}
  [MemModel μ Blk Loc Cell Info Γ Op Err] {σ ε E C R X M : Type}

/-- **The holders of the barriers' and rendezvous's component** (`HoldSplit` at `syncGhost`): the
barriers' slots and the completion rights of their open phases, and the rendezvous's member slots
(`SHx`, `syncIds`), tagged with the phase or meeting they wait at or are spent in (`syncTag`),
their pieces what they hold (`SyncOk`), for the requests that are not rendezvous requests: a
creation, a drop, a free and a test that finds its phase open move nothing, a member's arrival,
waiting or not, and a completion hand in, a leave and a test that finds its phase completed take
out (`sync_move_new`, `sync_move_drop`, `sync_move_free`, `sync_move_arrive`, `sync_move_pend`,
`sync_move_spend`, `sync_move_leave`, `sync_move_test`). -/
noncomputable def syncHoldSplit :
    HoldSplit (ε := ε) (M := M) (syncGhost (σ := σ) (μ := μ) (E := E) (C := C) (R := R)
      (Blk := Blk) (Loc := Loc) (Cell := Cell) (Info := Info) X) where
  Hx := SHx
  ids := syncIds
  tag := syncTag
  Ok := SyncOk
  Adm r := ∀ q, r ≠ .rdv q
  nodup := syncIds_nodup
  split := sync_split
  emp_of_none := sync_emp_of_none
  emp_out _ _ _ hx hκ hn := hκ.2 hx hn
  keep_cfg := sync_keep_cfg
  keep_spawn g k i n x q κ hκ := sync_keep_spawn g k i n x q κ hκ
  keep_join g k _ t κ hκ := sync_keep_join g k t κ hκ
  keep_detach g k _ t κ hκ := sync_keep_join g k t κ hκ
  move p sp po g k k' i th r l rS c h ρ κ hk hκ hJ hA hth hst hb := by
    cases r with
    | new n st f eo => exact sync_move_new sp hk hκ hJ hth hst hb
    | arrive b key c' opt =>
      cases har : opt.arrives with
      | true =>
        cases hw : opt.wait with
        | true => exact sync_move_arrive sp hk hκ hJ hth hst har hw hb
        | false => exact sync_move_pend sp hk hκ hJ hth hst har hw hb
      | false => exact sync_move_spend sp hk hκ hJ hth hst har hb
    | phase b n c' => exact sync_move_leave sp hk hκ hJ hth hst hb
    | drop b dk c' => exact sync_move_drop sp hk hκ hJ hth hst hb
    | test b sel f => exact sync_move_test sp hk hκ hJ hth hst hb
    | free b c' => exact sync_move_free sp hk hκ hJ hth hst hb
    | rdv q => exact absurd rfl (hA q)

/-- **The holders of the barriers' and rendezvous's component, for every request**
(`HoldSplit` at `syncGhost`, `Adm` true): `syncHoldSplit`'s holders, with the rendezvous's moves
accounted for too: a creation moves nothing, a meeting arrival hands in, a gathering takes out,
and a quit re-splits the meetings it completes (`sync_move_rdv_new`, `sync_move_meet`,
`sync_move_gathered`, `sync_move_quit`). -/
noncomputable def syncHoldSplitAll :
    HoldSplit (ε := ε) (M := M) (syncGhost (σ := σ) (μ := μ) (E := E) (C := C) (R := R)
      (Blk := Blk) (Loc := Loc) (Cell := Cell) (Info := Info) X) where
  Hx := SHx
  ids := syncIds
  tag := syncTag
  Ok := SyncOk
  Adm _ := True
  nodup := syncIds_nodup
  split := sync_split
  emp_of_none := sync_emp_of_none
  emp_out _ _ _ hx hκ hn := hκ.2 hx hn
  keep_cfg := sync_keep_cfg
  keep_spawn g k i n x q κ hκ := sync_keep_spawn g k i n x q κ hκ
  keep_join g k _ t κ hκ := sync_keep_join g k t κ hκ
  keep_detach g k _ t κ hκ := sync_keep_join g k t κ hκ
  move p sp po g k k' i th r l rS c h ρ κ hk hκ hJ _ hth hst hb := by
    cases r with
    | new n st f eo => exact sync_move_new sp hk hκ hJ hth hst hb
    | arrive b key c' opt =>
      cases har : opt.arrives with
      | true =>
        cases hw : opt.wait with
        | true => exact sync_move_arrive sp hk hκ hJ hth hst har hw hb
        | false => exact sync_move_pend sp hk hκ hJ hth hst har hw hb
      | false => exact sync_move_spend sp hk hκ hJ hth hst har hb
    | phase b n c' => exact sync_move_leave sp hk hκ hJ hth hst hb
    | drop b dk c' => exact sync_move_drop sp hk hκ hJ hth hst hb
    | test b sel f => exact sync_move_test sp hk hκ hJ hth hst hb
    | free b c' => exact sync_move_free sp hk hκ hJ hth hst hb
    | rdv q =>
      cases q with
      | new st f eo => exact sync_move_rdv_new sp hk hκ hJ hth hst hb
      | meet r key ms val dk f => exact sync_move_meet sp hk hκ hJ hth hst hb
      | gathered r n val f => exact sync_move_gathered sp hk hκ hJ hth hst hb
      | quit r dk c' => exact sync_move_quit sp hk hκ hJ hth hst hb

end Split

/-! ## Race freedom at the barriers' and rendezvous's component -/

section GraphRaceSync

open FVM.Memory.WeakModels

variable {μ Blk Loc Cell Info Γ : Type} {Op : Type → Type} {Err : Type}
  [MemModel μ Blk Loc Cell Info Γ Op Err] {σ ε E C R X V Md O : Type} [ModeClass Md]
  {p : Prog σ μ ε E C R (Access Loc V Md)}

/-- **A program proved with the guard discipline at the barriers' and rendezvous's component has
race-free graphs** (`PSpec.race_free_graph_modesK` at `syncHoldSplit`), for runs in which no
thread is ever blocked on a rendezvous request: every graph whose events are the run's labelled
events and whose updates read the last write before them has no data race under RC11's
happens-before and under SC's. -/
theorem _root_.FVM.Concurrency.SyncPSpec.race_free_graph_modes
    (sp : SyncPSpec (Blk := Blk) (Loc := Loc) (Cell := Cell) (Info := Info) p X)
    {Sh : Loc → Prop} {gd : Loc → Loc}
    (hG : PSpec.GuardedK sp Sh gd) {ms : Loc → Md → Prop} (hM : PSpec.GuardModesK sp Sh gd ms)
    {po : POrc} {g₀ : SyncG X Blk Loc Cell Info} {k₀ kf : Cfg σ μ E C R}
    (hAdm : ∀ L k i th q, Reach p po k₀ L k → k.get i = some th →
      th.status ≠ .blocked (.bar (.rdv q)))
    {Lf : List (Ev E (Access Loc V Md))} (h₀ : PInv sp po g₀ k₀) (hNR : NoReuse p po k₀)
    (hr : Reach p po k₀ Lf kf) (obs : E → Option O) {n : Nat} (hn : ∀ e ∈ Lf, e.1.enc < n)
    {G : Graph Md Loc V O} (hthr : G.thr = (List.range n).map (labsOf obs Lf))
    (hrf : RfLast obs Lf G) {rs : RE Md Loc V O} (hrs : RsChain rs) :
    ¬ G.Racy ((RC11.hb rs).den G) ∧ ¬ G.Racy ((SC.cat : Cat Md Loc V O).hb.den G) :=
  FVM.Concurrency.PSpec.race_free_graph_modesK syncHoldSplit sp hG hM
    (fun L k i th r hr hth hst q e => hAdm L k i th q hr hth (by rw [hst, e])) h₀ hNR hr obs hn
    hthr hrf hrs

/-- **The SC graphs of a program proved with the guard discipline at the barriers' and
rendezvous's component have no race of either kind** (`PSpec.scRaceFreeA_modesK` at
`syncHoldSplit`), for the label functions `P` whose SC graphs the program's runs realize
(`hreal`), at every oracle under which no thread is ever blocked on a rendezvous request. -/
theorem _root_.FVM.Concurrency.SyncPSpec.scRaceFreeA_modes
    (sp : SyncPSpec (Blk := Blk) (Loc := Loc) (Cell := Cell) (Info := Info) p X)
    {Sh : Loc → Prop} {gd : Loc → Loc} (hG : PSpec.GuardedK sp Sh gd) {ms : Loc → Md → Prop}
    (hms : ∀ l m m', ms l m → ms l m' → ModeClass.apart m m' = false)
    (hA : PSpec.AtomInK sp ms) {k₀ : Cfg σ μ E C R}
    (hAdm : ∀ po L k i th q, Reach p po k₀ L k → k.get i = some th →
      th.status ≠ .blocked (.bar (.rdv q)))
    (h₀ : ∀ po, ∃ g₀ : SyncG X Blk Loc Cell Info, PInv sp po g₀ k₀)
    (hNR : ∀ po, NoReuse p po k₀) (obs : E → Option O) {rs : RE Md Loc V O} (hrs : RsChain rs)
    {P : (Eid → Option (Lab Md Loc V O)) → Prop} {src : Sourceless}
    (hreal : ∀ H : Graph Md Loc V O, P H.lab → H.Wf → (SC.cat : Cat Md Loc V O).cons src H →
      Realizes p k₀ obs H) :
    ∀ H : Graph Md Loc V O, P H.lab → H.Wf → (SC.cat : Cat Md Loc V O).cons src H →
      H.RaceFreeA rs :=
  FVM.Concurrency.PSpec.scRaceFreeA_modesK syncHoldSplit sp hG hms hA
    (fun po L k i th r hr hth hst q e => hAdm po L k i th q hr hth (by rw [hst, e])) h₀ hNR
    obs hrs hreal

/-- **A program proved with the guard discipline at the barriers' and rendezvous's component has
race-free graphs**, with no hypothesis on its requests (`PSpec.race_free_graph_modesK` at
`syncHoldSplitAll`): every graph whose events are the run's labelled events and whose updates
read the last write before them has no data race under RC11's happens-before and under SC's. -/
theorem _root_.FVM.Concurrency.SyncPSpec.race_free_graph_modes'
    (sp : SyncPSpec (Blk := Blk) (Loc := Loc) (Cell := Cell) (Info := Info) p X)
    {Sh : Loc → Prop} {gd : Loc → Loc}
    (hG : PSpec.GuardedK sp Sh gd) {ms : Loc → Md → Prop} (hM : PSpec.GuardModesK sp Sh gd ms)
    {po : POrc} {g₀ : SyncG X Blk Loc Cell Info} {k₀ kf : Cfg σ μ E C R}
    {Lf : List (Ev E (Access Loc V Md))} (h₀ : PInv sp po g₀ k₀) (hNR : NoReuse p po k₀)
    (hr : Reach p po k₀ Lf kf) (obs : E → Option O) {n : Nat} (hn : ∀ e ∈ Lf, e.1.enc < n)
    {G : Graph Md Loc V O} (hthr : G.thr = (List.range n).map (labsOf obs Lf))
    (hrf : RfLast obs Lf G) {rs : RE Md Loc V O} (hrs : RsChain rs) :
    ¬ G.Racy ((RC11.hb rs).den G) ∧ ¬ G.Racy ((SC.cat : Cat Md Loc V O).hb.den G) :=
  FVM.Concurrency.PSpec.race_free_graph_modesK syncHoldSplitAll sp hG hM
    (fun _ _ _ _ _ _ _ _ => trivial) h₀ hNR hr obs hn hthr hrf hrs

/-- **The SC graphs of a program proved with the guard discipline at the barriers' and
rendezvous's component have no race of either kind**, with no hypothesis on its requests
(`PSpec.scRaceFreeA_modesK` at `syncHoldSplitAll`), for the label functions `P` whose SC graphs
the program's runs realize (`hreal`). -/
theorem _root_.FVM.Concurrency.SyncPSpec.scRaceFreeA_modes'
    (sp : SyncPSpec (Blk := Blk) (Loc := Loc) (Cell := Cell) (Info := Info) p X)
    {Sh : Loc → Prop} {gd : Loc → Loc} (hG : PSpec.GuardedK sp Sh gd) {ms : Loc → Md → Prop}
    (hms : ∀ l m m', ms l m → ms l m' → ModeClass.apart m m' = false)
    (hA : PSpec.AtomInK sp ms) {k₀ : Cfg σ μ E C R}
    (h₀ : ∀ po, ∃ g₀ : SyncG X Blk Loc Cell Info, PInv sp po g₀ k₀)
    (hNR : ∀ po, NoReuse p po k₀) (obs : E → Option O) {rs : RE Md Loc V O} (hrs : RsChain rs)
    {P : (Eid → Option (Lab Md Loc V O)) → Prop} {src : Sourceless}
    (hreal : ∀ H : Graph Md Loc V O, P H.lab → H.Wf → (SC.cat : Cat Md Loc V O).cons src H →
      Realizes p k₀ obs H) :
    ∀ H : Graph Md Loc V O, P H.lab → H.Wf → (SC.cat : Cat Md Loc V O).cons src H →
      H.RaceFreeA rs :=
  FVM.Concurrency.PSpec.scRaceFreeA_modesK syncHoldSplitAll sp hG hms hA
    (fun _ _ _ _ _ _ _ _ _ => trivial) h₀ hNR obs hrs hreal

end GraphRaceSync

end FVM.Memory.Binding
