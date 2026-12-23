import FVM.Libraries.Concurrency.PoolLogic.RdvRule.Pool
import FVM.Libraries.Concurrency.PoolLogic.RdvRule.Stuck

/-!
# The meeting rule's component: the rendezvous's own moves

The answers to the rendezvous requests keep the component's agreement (`RdvOkAll`) and turn a
thread's request assertion (`rdvRequestAssn`), beside what the rendezvous hold, into its assertion
at its new status beside what they hold after (`rdvGhost_bar_step`): a creation (the creator holds
every slot, its count moves on), an arrival (the meeting rule, `MeetOk.meet`), a leave of a
completed meeting (`rdvObligation`, with `MeetOk.leave`) and a quit (`MeetOk.quit`); they keep
`Cfg.NoPhaseWait` too (`rdvGhost_noPhase_bar`), changing only rendezvous statuses. From a request
assertion, no request faults (`rdvGhost_bar_fault_of`): a barrier request has the assertion
`False`, an arrival or a quit is accepted by the object, and a wait at a strict rendezvous for a
meeting without result meets no stuck pool, given as a hypothesis; at the meeting rule's component,
where no thread waits for a phase, `MeetsOk.no_stuck` gives it (`rdvGhost_bar_fault`).
-/

namespace FVM.Concurrency

open FVM FVM.Memory MProp

variable {μ Blk Loc Cell Info Γ : Type} {Op : Type → Type} {Err : Type}
  [MemModel μ Blk Loc Cell Info Γ Op Err] {σ ε E C R M X : Type} {jn : Tid → Tid → Prop}

/-! ## One rendezvous's ghost state -/

/-- The ghost state with rendezvous `r`'s slot states, meeting numbers, completions and gathers
set. -/
private def RdvGhost.moveAt (rg : RdvGhost Blk Loc Cell Info) (r : Tid)
    (sl : Tid → Option RSlot) (nm : Nat → Option Nat) (fin : Nat → Bool)
    (gat : Nat → Option Gather) : RdvGhost Blk Loc Cell Info :=
  { rg with
    slot := fun r' => if r' = r then sl else rg.slot r'
    num := fun r' => if r' = r then nm else rg.num r'
    fin := fun r' => if r' = r then fin else rg.fin r'
    gat := fun r' => if r' = r then gat else rg.gat r' }

private theorem moveAt_self (rg : RdvGhost Blk Loc Cell Info) (r : Tid)
    (sl : Tid → Option RSlot) (nm : Nat → Option Nat) (fin : Nat → Bool)
    (gat : Nat → Option Gather) :
    (rg.moveAt r sl nm fin gat).slot r = sl ∧ (rg.moveAt r sl nm fin gat).num r = nm ∧
      (rg.moveAt r sl nm fin gat).fin r = fin ∧ (rg.moveAt r sl nm fin gat).gat r = gat := by
  simp [RdvGhost.moveAt]

private theorem moveAt_ne (rg : RdvGhost Blk Loc Cell Info) {r r' : Tid}
    (sl : Tid → Option RSlot) (nm : Nat → Option Nat) (fin : Nat → Bool)
    (gat : Nat → Option Gather) (e : r' ≠ r) :
    (rg.moveAt r sl nm fin gat).slot r' = rg.slot r' ∧
      (rg.moveAt r sl nm fin gat).num r' = rg.num r' ∧
      (rg.moveAt r sl nm fin gat).fin r' = rg.fin r' ∧
      (rg.moveAt r sl nm fin gat).gat r' = rg.gat r' := by
  simp [RdvGhost.moveAt, e]

/-- A view entry names the protocol and a slot held by the viewer. -/
private theorem view_some {rg : RdvGhost Blk Loc Cell Info} {u r t : Tid}
    {π : RdvProtocol Blk Loc Cell Info} {p : Nat} (h : rg.view u r t = some (π, p)) :
    rg.protocol r = some π ∧ ∃ sg, rg.slot r t = some sg ∧ sg.who t = u ∧ sg.pos = p := by
  unfold RdvGhost.view at h
  cases hp : rg.protocol r with
  | none => simp [hp] at h
  | some π' =>
    cases hs : rg.slot r t with
    | none => simp [hp, hs] at h
    | some sg =>
      simp only [hp, hs] at h
      split at h
      · rename_i hw
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨rfl, sg, rfl, hw, rfl⟩
      · cases h

private theorem view_of {rg : RdvGhost Blk Loc Cell Info} {u r t : Tid}
    {π : RdvProtocol Blk Loc Cell Info} {sg : RSlot} (hp : rg.protocol r = some π)
    (hs : rg.slot r t = some sg) :
    rg.view u r t = if sg.who t = u then some (π, sg.pos) else none := by
  simp only [RdvGhost.view, hp, hs]

private theorem set_same {V : RdvView Blk Loc Cell Info} {r t : Tid}
    {v : Option (RdvProtocol Blk Loc Cell Info × Nat)} (h : V r t = v) : V.set r t v = V := by
  funext r' t'
  unfold RdvView.set
  by_cases e : r' = r ∧ t' = t
  · rw [ite_eq_left e, e.1, e.2, h]
  · rw [ite_eq_right e]

/-- The views after slot `t₀` of `r` is set: only that entry changes. -/
private theorem view_moveAt {rg : RdvGhost Blk Loc Cell Info} {r t₀ : Tid}
    {π : RdvProtocol Blk Loc Cell Info} (hp : rg.protocol r = some π) (v : Option RSlot)
    (nm : Nat → Option Nat) (fin : Nat → Bool) (gat : Nat → Option Gather) (u : Tid) :
    (rg.moveAt r (RSlot.upd (rg.slot r) t₀ v) nm fin gat).view u =
      (rg.view u).set r t₀
        (v.bind fun sg => if sg.who t₀ = u then some (π, sg.pos) else none) := by
  funext r' t
  unfold RdvView.set
  by_cases e : r' = r ∧ t = t₀
  · rw [ite_eq_left e, e.1, e.2]
    cases v <;> simp [RdvGhost.view, RdvGhost.moveAt, hp]
  · rw [ite_eq_right e]
    by_cases e1 : r' = r
    · have e2 : t ≠ t₀ := fun e2 => e ⟨e1, e2⟩
      rw [e1]
      simp [RdvGhost.view, RdvGhost.moveAt, RSlot.upd_ne _ _ e2]
    · simp [RdvGhost.view, RdvGhost.moveAt, e1]

private theorem view_moveAt_own {rg : RdvGhost Blk Loc Cell Info} {r t₀ : Tid}
    {π : RdvProtocol Blk Loc Cell Info} (hp : rg.protocol r = some π) {v : Option RSlot}
    (hv : ∀ sg, v = some sg → sg.who t₀ = t₀) (nm : Nat → Option Nat)
    (fin : Nat → Bool) (gat : Nat → Option Gather) :
    (rg.moveAt r (RSlot.upd (rg.slot r) t₀ v) nm fin gat).view t₀ =
      (rg.view t₀).set r t₀ (v.map fun sg => (π, sg.pos)) := by
  rw [view_moveAt hp]
  cases v with
  | none => rfl
  | some sg => simp [hv sg rfl]

private theorem view_moveAt_other {rg : RdvGhost Blk Loc Cell Info} {r t₀ u : Tid}
    {π : RdvProtocol Blk Loc Cell Info} (hp : rg.protocol r = some π) {sg₀ : RSlot}
    (hs : rg.slot r t₀ = some sg₀) (hw : sg₀.who t₀ ≠ u) {v : Option RSlot}
    (hv : ∀ sg, v = some sg → sg.who t₀ ≠ u) (nm : Nat → Option Nat)
    (fin : Nat → Bool) (gat : Nat → Option Gather) :
    (rg.moveAt r (RSlot.upd (rg.slot r) t₀ v) nm fin gat).view u = rg.view u := by
  rw [view_moveAt hp]
  have e1 : (v.bind fun sg => if sg.who t₀ = u then some (π, sg.pos) else none) = none := by
    cases v with
    | none => rfl
    | some sg => simp [hv sg rfl]
  rw [e1]
  exact set_same (by rw [view_of hp hs, ite_eq_right hw])

private theorem view_create {rg : RdvGhost Blk Loc Cell Info} {r : Tid}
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

/-! ## What the rendezvous hold -/

/-- A move of rendezvous `r` changes what `r` holds, next to `A` turning into `A'`, and keeps
what the others hold. -/
private theorem rdvsHeld_moveAt {rg : RdvGhost Blk Loc Cell Info} {r : Tid}
    {π : RdvProtocol Blk Loc Cell Info} (hnd : rg.ids.Nodup) (hr : r ∈ rg.ids)
    (hp : rg.protocol r = some π) {sl : Tid → Option RSlot} {nm : Nat → Option Nat}
    {fin : Nat → Bool} {gat : Nat → Option Gather} {A A' : MProp Blk Loc Cell Info}
    {a : Res Blk Loc Cell Info} (ha : (A ∗ rdvsHeld rg) a)
    (hAB : ∀ b, (A ∗ π.heldAll (rg.gat r) (rg.slot r)) b → (A' ∗ π.heldAll gat sl) b) :
    (A' ∗ rdvsHeld (rg.moveAt r sl nm fin gat)) a := by
  unfold rdvsHeld at ha ⊢
  have hids : (rg.moveAt r sl nm fin gat).ids = rg.ids := rfl
  rw [hids, sepAll_pick (rdvHeld (rg.moveAt r sl nm fin gat)) hr hnd]
  rw [sepAll_pick (rdvHeld rg) hr hnd] at ha
  have e2 : sepAll rg.ids (upd (rdvHeld (rg.moveAt r sl nm fin gat)) r emp) =
      sepAll rg.ids (upd (rdvHeld rg) r emp) := sepAll_congr fun r' _ => by
    by_cases e : r' = r
    · rw [e, upd_same, upd_same]
    · rw [upd_ne _ _ e, upd_ne _ _ e]
      simp [rdvHeld, RdvGhost.moveAt, e]
  have e3 : rdvHeld (rg.moveAt r sl nm fin gat) r = π.heldAll gat sl := by
    simp [rdvHeld, RdvGhost.moveAt, hp, RdvProtocol.heldAll]
  have e4 : rdvHeld rg r = π.heldAll (rg.gat r) (rg.slot r) := by
    simp [rdvHeld, hp, RdvProtocol.heldAll]
  rw [e2, e3]
  rw [e4, ← sep_assoc, sep_comm] at ha
  rw [← sep_assoc, sep_comm]
  exact sep_mono hAB a ha

/-- A creation keeps what the rendezvous hold: the new one holds nothing. -/
private theorem rdvsHeld_create {rg : RdvGhost Blk Loc Cell Info} {r : Tid}
    (π : RdvProtocol Blk Loc Cell Info) (i : Tid) (hr : r ∉ rg.ids) :
    rdvsHeld (rg.create r π i) = rdvsHeld rg := by
  unfold rdvsHeld
  show sepAll (rg.ids ++ [r]) _ = _
  rw [sepAll_snoc]
  have hnew : rdvHeld (rg.create r π i) r = emp := by
    rw [← π.heldAll_start i]
    simp [rdvHeld, RdvGhost.create, RdvProtocol.heldAll, RdvProtocol.startSlots]
  rw [hnew, sep_emp]
  refine sepAll_congr fun r' hr' => ?_
  have e : r' ≠ r := fun e => hr (e ▸ hr')
  simp [rdvHeld, RdvGhost.create, e]

/-! ## The pool's rendezvous objects -/

private theorem rdv?_setRdv_of {k : Cfg σ μ E C R} {r : Tid} {o o' : Rdv}
    (ho : k.rdv? r = some o) (hid : o'.id = r) (r' : Tid) :
    (k.setRdv o').rdv? r' = if r' = r then some o' else k.rdv? r' := by
  rw [Cfg.rdv?_setRdv, hid]
  by_cases e : r' = r
  · subst e; simp [ho]
  · simp [e]

private theorem setRdv_ids (k : Cfg σ μ E C R) (o : Rdv) :
    (k.setRdv o).rdvs.map Rdv.id = k.rdvs.map Rdv.id := by
  simp only [Cfg.setRdv, List.map_map]
  exact List.map_congr_left fun u _ => by by_cases h : u.id = o.id <;> simp [h]

private theorem mem_setRdv {k : Cfg σ μ E C R} {o o' : Rdv} (h : o' ∈ (k.setRdv o).rdvs) :
    o' ∈ k.rdvs ∨ o'.id = o.id := by
  simp only [Cfg.setRdv, List.mem_map] at h
  obtain ⟨u, hu, e⟩ := h
  by_cases hu' : u.id = o.id
  · simp only [hu', ite_true] at e; subst e; exact .inr rfl
  · simp only [hu', ite_false] at e; subst e; exact .inl hu

/-! ## The agreement across the rendezvous's moves -/

private theorem kidsOk_move {kd : Tid → Nat} {k k' : Cfg σ μ E C R} {i : Tid}
    {th th' : Thr σ μ E C R} (h : KidsOk kd k) (hth : k.get i = some th)
    (hget : ∀ t, k'.get t = if t = i then some th' else k.get t) (hk : th'.kids = th.kids) :
    KidsOk kd k' := by
  intro t u hu
  rw [hget] at hu
  by_cases e : t = i
  · rw [ite_eq_left e] at hu; cases hu; rw [hk, e]; exact h i th hth
  · rw [ite_eq_right e] at hu; exact h t u hu

private theorem kidsOk_bump {kd : Tid → Nat} {k k' : Cfg σ μ E C R} {i : Tid}
    {th th' : Thr σ μ E C R} (h : KidsOk kd k) (hth : k.get i = some th)
    (hget : ∀ t, k'.get t = if t = i then some th' else k.get t) (hk : th'.kids = th.kids + 1) :
    KidsOk (kidsBump kd i) k' := by
  intro t u hu
  rw [hget] at hu
  unfold kidsBump
  by_cases e : t = i
  · rw [ite_eq_left e] at hu; cases hu; rw [ite_eq_left e, hk, h i th hth]
  · rw [ite_eq_right e] at hu; rw [ite_eq_right e]; exact h t u hu

/-- A thread waiting for no meeting holds its own slot idle. -/
private theorem own_idle {rg : RdvGhost Blk Loc Cell Info} {k : Cfg σ μ E C R}
    (h : MeetsOk rg k jn) {i r : Tid} {th : Thr σ μ E C R} (hth : k.get i = some th)
    (hiw : th.status.rdvWait = none) {π : RdvProtocol Blk Loc Cell Info} {p : Nat}
    (hv : rg.view i r i = some (π, p)) :
    rg.protocol r = some π ∧ rg.slot r i = some (.idle i p) := by
  obtain ⟨hp, sg, hs, hwho, hpos⟩ := view_some hv
  refine ⟨hp, ?_⟩
  cases sg with
  | idle u p' =>
    simp only [RSlot.who] at hwho; simp only [RSlot.pos] at hpos; rw [hs, hwho, hpos]
  | wait j' v' =>
    obtain ⟨n', -, hw⟩ := h.slot_waits r i j' v' hs
    simp [Cfg.rdvWait, hth, hiw] at hw

/-- The next creation's id is no rendezvous's yet (`MeetsOk.made`). -/
private theorem MeetsOk.fresh {rg : RdvGhost Blk Loc Cell Info} {k : Cfg σ μ E C R}
    (h : MeetsOk rg k jn) {i : Tid} {th : Thr σ μ E C R} (hth : k.get i = some th) :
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
private theorem MeetsOk.create {rg : RdvGhost Blk Loc Cell Info} {k : Cfg σ μ E C R}
    (h : MeetsOk rg k jn) {i : Tid} {th : Thr σ μ E C R} (hth : k.get i = some th)
    (hiw : th.status.rdvWait = none) (π : RdvProtocol Blk Loc Cell Info) (c : C) :
    MeetsOk (rg.create th.next π i) (k.createRdv i th π.strict c π.exitOrd) jn := by
  have hid : th.id = i := Cfg.get_id hth
  obtain ⟨hfresh, hnone, hp0, hsl0, hnids⟩ := h.fresh hth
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
  have hst' : (∀ v, th'.status ≠ .done v) ∧ ∀ u f, th'.status = .blocked (.join u f) → jn i u :=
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

/-- **A move of thread `i` on its own slot of rendezvous `r`** keeps the agreement, given the
object's agreement after it: the move changes `i`'s entry (not its count of creations), replaces
`r`'s object, sets slot `i` of `r` to `v` (held by `i`), keeps the opened meetings' numbers, and
`i` waits for a meeting after it exactly at the slot's waiting state; a new waiting slot follows
the level rule, and `i` is neither finished nor waiting for a join after it, except one `jn`
admits. -/
private theorem MeetsOk.moveAt {rg : RdvGhost Blk Loc Cell Info} {k k' : Cfg σ μ E C R}
    (h : MeetsOk rg k jn) {i r : Tid} {th th' : Thr σ μ E C R} {π : RdvProtocol Blk Loc Cell Info}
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
      rg.slot r' t' = some (.idle i p) → rg.protocol r' = some π' → π'.above t' p (π.level j))
    (hst' : (∀ x, th'.status ≠ .done x) ∧ ∀ u f, th'.status = .blocked (.join u f) → jn i u) :
    MeetsOk (rg.moveAt r (RSlot.upd (rg.slot r) i v) nm fin gat) k' jn := by
  have hsl : ∀ r' t, (rg.moveAt r (RSlot.upd (rg.slot r) i v) nm fin gat).slot r' t =
      if r' = r ∧ t = i then v else rg.slot r' t := by
    intro r' t
    simp only [RdvGhost.moveAt]
    by_cases e1 : r' = r <;> by_cases e2 : t = i <;> simp [e1, e2, RSlot.upd]
  have hnum : ∀ r', (rg.moveAt r (RSlot.upd (rg.slot r) i v) nm fin gat).num r' =
      if r' = r then nm else rg.num r' := fun _ => rfl
  have hpr : ∀ r', (rg.moveAt r (RSlot.upd (rg.slot r) i v) nm fin gat).protocol r' =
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
  -- a waiting slot other than `(r, i)` is not `i`'s
  have hnoti : ∀ r' t j w, rg.slot r' t = some (.wait j w) → ¬ (r' = r ∧ t = i) → t ≠ i := by
    intro r' t j w hs hne e
    obtain ⟨n, -, hwt⟩ := h.slot_waits r' t j w hs
    rw [e, hthw] at hwt
    exact hne ⟨hw r' n w hwt, e⟩
  have hnum' : ∀ r' j n, rg.num r' j = some n →
      (rg.moveAt r (RSlot.upd (rg.slot r) i v) nm fin gat).num r' j = some n := by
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
          obtain ⟨e1, e2, e3, e4⟩ := moveAt_self rg r (RSlot.upd (rg.slot r) i v) nm fin gat
          refine ⟨o', by rw [hrdv, ite_eq_left e], ?_⟩
          rw [e, e1, e2, e3, e4]; exact hok
        · obtain ⟨o₁, ho₁, hok₁⟩ := h.object r' π' hr'
          obtain ⟨e1, e2, e3, e4⟩ := moveAt_ne rg (RSlot.upd (rg.slot r) i v) nm fin gat e
          refine ⟨o₁, by rw [hrdv, ite_eq_right e]; exact ho₁, ?_⟩
          rw [e1, e2, e3, e4]; exact hok₁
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

/-! ## The four answers -/

/-- **A creation** answered, in detail: the creator holds every slot of the new rendezvous, whose id
is the one its count names and had no protocol, and its count moves on; nothing is held. The
rendezvous's ghost state after it is the creation's (`RdvGhost.create`). Provisional. -/
theorem rdvGhost_step_new
    {Inv : Tid → X → RdvV X Blk Loc Cell Info → C → SAssn Blk Loc Cell Info σ E}
    {Wt : Tid → X → RdvV X Blk Loc Cell Info → Wait μ C R → SAssn Blk Loc Cell Info σ E}
    {g : RdvG X Blk Loc Cell Info} {k : Cfg σ μ E C R} {i : Tid} {th : Thr σ μ E C R}
    {st eo : Bool} {f : Tid → C} (hok : RdvOkAll g k jn) (hth : k.get i = some th)
    (hst : th.status = .blocked (.bar (.rdv (.new st f eo)))) {x : X} {os : Orc} {s : σ}
    {h : List E} {a : Res Blk Loc Cell Info}
    (ha : (rdvRequestAssn Inv Wt i x (g.1.perms i, g.2.1.view i, g.2.2 i) (.rdv (.new st f eo))
      os s h ∗ rdvsHeld g.2.1) a) :
    ∃ (g' : RdvG X Blk Loc Cell Info) (π : RdvProtocol Blk Loc Cell Info),
      RdvOkAll g' (k.createRdv i th st (f th.next) eo) jn ∧
      g'.1 = g.1 ∧
      (∀ j, j ≠ i →
        (g'.1.perms j, g'.2.1.view j, g'.2.2 j) = (g.1.perms j, g.2.1.view j, g.2.2 j)) ∧
      (Inv i x (g'.1.perms i, g'.2.1.view i, g'.2.2 i) (f th.next) os s h ∗
        rdvsHeld g'.2.1) a ∧
      g'.2.1 = g.2.1.create th.next π i ∧ g.2.1.protocol th.next = none := by
  obtain ⟨hho, hmo, hko⟩ := hok
  obtain ⟨a₁, a₂, h12, hA, hB⟩ := ha
  obtain ⟨π, rfl, rfl, hπ⟩ := hA
  have hid : th.id = i := Cfg.get_id hth
  have hnext : i.child (g.2.2 i) = th.next := by rw [hko i th hth, Thr.next, hid]
  have hπ' : Inv i x (g.1.perms i, (g.2.1.view i).add th.next π, g.2.2 i + 1) (f th.next) os s
      h a₁ := by rw [← hnext]; exact hπ
  obtain ⟨-, -, hp0, -, hnids⟩ := hmo.fresh hth
  have hget : ∀ t, (k.createRdv i th π.strict (f th.next) π.exitOrd).get t = if t = i then
      some { th with kids := th.kids + 1, status := .run (f th.next) } else k.get t :=
    Cfg.get_upd_of (k := k) hth rfl
  refine ⟨(g.1, g.2.1.create th.next π i, kidsBump g.2.2 i), π,
    ⟨hho.upd hth hget rfl rfl, hmo.create hth (by rw [hst]; rfl) π (f th.next),
      kidsOk_bump hko hth hget rfl⟩, rfl, fun j hj => ?_, ?_, rfl, hp0⟩
  · simp [view_create hp0, hj, kidsBump]
  · have hkb : kidsBump g.2.2 i i = g.2.2 i + 1 := by simp [kidsBump]
    show (Inv i x (g.1.perms i, (g.2.1.create th.next π i).view i, kidsBump g.2.2 i i)
      (f th.next) os s h ∗ rdvsHeld (g.2.1.create th.next π i)) a
    rw [rdvsHeld_create π i hnids, view_create hp0, ite_eq_left rfl, hkb]
    exact ⟨a₁, a₂, h12, hπ', hB⟩

/-- A creation answered (`rdvGhost_step_new`). -/
private theorem rdv_step_new
    {Inv : Tid → X → RdvV X Blk Loc Cell Info → C → SAssn Blk Loc Cell Info σ E}
    {Wt : Tid → X → RdvV X Blk Loc Cell Info → Wait μ C R → SAssn Blk Loc Cell Info σ E}
    {g : RdvG X Blk Loc Cell Info} {k : Cfg σ μ E C R} {i : Tid} {th : Thr σ μ E C R}
    {st eo : Bool} {f : Tid → C} (hok : RdvOkAll g k jn) (hth : k.get i = some th)
    (hst : th.status = .blocked (.bar (.rdv (.new st f eo)))) {x : X} {os : Orc} {s : σ}
    {h : List E} {a : Res Blk Loc Cell Info}
    (ha : (rdvRequestAssn Inv Wt i x (g.1.perms i, g.2.1.view i, g.2.2 i) (.rdv (.new st f eo))
      os s h ∗ rdvsHeld g.2.1) a) :
    ∃ g' : RdvG X Blk Loc Cell Info, RdvOkAll g' (k.createRdv i th st (f th.next) eo) jn ∧
      g'.1 = g.1 ∧
      (∀ j, j ≠ i →
        (g'.1.perms j, g'.2.1.view j, g'.2.2 j) = (g.1.perms j, g.2.1.view j, g.2.2 j)) ∧
      (Inv i x (g'.1.perms i, g'.2.1.view i, g'.2.2 i) (f th.next) os s h ∗
        rdvsHeld g'.2.1) a := by
  obtain ⟨g', -, h1, h2, h3, h4, -⟩ := rdvGhost_step_new (Wt := Wt) hok hth hst ha
  exact ⟨g', h1, h2, h3, h4⟩

/-- **An arrival** answered, in detail: the thread hands in its slot's `pre` with the payload it
brings (the meeting rule redistributes when the arrival completes the meeting, `MeetOk.meet`), and
waits for the meeting with its slot waiting there, the payload recorded. The meeting `j` of
protocol `π` it waits at is the first at or after its slot's position `p` that lists it, one it
attends, open before; the protocols, the other slots and the other meetings' completions and
gathers are kept. Provisional. -/
theorem rdvGhost_step_meet
    {Inv : Tid → X → RdvV X Blk Loc Cell Info → C → SAssn Blk Loc Cell Info σ E}
    {Wt : Tid → X → RdvV X Blk Loc Cell Info → Wait μ C R → SAssn Blk Loc Cell Info σ E}
    {g : RdvG X Blk Loc Cell Info} {k : Cfg σ μ E C R} {i r : Tid} {th : Thr σ μ E C R}
    {key : BKey} {ms : List Tid} {val : List Nat} {kd : DropKind} {f : Gather → C}
    {o o' : Rdv} {n : Nat} (hok : RdvOkAll g k jn) (hth : k.get i = some th)
    (hst : th.status = .blocked (.bar (.rdv (.meet r key ms val kd f))))
    (ho : k.rdv? r = some o) (hm : o.meet i key ms val = .ok (o', n)) {x : X} {os : Orc}
    {s : σ} {h : List E} {a : Res Blk Loc Cell Info}
    (ha : (rdvRequestAssn Inv Wt i x (g.1.perms i, g.2.1.view i, g.2.2 i)
      (.rdv (.meet r key ms val kd f)) os s h ∗ rdvsHeld g.2.1) a) :
    ∃ (rg' : RdvGhost Blk Loc Cell Info) (π : RdvProtocol Blk Loc Cell Info) (p j : Nat),
      RdvOkAll (g.1, rg', g.2.2)
        ((k.setRdv o').upd i { th with status := .blocked (.bar (.rdv (.gathered r n val f))) })
          jn ∧
      (∀ u, u ≠ i → rg'.view u = g.2.1.view u) ∧
      (Wt i x (g.1.perms i, rg'.view i, g.2.2 i) (.bar (.rdv (.gathered r n val f))) os s h ∗
        rdvsHeld rg') a ∧
      g.2.1.protocol r = some π ∧ g.2.1.slot r i = some (.idle i p) ∧ p ≤ j ∧ j < π.meetings ∧
      i ∈ π.live j ∧ (∀ j', p ≤ j' → j' < j → i ∉ π.mem j') ∧ g.2.1.fin r j = false ∧
      rg'.protocol = g.2.1.protocol ∧ rg'.slot r i = some (.wait j val) ∧
      (∀ r' t, ¬(r' = r ∧ t = i) → rg'.slot r' t = g.2.1.slot r' t) ∧
      (∀ r' j', ¬(r' = r ∧ j' = j) →
        rg'.fin r' j' = g.2.1.fin r' j' ∧ rg'.gat r' j' = g.2.1.gat r' j') := by
  obtain ⟨hho, hmo, hko⟩ := hok
  obtain ⟨a₁, a₂, h12, hA, hB⟩ := ha
  obtain ⟨π, p, j, hv, hpj, hj, hij, hskip, rfl, rfl, hlv, hA⟩ := hA
  obtain ⟨hp, hs⟩ := own_idle hmo hth (by rw [hst]; rfl) hv
  obtain ⟨o₀, ho₀, hmok⟩ := hmo.object r π hp
  rw [ho] at ho₀; cases ho₀
  have hfj : g.2.1.fin r j = false := by
    cases e : g.2.1.fin r j with
    | false => rfl
    | true =>
      have := hmok.finAll j e i (π.mem_of_live hj hij)
      rw [hs] at this; simp only [RSlot.reached] at this; omega
  obtain ⟨o'', n', nm', fin', gat', hm', hnj, hnm, -, hfin', hgat', hmok', hheld⟩ :=
    hmok.meet val hs hpj hj hij hskip
  rw [hm] at hm'
  simp only [Except.ok.injEq, Prod.mk.injEq] at hm'
  obtain ⟨rfl, rfl⟩ := hm'
  have hor : o'.id = r := by rw [Rdv.meet_id hm, Cfg.rdv?_id ho]
  have hget := Cfg.get_upd_status (k := k.setRdv o') hth
    (.blocked (.bar (.rdv (.gathered r n val f))))
  have hr : r ∈ g.2.1.ids := (hmo.ids r).2 (by rw [hp]; rfl)
  have hfull : ((π.handIn kd j i val ∗ fun a' => ∀ n, Wt i x (g.1.perms i,
      (g.2.1.view i).set r i (some (π, j + 1)), g.2.2 i) (.bar (.rdv (.gathered r n val f))) os s h
        a') ∗ rdvsHeld g.2.1) a := ⟨a₁, a₂, h12, hA, hB⟩
  refine ⟨g.2.1.moveAt r (RSlot.upd (g.2.1.slot r) i (some (.wait j val))) nm' fin' gat', π, p, j,
    ⟨hho.upd hth hget rfl rfl, ?_, kidsOk_move hko hth hget rfl⟩,
    fun u hu => view_moveAt_other hp hs (by simp [RSlot.who, Ne.symm hu])
      (fun sg e => by cases e; simp [RSlot.who, Ne.symm hu]) _ _ _, ?_, hp, hs, hpj, hj, hij,
    hskip, hfj, rfl, by simp [RdvGhost.moveAt], fun r' t e => ?_, fun r' j' e => ?_⟩
  · refine hmo.moveAt hth hget rfl (rdv?_setRdv_of ho hor)
      (fun o₁ h₁ => (mem_setRdv (k := k) (o := o') h₁).imp id fun e => e.trans hor)
      (setRdv_ids k o') hp ho hmok' hnm (fun sg e => by cases e; rfl)
      (fun r'' n'' w'' e => by rw [hst] at e; cases e)
      (fun r'' n'' w'' => ⟨fun e => ?_, fun ⟨e1, j', e2, e3⟩ => ?_⟩)
      (fun _ _ e r' t' p' π' hne hs' hp' => by
        cases e
        exact hlv r' t' π' p' hne
          (by show g.2.1.view i r' t' = _; rw [view_of hp' hs']; simp [RSlot.who, RSlot.pos]))
      ⟨fun _ e => (by cases e), fun _ _ e => (by cases e)⟩
    · simp only [Status.rdvWait, Option.some.injEq, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl, rfl⟩ := e
      exact ⟨rfl, j, rfl, hnj⟩
    · simp only [Option.some.injEq, RSlot.wait.injEq] at e2
      rw [← e2.1, hnj] at e3
      cases e3; rw [e1, ← e2.2]; rfl
  · rw [view_moveAt_own (v := some (.wait j val)) hp (fun sg e => by cases e; rfl)]
    refine rdvsHeld_moveAt hmo.ids_nodup hr hp hfull fun b hb => ?_
    rw [sep_comm (π.handIn kd j i val), sep_assoc] at hb
    obtain ⟨c₁, c₂, hc, hW, hH⟩ := hb
    exact ⟨c₁, c₂, hc, hW n, hheld c₂ (sep_mono_l (fun d hd => π.handIn_pre hd) hH)⟩
  · simp only [RdvGhost.moveAt]
    by_cases er : r' = r
    · rw [ite_eq_left er, er]
      exact RSlot.upd_ne _ _ (fun et => e ⟨er, et⟩)
    · rw [ite_eq_right er]
  · simp only [RdvGhost.moveAt]
    by_cases er : r' = r
    · rw [ite_eq_left er, ite_eq_left er, er]
      have hj' : j' ≠ j := fun ej => e ⟨er, ej⟩
      exact ⟨hfin' j' hj', hgat' j' hj'⟩
    · rw [ite_eq_right er, ite_eq_right er]; exact ⟨rfl, rfl⟩

/-- An arrival answered (`rdvGhost_step_meet`). -/
private theorem rdv_step_meet
    {Inv : Tid → X → RdvV X Blk Loc Cell Info → C → SAssn Blk Loc Cell Info σ E}
    {Wt : Tid → X → RdvV X Blk Loc Cell Info → Wait μ C R → SAssn Blk Loc Cell Info σ E}
    {g : RdvG X Blk Loc Cell Info} {k : Cfg σ μ E C R} {i r : Tid} {th : Thr σ μ E C R}
    {key : BKey} {ms : List Tid} {val : List Nat} {kd : DropKind} {f : Gather → C}
    {o o' : Rdv} {n : Nat} (hok : RdvOkAll g k jn) (hth : k.get i = some th)
    (hst : th.status = .blocked (.bar (.rdv (.meet r key ms val kd f))))
    (ho : k.rdv? r = some o) (hm : o.meet i key ms val = .ok (o', n)) {x : X} {os : Orc}
    {s : σ} {h : List E} {a : Res Blk Loc Cell Info}
    (ha : (rdvRequestAssn Inv Wt i x (g.1.perms i, g.2.1.view i, g.2.2 i)
      (.rdv (.meet r key ms val kd f)) os s h ∗ rdvsHeld g.2.1) a) :
    ∃ rg' : RdvGhost Blk Loc Cell Info,
      RdvOkAll (g.1, rg', g.2.2)
        ((k.setRdv o').upd i { th with status := .blocked (.bar (.rdv (.gathered r n val f))) })
          jn ∧
      (∀ u, u ≠ i → rg'.view u = g.2.1.view u) ∧
      (Wt i x (g.1.perms i, rg'.view i, g.2.2 i) (.bar (.rdv (.gathered r n val f))) os s h ∗
        rdvsHeld rg') a := by
  obtain ⟨rg', -, -, -, h1, h2, h3, -⟩ := rdvGhost_step_meet (Inv := Inv) hok hth hst ho hm ha
  exact ⟨rg', h1, h2, h3⟩

/-- **A leave** of a completed meeting answered, in detail, before the specification's leave: the
result is the meeting's recorded gather `gr`, whose entry for the thread is the payload its slot
recorded (`MeetOk.gatOf`); the thread takes out `post j i gr` beside its blocked assertion, its
slot idle after the meeting; the protocols, the other slots, the completions and the gathers are
kept. Provisional. -/
theorem rdvGhost_step_leave
    {Wt : Tid → X → RdvV X Blk Loc Cell Info → Wait μ C R → SAssn Blk Loc Cell Info σ E}
    {g : RdvG X Blk Loc Cell Info} {k : Cfg σ μ E C R}
    {i r : Tid} {th : Thr σ μ E C R} {n : Nat} {val : List Nat} {f : Gather → C} {o : Rdv}
    {gr : Gather} (hok : RdvOkAll g k jn) (hth : k.get i = some th)
    (hst : th.status = .blocked (.bar (.rdv (.gathered r n val f))))
    (ho : k.rdv? r = some o) (hres : o.result n = some gr) {x : X} {os : Orc} {s : σ}
    {h : List E} {a : Res Blk Loc Cell Info}
    (ha : (Wt i x (g.1.perms i, g.2.1.view i, g.2.2 i) (.bar (.rdv (.gathered r n val f))) os s h
      ∗ rdvsHeld g.2.1) a) :
    ∃ (rg' : RdvGhost Blk Loc Cell Info) (π : RdvProtocol Blk Loc Cell Info) (j : Nat),
      RdvOkAll (g.1, rg', g.2.2) (k.unblock i th (f gr)) jn ∧
      (∀ u, u ≠ i → rg'.view u = g.2.1.view u) ∧ rg'.view i = g.2.1.view i ∧
      ((Wt i x (g.1.perms i, g.2.1.view i, g.2.2 i) (.bar (.rdv (.gathered r n val f))) os s h ∗
        π.post j i gr) ∗ rdvsHeld rg') a ∧
      g.2.1.protocol r = some π ∧ g.2.1.slot r i = some (.wait j val) ∧
      g.2.1.gat r j = some gr ∧ (∃ vals, gr = π.gatherOf j vals ∧ vals i = val) ∧
      rg'.protocol = g.2.1.protocol ∧ rg'.slot r i = some (.idle i (j + 1)) ∧
      (∀ r' t, ¬(r' = r ∧ t = i) → rg'.slot r' t = g.2.1.slot r' t) ∧
      rg'.fin = g.2.1.fin ∧ rg'.gat = g.2.1.gat := by
  obtain ⟨hho, hmo, hko⟩ := hok
  obtain ⟨j, hs, hn⟩ := hmo.waits i r n val (by simp [Cfg.rdvWait, hth, hst, Status.rdvWait])
  obtain ⟨π, hp⟩ := Option.isSome_iff_exists.1 (hmo.slot_protocol r i _ hs)
  obtain ⟨o₀, ho₀, hmok⟩ := hmo.object r π hp
  rw [ho] at ho₀; cases ho₀
  have hf : g.2.1.fin r j = true := by
    cases e : g.2.1.fin r j with
    | true => rfl
    | false => rw [hmok.openRes j n hn e] at hres; cases hres
  obtain ⟨n', gr', hn', hgat, hres', hmok', hheld⟩ := hmok.leave hs hf
  rw [hn] at hn'; cases hn'
  rw [hres] at hres'; cases hres'
  obtain ⟨vals, hgv, hvals⟩ := hmok.gatOf j gr hgat
  have hget := Cfg.get_unblock k (f gr) hth
  have hr : r ∈ g.2.1.ids := (hmo.ids r).2 (by rw [hp]; rfl)
  have hvi : (g.2.1.moveAt r (RSlot.upd (g.2.1.slot r) i (some (.idle i (j + 1))))
      (g.2.1.num r) (g.2.1.fin r) (g.2.1.gat r)).view i = g.2.1.view i := by
    rw [view_moveAt_own (v := some (.idle i (j + 1))) hp (fun sg e => by cases e; rfl)]
    exact set_same (by rw [view_of hp hs]; simp [RSlot.who, RSlot.pos])
  refine ⟨g.2.1.moveAt r (RSlot.upd (g.2.1.slot r) i (some (.idle i (j + 1)))) (g.2.1.num r)
      (g.2.1.fin r) (g.2.1.gat r), π, j, ⟨hho.upd hth hget rfl rfl, ?_, kidsOk_move hko hth hget rfl⟩,
    fun u hu => view_moveAt_other hp hs (by simp [RSlot.who, Ne.symm hu])
      (fun sg e => by cases e; simp [RSlot.who, Ne.symm hu]) _ _ _, hvi, ?_, hp, hs, hgat,
    ⟨vals, hgv, hvals i val hs⟩, rfl, by simp [RdvGhost.moveAt], fun r' t e => ?_, ?_, ?_⟩
  · refine hmo.moveAt hth hget rfl (fun r' => ?_) (fun o'' h'' => .inl h'') rfl hp ho hmok'
      (fun _ _ e => e) (fun sg e => by cases e; rfl)
      (fun r'' n'' w'' e => by rw [hst] at e; cases e; rfl)
      (fun r'' n'' w'' => ⟨fun e => (by cases e), fun ⟨_, _, e, _⟩ => (by cases e)⟩)
      (fun _ _ e => by cases e) ⟨fun _ e => (by cases e), fun _ _ e => (by cases e)⟩
    show k.rdv? r' = _
    by_cases e : r' = r
    · rw [ite_eq_left e, e, ho]
    · rw [ite_eq_right e]
  · refine rdvsHeld_moveAt hmo.ids_nodup hr hp ha fun b hb => ?_
    have hb' := sep_mono hheld b hb
    rw [← sep_assoc] at hb'
    exact hb'
  · simp only [RdvGhost.moveAt]
    by_cases er : r' = r
    · rw [ite_eq_left er, er]
      exact RSlot.upd_ne _ _ (fun et => e ⟨er, et⟩)
    · rw [ite_eq_right er]
  · funext r' j'
    simp only [RdvGhost.moveAt]
    by_cases er : r' = r
    · rw [ite_eq_left er, er]
    · rw [ite_eq_right er]
  · funext r' j'
    simp only [RdvGhost.moveAt]
    by_cases er : r' = r
    · rw [ite_eq_left er, er]
    · rw [ite_eq_right er]

/-- **A leave** of a completed meeting answered: the result is the meeting's recorded gather `g`,
whose entry for the thread is the payload its slot recorded (`MeetOk.gatOf`), so the one its wait
carries; the thread takes out `post j i g` and resumes at its control of `g` (`rdvObligation`), its
slot idle after the meeting (`rdvGhost_step_leave`). -/
private theorem rdv_step_gathered
    {Inv : Tid → X → RdvV X Blk Loc Cell Info → C → SAssn Blk Loc Cell Info σ E}
    {Wt : Tid → X → RdvV X Blk Loc Cell Info → Wait μ C R → SAssn Blk Loc Cell Info σ E}
    (hob : rdvObligation Inv Wt) {g : RdvG X Blk Loc Cell Info} {k : Cfg σ μ E C R}
    {i r : Tid} {th : Thr σ μ E C R} {n : Nat} {val : List Nat} {f : Gather → C} {o : Rdv}
    {gr : Gather} (hok : RdvOkAll g k jn) (hth : k.get i = some th)
    (hst : th.status = .blocked (.bar (.rdv (.gathered r n val f))))
    (ho : k.rdv? r = some o) (hres : o.result n = some gr) {x : X} {os : Orc} {s : σ}
    {h : List E} {a : Res Blk Loc Cell Info}
    (ha : (Wt i x (g.1.perms i, g.2.1.view i, g.2.2 i) (.bar (.rdv (.gathered r n val f))) os s h
      ∗ rdvsHeld g.2.1) a) :
    ∃ rg' : RdvGhost Blk Loc Cell Info, RdvOkAll (g.1, rg', g.2.2) (k.unblock i th (f gr)) jn ∧
      (∀ u, u ≠ i → rg'.view u = g.2.1.view u) ∧
      (Inv i x (g.1.perms i, rg'.view i, g.2.2 i) (f gr) os s h ∗ rdvsHeld rg') a := by
  obtain ⟨rg', π, j, h1, h2, hvi, h3, hp, hs, -, hv, -⟩ := rdvGhost_step_leave hok hth hst ho hres ha
  refine ⟨rg', h1, h2, ?_⟩
  rw [hvi]
  exact sep_mono_l (fun d hd => hob i x _ r n val f π j gr os s h d
    (by show g.2.1.view i r i = _; rw [view_of hp hs]; simp [RSlot.who, RSlot.pos]) hv hd) h3

/-- **A quit** answered, in detail: the thread gives up its slot, every meeting ahead that lists it
being one it does not attend; the meetings it was the last missing member of complete, and their
attending members' `pre` become their `post` (the meeting rule, `MeetOk.quit`). The protocols, the
meeting numbers, the other rendezvous, the other slots and the meetings completed before are
kept. Provisional. -/
theorem rdvGhost_step_quit
    {Inv : Tid → X → RdvV X Blk Loc Cell Info → C → SAssn Blk Loc Cell Info σ E}
    {Wt : Tid → X → RdvV X Blk Loc Cell Info → Wait μ C R → SAssn Blk Loc Cell Info σ E}
    {g : RdvG X Blk Loc Cell Info} {k : Cfg σ μ E C R} {i r : Tid} {th : Thr σ μ E C R}
    {kd : DropKind} {c : C} {o o' : Rdv} (hok : RdvOkAll g k jn) (hth : k.get i = some th)
    (hst : th.status = .blocked (.bar (.rdv (.quit r kd c)))) (ho : k.rdv? r = some o)
    (hq : o.quit i = .ok o') {x : X} {os : Orc} {s : σ} {h : List E}
    {a : Res Blk Loc Cell Info}
    (ha : (rdvRequestAssn Inv Wt i x (g.1.perms i, g.2.1.view i, g.2.2 i) (.rdv (.quit r kd c))
      os s h ∗ rdvsHeld g.2.1) a) :
    ∃ (rg' : RdvGhost Blk Loc Cell Info) (π : RdvProtocol Blk Loc Cell Info) (p : Nat),
      RdvOkAll (g.1, rg', g.2.2) ((k.setRdv o').unblock i th c) jn ∧
      (∀ u, u ≠ i → rg'.view u = g.2.1.view u) ∧
      (Inv i x (g.1.perms i, rg'.view i, g.2.2 i) c os s h ∗ rdvsHeld rg') a ∧
      g.2.1.protocol r = some π ∧ g.2.1.slot r i = some (.idle i p) ∧ π.Quits i p ∧
      rg'.protocol = g.2.1.protocol ∧ rg'.slot r = RSlot.upd (g.2.1.slot r) i none ∧
      rg'.num = g.2.1.num ∧
      (∀ r', r' ≠ r → rg'.slot r' = g.2.1.slot r' ∧ rg'.fin r' = g.2.1.fin r' ∧
        rg'.gat r' = g.2.1.gat r') ∧
      ∀ j, g.2.1.fin r j = true → rg'.fin r j = true ∧ rg'.gat r j = g.2.1.gat r j := by
  obtain ⟨hho, hmo, hko⟩ := hok
  obtain ⟨a₁, a₂, h12, hA, hB⟩ := ha
  obtain ⟨π, p, hv, hna, hI⟩ := hA
  obtain ⟨hp, hs⟩ := own_idle hmo hth (by rw [hst]; rfl) hv
  obtain ⟨o₀, ho₀, hmok⟩ := hmo.object r π hp
  rw [ho] at ho₀; cases ho₀
  obtain ⟨o'', fin', gat', hq', -, hmok', hheld, hkeep⟩ := hmok.quit hs hna
  rw [hq] at hq'; cases hq'
  have hor : o'.id = r := by rw [Rdv.quit_id hq, Cfg.rdv?_id ho]
  have hget : ∀ t, ((k.setRdv o').unblock i th c).get t =
      if t = i then some { th with status := .run c } else k.get t :=
    Cfg.get_upd_status (k := k.setRdv o') hth _
  have hr : r ∈ g.2.1.ids := (hmo.ids r).2 (by rw [hp]; rfl)
  have hfull : (Inv i x (g.1.perms i, (g.2.1.view i).set r i none, g.2.2 i) c os s h ∗
      rdvsHeld g.2.1) a := ⟨a₁, a₂, h12, hI, hB⟩
  refine ⟨g.2.1.moveAt r (RSlot.upd (g.2.1.slot r) i none) (g.2.1.num r) fin' gat', π, p,
    ⟨hho.upd hth hget rfl rfl, ?_, kidsOk_move hko hth hget rfl⟩,
    fun u hu => view_moveAt_other hp hs (by simp [RSlot.who, Ne.symm hu])
      (fun sg e => by cases e) _ _ _, ?_, hp, hs, hna, rfl, by simp [RdvGhost.moveAt], ?_,
    fun r' e => ?_, fun j hf => ?_⟩
  · exact hmo.moveAt hth hget rfl (rdv?_setRdv_of ho hor)
      (fun o₁ h₁ => (mem_setRdv (k := k) (o := o') h₁).imp id fun e => e.trans hor)
      (setRdv_ids k o') hp ho hmok' (fun _ _ e => e) (fun sg e => by cases e)
      (fun r'' n'' w'' e => by rw [hst] at e; cases e)
      (fun r'' n'' w'' => ⟨fun e => (by cases e), fun ⟨_, _, e, _⟩ => (by cases e)⟩)
      (fun _ _ e => by cases e) ⟨fun _ e => (by cases e), fun _ _ e => (by cases e)⟩
  · rw [view_moveAt_own (v := none) hp (fun sg e => by cases e)]
    exact rdvsHeld_moveAt hmo.ids_nodup hr hp hfull (sep_mono hheld)
  · funext r'
    simp only [RdvGhost.moveAt]
    by_cases er : r' = r
    · rw [ite_eq_left er, er]
    · rw [ite_eq_right er]
  · simp only [RdvGhost.moveAt]
    rw [ite_eq_right e, ite_eq_right e, ite_eq_right e]; exact ⟨rfl, rfl, rfl⟩
  · simp only [RdvGhost.moveAt, ite_true]; exact hkeep j hf

/-- A quit answered (`rdvGhost_step_quit`). -/
private theorem rdv_step_quit
    {Inv : Tid → X → RdvV X Blk Loc Cell Info → C → SAssn Blk Loc Cell Info σ E}
    {Wt : Tid → X → RdvV X Blk Loc Cell Info → Wait μ C R → SAssn Blk Loc Cell Info σ E}
    {g : RdvG X Blk Loc Cell Info} {k : Cfg σ μ E C R} {i r : Tid} {th : Thr σ μ E C R}
    {kd : DropKind} {c : C} {o o' : Rdv} (hok : RdvOkAll g k jn) (hth : k.get i = some th)
    (hst : th.status = .blocked (.bar (.rdv (.quit r kd c)))) (ho : k.rdv? r = some o)
    (hq : o.quit i = .ok o') {x : X} {os : Orc} {s : σ} {h : List E}
    {a : Res Blk Loc Cell Info}
    (ha : (rdvRequestAssn Inv Wt i x (g.1.perms i, g.2.1.view i, g.2.2 i) (.rdv (.quit r kd c))
      os s h ∗ rdvsHeld g.2.1) a) :
    ∃ rg' : RdvGhost Blk Loc Cell Info,
      RdvOkAll (g.1, rg', g.2.2) ((k.setRdv o').unblock i th c) jn ∧
      (∀ u, u ≠ i → rg'.view u = g.2.1.view u) ∧
      (Inv i x (g.1.perms i, rg'.view i, g.2.2 i) c os s h ∗ rdvsHeld rg') a := by
  obtain ⟨rg', -, -, h1, h2, h3, -⟩ := rdvGhost_step_quit (Wt := Wt) hok hth hst ho hq ha
  exact ⟨rg', h1, h2, h3⟩

/-! ## The rendezvous's moves -/

/-- **The rendezvous's moves**: the answer to thread `i`'s rendezvous request keeps the agreement,
at a ghost state that keeps the indices and the others' views; the thread's request assertion
beside what the rendezvous hold becomes its assertion at its new status beside what they hold
after. -/
theorem rdvGhost_bar_step
    {Inv : Tid → X → RdvV X Blk Loc Cell Info → C → SAssn Blk Loc Cell Info σ E}
    {Post : Tid → X → R → SAssn Blk Loc Cell Info σ E}
    {Wt : Tid → X → RdvV X Blk Loc Cell Info → Wait μ C R → SAssn Blk Loc Cell Info σ E}
    (hob : rdvObligation Inv Wt) {g : RdvG X Blk Loc Cell Info} {k k' : Cfg σ μ E C R}
    {i : Tid} {th : Thr σ μ E C R} {r : BarReq C} {l : List (Ev E M)}
    (hok : RdvOkAll g k jn) (_hjd : JoinedDone k) (_hids : k.IdsOk) (hth : k.get i = some th)
    (hst : th.status = .blocked (.bar r))
    (hb : k.barMove (ε := ε) (M := M) i th r = some (.ret l (.ok (), k')))
    {th' : Thr σ μ E C R} (hth' : k'.get i = some th') {x : X} {os : Orc} {s : σ} {h : List E}
    {a : Res Blk Loc Cell Info}
    (ha : (rdvRequestAssn Inv Wt i x (g.1.perms i, g.2.1.view i, g.2.2 i) r os s h ∗
      rdvsHeld g.2.1) a) :
    ∃ g' : RdvG X Blk Loc Cell Info, RdvOkAll g' k' jn ∧ g'.1.ix = g.1.ix ∧
      (∀ j, j ≠ i →
        (g'.1.perms j, g'.2.1.view j, g'.2.2 j) = (g.1.perms j, g.2.1.view j, g.2.2 j)) ∧
      (stOf (fun (v : RdvV X Blk Loc Cell Info) t xt => v.1 t = some xt)
          (fun (v : RdvV X Blk Loc Cell Info) t => (v.1.erase t, v.2.1, v.2.2)) rdvRequestAssn Inv
          Post Wt i x (g'.1.perms i, g'.2.1.view i, g'.2.2 i) th'.status os s h ∗
        rdvsHeld g'.2.1) a := by
  cases r with
  | rdv q =>
    cases q with
    | new st f eo =>
      simp only [Cfg.barMove, Cfg.rdvMove, Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at hb
      obtain ⟨-, -, rfl⟩ := hb
      have hg : ∀ t, (k.createRdv i th st (f th.next) eo).get t = if t = i then
          some { th with kids := th.kids + 1, status := .run (f th.next) } else k.get t :=
        Cfg.get_upd_of (k := k) hth rfl
      rw [hg, ite_eq_left rfl] at hth'
      cases hth'
      obtain ⟨g', h1, h2, h3, h4⟩ := rdv_step_new hok hth hst ha
      exact ⟨g', h1, by rw [h2], h3, h4⟩
    | meet r key ms val kd f =>
      simp only [Cfg.barMove, Cfg.rdvMove] at hb
      cases ho : k.rdv? r with
      | none => simp [ho] at hb
      | some o =>
        simp only [ho] at hb
        cases hm : o.meet i key ms val with
        | error why => simp [hm] at hb
        | ok res =>
          obtain ⟨o', n⟩ := res
          simp only [hm, Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at hb
          obtain ⟨-, -, rfl⟩ := hb
          rw [Cfg.get_upd_status (k := k.setRdv o') hth, ite_eq_left rfl] at hth'
          cases hth'
          obtain ⟨rg', h1, h2, h3⟩ := rdv_step_meet hok hth hst ho hm ha
          exact ⟨(g.1, rg', g.2.2), h1, rfl, fun j hj => by rw [h2 j hj], h3⟩
    | gathered r n val f =>
      simp only [Cfg.barMove, Cfg.rdvMove] at hb
      cases ho : k.rdv? r with
      | none => simp [ho] at hb
      | some o =>
        simp only [ho] at hb
        cases hres : o.result n with
        | some gr =>
          simp only [hres, Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at hb
          obtain ⟨-, -, rfl⟩ := hb
          rw [Cfg.get_unblock k _ hth, ite_eq_left rfl] at hth'
          cases hth'
          obtain ⟨rg', h1, h2, h3⟩ := rdv_step_gathered hob hok hth hst ho hres ha
          exact ⟨(g.1, rg', g.2.2), h1, rfl, fun j hj => by rw [h2 j hj], h3⟩
        | none =>
          simp only [hres] at hb
          split at hb
          · simp at hb
          · cases hb
    | quit r kd c =>
      simp only [Cfg.barMove, Cfg.rdvMove] at hb
      cases ho : k.rdv? r with
      | none => simp [ho] at hb
      | some o =>
        simp only [ho] at hb
        cases hq : o.quit i with
        | error why => simp [hq] at hb
        | ok o' =>
          simp only [hq, Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at hb
          obtain ⟨-, -, rfl⟩ := hb
          have hg : ∀ t, ((k.setRdv o').unblock i th c).get t = if t = i then
              some { th with status := .run c } else k.get t :=
            Cfg.get_upd_status (k := k.setRdv o') hth _
          rw [hg, ite_eq_left rfl] at hth'
          cases hth'
          obtain ⟨rg', h1, h2, h3⟩ := rdv_step_quit hok hth hst ho hq ha
          exact ⟨(g.1, rg', g.2.2), h1, rfl, fun j hj => by rw [h2 j hj], h3⟩
  | _ => obtain ⟨-, -, -, ⟨⟩, -⟩ := ha

/-- **The rendezvous's moves keep `Cfg.NoPhaseWait`**: from a request assertion, the request is a
rendezvous's, and its answer changes only the requesting thread's status, to a running one or a
wait for a meeting. -/
theorem rdvGhost_noPhase_bar
    {Inv : Tid → X → RdvV X Blk Loc Cell Info → C → SAssn Blk Loc Cell Info σ E}
    {Wt : Tid → X → RdvV X Blk Loc Cell Info → Wait μ C R → SAssn Blk Loc Cell Info σ E}
    {k k' : Cfg σ μ E C R} {i : Tid} {th : Thr σ μ E C R} {r : BarReq C} {l : List (Ev E M)}
    {x : X} {v : RdvV X Blk Loc Cell Info} {os : Orc} {s : σ} {h : List E}
    (hph : k.NoPhaseWait) (hth : k.get i = some th)
    (hb : k.barMove (ε := ε) (M := M) i th r = some (.ret l (.ok (), k')))
    (ha : ∃ a, rdvRequestAssn Inv Wt i x v r os s h a) : k'.NoPhaseWait := by
  cases r with
  | rdv q =>
    cases q with
    | new st f eo =>
      simp only [Cfg.barMove, Cfg.rdvMove, Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at hb
      obtain ⟨-, -, rfl⟩ := hb
      have hg : ∀ t, (k.createRdv i th st (f th.next) eo).get t = if t = i then
          some { th with kids := th.kids + 1, status := .run (f th.next) } else k.get t :=
        Cfg.get_upd_of (k := k) hth rfl
      exact hph.upd hg rfl
    | meet r key ms val kd f =>
      simp only [Cfg.barMove, Cfg.rdvMove] at hb
      cases ho : k.rdv? r with
      | none => simp [ho] at hb
      | some o =>
        simp only [ho] at hb
        cases hm : o.meet i key ms val with
        | error why => simp [hm] at hb
        | ok res =>
          obtain ⟨o', n⟩ := res
          simp only [hm, Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at hb
          obtain ⟨-, -, rfl⟩ := hb
          exact hph.upd (Cfg.get_upd_status (k := k.setRdv o') hth _) rfl
    | gathered r n val f =>
      simp only [Cfg.barMove, Cfg.rdvMove] at hb
      cases ho : k.rdv? r with
      | none => simp [ho] at hb
      | some o =>
        simp only [ho] at hb
        cases hres : o.result n with
        | some gr =>
          simp only [hres, Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at hb
          obtain ⟨-, -, rfl⟩ := hb
          exact hph.upd (Cfg.get_unblock k _ hth) rfl
        | none =>
          simp only [hres] at hb
          split at hb
          · simp at hb
          · cases hb
    | quit r kd c =>
      simp only [Cfg.barMove, Cfg.rdvMove] at hb
      cases ho : k.rdv? r with
      | none => simp [ho] at hb
      | some o =>
        simp only [ho] at hb
        cases hq : o.quit i with
        | error why => simp [hq] at hb
        | ok o' =>
          simp only [hq, Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at hb
          obtain ⟨-, -, rfl⟩ := hb
          have hg : ∀ t, ((k.setRdv o').unblock i th c).get t = if t = i then
              some { th with status := .run c } else k.get t :=
            Cfg.get_upd_status (k := k.setRdv o') hth _
          exact hph.upd hg rfl
  | _ => obtain ⟨a, ⟨⟩⟩ := ha

/-- **No rendezvous fault from a request assertion, given that a wait for a meeting without result
meets no stuck pool** (`hns`). A barrier request has the assertion `False`; a creation never
faults; an arrival or a quit holds its own slot of a rendezvous that exists, idle, and the object
accepts it (`MeetOk.meet`, `MeetOk.quit`); a wait at a strict rendezvous for a meeting without
result faults only in a stuck pool, which `hns` excludes. -/
theorem rdvGhost_bar_fault_of
    {Inv : Tid → X → RdvV X Blk Loc Cell Info → C → SAssn Blk Loc Cell Info σ E}
    {Wt : Tid → X → RdvV X Blk Loc Cell Info → Wait μ C R → SAssn Blk Loc Cell Info σ E}
    {g : RdvG X Blk Loc Cell Info} {k k' : Cfg σ μ E C R} {i : Tid} {th : Thr σ μ E C R}
    {r : BarReq C} {l : List (Ev E M)} {b : Tid} {why : BarFail} {os : Orc} {s : σ} {h : List E}
    (hmo : MeetsOk g.2.1 k jn)
    (hns : ∀ (u r : Tid) (n : Nat) (v : List Nat) (o : Rdv), k.rdvWait u = some (r, n, v) →
      k.rdv? r = some o → o.result n = none → k.stuck = false)
    (hth : k.get i = some th) (hst : th.status = .blocked (.bar r))
    (ha : ∃ a, rdvRequestAssn Inv Wt i (g.1.ix i) (g.1.perms i, g.2.1.view i, g.2.2 i) r os s h a)
    (hb : k.barMove (ε := ε) (M := M) i th r = some (.ret l (.error (.bar b why), k'))) :
    False := by
  cases r with
  | rdv q =>
    cases q with
    | new st f eo => simp [Cfg.barMove, Cfg.rdvMove] at hb
    | meet r key ms val kd f =>
      obtain ⟨a, π, p, j, hv, hpj, hj, hij, hskip, rfl, rfl, -, -⟩ := ha
      obtain ⟨hp, hs⟩ := own_idle hmo hth (by rw [hst]; rfl) hv
      obtain ⟨o, ho, hmok⟩ := hmo.object r π hp
      obtain ⟨o', n, _, _, _, hm, -⟩ := hmok.meet val hs hpj hj hij hskip
      simp [Cfg.barMove, Cfg.rdvMove, ho, hm] at hb
    | gathered r n val f =>
      simp only [Cfg.barMove, Cfg.rdvMove] at hb
      cases ho : k.rdv? r with
      | none => simp [ho] at hb
      | some o =>
        simp only [ho] at hb
        cases hres : o.result n with
        | some gr => simp [hres] at hb
        | none =>
          simp only [hres] at hb
          split at hb
          · rename_i hstk
            simp only [Bool.and_eq_true] at hstk
            have hw : k.rdvWait i = some (r, n, val) := by
              simp [Cfg.rdvWait, hth, hst, Status.rdvWait]
            have := hns i r n val o hw ho hres
            rw [hstk.2] at this; cases this
          · cases hb
    | quit r kd c =>
      obtain ⟨a, π, p, hv, hna, -⟩ := ha
      obtain ⟨hp, hs⟩ := own_idle hmo hth (by rw [hst]; rfl) hv
      obtain ⟨o, ho, hmok⟩ := hmo.object r π hp
      obtain ⟨o', -, -, hq, -⟩ := hmok.quit hs hna
      simp [Cfg.barMove, Cfg.rdvMove, ho, hq] at hb
  | _ => obtain ⟨a, ⟨⟩⟩ := ha

/-- **No rendezvous fault from a request assertion** at the meeting rule's component, where no
thread waits for a barrier's phase: `rdvGhost_bar_fault_of`, a stuck pool at a meeting being
excluded by `MeetsOk.no_stuck`, a holder blocked on a join `jn` admits counting as one that can move
(`hjn`). Provisional: the parameter `jn` and the premise `hjn` (CONTRIBUTING, "Stability tiers");
the default needs neither. -/
theorem rdvGhost_bar_fault
    {Inv : Tid → X → RdvV X Blk Loc Cell Info → C → SAssn Blk Loc Cell Info σ E}
    {Wt : Tid → X → RdvV X Blk Loc Cell Info → Wait μ C R → SAssn Blk Loc Cell Info σ E}
    {g : RdvG X Blk Loc Cell Info} {k k' : Cfg σ μ E C R} {i : Tid} {th : Thr σ μ E C R}
    {r : BarReq C} {l : List (Ev E M)} {b : Tid} {why : BarFail} {os : Orc} {s : σ} {h : List E}
    (hok : RdvOkAll g k jn) (hph : k.NoPhaseWait) (_hjd : JoinedDone k) (_hids : k.IdsOk)
    (hth : k.get i = some th) (hst : th.status = .blocked (.bar r))
    (ha : ∃ a, rdvRequestAssn Inv Wt i (g.1.ix i) (g.1.perms i, g.2.1.view i, g.2.2 i) r os s h a)
    (hb : k.barMove (ε := ε) (M := M) i th r = some (.ret l (.error (.bar b why), k')))
    (hjn : k.JoinsLive jn := by exact Cfg.joinsLive_none _) :
    False :=
  rdvGhost_bar_fault_of hok.2.1 (fun _ _ _ _ _ hw ho hres => hok.2.1.no_stuck hph hw ho hres hjn)
    hth hst ha hb

end FVM.Concurrency
