import FVM.Libraries.Concurrency.PoolLogic.RdvRule.Object

/-!
# The meeting rule's component: the pool's moves other than the rendezvous's own

The meeting rule's ghost component keeps the join permissions, the rendezvous's ghost state and
each thread's count of creations (`RdvG`). Its agreement with a configuration (`RdvOkAll`): the
join permissions as `HoldOk` says, the rendezvous as `MeetsOk` says, and the counts as the threads'
(`KidsOk`). This file shows that every move of the pool other than a rendezvous request keeps it: a
step that does not spawn (ending as `RdvEndCore` allows), a spawn (passing permissions and slots,
`RdvGhost.give`), a join, a wake-up on a condition and a detach; and the views and resources after
a spawn. Each of these moves also keeps `Cfg.NoPhaseWait`, the part of the component's invariant
beside `RdvOkAll` (`rdvGhost_noPhase_step` and the like): a step never ends at a barrier request,
and the others resume threads or add running ones.
-/

namespace FVM.Concurrency

open FVM FVM.Memory MProp

variable {μ Blk Loc Cell Info Γ : Type} {Op : Type → Type} {Err : Type}
  [MemModel μ Blk Loc Cell Info Γ Op Err] {σ ε E C R M X : Type}

/-- **The count of creations agrees**: the ghost count of each thread is its `Thr.kids`. -/
def KidsOk (kd : Tid → Nat) (k : Cfg σ μ E C R) : Prop :=
  ∀ t th, k.get t = some th → kd t = th.kids

/-- The meeting rule's ghost state: join permissions, the rendezvous's, the counts of creations. -/
abbrev RdvG (X Blk Loc Cell Info : Type) := Ghost X × RdvGhost Blk Loc Cell Info × (Tid → Nat)

/-- **The meeting rule's component agrees with a configuration**, a holder of a slot with a
meeting ahead blocked only on the joins `jn` admits (none by default, `MeetsOk`). Provisional: the
parameter `jn`. -/
def RdvOkAll (g : RdvG X Blk Loc Cell Info) (k : Cfg σ μ E C R)
    (jn : Tid → Tid → Prop := fun _ _ => False) : Prop :=
  HoldOk g.1 k ∧ MeetsOk g.2.1 k jn ∧ KidsOk g.2.2 k

variable {jn : Tid → Tid → Prop}

/-- The counts after thread `i` spawned `n`: `i`'s moves on, `n` starts at `0`. -/
def kidsSpawn (kd : Tid → Nat) (i n : Tid) : Tid → Nat :=
  fun t => if t = i then kd i + 1 else if t = n then 0 else kd t

/-- The counts after thread `i` created an object: `i`'s moves on. -/
def kidsBump (kd : Tid → Nat) (i : Tid) : Tid → Nat :=
  fun t => if t = i then kd i + 1 else kd t

/-! ## Helpers: the ghost state's slots after a spawn -/

section Helpers

@[simp] private theorem give_protocol (rg : RdvGhost Blk Loc Cell Info) (n : Tid)
    (W : RdvView Blk Loc Cell Info) : (rg.give n W).protocol = rg.protocol := rfl

@[simp] private theorem give_ids (rg : RdvGhost Blk Loc Cell Info) (n : Tid)
    (W : RdvView Blk Loc Cell Info) : (rg.give n W).ids = rg.ids := rfl

@[simp] private theorem give_fin (rg : RdvGhost Blk Loc Cell Info) (n : Tid)
    (W : RdvView Blk Loc Cell Info) : (rg.give n W).fin = rg.fin := rfl

@[simp] private theorem give_gat (rg : RdvGhost Blk Loc Cell Info) (n : Tid)
    (W : RdvView Blk Loc Cell Info) : (rg.give n W).gat = rg.gat := rfl

@[simp] private theorem give_num (rg : RdvGhost Blk Loc Cell Info) (n : Tid)
    (W : RdvView Blk Loc Cell Info) : (rg.give n W).num = rg.num := rfl

private theorem map_give_shape (n : Tid) (sg : Option RSlot) :
    (sg.map (RSlot.give n)).map RSlot.shape = sg.map RSlot.shape := by
  cases sg <;> simp

/-- A slot a spawn passes keeps its shape. -/
private theorem give_shape_eq (rg : RdvGhost Blk Loc Cell Info) (n : Tid)
    (W : RdvView Blk Loc Cell Info) (r t : Tid) :
    ((rg.give n W).slot r t).map RSlot.shape = (rg.slot r t).map RSlot.shape := by
  simp only [RdvGhost.give]
  split
  · exact map_give_shape n _
  · rfl

private theorem give_slot_of_none {rg : RdvGhost Blk Loc Cell Info} {n : Tid}
    {W : RdvView Blk Loc Cell Info} {r t : Tid} (hy : W r t = none) :
    (rg.give n W).slot r t = rg.slot r t := by
  simp [RdvGhost.give, hy]

private theorem view_of {rg : RdvGhost Blk Loc Cell Info} {u r t : Tid}
    {π : RdvProtocol Blk Loc Cell Info} {sg : RSlot} (hp : rg.protocol r = some π)
    (hs : rg.slot r t = some sg) :
    rg.view u r t = if sg.who t = u then some (π, sg.pos) else none := by
  simp only [RdvGhost.view, hp, hs]

private theorem view_eq_some {rg : RdvGhost Blk Loc Cell Info} {u r t : Tid}
    {y : RdvProtocol Blk Loc Cell Info × Nat} (h : rg.view u r t = some y) :
    ∃ π sg, rg.protocol r = some π ∧ rg.slot r t = some sg ∧ sg.who t = u ∧ y = (π, sg.pos) := by
  cases hp : rg.protocol r with
  | none => simp [RdvGhost.view, hp] at h
  | some π =>
    cases hs : rg.slot r t with
    | none => simp [RdvGhost.view, hp, hs] at h
    | some sg =>
      rw [view_of hp hs] at h
      split at h
      · rename_i hw; cases h; exact ⟨π, sg, rfl, rfl, hw, rfl⟩
      · cases h

private theorem view_give_of_none {rg : RdvGhost Blk Loc Cell Info} {n u : Tid}
    {W : RdvView Blk Loc Cell Info} {r t : Tid} (hy : W r t = none) :
    (rg.give n W).view u r t = rg.view u r t := by
  simp [RdvGhost.view, RdvGhost.give, hy]

end Helpers

/-! ## The rendezvous's agreement across moves -/

section Frame

private theorem Cfg.rdv?_of_rdvs {k k' : Cfg σ μ E C R} (h : k'.rdvs = k.rdvs) (r : Tid) :
    k'.rdv? r = k.rdv? r := by
  simp [Cfg.rdv?, h]

/-- **A move that touches no rendezvous and no slot** keeps `MeetsOk`: the rendezvous stay, the
threads too, the counts of creations do not decrease, nobody starts or stops waiting for a meeting,
and a holder of a slot with a meeting ahead is still neither finished nor waiting for a
join. -/
theorem MeetsOk.frame {rg : RdvGhost Blk Loc Cell Info} {k k' : Cfg σ μ E C R}
    (h : MeetsOk rg k jn) (hrdvs : k'.rdvs = k.rdvs) (hhas : ∀ t, k.has t = true → k'.has t = true)
    (hkids : ∀ t, k.kidsOf t ≤ k'.kidsOf t) (hwait : ∀ t, k'.rdvWait t = k.rdvWait t)
    (hact : ∀ r t h p π, rg.protocol r = some π → rg.slot r t = some (.idle h p) → π.ahead t p →
      ∃ th, k'.get h = some th ∧ (∀ v, th.status ≠ .done v) ∧
        ∀ u f, th.status = .blocked (.join u f) → jn h u) :
    MeetsOk rg k' jn := by
  refine ⟨h.ids, h.ids_nodup, fun r π hr => ?_, h.slot_protocol, by rw [hrdvs]; exact h.nodup,
    fun o ho => ?_, fun r t sg hs => hhas _ (h.has r t sg hs),
    fun t r n v hw => h.waits t r n v (by rw [← hwait]; exact hw),
    fun r t j v hs => by simp only [hwait]; exact h.slot_waits r t j v hs, h.level, hact⟩
  · rw [Cfg.rdv?_of_rdvs hrdvs]; exact h.object r π hr
  · obtain ⟨t, j, hj, hid⟩ := h.made o (by rw [← hrdvs]; exact ho)
    exact ⟨t, j, Nat.lt_of_lt_of_le hj (hkids t), hid⟩

/-- The slots a spawn passes from a thread that waits for no meeting are idle slots of it. -/
private theorem give_idle {rg : RdvGhost Blk Loc Cell Info} {k : Cfg σ μ E C R} {i n : Tid}
    {W : RdvView Blk Loc Cell Info} (h : MeetsOk rg k jn) (hW : W.Sub (rg.view i))
    (hiw : k.rdvWait i = none) {r t : Tid} {y : RdvProtocol Blk Loc Cell Info × Nat}
    (hy : W r t = some y) :
    ∃ π p, rg.protocol r = some π ∧ rg.slot r t = some (.idle i p) ∧
      (rg.give n W).slot r t = some (.idle n p) ∧ y = (π, p) := by
  obtain ⟨π, sg, hp, hs, hw, rfl⟩ := view_eq_some (hW r t y hy)
  cases sg with
  | idle h' p =>
    simp only [RSlot.who] at hw; subst hw
    exact ⟨π, p, hp, hs, by simp [RdvGhost.give, hy, hs, RSlot.give], rfl⟩
  | wait j v =>
    simp only [RSlot.who] at hw; subst hw
    obtain ⟨m, -, hm⟩ := h.slot_waits r t j v hs
    rw [hiw] at hm; cases hm

/-- **A spawn that passes slots** to the fresh child `n` keeps `MeetsOk`: the slots passed are idle
slots of the parent, which waits for no meeting, and the child waits for none either. -/
theorem MeetsOk.give {rg : RdvGhost Blk Loc Cell Info} {k k' : Cfg σ μ E C R} {i n : Tid}
    {W : RdvView Blk Loc Cell Info} (h : MeetsOk rg k jn) (hrdvs : k'.rdvs = k.rdvs)
    (hhas : ∀ t, k.has t = true → k'.has t = true) (hkids : ∀ t, k.kidsOf t ≤ k'.kidsOf t)
    (hwait : ∀ t, k'.rdvWait t = k.rdvWait t)
    (hW : W.Sub (rg.view i)) (hiw : k.rdvWait i = none) (hn : k.get n = none)
    (hn' : k'.has n = true)
    (hact : ∀ r t h p π, rg.protocol r = some π → (rg.give n W).slot r t = some (.idle h p) →
      π.ahead t p → ∃ th, k'.get h = some th ∧ (∀ v, th.status ≠ .done v) ∧
        ∀ u f, th.status = .blocked (.join u f) → jn h u) :
    MeetsOk (rg.give n W) k' jn := by
  have hnw : k.rdvWait n = none := by simp [Cfg.rdvWait, hn]
  have hsl : ∀ r t, (rg.give n W).slot r t = rg.slot r t ∨
      ∃ p, rg.slot r t = some (.idle i p) ∧ (rg.give n W).slot r t = some (.idle n p) := by
    intro r t
    cases hy : W r t with
    | none => exact .inl (give_slot_of_none hy)
    | some y =>
      obtain ⟨π, p, -, hs, hs', -⟩ := give_idle (n := n) h hW hiw hy
      exact .inr ⟨p, hs, hs'⟩
  have hwt : ∀ r t j v, (rg.give n W).slot r t = some (.wait j v) →
      rg.slot r t = some (.wait j v) :=
    fun r t j v hs => by
      rcases hsl r t with e | ⟨p, -, e⟩ <;> rw [e] at hs
      · exact hs
      · cases hs
  refine ⟨h.ids, h.ids_nodup, fun r π hr => ?_, fun r t sg hs => ?_,
    by rw [hrdvs]; exact h.nodup, fun o ho => ?_, fun r t sg hs => ?_, fun t r m v hw => ?_,
    fun r t j v hs => ?_, fun r t j v π r' t' p π' hs hr hs' hr' => ?_, hact⟩
  · obtain ⟨o, ho, hok⟩ := h.object r π hr
    exact ⟨o, by rw [Cfg.rdv?_of_rdvs hrdvs]; exact ho,
      hok.congr fun t => give_shape_eq rg n W r t⟩
  · rcases hsl r t with e | ⟨p, e₀, e⟩
    · rw [e] at hs; exact h.slot_protocol r t sg hs
    · exact h.slot_protocol r t _ e₀
  · obtain ⟨t, j, hj, hid⟩ := h.made o (by rw [← hrdvs]; exact ho)
    exact ⟨t, j, Nat.lt_of_lt_of_le hj (hkids t), hid⟩
  · rcases hsl r t with e | ⟨p, -, e⟩
    · rw [e] at hs; exact hhas _ (h.has r t sg hs)
    · rw [e] at hs; cases hs; exact hn'
  · obtain ⟨j, hs, hm⟩ := h.waits t r m v (by rw [← hwait]; exact hw)
    refine ⟨j, ?_, hm⟩
    rcases hsl r t with e | ⟨p, e₀, -⟩
    · rw [e]; exact hs
    · rw [hs] at e₀; cases e₀
  · obtain ⟨m, hm, hw⟩ := h.slot_waits r t j v (hwt r t j v hs)
    exact ⟨m, hm, by rw [hwait]; exact hw⟩
  · rcases hsl r' t' with e | ⟨p', -, e⟩
    · rw [e] at hs'; exact h.level r t j v π r' t' p π' (hwt r t j v hs) hr hs' hr'
    · rw [e] at hs'; cases hs'
      obtain ⟨m, -, hm⟩ := h.slot_waits r n j v (hwt r n j v hs)
      rw [hnw] at hm; cases hm

/-- A move that keeps every thread's count of creations, changes no thread's status other than
by resuming threads that waited for no meeting, and keeps the rendezvous keeps `MeetsOk` and
`KidsOk`. -/
private theorem rdvOk_resume {rg : RdvGhost Blk Loc Cell Info} {kd : Tid → Nat}
    {k k' : Cfg σ μ E C R} (hmo : MeetsOk rg k jn) (hkd : KidsOk kd k) (hrdvs : k'.rdvs = k.rdvs)
    (hget : ∀ t, k'.get t = k.get t ∨ ∃ th th', k.get t = some th ∧ k'.get t = some th' ∧
      th'.kids = th.kids ∧ (th'.status = th.status ∨
        (∃ c, th'.status = .run c) ∧ th.status.rdvWait = none)) :
    MeetsOk rg k' jn ∧ KidsOk kd k' := by
  have hhas : ∀ t, k.has t = true → k'.has t = true := fun t ht => by
    rcases hget t with e | ⟨th, th', -, e, -⟩
    · unfold Cfg.has; rw [e]; exact ht
    · unfold Cfg.has; rw [e]; rfl
  refine ⟨hmo.frame hrdvs hhas (fun t => ?_) (fun t => ?_)
    fun r t h p π hp hs ha => ?_, fun t th' ht => ?_⟩
  · rcases hget t with e | ⟨th, th', e₀, e, hk, -⟩
    · exact Nat.le_of_eq (by unfold Cfg.kidsOf; rw [e])
    · exact Nat.le_of_eq (by unfold Cfg.kidsOf; rw [e, e₀]; simp [hk])
  · rcases hget t with e | ⟨th, th', e₀, e, -, hs⟩
    · unfold Cfg.rdvWait; rw [e]
    · unfold Cfg.rdvWait; rw [e, e₀]
      show th'.status.rdvWait = th.status.rdvWait
      rcases hs with hs | ⟨⟨c, hc⟩, hw⟩
      · rw [hs]
      · rw [hc, hw]; rfl
  · obtain ⟨th₀, h₀, hd, hj⟩ := hmo.active r t h p π hp hs ha
    rcases hget h with e | ⟨th, th', e₀, e, -, hst⟩
    · exact ⟨th₀, by rw [e, h₀], hd, hj⟩
    · rw [h₀] at e₀; cases e₀
      rcases hst with hst | ⟨⟨c, hc⟩, -⟩
      · exact ⟨th', e, (by rw [hst]; exact hd), (by rw [hst]; exact hj)⟩
      · exact ⟨th', e, (fun _ h' => by rw [hc] at h'; cases h'),
          (fun _ _ h' => by rw [hc] at h'; cases h')⟩
  · rcases hget t with e | ⟨th, th'', e₀, e, hk, -⟩
    · rw [e] at ht; exact hkd t th' ht
    · rw [e] at ht; cases ht; rw [hk]; exact hkd t th e₀

/-- What a step's end that `RdvEndCore` allows, and that spawns nothing, leads to: no wait for a
meeting, and no finish nor join while a slot has a meeting ahead. -/
private theorem endOk_facts {V : RdvView Blk Loc Cell Info} {nx : Next σ μ C R} {n : Tid}
    (hch : nx.child (E := E) n = []) (hend : RdvEndCore V nx) :
    (∀ m, nx.kids m = m) ∧ (nx.status n).rdvWait = none ∧
      ((∃ r t π p, V r t = some (π, p) ∧ π.ahead t p) →
        (∀ v, nx.status n ≠ .done v) ∧ ∀ u f, nx.status n ≠ .blocked (.join u f)) := by
  cases nx with
  | spawn => simp [Next.child] at hch
  | cont c =>
    exact ⟨fun _ => rfl, rfl, fun _ => ⟨(fun _ h => by cases h), (fun _ _ h => by cases h)⟩⟩
  | done v =>
    have hI : V.Idle := hend
    exact ⟨fun _ => rfl, rfl, fun ⟨r, t, π, p, hv, ha⟩ => absurd ha (hI r t π p hv)⟩
  | block w =>
    cases w with
    | join u f =>
      have hI : V.Idle := hend
      exact ⟨fun _ => rfl, rfl, fun ⟨r, t, π, p, hv, ha⟩ => absurd ha (hI r t π p hv)⟩
    | bar q =>
      cases q with
      | rdv q =>
        cases q with
        | gathered => exact (hend : False).elim
        | _ =>
          exact ⟨fun _ => rfl, rfl, fun _ => ⟨(fun _ h => by cases h), (fun _ _ h => by cases h)⟩⟩
      | _ =>
        exact ⟨fun _ => rfl, rfl, fun _ => ⟨(fun _ h => by cases h), (fun _ _ h => by cases h)⟩⟩
    | _ =>
      exact ⟨fun _ => rfl, rfl, fun _ => ⟨(fun _ h => by cases h), (fun _ _ h => by cases h)⟩⟩

/-- A step's end that `RdvEndOk` allows, and that spawns nothing, waits for no phase: it makes no
barrier request. -/
private theorem endOk_barWait {V : RdvView Blk Loc Cell Info} {nx : Next σ μ C R} {n : Tid}
    (hch : nx.child (E := E) n = []) (hend : RdvEndOk V nx) : (nx.status n).barWait = none := by
  cases nx with
  | spawn => simp [Next.child] at hch
  | block w =>
    cases w with
    | bar q =>
      cases q with
      | rdv => rfl
      | _ => exact (hend : False).elim
    | _ => rfl
  | _ => rfl

end Frame

variable {p : Prog σ μ ε E C R M}

/-- The threads after a step that spawns nothing: only the stepping thread's entry changes. -/
private theorem get_after_noChild (p : Prog σ μ ε E C R M) {k : Cfg σ μ E C R} {i : Tid}
    {th : Thr σ μ E C R} {l : List E} {nx : Next σ μ C R} {s' : σ} (hth : k.get i = some th)
    (hch : nx.child (E := E) th.next = []) (t : Tid) :
    (k.after p i th l s' nx).get t = if t = i then
      some { th with kids := nx.kids th.kids, st := s', hist := th.hist ++ l,
                     status := nx.status th.next } else k.get t := by
  rw [Cfg.get_after p k hth]
  split
  · rfl
  · rw [hch]; cases k.get t <;> rfl

/-- The threads after a spawn: the parent's entry changes, the child is new and running. -/
private theorem get_after_spawn (p : Prog σ μ ε E C R M) {k : Cfg σ μ E C R} {i : Tid}
    {th : Thr σ μ E C R} {l : List E} {c₀ : C} {s₀ : σ} {f : Tid → C} {s' : σ} {kd : DropKind}
    (hids : k.IdsOk) (hth : k.get i = some th) :
    (k.after p i th l s' (.spawn c₀ s₀ f kd)).get th.next =
        some { id := th.next, st := s₀, status := .run c₀ } ∧
      ∀ t, t ≠ th.next → (k.after p i th l s' (.spawn c₀ s₀ f kd)).get t =
        if t = i then some { th with kids := th.kids + 1, st := s', hist := th.hist ++ l,
                                     status := .run (f th.next) } else k.get t := by
  have hfresh : k.get th.next = none := hids.fresh (Cfg.get_mem hth)
  have hni : th.next ≠ i := by rw [← Cfg.get_id hth]; exact Tid.child_ne_self _ _
  refine ⟨?_, fun t htn => ?_⟩
  · rw [Cfg.get_after p k hth, ite_eq_right hni, hfresh]
    simp [Next.child]
  · rw [Cfg.get_after p k hth]
    split
    · rfl
    · cases e : k.get t with
      | some u => rfl
      | none =>
        simp only [Option.none_or]
        cases e' : List.find? (fun x => x.id == t) (Next.child (E := E) th.next
          (Next.spawn c₀ s₀ f kd)) with
        | none => rfl
        | some u => exact absurd (Next.find?_child e').1 htn

/-- **The spawned id is fresh and named by the count**: no permission for it, and it is
`i.child kids`. -/
theorem rdvGhost_fresh {g : RdvG X Blk Loc Cell Info} {k : Cfg σ μ E C R} {i : Tid}
    {th : Thr σ μ E C R} (hok : RdvOkAll g k jn) (hth : k.get i = some th)
    (hn : k.get th.next = none) : g.1.perms i th.next = none ∧ th.next = i.child (g.2.2 i) := by
  obtain ⟨hho, -, hkd⟩ := hok
  refine ⟨by simp [Ghost.perms, hho.hold_none hn], ?_⟩
  show th.id.child th.kids = i.child (g.2.2 i)
  rw [Cfg.get_id hth, hkd i th hth]

/-- **A step that does not spawn, by the status it leads to**, keeps the agreement: the step keeps
the count of creations, leads to no wait for a meeting and, when the thread holds a slot with a
meeting ahead, to neither a finish nor a join but one `jn` admits (`hend`). The common part of
`rdvGhost_ok_step` and `rdvGhost_ok_step_join`. Provisional. -/
theorem rdvGhost_ok_step_of (p : Prog σ μ ε E C R M) (po : POrc) {g : RdvG X Blk Loc Cell Info}
    {k : Cfg σ μ E C R} {i : Tid} {th : Thr σ μ E C R} {c : C} {l : List E}
    {nx : Next σ μ C R} {s' : σ} (hok : RdvOkAll g k jn)
    (hth : k.get i = some th) (hst : th.status = .run c)
    (hr : (p.step i c).run (po.thr i) (k.stateOf p th) = .ret l (.ok nx, s'))
    (hf : nx.fault (ε := ε) i = none) (hch : nx.child (E := E) th.next = [])
    (hend : (∀ m, nx.kids m = m) ∧ (nx.status th.next).rdvWait = none ∧
      ((∃ r t π p, g.2.1.view i r t = some (π, p) ∧ π.ahead t p) →
        (∀ v, nx.status th.next ≠ .done v) ∧
          ∀ u f, nx.status th.next = .blocked (.join u f) → jn i u)) :
    RdvOkAll g (k.after p i th l s' nx) jn := by
  obtain ⟨hho, hmo, hkd⟩ := hok
  have hc : StepCase p po k i _ (k.after p i th l s' nx) := .step hth hst hr hf
  have hmono : ∀ t, k.has t = true → (k.after p i th l s' nx).has t = true :=
    fun t h => hc.has_mono h
  have hkids : ∀ t, k.kidsOf t ≤ (k.after p i th l s' nx).kidsOf t := fun t => by
    obtain ⟨c, -, -, e⟩ := hc.spawns t; omega
  have hgeti := get_after_noChild p (l := l) (s' := s') hth hch
  obtain ⟨hnk, hrw, hact⟩ := hend
  have hwait : ∀ t, (k.after p i th l s' nx).rdvWait t = k.rdvWait t := fun t => by
    unfold Cfg.rdvWait; rw [hgeti]
    by_cases ht : t = i
    · rw [ite_eq_left ht, ht, hth]
      show (nx.status th.next).rdvWait = th.status.rdvWait
      rw [hrw, hst]; rfl
    · rw [ite_eq_right ht]
  refine ⟨hho.of_live hmono fun _ _ hu huj => after_live p l s' nx hth hu huj,
    hmo.frame rfl hmono hkids hwait fun r t h q π hp hs ha => ?_, fun t u hu => ?_⟩
  · by_cases hhi : h = i
    · subst hhi
      have hv : g.2.1.view h r t = some (π, q) := by
        rw [view_of hp hs]; simp [RSlot.who, RSlot.pos]
      obtain ⟨hd, hj⟩ := hact ⟨r, t, π, q, hv, ha⟩
      exact ⟨_, by rw [hgeti, ite_eq_left rfl], hd, hj⟩
    · obtain ⟨th₀, h₀, hd, hj⟩ := hmo.active r t h q π hp hs ha
      exact ⟨th₀, by rw [hgeti, ite_eq_right hhi, h₀], hd, hj⟩
  · rw [hgeti] at hu
    by_cases ht : t = i
    · rw [ite_eq_left ht] at hu; cases hu
      show g.2.2 t = nx.kids th.kids
      rw [hnk, ht]; exact hkd i th hth
    · rw [ite_eq_right ht] at hu; exact hkd t u hu

/-- **A step that does not spawn** keeps the agreement, when it ends as `RdvEndCore` allows (as
`RdvEndOk` does, or at a barrier request): a finish or a join only with no meeting ahead, so none
`jn` need admit. -/
theorem rdvGhost_ok_step (p : Prog σ μ ε E C R M) (po : POrc) {g : RdvG X Blk Loc Cell Info}
    {k : Cfg σ μ E C R} {i : Tid} {th : Thr σ μ E C R} {c : C} {l : List E}
    {nx : Next σ μ C R} {s' : σ} (hok : RdvOkAll g k jn) (_hjd : JoinedDone k) (_hids : k.IdsOk)
    (hth : k.get i = some th) (hst : th.status = .run c)
    (hr : (p.step i c).run (po.thr i) (k.stateOf p th) = .ret l (.ok nx, s'))
    (hf : nx.fault (ε := ε) i = none) (hch : nx.child (E := E) th.next = [])
    (hend : RdvEndCore (g.2.1.view i) nx) : RdvOkAll g (k.after p i th l s' nx) jn := by
  obtain ⟨hnk, hrw, hact⟩ := endOk_facts (E := E) (n := th.next) hch hend
  exact rdvGhost_ok_step_of p po hok hth hst hr hf hch
    ⟨hnk, hrw, fun ha => ⟨(hact ha).1, fun u f e => ((hact ha).2 u f e).elim⟩⟩

/-- **A step that blocks the thread on a join `jn` admits** keeps the agreement, whatever slots the
thread holds: the ghost state stays, the thread waits for the join of `t` and keeps its slots, and
a holder blocked on that join is one `jn` admits (`jn i t`). Provisional. -/
theorem rdvGhost_ok_step_join (p : Prog σ μ ε E C R M) (po : POrc) {g : RdvG X Blk Loc Cell Info}
    {k : Cfg σ μ E C R} {i : Tid} {th : Thr σ μ E C R} {c : C} {l : List E}
    {nx : Next σ μ C R} {s' : σ} (hok : RdvOkAll g k jn) (_hjd : JoinedDone k) (_hids : k.IdsOk)
    (hth : k.get i = some th) (hst : th.status = .run c)
    (hr : (p.step i c).run (po.thr i) (k.stateOf p th) = .ret l (.ok nx, s'))
    (hf : nx.fault (ε := ε) i = none) (hch : nx.child (E := E) th.next = [])
    {t : Tid} {f : R → C} (hnx : nx = .block (.join t f)) (hjn : jn i t) :
    RdvOkAll g (k.after p i th l s' nx) jn := by
  subst hnx
  exact rdvGhost_ok_step_of p po hok hth hst hr hf hch
    ⟨fun _ => rfl, rfl, fun _ => ⟨(fun _ h => by cases h), (fun _ _ h => by cases h; exact hjn)⟩⟩

/-- **A spawn** keeps the agreement, at the ghost state after it: the parent passes the child
permissions and slots it holds; the parent's count moves on, the child's starts at `0`. -/
theorem rdvGhost_ok_spawn (p : Prog σ μ ε E C R M) (po : POrc) {g : RdvG X Blk Loc Cell Info}
    {k : Cfg σ μ E C R} {i : Tid} {th : Thr σ μ E C R} {c : C} {l : List E} {c₀ : C} {s₀ : σ}
    {f : Tid → C} {s' : σ} {x : X} {q : Perms X × RdvView Blk Loc Cell Info} {kd : DropKind}
    (hok : RdvOkAll g k jn) (_hjd : JoinedDone k) (hids : k.IdsOk) (hth : k.get i = some th)
    (hst : th.status = .run c)
    (hr : (p.step i c).run (po.thr i) (k.stateOf p th) = .ret l (.ok (.spawn c₀ s₀ f kd), s'))
    (hq : q.1.Sub (g.1.perms i) ∧ q.2.Sub (g.2.1.view i)) :
    RdvOkAll (g.1.spawn i th.next x q.1, g.2.1.give th.next q.2, kidsSpawn g.2.2 i th.next)
      (k.after p i th l s' (.spawn c₀ s₀ f kd)) jn := by
  obtain ⟨hho, hmo, hkd⟩ := hok
  obtain ⟨hQ, hW⟩ := hq
  have hc : StepCase p po k i _ (k.after p i th l s' (.spawn c₀ s₀ f kd)) := .step hth hst hr rfl
  have hmono : ∀ t, k.has t = true → (k.after p i th l s' (.spawn c₀ s₀ f kd)).has t = true :=
    fun t h => hc.has_mono h
  have hkids : ∀ t, k.kidsOf t ≤ (k.after p i th l s' (.spawn c₀ s₀ f kd)).kidsOf t := fun t => by
    obtain ⟨c, -, -, e⟩ := hc.spawns t; omega
  have hid := Cfg.get_id hth
  have hfresh : k.get th.next = none := hids.fresh (Cfg.get_mem hth)
  have hni : th.next ≠ i := by rw [← hid]; exact Tid.child_ne_self _ _
  have hiw : k.rdvWait i = none := by simp [Cfg.rdvWait, hth, hst, Status.rdvWait]
  have hself : (k.after p i th l s' (.spawn c₀ s₀ f kd)).get i =
      some { th with kids := th.kids + 1, st := s', hist := th.hist ++ l,
                     status := .run (f th.next) } := by
    rw [Cfg.get_after p k hth, ite_eq_left rfl]; rfl
  obtain ⟨hnget, hgeti⟩ := get_after_spawn p (l := l) (s' := s') (c₀ := c₀) (s₀ := s₀) (f := f)
    (kd := kd) hids hth
  have hwait : ∀ t, (k.after p i th l s' (.spawn c₀ s₀ f kd)).rdvWait t = k.rdvWait t := by
    intro t
    by_cases htn : t = th.next
    · rw [htn]; simp [Cfg.rdvWait, hnget, hfresh, Status.rdvWait]
    · unfold Cfg.rdvWait; rw [hgeti t htn]
      by_cases ht : t = i
      · rw [ite_eq_left ht, ht, hth]; simp [hst, Status.rdvWait]
      · rw [ite_eq_right ht]
  refine ⟨hho.spawn hQ (Cfg.has_of_get hth) hni hmono
    (fun _ _ hu huj => after_live p l s' _ hth hu huj) ⟨_, hnget, rfl, rfl⟩,
    hmo.give rfl hmono hkids hwait hW hiw hfresh (Cfg.has_of_get hnget)
      fun r t h m π hp hs ha => ?_, fun t u hu => ?_⟩
  · by_cases htn : h = th.next
    · rw [htn]
      exact ⟨_, hnget, (fun _ h => by cases h), (fun _ _ h => by cases h)⟩
    · by_cases hhi : h = i
      · rw [hhi]
        exact ⟨_, hself, (fun _ h => by cases h), (fun _ _ h => by cases h)⟩
      · have hs0 : g.2.1.slot r t = some (.idle h m) := by
          cases hy : q.2 r t with
          | none => rw [give_slot_of_none hy] at hs; exact hs
          | some y =>
            obtain ⟨_, _, _, _, hs', _⟩ := give_idle (n := th.next) hmo hW hiw hy
            rw [hs'] at hs; cases hs; exact absurd rfl htn
        obtain ⟨th₀, h₀, hd, hj⟩ := hmo.active r t h m π hp hs0 ha
        exact ⟨th₀, by rw [hgeti h htn, ite_eq_right hhi, h₀], hd, hj⟩
  · by_cases htn : t = th.next
    · rw [htn, hnget] at hu; cases hu
      simp [kidsSpawn, htn, hni]
    · rw [hgeti t htn] at hu
      by_cases ht : t = i
      · rw [ite_eq_left ht] at hu; cases hu
        simp only [kidsSpawn, ite_eq_left ht]; rw [hkd i th hth]
      · rw [ite_eq_right ht] at hu
        simp only [kidsSpawn, ite_eq_right ht, ite_eq_right htn]; exact hkd t u hu

/-- **The views after a spawn by a thread that waits for no meeting**: `rdvGhost_view_spawn`
with the parent's wait excluded, as at a spawn (the parent runs). The slots passed are idle slots
of the parent, which move to the child. -/
theorem rdvGhost_view_spawn_of {g : RdvG X Blk Loc Cell Info} {k : Cfg σ μ E C R} {i n : Tid}
    {x : X} {q : Perms X × RdvView Blk Loc Cell Info} (hok : RdvOkAll g k jn) (hi : k.has i = true)
    (hn : k.get n = none) (hiw : k.rdvWait i = none)
    (hq : q.1.Sub (g.1.perms i) ∧ q.2.Sub (g.2.1.view i)) :
    ((g.1.spawn i n x q.1).perms i, (g.2.1.give n q.2).view i, kidsSpawn g.2.2 i n i) =
        (((g.1.perms i).without q.1).add n x, (g.2.1.view i).without q.2, g.2.2 i + 1) ∧
      ((g.1.spawn i n x q.1).perms n, (g.2.1.give n q.2).view n, kidsSpawn g.2.2 i n n) =
        (q.1, q.2, 0) ∧
      ∀ j, j ≠ i → j ≠ n →
        ((g.1.spawn i n x q.1).perms j, (g.2.1.give n q.2).view j, kidsSpawn g.2.2 i n j) =
          (g.1.perms j, g.2.1.view j, g.2.2 j) := by
  obtain ⟨hho, hmo, -⟩ := hok
  have hin : i ≠ n := fun h => by subst h; simp [Cfg.has, hn] at hi
  have hfree := hho.hold_none hn
  have hnh := hho.not_holder hn
  have hnsl : ∀ r t sg, g.2.1.slot r t = some sg → sg.who t ≠ n := fun r t sg hs e => by
    have := hmo.has r t sg hs; rw [e] at this; simp [Cfg.has, hn] at this
  have hpar : (g.2.1.give n q.2).view i = (g.2.1.view i).without q.2 := by
    funext r t
    cases hy : q.2 r t with
    | none => rw [view_give_of_none hy]; simp [RdvView.without, hy]
    | some y =>
      obtain ⟨π, p, hp, -, hs', -⟩ := give_idle (n := n) hmo hq.2 hiw hy
      rw [view_of (rg := g.2.1.give n q.2) hp hs']
      simp [RdvView.without, hy, RSlot.who, Ne.symm hin]
  have hchild : (g.2.1.give n q.2).view n = q.2 := by
    funext r t
    cases hy : q.2 r t with
    | some y =>
      obtain ⟨π, p, hp, -, hs', rfl⟩ := give_idle (n := n) hmo hq.2 hiw hy
      rw [view_of (rg := g.2.1.give n q.2) hp hs']; simp [RSlot.who, RSlot.pos]
    | none =>
      rw [view_give_of_none hy]
      cases hp : g.2.1.protocol r with
      | none => simp [RdvGhost.view, hp]
      | some π =>
        cases hs : g.2.1.slot r t with
        | none => simp [RdvGhost.view, hp, hs]
        | some sg => rw [view_of hp hs]; simp [hnsl r t sg hs]
  have hother : ∀ j, j ≠ i → j ≠ n → (g.2.1.give n q.2).view j = g.2.1.view j := by
    intro j hji hjn
    funext r t
    cases hy : q.2 r t with
    | none => exact view_give_of_none hy
    | some y =>
      obtain ⟨π, p, hp, hs, hs', -⟩ := give_idle (n := n) hmo hq.2 hiw hy
      rw [view_of (rg := g.2.1.give n q.2) hp hs', view_of hp hs]
      simp [RSlot.who, Ne.symm hji, Ne.symm hjn]
  refine ⟨?_, ?_, fun j hji hjn => ?_⟩
  · rw [Ghost.spawn_perms_self hin, hpar]; simp [kidsSpawn]
  · rw [Ghost.spawn_perms_child hin hfree hnh hq.1, hchild]; simp [kidsSpawn, Ne.symm hin]
  · rw [Ghost.spawn_perms_other hfree hq.1 hjn hji, hother j hji hjn]; simp [kidsSpawn, hji, hjn]

/-- **The views after a spawn**: the parent's without what it passed and with its count moved on,
the child's what it was passed with count `0`, the others' kept. -/
theorem rdvGhost_view_spawn {g : RdvG X Blk Loc Cell Info} {k : Cfg σ μ E C R} {i n : Tid} {x : X}
    {q : Perms X × RdvView Blk Loc Cell Info} (hok : RdvOkAll g k jn) (hi : k.has i = true)
    (hn : k.get n = none) (hq : q.1.Sub (g.1.perms i) ∧ q.2.Sub (g.2.1.view i))
    (hrun : ∃ (th : Thr σ μ E C R) (c : C), k.get i = some th ∧ th.status = .run c) :
    ((g.1.spawn i n x q.1).perms i, (g.2.1.give n q.2).view i, kidsSpawn g.2.2 i n i) =
        (((g.1.perms i).without q.1).add n x, (g.2.1.view i).without q.2, g.2.2 i + 1) ∧
      ((g.1.spawn i n x q.1).perms n, (g.2.1.give n q.2).view n, kidsSpawn g.2.2 i n n) =
        (q.1, q.2, 0) ∧
      ∀ j, j ≠ i → j ≠ n →
        ((g.1.spawn i n x q.1).perms j, (g.2.1.give n q.2).view j, kidsSpawn g.2.2 i n j) =
          (g.1.perms j, g.2.1.view j, g.2.2 j) := by
  obtain ⟨th, c, hth, hst⟩ := hrun
  exact rdvGhost_view_spawn_of hok hi hn (by simp [Cfg.rdvWait, hth, hst, Status.rdvWait]) hq

/-- A spawn keeps what the rendezvous hold. -/
theorem rdvsHeld_give (rg : RdvGhost Blk Loc Cell Info) (n : Tid) (W : RdvView Blk Loc Cell Info) :
    rdvsHeld (rg.give n W) = rdvsHeld rg := by
  unfold rdvsHeld
  rw [give_ids]
  refine sepAll_congr fun r _ => ?_
  unfold rdvHeld
  rw [give_protocol, give_gat]
  cases rg.protocol r with
  | none => rfl
  | some π => exact RdvProtocol.heldAll_congr fun t => give_shape_eq rg n W r t

/-- **A join** keeps the agreement: the joiner's permission is consumed, no slot moves. -/
theorem rdvGhost_ok_join {g : RdvG X Blk Loc Cell Info} {k : Cfg σ μ E C R} {i t : Tid}
    {th u : Thr σ μ E C R} {f : R → C} {v : R} {xt : X} (hok : RdvOkAll g k jn)
    (_hjd : JoinedDone k) (_hids : k.IdsOk) (hth : k.get i = some th)
    (hst : th.status = .blocked (.join t f)) (hu : k.get t = some u) (hus : u.status = .done v)
    (_huj : u.joined = false) (hj : g.1.perms i t = some xt) :
    RdvOkAll (g.1.join t, g.2.1, g.2.2) (k.wake i t th u (f v)) jn := by
  obtain ⟨hho, hmo, hkd⟩ := hok
  have hit := join_ne hth hst hu hus
  have hw := Cfg.get_wake k (f v) hth hu hit
  obtain ⟨hm, hk⟩ := rdvOk_resume (k' := k.wake i t th u (f v)) hmo hkd rfl fun w => by
    by_cases hwi : w = i
    · subst hwi
      refine .inr ⟨th, { th with status := .run (f v) }, hth, by rw [hw, ite_eq_left rfl], rfl,
        .inr ⟨⟨f v, rfl⟩, by rw [hst]; rfl⟩⟩
    · by_cases hwt : w = t
      · subst hwt
        exact .inr ⟨u, { u with joined := true }, hu,
          by rw [hw, ite_eq_right hwi, ite_eq_left rfl], rfl, .inl rfl⟩
      · exact .inl (by rw [hw, ite_eq_right hwi, ite_eq_right hwt])
  exact ⟨hho.join hth hst hu hus, hm, hk⟩

/-- **A wake-up on a condition** keeps the agreement. -/
theorem rdvGhost_ok_wake {g : RdvG X Blk Loc Cell Info} {k : Cfg σ μ E C R} {i : Tid}
    {th : Thr σ μ E C R} {q : μ → Bool} {c : C} (hok : RdvOkAll g k jn) (hjd : JoinedDone k)
    (_hids : k.IdsOk) (hth : k.get i = some th) (hst : th.status = .blocked (.cond q c)) :
    RdvOkAll g (k.unblock i th c) jn := by
  obtain ⟨hho, hmo, hkd⟩ := hok
  have hget := Cfg.get_unblock k c hth
  obtain ⟨hm, hk⟩ := rdvOk_resume (k' := k.unblock i th c) hmo hkd rfl fun w => by
    by_cases hwi : w = i
    · subst hwi
      refine .inr ⟨th, { th with status := .run c }, hth, by rw [hget, ite_eq_left rfl], rfl,
        .inr ⟨⟨c, rfl⟩, by rw [hst]; rfl⟩⟩
    · exact .inl (by rw [hget, ite_eq_right hwi])
  exact ⟨hho.unblock hth (joined_false hjd hth (by rw [hst]; intro r h; cases h)), hm, hk⟩

/-- **A detach** keeps the agreement: the detacher's permission is consumed, no slot moves. -/
theorem rdvGhost_ok_detach {g : RdvG X Blk Loc Cell Info} {k : Cfg σ μ E C R} {i t : Tid}
    {th u : Thr σ μ E C R} {c : C} {xt : X} (hok : RdvOkAll g k jn) (_hjd : JoinedDone k)
    (_hids : k.IdsOk) (hth : k.get i = some th) (hst : th.status = .blocked (.detach t c))
    (hu : k.get t = some u) (_huj : u.joined = false) (_hud : u.detached = false)
    (hj : g.1.perms i t = some xt) :
    RdvOkAll (g.1.join t, g.2.1, g.2.2) (k.detachT i t th u c) jn := by
  obtain ⟨hho, hmo, hkd⟩ := hok
  have hhold := (Ghost.perms_eq_some hj).1
  have hti : t ≠ i := (hho t i hhold).2.1
  have hget := Cfg.get_detachT_ne k c hth hu hti
  obtain ⟨hm, hk⟩ := rdvOk_resume (k' := k.detachT i t th u c) hmo hkd
    (Cfg.detachT_rdvs _ _ _ _ _ _) fun w => by
    by_cases hwi : w = i
    · subst hwi
      refine .inr ⟨th, { th with status := .run c }, hth, by rw [hget, ite_eq_left rfl], rfl,
        .inr ⟨⟨c, rfl⟩, by rw [hst]; rfl⟩⟩
    · by_cases hwt : w = t
      · subst hwt
        exact .inr ⟨u, { u with detached := true }, hu,
          by rw [hget, ite_eq_right hwi, ite_eq_left rfl], rfl, .inl rfl⟩
      · exact .inl (by rw [hget, ite_eq_right hwi, ite_eq_right hwt])
  exact ⟨hho.detach hth hu hhold, hm, hk⟩

/-! ## No wait for a phase across the pool's moves -/

/-- **A step that does not spawn** keeps `Cfg.NoPhaseWait`, when it ends as `RdvEndOk` allows: it
never ends at a barrier request. -/
theorem rdvGhost_noPhase_step (p : Prog σ μ ε E C R M) {V : RdvView Blk Loc Cell Info}
    {k : Cfg σ μ E C R} {i : Tid} {th : Thr σ μ E C R} {l : List E} {nx : Next σ μ C R} {s' : σ}
    (h : k.NoPhaseWait) (hth : k.get i = some th) (hch : nx.child (E := E) th.next = [])
    (hend : RdvEndOk V nx) : (k.after p i th l s' nx).NoPhaseWait :=
  h.upd (get_after_noChild p hth hch) (endOk_barWait (E := E) hch hend)

/-- **A spawn** keeps `Cfg.NoPhaseWait`: the parent runs on and the child starts running. -/
theorem rdvGhost_noPhase_spawn (p : Prog σ μ ε E C R M) {k : Cfg σ μ E C R} {i : Tid}
    {th : Thr σ μ E C R} {l : List E} {c₀ : C} {s₀ : σ} {f : Tid → C} {s' : σ} {kd : DropKind}
    (h : k.NoPhaseWait) (hids : k.IdsOk) (hth : k.get i = some th) :
    (k.after p i th l s' (.spawn c₀ s₀ f kd)).NoPhaseWait := fun t => by
  obtain ⟨hnget, hgeti⟩ := get_after_spawn p (l := l) (s' := s') (c₀ := c₀) (s₀ := s₀) (f := f)
    (kd := kd) hids hth
  by_cases htn : t = th.next
  · rw [htn, Cfg.barWait_of_get hnget]; rfl
  · unfold Cfg.barWait; rw [hgeti t htn]
    by_cases ht : t = i
    · rw [ite_eq_left ht]; rfl
    · rw [ite_eq_right ht]; exact h t

/-- **A join** keeps `Cfg.NoPhaseWait`: the joiner resumes, the joined thread's status stays. -/
theorem rdvGhost_noPhase_join {k : Cfg σ μ E C R} {i t : Tid} {th u : Thr σ μ E C R} {f : R → C}
    {v : R} (h : k.NoPhaseWait) (hth : k.get i = some th) (hst : th.status = .blocked (.join t f))
    (hu : k.get t = some u) (hus : u.status = .done v) : (k.wake i t th u (f v)).NoPhaseWait :=
  fun w => by
  unfold Cfg.barWait; rw [Cfg.get_wake k (f v) hth hu (join_ne hth hst hu hus)]
  by_cases hwi : w = i
  · rw [ite_eq_left hwi]; rfl
  · rw [ite_eq_right hwi]
    by_cases hwt : w = t
    · rw [ite_eq_left hwt]; show u.status.barWait = none; rw [hus]; rfl
    · rw [ite_eq_right hwt]; exact h w

/-- **A wake-up on a condition** keeps `Cfg.NoPhaseWait`: the thread resumes. -/
theorem rdvGhost_noPhase_wake {k : Cfg σ μ E C R} {i : Tid} {th : Thr σ μ E C R} {c : C}
    (h : k.NoPhaseWait) (hth : k.get i = some th) : (k.unblock i th c).NoPhaseWait :=
  h.upd (Cfg.get_unblock k c hth) rfl

/-- **A detach** keeps `Cfg.NoPhaseWait`: the detacher resumes, the detached thread's status
stays. -/
theorem rdvGhost_noPhase_detach {k : Cfg σ μ E C R} {i t : Tid} {th u : Thr σ μ E C R} {c : C}
    (h : k.NoPhaseWait) (hth : k.get i = some th) (hu : k.get t = some u) (hti : t ≠ i) :
    (k.detachT i t th u c).NoPhaseWait := fun w => by
  unfold Cfg.barWait; rw [Cfg.get_detachT_ne k c hth hu hti]
  by_cases hwi : w = i
  · rw [ite_eq_left hwi]; rfl
  · rw [ite_eq_right hwi]
    by_cases hwt : w = t
    · rw [ite_eq_left hwt]; show u.status.barWait = none
      rw [← Cfg.barWait_of_get hu]; exact h t
    · rw [ite_eq_right hwt]; exact h w

end FVM.Concurrency
