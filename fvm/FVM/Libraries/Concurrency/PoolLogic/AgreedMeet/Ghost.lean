import FVM.Libraries.Concurrency.PoolLogic.AgreedMeet.Defs

/-!
# Agreed groups closed at a meeting: the ghost component

The barriers' and rendezvous's component (`syncGhost`) with the groups meetings close beside it
(`agMeetGhost`; docs: pool logic, "Agreed groups closed at a meeting"): its ghost state pairs the
combined component's with the groups' (`AgMG`), a thread's view pairs its view there with its view
of the groups (`AgMV`), and the resources held are the barriers' and rendezvous's next to what the
groups hold (`AgMG.held`). The groups agree with the rendezvous's ghost state (`AgMG.Ok`): their
agreement reads the members' slots. Provisional: no language uses this module yet, so a release may
change it without an alias.

The groups change at running steps only (`AgMAct`, `PoolLogic.AgreedMeet`). The component's moves
are the combined component's, the thread's assertions read at its view of the groups (`agmFix`); an
arrival at a meeting also owes the groups what `AgMArrive` says (the opener opened, a member of a
group the meeting closes wrote every cell), so that the moves, which change the slots only as the
meeting rule does (`RdvSlotStep`, `syncGhost_bar_step_slots`), keep the groups' agreement.
-/

namespace FVM.Concurrency

open FVM FVM.Memory MProp

variable {μ Blk Loc Cell Info Γ : Type} {Op : Type → Type} {Err : Type}
  [MemModel μ Blk Loc Cell Info Γ Op Err] {σ ε E C R M X : Type}

namespace AgMG

variable {ap : AgPlan Blk Loc Cell Info} {G : AgMG Blk Loc Cell Info}
  {rg rg' : RdvGhost Blk Loc Cell Info} {k k' : Cfg σ μ E C R}

/-- A thread's view of the ghost state with no group. -/
theorem view_empty (t : Tid) : (AgMG.empty : AgMG Blk Loc Cell Info).view t = fun _ => AgMTv.none :=
  rfl

/-- The ghost state with no group holds nothing. -/
theorem held_empty : (AgMG.empty : AgMG Blk Loc Cell Info).held = emp := rfl

/-- The ghost state with no group agrees with the rendezvous's ghost state at the start. -/
theorem empty_ok (k : Cfg σ μ E C R) :
    (AgMG.empty : AgMG Blk Loc Cell Info).Ok ap RdvGhost.empty k :=
  ⟨List.nodup_nil, fun _ _ h => (by cases h), fun _ h => (by cases h), fun _ _ h => (by cases h),
    fun _ _ _ _ h => (by cases h), fun _ _ _ _ h => (by cases h), fun _ _ h => (by cases h),
    fun _ _ h => (by cases h), fun _ _ _ h => (by cases h), fun _ _ _ _ h => (by cases h)⟩

/-- The agreement holds of a configuration that keeps every thread. -/
theorem Ok.mono (h : G.Ok ap rg k) (hk : ∀ t, k.has t = true → k'.has t = true) : G.Ok ap rg k' :=
  { h with absent := fun t ht => h.absent t (by
      cases hg : k.get t with
      | none => rfl
      | some th =>
        have := hk t (Cfg.has_of_get hg)
        simp [Cfg.has, ht] at this) }

/-- The agreement holds of a configuration with the same threads. -/
theorem Ok.of_ids (h : G.Ok ap rg k) (he : k'.thr.map Thr.id = k.thr.map Thr.id) : G.Ok ap rg k' :=
  h.mono fun t ht => by
    obtain ⟨th, hth⟩ := Cfg.has_iff.mp ht
    have hm := Cfg.mem_ids_of_get hth
    rw [← he] at hm
    obtain ⟨th', hth', rfl⟩ := List.mem_map.mp hm
    exact Cfg.get_isSome_of_mem hth'

/-- Passing slots to a thread keeps how far each slot reached. -/
theorem reached_give (n : Tid) (W : RdvView Blk Loc Cell Info) (r t : Tid) (j : Nat) :
    RSlot.reached j ((rg.give n W).slot r t) ↔ RSlot.reached j (rg.slot r t) := by
  simp only [RdvGhost.give]
  split
  · cases rg.slot r t with
    | none => exact Iff.rfl
    | some sg => cases sg <;> exact Iff.rfl
  · exact Iff.rfl

/-- **A spawn keeps the agreement**: it passes slots without moving them. -/
theorem Ok.give (h : G.Ok ap rg k) (n : Tid) (W : RdvView Blk Loc Cell Info)
    (hk : ∀ t, k.has t = true → k'.has t = true) : G.Ok ap (rg.give n W) k' := by
  have h' := h.mono hk
  exact ⟨h'.nodup, h'.listed, h'.ids_some, fun γ s hγ => h'.plan γ s hγ,
    fun r π j A hp hA hn => by rw [reached_give]; exact h'.closed r π j A hp hA hn,
    h'.agreed,
    fun γ s hγ l hl ⟨m, hm, hw, hr⟩ =>
      h'.full γ s hγ l hl ⟨m, hm, hw, (reached_give n W _ _ _).1 hr⟩,
    fun γ s hγ hs m hm => (reached_give n W _ _ _).2 (h'.splitAll γ s hγ hs m hm), h'.taken,
    h'.absent⟩

/-- **A move of the combined component keeps the agreement**: it moves the slots as the meeting
rule does (`RdvSlotStep`), the mover's arrival owing what `AgMArrive` says, and keeps every
thread. -/
theorem Ok.barStep {X C : Type} (h : G.Ok ap rg k) {i : Tid} {q : BarReq C}
    (hs : RdvSlotStep rg rg' i q) {v : SyncV X Blk Loc Cell Info} (hv : v.2.2.1 = rg.view i)
    (hA : AgMArrive ap i v (G.view i) q) : G.Ok ap rg' k := by
  obtain ⟨hprot, hnew, hmove⟩ := hs
  -- how far a slot reached never decreases
  have mono : ∀ r π t j, rg.protocol r = some π → RSlot.reached j (rg.slot r t) →
      RSlot.reached j (rg'.slot r t) := by
    intro r π t j hp hr
    by_cases he : rg'.slot r t = rg.slot r t
    · rw [he]; exact hr
    obtain ⟨-, hm⟩ := hmove r π t hp he
    revert hr hm
    cases rg.slot r t with
    | none => cases rg'.slot r t <;> simp [RdvSlotMove]
    | some sg =>
      cases rg'.slot r t with
      | none =>
        cases sg <;> simp [RdvSlotMove, RSlot.reached]
      | some sg' =>
        cases sg <;> cases sg' <;> simp only [RdvSlotMove, RSlot.reached, false_imp_iff,
          imp_true_iff] <;> omega
  -- a slot newly reaching meeting `j`, which its member attends, is the mover's, arriving at `j`
  have fresh : ∀ r π t j, rg.protocol r = some π → j < π.meetings → t ∈ π.live j →
      ¬ RSlot.reached j (rg.slot r t) → RSlot.reached j (rg'.slot r t) →
      t = i ∧ ∃ p, rg.view i r i = some (π, p) ∧ p ≤ j ∧
        (∀ j', p ≤ j' → j' < j → i ∉ π.mem j') ∧
        ∃ key ms val kd f, q = .rdv (.meet r key ms val kd f) := by
    intro r π t j hp hj hl hn hr
    have hmem : t ∈ π.mem j := π.mem_of_live hj hl
    by_cases he : rg'.slot r t = rg.slot r t
    · rw [he] at hr; exact absurd hr hn
    obtain ⟨rfl, hm⟩ := hmove r π t hp he
    revert hn hr hm
    cases ho : rg.slot r t with
    | none => intro hn; exact absurd trivial hn
    | some sg =>
      cases hn' : rg'.slot r t with
      | none =>
        cases sg with
        | idle h p =>
          intro hn _ hm
          simp only [RdvSlotMove] at hm
          obtain ⟨-, hq, -⟩ := hm
          simp only [RSlot.reached, Nat.not_lt] at hn
          exact absurd hl (hq j hn hj hmem).1
        | wait j₁ v₁ => intro _ _ hm; simp [RdvSlotMove] at hm
      | some sg' =>
        cases sg with
        | idle h p =>
          cases sg' with
          | idle h' p' => intro _ _ hm; simp [RdvSlotMove] at hm
          | wait j' v' =>
            intro hn hr hm
            simp only [RdvSlotMove] at hm
            obtain ⟨rfl, ⟨key, ms, kd, f, hq⟩, hpj, -, -, hfirst⟩ := hm
            simp only [RSlot.reached, Nat.not_lt] at hn hr
            refine ⟨rfl, p, ?_, hn, fun j₂ h₁ h₂ => hfirst j₂ h₁ (by omega), key, ms, v', kd, f, hq⟩
            simp [RdvGhost.view, hp, ho, RSlot.who, RSlot.pos]
        | wait j₁ v₁ =>
          cases sg' with
          | idle h' p' =>
            intro hn hr hm
            simp only [RdvSlotMove] at hm
            obtain ⟨-, rfl, -⟩ := hm
            simp only [RSlot.reached] at hn hr
            omega
          | wait j' v' => intro _ _ hm; simp [RdvSlotMove] at hm
  -- a rendezvous the move creates has every member's slot at position `0`
  have newSlot : ∀ r π t j, rg.protocol r = none → rg'.protocol r = some π → t ∈ π.slots →
      ¬ RSlot.reached j (rg'.slot r t) := by
    intro r π t j hp hp' ht
    obtain ⟨h0, hs⟩ := hnew r π hp hp'
    cases e : rg'.slot r t with
    | none => exact absurd e (hs t ht)
    | some sg =>
      have := h0 t sg e
      cases sg with
      | idle h p => simp only [RSlot.pos] at this; simp [RSlot.reached, this]
      | wait j' v' => simp [RSlot.pos] at this
  have hvi : (G.view i) = G.view i := rfl
  refine ⟨h.nodup, h.listed, h.ids_some, fun γ s hγ => ⟨hprot _ _ (h.plan γ s hγ).1,
    (h.plan γ s hγ).2⟩, ?_, h.agreed, ?_, ?_, h.taken, h.absent⟩
  · -- a group not opened keeps its opener before the opening meeting
    intro r π j A hp' hA' hn
    cases hp : rg.protocol r with
    | none =>
      have hlt := ap.lt π j A hA'
      exact newSlot r π A.opener A.openAt hp hp' (π.mem_slots _ (by omega) _
        (π.mem_of_live (by omega) (ap.opener_live π j A hA')))
    | some π₀ =>
      have e := hprot r π₀ hp
      rw [hp'] at e; cases e
      have hlt := ap.lt π j A hA'
      intro hr
      obtain ⟨rfl, p, hvp, hpj, hfirst, key, ms, val, kd, f, rfl⟩ :=
        fresh r π A.opener A.openAt hp (by omega) (ap.opener_live π j A hA')
          (h.closed r π j A hp hA' hn) hr
      have := (hA π p A.openAt (by rw [hv]; exact hvp) hpj (by omega)
        (π.mem_of_live (by omega) (ap.opener_live π j A hA')) hfirst j A hA').1 rfl rfl
      simp [view, hn, AgMTv.none] at this
  · -- once a member writing a cell reached the closing meeting, that cell holds the value
    intro γ s hγ l hl ⟨m, hm, hWm, hr⟩
    obtain ⟨hp, hA'⟩ := h.plan γ s hγ
    by_cases hr₀ : RSlot.reached γ.2 (rg.slot γ.1 m)
    · exact h.full γ s hγ l hl ⟨m, hm, hWm, hr₀⟩
    have hlt := ap.lt s.π γ.2 s.A hA'
    have hml := (ap.M_live s.π γ.2 s.A hA' m hm).2
    obtain ⟨rfl, p, hvp, hpj, hfirst, key, ms, val, kd, f, rfl⟩ :=
      fresh γ.1 s.π m γ.2 hp hlt.2 hml hr₀ hr
    have hw := (hA s.π p γ.2 (by rw [hv]; exact hvp) hpj hlt.2 (s.π.mem_of_live hlt.2 hml) hfirst
      γ.2 s.A hA').2 rfl hm l hl hWm
    simp only [view, hγ, AgMSt.tv] at hw
    exact (h.agreed γ s _ l hγ hw).2
  · -- the split keeps every member past the closing meeting
    intro γ s hγ hs m hm
    exact mono γ.1 s.π m γ.2 (h.plan γ s hγ).1 (h.splitAll γ s hγ hs m hm)

/-- The view of a thread that does not exist: no group written, taken or opened. -/
theorem view_absent (h : G.Ok ap rg k) {n : Tid} (hn : k.get n = none) :
    G.view n = fun _ => AgMTv.none := by
  funext γ
  simp only [view]
  cases hγ : G.st γ with
  | none => rfl
  | some s =>
    obtain ⟨hw, ht, ho⟩ := h.absent n hn γ s hγ
    simp only [AgMSt.tv, AgMTv.none, ht, ho, decide_false, AgMTv.mk.injEq, and_true]
    funext l
    exact propext ⟨fun e => hw l e, False.elim⟩

end AgMG

/-- **A move answering a request never leaves its thread at an arrival**: it resumes, waits for a
phase, or waits for a meeting. -/
theorem barMove_not_meet {k k' : Cfg σ μ E C R} {i : Tid} {th th' : Thr σ μ E C R}
    {q : BarReq C} {l : List (Ev E M)} (hth : k.get i = some th)
    (hb : k.barMove (ε := ε) i th q = some (.ret l (.ok (), k'))) (hth' : k'.get i = some th')
    (r : Tid) (key : BKey) (ms : List Tid) (val : List Nat) (kd : DropKind) (f : Gather → C) :
    th'.status ≠ .blocked (.bar (.rdv (.meet r key ms val kd f))) := by
  intro hs
  have hup : ∀ (k₁ : Cfg σ μ E C R) (st : Status μ C R), k₁.get i = some th →
      (k₁.upd i { th with status := st }).get i = some th' → th'.status = st := by
    intro k₁ st h₁ h₂
    rw [Cfg.get_upd_status h₁, ite_eq_left rfl] at h₂
    cases h₂; rfl
  have hun : ∀ (k₁ : Cfg σ μ E C R) (c : C), k₁.get i = some th →
      (k₁.unblock i th c).get i = some th' → th'.status = .run c := by
    intro k₁ c h₁ h₂
    rw [Cfg.get_unblock _ c h₁, ite_eq_left rfl] at h₂
    cases h₂; rfl
  have hcr : ∀ (k₁ : Cfg σ μ E C R) (c : C), k₁.get i = some th →
      (k₁.upd i { th with kids := th.kids + 1, status := .run c }).get i = some th' →
      th'.status = .run c := by
    intro k₁ c h₁ h₂
    rw [Cfg.get_upd_of (th' := { th with kids := th.kids + 1, status := .run c }) h₁ rfl,
      ite_eq_left rfl] at h₂
    cases h₂; rfl
  cases q with
  | new n st f' eo =>
    simp only [Cfg.barMove, Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at hb
    obtain ⟨-, -, rfl⟩ := hb
    rw [hcr k _ hth hth'] at hs; cases hs
  | arrive b key' c opt =>
    simp only [Cfg.barMove] at hb
    cases hob : k.bar? b with
    | none => simp [hob] at hb
    | some o =>
      simp only [hob] at hb
      cases har : o.arrive i (opt.arr key') with
      | error why => simp [har] at hb
      | ok o' =>
        simp only [har, Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at hb
        obtain ⟨-, -, rfl⟩ := hb
        rw [hup (k.setBar o') _ hth hth'] at hs
        unfold ArrOpt.after at hs
        split at hs <;> cases hs
  | phase b n c =>
    simp only [Cfg.barMove] at hb
    cases hob : k.bar? b with
    | none => simp [hob] at hb
    | some o =>
      simp only [hob] at hb
      split at hb
      · simp only [Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at hb
        obtain ⟨-, -, rfl⟩ := hb
        rw [hun k c hth hth'] at hs; cases hs
      · split at hb <;> simp at hb
  | drop b dk c =>
    simp only [Cfg.barMove] at hb
    cases hob : k.bar? b with
    | none => simp [hob] at hb
    | some o =>
      simp only [hob] at hb
      cases hd : o.drop i with
      | error why => simp [hd] at hb
      | ok o' =>
        simp only [hd, Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at hb
        obtain ⟨-, -, rfl⟩ := hb
        rw [hun (k.setBar o') c hth hth'] at hs; cases hs
  | test b sel f' =>
    simp only [Cfg.barMove] at hb
    cases hob : k.bar? b with
    | none => simp [hob] at hb
    | some o =>
      simp only [hob] at hb
      split at hb
      · simp at hb
      · simp only [Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at hb
        obtain ⟨-, -, rfl⟩ := hb
        rw [hun (k.setBar (o.observe sel)) _ hth hth'] at hs; cases hs
  | free b c =>
    simp only [Cfg.barMove] at hb
    cases hob : k.bar? b with
    | none => simp [hob] at hb
    | some o =>
      simp only [hob] at hb
      split at hb
      · simp at hb
      · simp only [Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at hb
        obtain ⟨-, -, rfl⟩ := hb
        rw [hun (k.setBar { o with freed := true }) c hth hth'] at hs; cases hs
  | rdv q =>
    cases q with
    | new st f' eo =>
      simp only [Cfg.barMove, Cfg.rdvMove, Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at hb
      obtain ⟨-, -, rfl⟩ := hb
      rw [hcr k _ hth hth'] at hs; cases hs
    | meet r' key' ms' v' kd' f' =>
      simp only [Cfg.barMove, Cfg.rdvMove] at hb
      cases ho : k.rdv? r' with
      | none => simp [ho] at hb
      | some o =>
        simp only [ho] at hb
        cases hm : o.meet i key' ms' v' with
        | error why => simp [hm] at hb
        | ok res =>
          obtain ⟨o', n⟩ := res
          simp only [hm, Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at hb
          obtain ⟨-, -, rfl⟩ := hb
          rw [hup (k.setRdv o') _ hth hth'] at hs; cases hs
    | gathered r' n v' f' =>
      simp only [Cfg.barMove, Cfg.rdvMove] at hb
      cases ho : k.rdv? r' with
      | none => simp [ho] at hb
      | some o =>
        simp only [ho] at hb
        cases hres : o.result n with
        | some g =>
          simp only [hres, Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at hb
          obtain ⟨-, -, rfl⟩ := hb
          rw [hun k _ hth hth'] at hs; cases hs
        | none =>
          simp only [hres] at hb
          split at hb <;> simp at hb
    | quit r' kd' c =>
      simp only [Cfg.barMove, Cfg.rdvMove] at hb
      cases ho : k.rdv? r' with
      | none => simp [ho] at hb
      | some o =>
        simp only [ho] at hb
        cases hq : o.quit i with
        | error why => simp [hq] at hb
        | ok o' =>
          simp only [hq, Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at hb
          obtain ⟨-, -, rfl⟩ := hb
          rw [hun (k.setRdv o') c hth hth'] at hs; cases hs

/-- A family of assertions over views paired with a view of the groups meetings close, read at the
view of the groups `a`. -/
def agmFix {V Y : Type} (A : Tid → X → V × AgMV Loc → Y → SAssn Blk Loc Cell Info σ E)
    (a : AgMV Loc) : Tid → X → V → Y → SAssn Blk Loc Cell Info σ E :=
  fun j x v y => A j x (v, a) y

/-- **The combined component with the groups meetings close beside it**, for what barrier phases
carry `cy`, what meetings carry `rc` and the groups `ap` names (nothing by default): views and
ghost states paired with the groups', the groups' resources held beside the combined component's,
an arrival owing the groups what `AgMArrive` says, every move the combined component's. -/
def agMeetGhost (X : Type) (cy : BarCarry Blk Loc Cell Info := BarCarry.none)
    (rc : RdvCarry Blk Loc Cell Info := RdvCarry.none)
    (ap : AgPlan Blk Loc Cell Info := AgPlan.none) :
    PGhost X σ μ E C R Blk Loc Cell Info :=
  let K : PGhost X σ μ E C R Blk Loc Cell Info := syncGhost X cy rc
  { St := SyncG X Blk Loc Cell Info × AgMG Blk Loc Cell Info
    V := SyncV X Blk Loc Cell Info × AgMV Loc
    Gift := K.Gift
    ix := fun g => K.ix g.1
    view := fun g t => (K.view g.1 t, g.2.view t)
    start := fun x₀ => (K.start x₀, AgMG.empty)
    empty := (K.empty, fun _ => AgMTv.none)
    Ok := fun g k => K.Ok g.1 k ∧ g.2.Ok ap g.1.2.2.1 k
    Hold := fun g k => K.Hold g.1 k ∗ g.2.held
    Fresh := fun i v n => K.Fresh i v.1 n
    GiftOk := fun v q => K.GiftOk v.1 q
    parent := fun v n x q => (K.parent v.1 n x q, v.2)
    child := fun q => (K.child q, fun _ => AgMTv.none)
    spawn := fun g i n x q => (K.spawn g.1 i n x q, g.2)
    Joins := fun v t xt => K.Joins v.1 t xt
    joined := fun v t => (K.joined v.1 t, v.2)
    join := fun g i t => (K.join g.1 i t, g.2)
    detached := fun v t => (K.detached v.1 t, v.2)
    detach := fun g i t => (K.detach g.1 i t, g.2)
    EndOk := fun x v nx => K.EndOk x v.1 nx
    ReqA := fun Inv Wt i x v r o s h a =>
      AgMArrive ap i v.1 v.2 r ∧ K.ReqA (agmFix Inv v.2) (agmFix Wt v.2) i x v.1 r o s h a
    Ob := fun Inv Wt => ∀ a, K.Ob (agmFix Inv a) (agmFix Wt a)
    start_ok := fun x₀ m s₀ c₀ => ⟨K.start_ok x₀ m s₀ c₀, AgMG.empty_ok _⟩
    start_ix := K.start_ix
    start_view := fun x₀ => by
      show (K.view (K.start x₀) .root, _) = _
      rw [K.start_view x₀]; rfl
    start_hold := fun x₀ m s₀ c₀ => by
      show (K.Hold (K.start x₀) _ ∗ AgMG.empty.held) = emp
      rw [K.start_hold, AgMG.held_empty, sep_emp]
    hold_bars := fun g k k' h => by
      show (K.Hold g.1 k' ∗ _) = (K.Hold g.1 k ∗ _)
      rw [K.hold_bars g.1 k k' h]
    fresh := fun g k i th c hok hth hst hn => K.fresh g.1 k i th c hok.1 hth hst hn
    ok_step := fun p po g k i th c l nx s' hok hjd hids hth hst hr hf hch hend =>
      ⟨K.ok_step p po g.1 k i th c l nx s' hok.1 hjd hids hth hst hr hf hch hend,
        hok.2.mono fun _ ht => (StepCase.step hth hst hr hf).has_mono ht⟩
    ok_spawn := fun p po g k i th c l c₀ s₀ f s' x q kd hok hjd hids hth hst hr hq =>
      ⟨K.ok_spawn p po g.1 k i th c l c₀ s₀ f s' x q kd hok.1 hjd hids hth hst hr hq,
        hok.2.give th.next q.2.2 fun _ ht =>
          (StepCase.step (po := po) hth hst hr rfl).has_mono ht⟩
    view_spawn := fun g k i th c x q hok hth hst hn hq => by
      obtain ⟨h1, h2, h3⟩ := K.view_spawn g.1 k i th c x q hok.1 hth hst hn hq
      refine ⟨?_, ?_, fun j hji hjn => ?_⟩
      · show (_, _) = (_, _)
        rw [h1]
      · show (_, _) = (_, _)
        rw [h2, AgMG.view_absent hok.2 hn]
      · show (_, _) = (_, _)
        rw [h3 j hji hjn]
    ix_spawn := fun g i n x q j => K.ix_spawn g.1 i n x q j
    hold_spawn := fun g i n x q k => by
      show (K.Hold _ k ∗ _) = (K.Hold _ k ∗ _)
      rw [K.hold_spawn]
    join_ix := fun g k i t xt hok hJ => K.join_ix g.1 k i t xt hok.1 hJ
    join_live := fun g k i t xt hok hi hJ => K.join_live g.1 k i t xt hok.1 hi hJ
    join_one := fun g k i j t xi xj hok hi hj => K.join_one g.1 k i j t xi xj hok.1 hi hj
    ok_join := fun g k i th u t f r xt hok hjd hids hth hst hu hus huj hJ => by
      refine ⟨K.ok_join g.1 k i th u t f r xt hok.1 hjd hids hth hst hu hus huj hJ,
        hok.2.of_ids ?_⟩
      have hit : i ≠ t := fun e => by
        subst e; rw [hth] at hu; cases hu; rw [hst] at hus; cases hus
      unfold Cfg.wake
      rw [Cfg.ids_upd _ (by simpa using Cfg.get_id hth), Cfg.ids_upd _ (by simpa using Cfg.get_id hu)]
    view_join := fun g k i t xt u r hok hu hus huj hJ => by
      obtain ⟨h1, h2⟩ := K.view_join g.1 k i t xt u r hok.1 hu hus huj hJ
      refine ⟨?_, fun j hji hjt => ?_⟩
      · show (_, _) = (_, _)
        rw [h1]
      · show (_, _) = (_, _)
        rw [h2 j hji hjt]
    ix_join := fun g i t => K.ix_join g.1 i t
    hold_join := fun g i t k => by
      show (K.Hold (K.join g.1 i t) k ∗ _) = (K.Hold g.1 k ∗ _)
      rw [K.hold_join g.1 i t k]
    ok_wake := fun g k i th q c hok hjd hids hth hst hq =>
      ⟨K.ok_wake g.1 k i th q c hok.1 hjd hids hth hst hq,
        hok.2.of_ids (Cfg.ids_upd _ (by simpa using Cfg.get_id hth))⟩
    ok_detach := fun g k i th u t c xt hok hjd hids hth hst hu huj hud hJ =>
      ⟨K.ok_detach g.1 k i th u t c xt hok.1 hjd hids hth hst hu huj hud hJ,
        hok.2.of_ids (Cfg.ids_detachT _ _ hth hu)⟩
    view_detach := fun g k i t xt hok hJ => by
      obtain ⟨h1, h2⟩ := K.view_detach g.1 k i t xt hok.1 hJ
      refine ⟨?_, fun j hji => ?_⟩
      · show (_, _) = (_, _)
        rw [h1]
      · show (_, _) = (_, _)
        rw [h2 j hji]
    ix_detach := fun g i t => K.ix_detach g.1 i t
    hold_detach := fun g i t k => by
      show (K.Hold (K.detach g.1 i t) k ∗ _) = (K.Hold g.1 k ∗ _)
      rw [K.hold_detach g.1 i t k]
    bar_step := fun Inv Post Wt hob g k k' i th r l hok hjd hids hth hst hb th' hth' o s h a ha => by
      obtain ⟨-, hidsk, -⟩ := Cfg.barMove_keeps hth hb
      obtain ⟨a₁, a₂, h₁₂, ⟨hArr, hR⟩, hH⟩ := ha
      obtain ⟨b₁, b₂, hb₁₂, hS, hG⟩ := hH
      obtain ⟨c, hc₁, hc₂⟩ := Res.Join.assoc hb₁₂.comm h₁₂.comm
      obtain ⟨g₁, hok₁, hix, -, hvo, hA', hslots⟩ := syncGhost_bar_step_slots (cy := cy) (rc := rc)
        (hob (g.2.view i)) hok.1 hjd hids hth hst hb hth' (a := c) ⟨a₁, b₁, hc₁.comm, hR, hS⟩
      refine ⟨(g₁, g.2), ⟨hok₁, (hok.2.barStep hslots rfl hArr).of_ids hidsk⟩, hix,
        fun j hj => ?_, ?_⟩
      · show (SyncG.view g₁ j, g.2.view j) = (SyncG.view g.1 j, g.2.view j)
        rw [hvo j hj]
      · obtain ⟨d₁, d₂, hd, hS₁, hH₁⟩ := hA'
        obtain ⟨e, he₁, he₂⟩ := Res.Join.assoc hd hc₂.comm
        refine ⟨d₁, e, he₂, ?_, d₂, b₂, he₁, hH₁, hG⟩
        revert hS₁
        cases hs' : th'.status with
        | run c => exact id
        | done v => exact id
        | blocked w =>
          cases w with
          | join t f => exact id
          | cond q c => exact id
          | detach t c => exact id
          | bar q =>
            intro hq
            refine ⟨?_, hq⟩
            cases q with
            | rdv q' =>
              cases q' with
              | meet r' key ms val kd f =>
                exact absurd hs' (barMove_not_meet hth hb hth' r' key ms val kd f)
              | _ => trivial
            | _ => trivial
    bar_fault := fun Inv Wt hob g k k' i th r l b why o s h hok hjd hids hth hst ha hb =>
      K.bar_fault (agmFix Inv (g.2.view i)) (agmFix Wt (g.2.view i)) (hob _) g.1 k k' i th r l b why
        o s h hok.1 hjd hids hth hst (let ⟨a, ha⟩ := ha; ⟨a, ha.2⟩) hb }

end FVM.Concurrency
