import FVM.Libraries.GpuKit.LogicSync
import FVM.Libraries.Concurrency.PoolLogic.AgreedMeet.Parts

/-!
# The launch rule with agreed groups closed at a meeting

The launch rule of the combined logic (`syncLaunchSpec`, `FVM.GpuKit.LogicSync`) for threads that
also write one value to shared cells with no order between their writes, in groups that a meeting
of a rendezvous closes (`AgMSpec`, `PoolLogic.AgreedMeet`; docs: pool logic, "Agreed groups closed
at a meeting"). The plan of the groups (`AgPlan`, keyed by the rendezvous's protocols) is a
parameter of the launch, as what barrier phases and meetings carry are. Provisional: no language
uses this module yet, so a release may change it without an alias.

**What the language supplies** (`AgMLaunchSpec`): what `SyncLaunchSpec` asks, the threads'
specification by its parts under the rule (`AgMSyncSpec` at the plan), each thread starting with
no group seen (`AgMTv.none`). The host opens, writes and takes no group: its steps use none.

**The launch rule** (`agmLaunchSpec`): the launch then has a specification by its parts under the
rule, at indices `LaunchIdx`, its host's steps proved here as `syncLaunchSpec`'s; a thread's step
uses the group its specification names, its view of the groups unchanged by the lift. So the
rule's adequacy, safety and absence of faults hold for the whole launch, from a start where the
host owns `S₀`: `agm_launch_no_bar_fault`, `agm_launch_no_join_fault`, `agm_launch_done` (with
`agm_launch_done_of`), `agm_launch_safety_kind`, `agm_launch_fault_kind`, `agm_launch_run_safe`,
and the `_ready` forms from the configuration after the set-up (`agm_launch_ready`).

A step that uses no group names an act that gives nothing back (`AgMAct.stay`), at some values of
the cells, so the rule asks for a cell value to exist (`Nonempty Cell`).
-/

namespace FVM.GpuKit

open FVM FVM.Memory FVM.SemM FVM.Concurrency MemModel MProp

variable {σ μ ε E C R M : Type} {Blk Loc Cell Info Γ : Type} {Op : Type → Type} {Err : Type}
  [MemModel μ Blk Loc Cell Info Γ Op Err] {Y : Type}

/-! ## The specification -/

/-- **A launch's specification under the rule for groups meetings close**, what the language
supplies, at what barrier phases carry `cy`, what meetings carry `rc` and the plan of the groups
`ap`: as `SyncLaunchSpec`, the threads' specification an `AgMSyncSpec`, each thread starting with no
group seen. -/
structure AgMLaunchSpec (lc : Launch σ μ ε E C R M) (Y : Type)
    (cy : BarCarry Blk Loc Cell Info := BarCarry.none)
    (rc : RdvCarry Blk Loc Cell Info := RdvCarry.none)
    (ap : AgPlan Blk Loc Cell Info := AgPlan.none) where
  /-- the specification of the language's thread program, by its parts, under the rule -/
  ts : AgMSyncSpec lc.tp Y cy rc ap
  /-- thread `i`'s index in it -/
  y : Nat → Y
  /-- the protocol of the plan's barrier `k` -/
  proto : Nat → BarProtocol Blk Loc Cell Info
  /-- thread `i`'s slot of the plan's barrier `k`, if it is a member -/
  slot : Nat → Nat → Option Nat
  /-- the resource the host hands thread `i` at its spawn -/
  pre : Nat → MProp Blk Loc Cell Info
  /-- each protocol has its barrier's size, positive, and strictness -/
  proto_ok : ∀ k b, lc.plan[k]? = some b →
    (proto k).slots = b.size ∧ (proto k).strict = b.strict ∧ 0 < b.size
  /-- launch barriers have no completion rights -/
  proto_rights : ∀ k, (proto k).rights = 0 := by intro _; rfl
  /-- launch barriers have no observer rights -/
  proto_observers : ∀ k, (proto k).observers = 0 := by intro _; rfl
  /-- a thread's slot is a slot of a barrier of the plan -/
  slot_lt : ∀ i k s, i < lc.threads → slot i k = some s → k < lc.plan.length ∧ s < (proto k).slots
  /-- no two threads hold one slot -/
  slot_inj : ∀ i i' k s, i < lc.threads → i' < lc.threads → slot i k = some s →
    slot i' k = some s → i = i'
  /-- every slot of every barrier is a thread's -/
  slot_all : ∀ k s, k < lc.plan.length → s < (proto k).slots →
    ∃ i, i < lc.threads ∧ slot i k = some s
  /-- the protocol of the launch's rendezvous `k` -/
  rproto : Nat → RdvProtocol Blk Loc Cell Info
  /-- each rendezvous protocol has its rendezvous's strictness and exit order -/
  rproto_ok : ∀ k r, lc.rdvs[k]? = some r →
    (rproto k).strict = r.strict ∧ (rproto k).exitOrd = r.exitOrd
  /-- a rendezvous's members are threads of the launch -/
  rmembers : ∀ k t, k < lc.rdvs.length → t ∈ (rproto k).slots →
    ∃ i, i < lc.threads ∧ t = lc.tid i
  /-- **the threads' start**: as `SyncLaunchSpec.start`, the thread seeing no group -/
  start : ∀ i ids o m a, i < lc.threads → ids.length = lc.plan.length + lc.rdvs.length →
    (ids.take lc.plan.length).Nodup →
    ids.drop lc.plan.length =
      (List.range' lc.plan.length lc.rdvs.length).map Tid.root.child → pre i a →
    ts.Inv (lc.tid i) (y i)
      ((Perms.empty, slotView proto (fun k s => slot i k = some s) (ids.take lc.plan.length),
        rdvSlotView rproto (ids.drop lc.plan.length) (lc.tid i), 0), fun _ => AgMTv.none)
      (lc.init i ids) o (lc.tp.L.set m (lc.st i ids)) [] a
  /-- the host's resource before its set-up -/
  S₀ : SAssn Blk Loc Cell Info σ E
  /-- the set-up's error assertion -/
  QE₀ : SEAssn Blk Loc Cell Info ε σ E
  /-- **the set-up**: from `S₀`, the host's set-up ends with the shared resource beside every
  thread's resource -/
  setup_ok : LTriple lc.tp.L lc.setup S₀
    (fun _ => withS lc.tp.L ts.S fun _ _ _ => sepAll (List.range lc.threads) pre) QE₀ fun _ => True

namespace AgMLaunchSpec

variable {lc : Launch σ μ ε E C R M} {cy : BarCarry Blk Loc Cell Info}
  {rc : RdvCarry Blk Loc Cell Info} {ap : AgPlan Blk Loc Cell Info}

/-- **What thread `i` leaves the host**: its postcondition, at some id, result and point. -/
def doneR (sp : AgMLaunchSpec (Blk := Blk) (Loc := Loc) (Cell := Cell) (Info := Info) lc Y cy rc ap)
    (i : Nat) : MProp Blk Loc Cell Info :=
  fun a => ∃ t v o s h, sp.ts.Post t (sp.y i) v o s h a

/-- The barrier slots no thread before `i` holds: what the host holds before spawning thread
`i`. -/
def left (sp : AgMLaunchSpec (Blk := Blk) (Loc := Loc) (Cell := Cell) (Info := Info) lc Y cy rc ap)
    (i k s : Nat) : Prop :=
  s < (sp.proto k).slots ∧ ∀ j, j < i → sp.slot j k ≠ some s

/-- **The launch's running assertion**: the host's, as `SyncLaunchSpec.Inv`'s at its view at the
combined component, whatever its view of the groups; a launched thread's, with permissions of
launched threads only, the thread specification's. -/
def Inv (sp : AgMLaunchSpec (Blk := Blk) (Loc := Loc) (Cell := Cell) (Info := Info) lc Y cy rc ap) :
    Tid → LaunchIdx Y → SyncV (LaunchIdx Y) Blk Loc Cell Info × AgMV Loc → LaunchCtl C →
      SAssn Blk Loc Cell Info σ E
  | t, .host, v, .create ids => fun _ _ _ a => t = .root ∧
    ids.length ≤ lc.plan.length + lc.rdvs.length ∧ (ids.take lc.plan.length).Nodup ∧
    ids.drop lc.plan.length =
      (List.range' lc.plan.length (ids.length - lc.plan.length)).map Tid.root.child ∧
    v.1.1 = Perms.empty ∧
    v.1.2.1 = slotView sp.proto (fun k s => s < (sp.proto k).slots) (ids.take lc.plan.length) ∧
    v.1.2.2.1 = rdvSelView sp.rproto (fun _ _ => True) (ids.drop lc.plan.length) ∧
    v.1.2.2.2 = ids.length ∧ sepAll (List.range lc.threads) sp.pre a
  | t, .host, v, .spawn ids i ts => fun _ _ _ a => t = .root ∧ i ≤ lc.threads ∧ ts.length = i ∧
    ids.length = lc.plan.length + lc.rdvs.length ∧ (ids.take lc.plan.length).Nodup ∧
    ids.drop lc.plan.length = (List.range' lc.plan.length lc.rdvs.length).map Tid.root.child ∧
    ts.Nodup ∧ v.1.2.1 = slotView sp.proto (sp.left i) (ids.take lc.plan.length) ∧
    v.1.2.2.1 = rdvSelView sp.rproto (lc.rleft i) (ids.drop lc.plan.length) ∧
    v.1.2.2.2 = ids.length + i ∧ (∀ j (h : j < ts.length), v.1.1 ts[j] = some (.thread (sp.y j))) ∧
    sepAll (List.range' i (lc.threads - i)) sp.pre a
  | _, .host, v, .join ts k => fun _ _ _ a => ts.length + k = lc.threads ∧ ts.Nodup ∧
    (∀ b s, v.1.2.1 b s = none) ∧ (∀ r t, v.1.2.2.1 r t = none) ∧
    (∀ j (h : j < ts.length), v.1.1 ts[j] = some (.thread (sp.y (k + j)))) ∧
    sepAll (List.range k) sp.doneR a
  | t, .thread y, v, .thread c => fun o s h a => v.1.1 = liftP (lowerP v.1.1) ∧
    sp.ts.Inv t y ((lowerP v.1.1, v.1.2), v.2) c o s h a
  | _, _, _, _ => fun _ _ _ _ => False

/-- **The launch's final assertion**: the host's, the status and every thread's postcondition; a
launched thread's, the thread specification's. -/
def Post
    (sp : AgMLaunchSpec (Blk := Blk) (Loc := Loc) (Cell := Cell) (Info := Info) lc Y cy rc ap) :
    Tid → LaunchIdx Y → R → SAssn Blk Loc Cell Info σ E
  | _, .host, r => fun _ _ _ a => r = lc.ok ∧ sepAll (List.range lc.threads) sp.doneR a
  | t, .thread y, r => sp.ts.Post t y r

/-- **The launch's blocked assertion**: the host's at a join of the thread of index `k`, holding no
slot; a launched thread's, at a wait of the language mapped, the thread specification's. -/
def Wt (sp : AgMLaunchSpec (Blk := Blk) (Loc := Loc) (Cell := Cell) (Info := Info) lc Y cy rc ap) :
    Tid → LaunchIdx Y → SyncV (LaunchIdx Y) Blk Loc Cell Info × AgMV Loc →
      Wait μ (LaunchCtl C) R → SAssn Blk Loc Cell Info σ E
  | _, .host, v, .join t f => fun _ _ _ a => ∃ ts k, (∀ r, f r = .join ts (k + 1)) ∧
    v.1.1 t = some (.thread (sp.y k)) ∧ ts.length + k + 1 = lc.threads ∧ (t :: ts).Nodup ∧
    (∀ b s, v.1.2.1 b s = none) ∧ (∀ r u, v.1.2.2.1 r u = none) ∧
    (∀ j (h : j < ts.length), v.1.1 ts[j] = some (.thread (sp.y (k + 1 + j)))) ∧
    sepAll (List.range k) sp.doneR a
  | _, .host, _, _ => fun _ _ _ _ => False
  | t, .thread y, v, w => fun o s h a => v.1.1 = liftP (lowerP v.1.1) ∧
    ∃ w₀ : Wait μ C R, w = w₀.mapCtl .thread ∧ sp.ts.Wt t y ((lowerP v.1.1, v.1.2), v.2) w₀ o s h a

/-- **The launch's error assertion**: a launched thread's, the thread specification's; the host's
steps do not err. -/
def QE (sp : AgMLaunchSpec (Blk := Blk) (Loc := Loc) (Cell := Cell) (Info := Info) lc Y cy rc ap) :
    Tid → LaunchIdx Y → SyncV (LaunchIdx Y) Blk Loc Cell Info × AgMV Loc → LaunchCtl C →
      SEAssn Blk Loc Cell Info ε σ E
  | t, .thread y, v, .thread c => sp.ts.QE t y ((lowerP v.1.1, v.1.2), v.2) c
  | _, _, _, _ => fun _ _ _ _ => False

/-- **The group a step uses**: a launched thread's, the thread specification's; the host's,
none. -/
def uses
    (sp : AgMLaunchSpec (Blk := Blk) (Loc := Loc) (Cell := Cell) (Info := Info) lc Y cy rc ap) :
    Tid → LaunchIdx Y → SyncV (LaunchIdx Y) Blk Loc Cell Info × AgMV Loc → LaunchCtl C →
      Option AgMUse
  | t, .thread y, v, .thread c => sp.ts.uses t y ((lowerP v.1.1, v.1.2), v.2) c
  | _, _, _, _ => none

end AgMLaunchSpec

/-! ## The host's steps and the threads' steps -/

namespace AgMLaunchSpec

open Classical

variable {lc : Launch σ μ ε E C R M} {cy : BarCarry Blk Loc Cell Info}
  {rc : RdvCarry Blk Loc Cell Info} {ap : AgPlan Blk Loc Cell Info}
  (sp : AgMLaunchSpec (Blk := Blk) (Loc := Loc) (Cell := Cell) (Info := Info) lc Y cy rc ap)

/-- A launched thread's assertion from the thread specification's, permissions lifted. -/
theorem inv_lift {t : Tid} {y : Y} {P : Perms Y} {BV : BarView Blk Loc Cell Info}
    {RV : RdvView Blk Loc Cell Info} {kd : Nat} {q : AgMV Loc} {c : C} {o : Orc} {s : σ}
    {h : List E} {a : Res Blk Loc Cell Info} (hI : sp.ts.Inv t y ((P, BV, RV, kd), q) c o s h a) :
    sp.Inv t (.thread y) ((liftP P, BV, RV, kd), q) (.thread c) o s h a :=
  ⟨by rw [lowerP_liftP], by simp only [lowerP_liftP]; exact hI⟩

/-- A launched thread's blocked assertion from the thread specification's, its wait mapped. -/
theorem wt_lift {t : Tid} {y : Y} {P : Perms Y} {BV : BarView Blk Loc Cell Info}
    {RV : RdvView Blk Loc Cell Info} {kd : Nat} {q : AgMV Loc} {w : Wait μ C R} {o : Orc} {s : σ}
    {h : List E} {a : Res Blk Loc Cell Info} (hW : sp.ts.Wt t y ((P, BV, RV, kd), q) w o s h a) :
    sp.Wt t (.thread y) ((liftP P, BV, RV, kd), q) (w.mapCtl .thread) o s h a :=
  ⟨by rw [lowerP_liftP], w, rfl, by simp only [lowerP_liftP]; exact hW⟩

/-- **A thread's request, its controls mapped**: what the thread specification's assertions ask
at a request of the combined component gives what the launch's ask at the mapped request. -/
theorem req_lift {t : Tid} {y : Y} {P : Perms Y} {BV : BarView Blk Loc Cell Info}
    {RV : RdvView Blk Loc Cell Info} {kd : Nat} {q : AgMV Loc} {r : BarReq C} {o : Orc} {s : σ}
    {h : List E} {a : Res Blk Loc Cell Info}
    (hn : syncRequestAssn cy.carryIn rc.meetIn (agmFix sp.ts.Inv q) (agmFix sp.ts.Wt q) t y
      (P, BV, RV, kd) r o s h a) :
    syncRequestAssn cy.carryIn rc.meetIn (agmFix sp.Inv q) (agmFix sp.Wt q) t (.thread y)
      (liftP P, BV, RV, kd) (r.mapCtl .thread) o s h a := by
  rcases r with ⟨n, st, f, eo⟩ | ⟨b, key, c, opt⟩ | ⟨b, n, c⟩ | ⟨b, dk, c⟩ | ⟨b, sel, f⟩ |
    ⟨b, c⟩ | q'
  · intro hb
    obtain ⟨π, h1, h2, h3⟩ := hn hb
    exact ⟨π, h1, h2, sp.inv_lift h3⟩
  · obtain ⟨hc, hn⟩ := hn
    refine ⟨hc, ?_⟩
    cases har : opt.arrives with
    | true =>
      simp only [barRequestAssn, har] at hn ⊢
      cases hwt : opt.wait with
      | true =>
        simp only [hwt] at hn ⊢
        obtain ⟨hopt, sl, π, m, h1, h2, h3, h4, h5, h6, hp, hk, W, hW1, hW2, hW3, a₁, a₂, hj, h7,
          h8⟩ := hn
        exact ⟨hopt, sl, π, m, h1, h2, h3, h4, h5, h6, hp, hk, W, hW1, hW2, hW3, a₁, a₂, hj, h7,
          sp.wt_lift h8⟩
      | false =>
        simp only [hwt] at hn ⊢
        obtain ⟨hopt, sl, π, m, h1, h2, h3, h4, h5, hk, W, hW1, hW2, hW3, a₁, a₂, hj, h7, h8⟩ := hn
        exact ⟨hopt, sl, π, m, h1, h2, h3, h4, h5, hk, W, hW1, hW2, hW3, a₁, a₂, hj, h7,
          sp.inv_lift h8⟩
    | false =>
      simp only [barRequestAssn, har] at hn ⊢
      obtain ⟨hopt, cr, π, n, h1, h2, h3, hb, a₁, a₂, hj, h4, h5⟩ := hn
      exact ⟨hopt, cr, π, n, h1, h2, h3, hb, a₁, a₂, hj, h4, sp.inv_lift h5⟩
  · exact sp.wt_lift hn
  · obtain ⟨sl, π, h1, h0, h2, h3⟩ := hn
    exact ⟨sl, π, h1, h0, h2, sp.inv_lift h3⟩
  · rcases hn with ⟨sl, π, m, h1, h2, h3, h4⟩ | ⟨c, π, h1, h2, h3, h4⟩ |
      ⟨c, π, m, h1, h2, h3, h4, h5, h6, h7⟩
    · exact .inl ⟨sl, π, m, h1, h2, sp.inv_lift h3, sp.wt_lift h4⟩
    · exact .inr (.inl ⟨c, π, h1, h2, sp.inv_lift h3, sp.inv_lift h4⟩)
    · exact .inr (.inr ⟨c, π, m, h1, h2, h3, h4, h5, sp.inv_lift h6, sp.inv_lift h7⟩)
  · obtain ⟨hπ, h1⟩ := hn
    exact ⟨hπ, sp.inv_lift h1⟩
  · rcases q' with ⟨st, f, eo⟩ | ⟨r, key, ms, val, dk, f⟩ | ⟨r, n, f⟩ | ⟨r, dk, c⟩
    · obtain ⟨π, h1, h2, h3⟩ := hn
      exact ⟨π, h1, h2, sp.inv_lift h3⟩
    · obtain ⟨hc, W, hW1, hW2, hW3, π, p, j, h1, h2, h3, h4, h5, h6, h7, h8, a₁, a₂, hj,
        h10, h11⟩ := hn
      exact ⟨hc, W, hW1, hW2, hW3, π, p, j, h1, h2, h3, h4, h5, h6, h7, h8, a₁, a₂, hj,
        h10, fun n => sp.wt_lift (h11 n)⟩
    · exact sp.wt_lift hn
    · obtain ⟨π, p, h1, h2, h4⟩ := hn
      exact ⟨π, p, h1, h2, sp.inv_lift h4⟩

/-- **A thread's step end, its controls mapped**: what the thread specification asks after a step
gives what the launch's asks after the mapped step, at the same view of the groups. -/
theorem agmNextAssn_mapCtl {L : Lens σ μ} {t : Tid} {y : Y} {P : Perms Y}
    {BV : BarView Blk Loc Cell Info} {RV : RdvView Blk Loc Cell Info} {kd : Nat} {q : AgMV Loc}
    {nx : Next σ μ C R} {o : Orc} {s : σ} {h : List E} {a : Res Blk Loc Cell Info}
    (hn : agmNextAssn cy rc ap sp.ts.Inv sp.ts.Post sp.ts.Wt L t y ((P, BV, RV, kd), q) nx o s h
      a) :
    agmNextAssn cy rc ap sp.Inv sp.Post sp.Wt L t (.thread y) ((liftP P, BV, RV, kd), q)
      (nx.mapCtl .thread) o s h a := by
  cases nx with
  | cont c => exact ⟨hn.1, sp.inv_lift hn.2⟩
  | done r => exact ⟨hn.1, hn.2⟩
  | spawn c₀ s₀ k dk =>
    have hPn : ∀ n, liftP P n = none → P n = none := fun n h => by simpa [liftP] using h
    cases dk
    · intro o' hP
      obtain ⟨y', Q, W, U, hQ, hW, hU, a₁, a₂, hj, h₁, h₂⟩ := hn o' (hPn _ hP)
      refine ⟨.thread y', liftP Q, W, U, liftP_sub hQ, hW, hU, a₁, a₂, hj, ?_, sp.inv_lift h₂⟩
      show sp.Inv t (.thread y) ((((liftP P).without (liftP Q)).add (t.child kd) (.thread y'),
        BV.without W, RV.without U, kd + 1), q) (.thread (k (t.child kd))) o s h a₁
      rw [← liftP_without, ← liftP_add]
      exact sp.inv_lift h₁
    · intro o' hP
      obtain ⟨y', Q, W, U, hQ, hW, hU, h₁, h₂⟩ := hn o' (hPn _ hP)
      refine ⟨.thread y', liftP Q, W, U, liftP_sub hQ, hW, hU, ?_, sp.inv_lift h₂⟩
      show sp.Inv t (.thread y) ((((liftP P).without (liftP Q)).add (t.child kd) (.thread y'),
        BV.without W, RV.without U, kd + 1), q) (.thread (k (t.child kd))) o s h a
      rw [← liftP_without, ← liftP_add]
      exact sp.inv_lift h₁
  | block w =>
    rcases w with ⟨t', f⟩ | ⟨q', c⟩ | r | ⟨t', c⟩
    · obtain ⟨he, ⟨xt, hxt⟩, hW⟩ := hn
      exact ⟨he, ⟨.thread xt, by
        show liftP P t' = _; simp [liftP, show P t' = some xt from hxt]⟩, sp.wt_lift hW⟩
    · exact ⟨hn.1, sp.wt_lift hn.2⟩
    · obtain ⟨he, harr, hreq⟩ := hn
      refine ⟨?_, ?_, sp.req_lift hreq⟩
      · rcases r with _ | _ | _ | _ | _ | _ | (_ | _ | _ | _) <;>
          first | trivial | exact (id he : False).elim
      · rcases r with _ | _ | _ | _ | _ | _ | (_ | _ | _ | _) <;> exact harr
    · obtain ⟨he, ⟨xt, hxt⟩, hI⟩ := hn
      refine ⟨he, ⟨.thread xt, by
        show liftP P t' = _; simp [liftP, show P t' = some xt from hxt]⟩, ?_⟩
      show sp.Inv t (.thread y) (((liftP P).erase t', BV, RV, kd), q) (.thread c) o s h a
      rw [← liftP_erase]
      exact sp.inv_lift hI

/-- The host's barrier view before it spawns thread `i`, once every thread has its slots: none. -/
theorem left_none {bars : List Tid} (hlen : bars.length = lc.plan.length) (b : Tid) (s : Nat) :
    slotView sp.proto (sp.left lc.threads) bars b s = none := by
  refine slotView_none _ (fun k s hk ⟨hs, hno⟩ => ?_) b s
  obtain ⟨i, hi, hsl⟩ := sp.slot_all k s (hlen ▸ hk) hs
  exact hno i hi hsl

/-- The host's rendezvous view once every thread has its slots: none. -/
theorem rleft_none {rids : List Tid} (hlen : rids.length = lc.rdvs.length) (r t : Tid) :
    rdvSelView sp.rproto (lc.rleft lc.threads) rids r t = none := by
  refine rdvSelView_none _ (fun k t hk ht hno => ?_) r t
  obtain ⟨i, hi, rfl⟩ := sp.rmembers k t (hlen ▸ hk) ht
  exact hno i hi rfl

/-- **The host's creation step.** -/
theorem host_create (t : Tid) (v : SyncV (LaunchIdx Y) Blk Loc Cell Info × AgMV Loc)
    (ids : List Tid)
    {o : Orc} {s : σ} {h : List E} {a : Res Blk Loc Cell Info}
    (hI : sp.Inv t .host v (.create ids) o s h a) :
    agmNextAssn cy rc ap sp.Inv sp.Post sp.Wt lc.tp.L t .host v
      (hostCreateAll lc.plan lc.rdvs ids .create (.spawn ids 0 [])) o s h a := by
  obtain ⟨rfl, hlen, hnd, hdrop, hP, hBV, hRV, hkd, hr⟩ := hI
  unfold hostCreateAll
  cases hb : lc.plan[ids.length]? with
  | some bn =>
    obtain ⟨hsl, hst, hpos⟩ := sp.proto_ok _ _ hb
    have hlt : ids.length < lc.plan.length := (List.getElem?_eq_some_iff.1 hb).1
    have htk : ids.take lc.plan.length = ids := List.take_of_length_le (by omega)
    have hdk : ids.drop lc.plan.length = [] := List.drop_of_length_le (by omega)
    rw [htk] at hnd hBV
    refine ⟨trivial, trivial, fun hb' => ?_⟩
    generalize Tid.root.child v.1.2.2.2 = b at hb' ⊢
    refine ⟨sp.proto ids.length, hsl, hst, ?_⟩
    have hnb : b ∉ ids := by
      intro hm
      have hk := List.idxOf_lt_length_iff.2 hm
      have h0 : v.1.2.1 b 0 = none := hb' 0
      have hb2 := List.getElem_idxOf hk
      rw [hBV, ← hb2, slotView_getElem _ hnd hk] at h0
      obtain ⟨bn', hbn'⟩ : ∃ bn', lc.plan[ids.idxOf b]? = some bn' :=
        ⟨_, List.getElem?_eq_getElem (by omega)⟩
      obtain ⟨h1, -, h3⟩ := sp.proto_ok _ _ hbn'
      simp only [h1, h3, ↓reduceIte] at h0
      cases h0
    have hk' : (ids ++ [b]).length ≤ lc.plan.length := by simp; omega
    refine ⟨rfl, by simp; omega, ?_, ?_, hP, ?_, ?_, ?_, hr⟩
    · rw [List.take_of_length_le hk']
      refine List.nodup_append.2 ⟨hnd, by simp, ?_⟩
      intro x hx y hy; simp at hy; subst hy; exact fun e => hnb (e ▸ hx)
    · rw [List.drop_of_length_le hk', show (ids ++ [b]).length - lc.plan.length = 0 by omega]
      rfl
    · show v.1.2.1.add b (sp.proto ids.length) = _
      rw [hBV, List.take_of_length_le hk']
      exact slotView_add _ hnb (sp.proto_rights _) (sp.proto_observers _)
    · show v.1.2.2.1 = _
      rw [hRV, hdk, List.drop_of_length_le hk']
    · show v.1.2.2.2 + 1 = _
      simp [hkd]
  | none =>
    have hge : lc.plan.length ≤ ids.length := List.getElem?_eq_none_iff.1 hb
    have htk' : ∀ x : Tid, (ids ++ [x]).take lc.plan.length = ids.take lc.plan.length :=
      fun _ => List.take_append_of_le_length hge
    have hdl : (ids.drop lc.plan.length).length = ids.length - lc.plan.length := by simp
    cases hr' : lc.rdvs[ids.length - lc.plan.length]? with
    | some rn =>
      obtain ⟨hst, heo⟩ := sp.rproto_ok _ _ hr'
      have hlt : ids.length - lc.plan.length < lc.rdvs.length :=
        (List.getElem?_eq_some_iff.1 hr').1
      refine ⟨trivial, trivial, sp.rproto (ids.length - lc.plan.length), hst, heo, ?_⟩
      show sp.Inv .root .host ((v.1.1, v.1.2.1,
        v.1.2.2.1.add (Tid.root.child v.1.2.2.2) (sp.rproto (ids.length - lc.plan.length)),
        v.1.2.2.2 + 1), v.2) (.create (ids ++ [Tid.root.child v.1.2.2.2])) o s h a
      rw [hkd]
      have hnr : Tid.root.child ids.length ∉ ids.drop lc.plan.length := by
        rw [hdrop]
        intro hm
        obtain ⟨x, hx, he⟩ := List.mem_map.1 hm
        rw [Tid.child_inj] at he
        rw [List.mem_range'_1] at hx
        omega
      refine ⟨rfl, by simp; omega, by rw [htk']; exact hnd, ?_, hP, by rw [htk']; exact hBV, ?_,
        by simp, hr⟩
      · rw [List.drop_append_of_le_length hge, hdrop, List.length_append, List.length_singleton,
          show ids.length + 1 - lc.plan.length = (ids.length - lc.plan.length) + 1 by omega,
          List.range'_concat, List.map_append]
        simp only [List.map_cons, List.map_nil, List.cons.injEq, Tid.child_inj, and_true,
          true_and, List.append_cancel_left_eq]
        omega
      · show v.1.2.2.1.add _ _ = _
        rw [List.drop_append_of_le_length hge, hRV, ← hdl]
        exact rdvSelView_add _ hnr
    | none =>
      have hge2 : lc.rdvs.length ≤ ids.length - lc.plan.length :=
        List.getElem?_eq_none_iff.1 hr'
      have hil : ids.length = lc.plan.length + lc.rdvs.length := by omega
      refine ⟨trivial, rfl, Nat.zero_le _, rfl, hil, hnd, ?_, List.nodup_nil, ?_, ?_,
        by rw [hkd]; rfl, fun j h => absurd h (Nat.not_lt_zero _),
        by simpa [List.range_eq_range'] using hr⟩
      · rw [hdrop, show ids.length - lc.plan.length = lc.rdvs.length by omega]
      · rw [hBV]; exact slotView_congr _ fun k s _ => by simp [left]
      · rw [hRV]; exact rdvSelView_congr _ fun k t _ _ => by simp [Launch.rleft]

/-- **The host's spawn step**: the child is thread `i`, `Launch.tid i`. -/
theorem host_spawn (t : Tid) (v : SyncV (LaunchIdx Y) Blk Loc Cell Info × AgMV Loc) (ids : List Tid)
    (i : Nat) (ts : List Tid) {o : Orc} {s : σ} {h : List E} {a : Res Blk Loc Cell Info}
    (hI : sp.Inv t .host v (.spawn ids i ts) o s h a) :
    agmNextAssn cy rc ap sp.Inv sp.Post sp.Wt lc.tp.L t .host v
      (hostSpawnId lc.threads i (.thread (lc.init i ids)) (lc.st i ids)
        (fun t => .spawn ids (i + 1) (ts ++ [t])) (.join ts 0)) o s h a := by
  obtain ⟨rfl, hi, hlen, hil, hnd, hdrop, htnd, hBV, hRV, hkd, hP, hr⟩ := hI
  unfold hostSpawnId
  by_cases hin : i < lc.threads
  · simp only [hin, ↓reduceIte]
    intro o' hPn
    have hn : Tid.root.child v.1.2.2.2 = lc.tid i := by
      rw [hkd, hil]; rfl
    rw [hn] at hPn
    show ∃ (x' : LaunchIdx Y) (Q : Perms (LaunchIdx Y)) (W : BarView Blk Loc Cell Info)
        (U : RdvView Blk Loc Cell Info), Q.Sub v.1.1 ∧ W.Sub v.1.2.1 ∧ U.Sub v.1.2.2.1 ∧
      (sp.Inv .root .host (((v.1.1.without Q).add (Tid.root.child v.1.2.2.2) x', v.1.2.1.without W,
          v.1.2.2.1.without U, v.1.2.2.2 + 1), v.2)
          (.spawn ids (i + 1) (ts ++ [Tid.root.child v.1.2.2.2])) o s h ∗
        sp.Inv (Tid.root.child v.1.2.2.2) x' ((Q, W, U, 0), fun _ => AgMTv.none)
          (.thread (lc.init i ids)) o' (lc.tp.L.set (lc.tp.L.get s) (lc.st i ids)) []) a
    rw [hn]
    have hsplit : List.range' i (lc.threads - i) =
        i :: List.range' (i + 1) (lc.threads - (i + 1)) := by
      rw [show lc.threads - i = (lc.threads - (i + 1)) + 1 by omega, List.range'_succ]
    rw [hsplit] at hr
    obtain ⟨a₁, a₂, hj, hpre, hrest⟩ := hr
    have hnts : lc.tid i ∉ ts := by
      intro hm
      obtain ⟨j, hj', he⟩ := List.getElem_of_mem hm
      rw [← he, hP j hj'] at hPn; cases hPn
    refine ⟨.thread (sp.y i), Perms.empty,
      slotView sp.proto (fun k s => sp.slot i k = some s) (ids.take lc.plan.length),
      rdvSlotView sp.rproto (ids.drop lc.plan.length) (lc.tid i),
      Perms.empty_sub _, ?_, ?_, a₂, a₁, hj.comm, ?_, ?_⟩
    · rw [hBV]
      refine slotView_sub _ fun k s _ hs => ?_
      obtain ⟨-, hlt⟩ := sp.slot_lt i k s hin hs
      exact ⟨hlt, fun j hj e => by
        have := sp.slot_inj j i k s (by omega) hin e hs; omega⟩
    · rw [hRV]
      refine rdvSelView_sub _ fun k t _ _ ht j hj e => ?_
      rw [ht] at e
      have := lc.tid_inj e; omega
    · refine ⟨rfl, by omega, by simp [hlen], hil, hnd, hdrop,
        List.nodup_append.2 ⟨htnd, by simp, ?_⟩, ?_, ?_,
        by show v.1.2.2.2 + 1 = ids.length + (i + 1); omega, fun j hj' => ?_,
        hrest⟩
      · intro x hx y hy; simp at hy; subst hy; exact fun e => hnts (e ▸ hx)
      · show v.1.2.1.without _ = _
        rw [hBV, slotView_without]
        refine slotView_congr _ fun k s _ => ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, fun j hj e => ?_⟩,
          fun ⟨h1, h2⟩ => ⟨⟨h1, fun j hj => h2 j (by omega)⟩, h2 i (by omega)⟩⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
        · exact h2 j hj e
        · exact h3 e
      · show v.1.2.2.1.without _ = _
        rw [hRV]
        unfold rdvSlotView
        rw [rdvSelView_without]
        refine rdvSelView_congr _ fun k t _ _ => ⟨fun ⟨h1, h2⟩ j hj e => ?_,
          fun h2 => ⟨fun j hj => h2 j (by omega), fun e => h2 i (by omega) e⟩⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
        · exact h1 j hj e
        · exact h2 e
      · show ((v.1.1.without Perms.empty).add (lc.tid i) (.thread (sp.y i))) _ = _
        rw [Perms.without_empty]
        simp only [List.length_append, List.length_singleton] at hj'
        by_cases hjl : j < ts.length
        · rw [List.getElem_append_left hjl]
          have hne' : ts[j] ≠ lc.tid i := fun e => hnts (e ▸ List.getElem_mem hjl)
          simp [Perms.add, hne', hP j hjl]
        · have : j = ts.length := by omega
          subst this
          simp [Perms.add, hlen]
    · exact ⟨rfl, sp.start i ids o' (lc.tp.L.get s) a₁ hin hil hnd hdrop hpre⟩
  · simp only [hin, ↓reduceIte]
    have hi' : i = lc.threads := by omega
    subst hi'
    refine ⟨trivial, by omega, htnd, fun b s => ?_, fun r t => ?_,
      fun j hj' => by simpa using hP j hj',
      by simpa [sepAll] using hr⟩
    · rw [hBV]; exact sp.left_none (by simp; omega) b s
    · rw [hRV]; exact sp.rleft_none (by simp; omega) r t

/-- **The host's join step.** -/
theorem host_join (t : Tid) (v : SyncV (LaunchIdx Y) Blk Loc Cell Info × AgMV Loc)
    (ts : List Tid) (k : Nat)
    {o : Orc} {s : σ} {h : List E} {a : Res Blk Loc Cell Info}
    (hI : sp.Inv t .host v (.join ts k) o s h a) :
    agmNextAssn cy rc ap sp.Inv sp.Post sp.Wt lc.tp.L t .host v
      (hostJoinIds ts (fun ts' => .join ts' (k + 1)) lc.ok) o s h a := by
  obtain ⟨hlen, hnd, hBV, hRV, hP, hr⟩ := hI
  have hidle : v.1.2.1.Idle := fun b s π n h => by rw [hBV] at h; cases h
  have hridle : v.1.2.2.1.Idle := fun r t π p h => by rw [hRV] at h; cases h
  cases ts with
  | nil =>
    simp only [List.length_nil, Nat.zero_add] at hlen
    subst hlen
    exact ⟨⟨hidle, hridle⟩, rfl, hr⟩
  | cons t' ts =>
    refine ⟨⟨hidle, hridle⟩, ⟨_, hP 0 (by simp)⟩, ts, k, fun _ => rfl, hP 0 (by simp),
      by simp at hlen; omega, hnd, hBV, hRV, fun j hj => ?_, hr⟩
    have := hP (j + 1) (by simp; omega)
    simpa [Nat.add_assoc, Nat.add_comm 1 j] using this


end AgMLaunchSpec

/-! ## The launch rule -/

/-- **The launch rule under the rule for groups meetings close**: a launch whose language supplies
its threads' specification by its parts under the rule, its barriers' and rendezvous's protocols,
its threads' slots and resources and their start (`AgMLaunchSpec`) has a specification by its
parts under the rule, the host's steps proved here: they use no group, and give back nothing
(`AgMAct.stay` at some values of the cells, which `Nonempty Cell` provides). The guarantee of a
thread is the thread specification's or no change of the memory (the host's steps). -/
def agmLaunchSpec [Nonempty Cell] {lc : Launch σ μ ε E C R M} {cy : BarCarry Blk Loc Cell Info}
    {rc : RdvCarry Blk Loc Cell Info} {ap : AgPlan Blk Loc Cell Info}
    (sp : AgMLaunchSpec (Blk := Blk) (Loc := Loc) (Cell := Cell) (Info := Info) lc Y cy rc ap) :
    AgMSyncSpec (launchProg lc) (LaunchIdx Y) cy rc ap where
  S := sp.ts.S
  Inv := sp.Inv
  Post := sp.Post
  Wt := sp.Wt
  QE := sp.QE
  D := sp.ts.D
  G t m m' := m = m' ∨ sp.ts.G t m m'
  uses := sp.uses
  triple i x v c u := by
    cases x with
    | host =>
      cases c with
      | setup => exact LTriple.of_false fun _ _ _ _ ⟨_, _, _, _, _, _, _, _, hI⟩ => hI
      | create ids => exact SyncLaunchSpec.tpure _ fun o s h a
          ⟨a₁, a₂, hj, hS, b₁, b₂, hb, hl, hI⟩ =>
          ⟨a₁, a₂, hj, hS, .stay (fun _ => Classical.ofNonempty) (fun _ => False), b₁, b₂, hb, hl,
            sp.host_create i v ids hI⟩
      | spawn ids j ts => exact SyncLaunchSpec.tpure _ fun o s h a
          ⟨a₁, a₂, hj, hS, b₁, b₂, hb, hl, hI⟩ =>
          ⟨a₁, a₂, hj, hS, .stay (fun _ => Classical.ofNonempty) (fun _ => False), b₁, b₂, hb, hl,
            sp.host_spawn i v ids j ts hI⟩
      | join ts k => exact SyncLaunchSpec.tpure _ fun o s h a
          ⟨a₁, a₂, hj, hS, b₁, b₂, hb, hl, hI⟩ =>
          ⟨a₁, a₂, hj, hS, .stay (fun _ => Classical.ofNonempty) (fun _ => False), b₁, b₂, hb, hl,
            sp.host_join i v ts k hI⟩
      | thread c => exact LTriple.of_false fun _ _ _ _ ⟨_, _, _, _, _, _, _, _, hI⟩ => hI
    | thread y =>
      cases c with
      | thread c =>
        obtain ⟨⟨P, BV, RV, kd⟩, q⟩ := v
        refine LTriple.pre (P := fun o s h a => P = liftP (lowerP P) ∧
          (sp.ts.S (lc.tp.L.get s) ∗ (AgMV.lent ap RV q i
            (sp.ts.uses i y ((lowerP P, BV, RV, kd), q) c) u ∗
              sp.ts.Inv i y ((lowerP P, BV, RV, kd), q) c o s h)) a) ?_
          fun o s h a ⟨a₁, a₂, hj, hS, b₁, b₂, hb, hl, hP', hI⟩ =>
            ⟨hP', a₁, a₂, hj, hS, b₁, b₂, hb, hl, hI⟩
        refine LTriple.pure_pre fun hP => ?_
        obtain ⟨P₀, rfl⟩ : ∃ P₀, P = liftP P₀ := ⟨_, hP⟩
        have hu : sp.uses i (.thread y) ((liftP P₀, BV, RV, kd), q) (.thread c) =
            sp.ts.uses i y ((P₀, BV, RV, kd), q) c := by
          simp only [AgMLaunchSpec.uses, lowerP_liftP]
        show LTriple lc.tp.L (lc.tp.step i c >>= fun nx => pure (nx.mapCtl LaunchCtl.thread)) _
          (fun nx o s h => sp.ts.S (lc.tp.L.get s) ∗ fun r => ∃ e : AgMAct Loc Cell,
            (AgMAct.back ap RV q i (sp.uses i (.thread y) ((liftP P₀, BV, RV, kd), q) (.thread c))
              u e ∗ agmNextAssn cy rc ap sp.Inv sp.Post sp.Wt lc.tp.L i (.thread y)
                ((liftP P₀, BV, RV, kd), AgMAct.view ap RV q
                  (sp.uses i (.thread y) ((liftP P₀, BV, RV, kd), q) (.thread c)) e) nx o s h) r)
          (sp.ts.QE i y ((lowerP (liftP P₀), BV, RV, kd), q) c) _
        rw [hu, lowerP_liftP]
        refine LTriple.bind_ret (sp.ts.triple i y ((P₀, BV, RV, kd), q) c u) fun nx o s h a hn => ?_
        obtain ⟨a₁, a₂, hj, hS, e, b₁, b₂, hb, hB, hN⟩ := hn
        exact ⟨a₁, a₂, hj, hS, e, b₁, b₂, hb, hB, sp.agmNextAssn_mapCtl hN⟩
      | _ => exact LTriple.of_false fun _ _ _ _ ⟨_, _, _, _, _, _, _, _, hI⟩ => hI
  guar i x v c u o s h l r s' hwf hown hr := by
    cases c with
    | thread c =>
      cases x with
      | host => exact own_elim hown fun _ hr => sep_elim_right hr fun _ hb =>
          sep_elim_right hb fun _ hc => hc.elim
      | thread y =>
        right
        change (lc.tp.step i c >>= fun nx => pure (nx.mapCtl LaunchCtl.thread)).run o s = _ at hr
        cases hx : (lc.tp.step i c).run o s with
        | ret l₀ p =>
          obtain ⟨e | r₀, s₁⟩ := p
          · rw [SemM.run_bind, hx] at hr; simp at hr
          · rw [SemM.run_bind, hx] at hr
            simp at hr
            obtain ⟨rfl, -, rfl⟩ := hr
            exact sp.ts.guar i y ((lowerP v.1.1, v.1.2), v.2) c u o s h l₀ r₀ s₁ hwf
              (own_mono (fun _ ⟨a₁, a₂, hj, hS, b₁, b₂, hb, hl, _, hI⟩ =>
                ⟨a₁, a₂, hj, hS, b₁, b₂, hb, hl, hI⟩) hown) hx
        | div d => rw [SemM.run_bind, hx] at hr; cases hr
    | setup => cases x <;> exact own_elim hown fun _ hr => sep_elim_right hr fun _ hb =>
        sep_elim_right hb fun _ hc => hc.elim
    | _ =>
      left
      simp [launchProg, launchStep] at hr
      rw [hr.2.2]
  stableInv i j hij x v c o s h a m' hg hwf hv hI := by
    cases x <;> cases c <;> try exact hI
    obtain ⟨hP, hI⟩ := hI
    refine ⟨hP, ?_⟩
    rcases hg with rfl | hg
    · change sp.ts.Inv _ _ _ _ o (lc.tp.L.set (lc.tp.L.get s) s) h a
      rw [Lens.set_get]; exact hI
    · exact sp.ts.stableInv i j hij _ _ _ o s h a m' hg hwf hv hI
  stablePost i j hij x r o s h a m' hg hwf hv hI := by
    cases x with
    | host => exact hI
    | thread y =>
      rcases hg with rfl | hg
      · change sp.ts.Post _ _ _ o (lc.tp.L.set (lc.tp.L.get s) s) h a
        rw [Lens.set_get]; exact hI
      · exact sp.ts.stablePost i j hij y r o s h a m' hg hwf hv hI
  stableWt i j hij x v w o s h a m' hg hwf hv hI := by
    cases x with
    | host => rcases w with ⟨t, f⟩ | ⟨q, c⟩ | r | ⟨t, c⟩ <;> exact hI
    | thread y =>
      obtain ⟨hP, w₀, hw, hW⟩ := hI
      refine ⟨hP, w₀, hw, ?_⟩
      rcases hg with rfl | hg
      · change sp.ts.Wt _ _ _ _ o (lc.tp.L.set (lc.tp.L.get s) s) h a
        rw [Lens.set_get]; exact hW
      · exact sp.ts.stableWt i j hij y _ w₀ o s h a m' hg hwf hv hW
  join i x v t f xt r o s h o' s' h' a hxt ha := by
    cases x with
    | host =>
      obtain ⟨a₁, a₂, hj, ⟨ts, k, hf, hPt, hlen, hnd, hBV, hRV, hPs, hr⟩, hpost⟩ := ha
      rw [hPt] at hxt; cases hxt
      rw [hf r]
      refine ⟨by omega, (List.nodup_cons.1 hnd).2, hBV, hRV, fun j hj' => ?_, ?_⟩
      · have hne : ts[j] ≠ t := fun e => (List.nodup_cons.1 hnd).1 (e ▸ List.getElem_mem hj')
        simp only [Perms.erase, hne, ↓reduceIte]
        rw [hPs j hj', Nat.add_assoc]
      · rw [List.range_succ, sepAll_append]
        exact ⟨a₁, a₂, hj, hr, a₂, Res.emp, (Res.Join.emp_left_iff.2 rfl).comm,
          ⟨t, r, o', s', h', hpost⟩, rfl⟩
    | thread y =>
      obtain ⟨a₁, a₂, hj, ⟨hP, w₀, hw, hW⟩, hpost⟩ := ha
      rcases w₀ with ⟨t₀, f₀⟩ | ⟨q, c⟩ | r | ⟨t₀, c⟩ <;> try cases hw
      obtain ⟨⟨P, BV, RV, kd⟩, qv⟩ := v
      obtain ⟨P, rfl⟩ : ∃ P', P = liftP P' := ⟨_, hP⟩
      have hW' : sp.ts.Wt i y ((P, BV, RV, kd), qv) (.join t f₀) o s h a₁ := by
        simpa only [lowerP_liftP] using hW
      obtain ⟨yt, hyt, rfl⟩ := Option.map_eq_some_iff.1 hxt
      have hI := sp.ts.join i y ((P, BV, RV, kd), qv) t f₀ yt r o s h o' s' h' a hyt
        ⟨a₁, a₂, hj, hW', hpost⟩
      show sp.Inv i (.thread y) (((liftP P).erase t, BV, RV, kd), qv) (.thread (f₀ r)) o s h a
      rw [← liftP_erase]
      exact sp.inv_lift hI
  wake i x v q c o s h a hq hW := by
    cases x with
    | host => exact hW.elim
    | thread y =>
      obtain ⟨hP, w₀, hw, hW⟩ := hW
      rcases w₀ with ⟨t₀, f₀⟩ | ⟨q₀, c₀⟩ | r | ⟨t₀, c₀⟩ <;> try cases hw
      exact ⟨hP, sp.ts.wake i y _ q c₀ o s h a hq hW⟩
  leave i x v b n c sl π o s h a hv Ws G hG hC ha := by
    cases x with
    | host => exact sep_elim_left ha fun _ hf => hf.elim
    | thread y =>
      obtain ⟨a₁, a₂, hj, ⟨hP, w₀, hw, hW⟩, hpost⟩ := ha
      rcases w₀ with ⟨t₀, f₀⟩ | ⟨q₀, c₀⟩ | r | ⟨t₀, c₀⟩ <;> try cases hw
      rcases r with ⟨⟩ | ⟨⟩ | ⟨b₀, n₀, c₀⟩ | ⟨⟩ | ⟨⟩ <;> cases hw
      exact ⟨hP, sp.ts.leave i y _ _ _ c₀ sl π o s h a hv Ws G hG hC ⟨a₁, a₂, hj, hW, hpost⟩⟩
  gathered i x v r n val f π j g o s h a hv hg Ws G hG hC ha := by
    cases x with
    | host => exact sep_elim_left ha fun _ hf => hf.elim
    | thread y =>
      obtain ⟨a₁, a₂, hj, ⟨hP, w₀, hw, hW⟩, hpost⟩ := ha
      rcases w₀ with ⟨t₀, f₀⟩ | ⟨q₀, c₀⟩ | r₀ | ⟨t₀, c₀⟩ <;> try cases hw
      rcases r₀ with ⟨⟩ | ⟨⟩ | ⟨⟩ | ⟨⟩ | ⟨⟩ | ⟨⟩ | q <;> try cases hw
      rcases q with ⟨⟩ | ⟨⟩ | ⟨r₁, n₁, v₁, f₁⟩ | ⟨⟩ <;> cases hw
      exact ⟨hP, sp.ts.gathered i y _ _ _ _ f₁ π j g o s h a hv hg Ws G hG hC
        ⟨a₁, a₂, hj, hW, hpost⟩⟩

/-! ## The set-up -/

namespace AgMLaunchSpec

variable {lc : Launch σ μ ε E C R M} {cy : BarCarry Blk Loc Cell Info}
  {rc : RdvCarry Blk Loc Cell Info} {ap : AgPlan Blk Loc Cell Info}
  (sp : AgMLaunchSpec (Blk := Blk) (Loc := Loc) (Cell := Cell) (Info := Info) lc Y cy rc ap)

open Lean.Order Std.WP in
/-- **The set-up's end**: a set-up that returns, run from `S₀` over a memory satisfying `Wf`,
leaves the shared resource beside every thread's resource. -/
theorem setup_own {o : Orc} {m : μ} {s₀ s₁ : σ} {l₀ : List E} (hwf : Wf m)
    (h : own (sp.S₀ o (lc.tp.L.set m s₀) []) m)
    (hs : lc.setup.run o (lc.tp.L.set m s₀) = .ret l₀ (.ok (), s₁)) :
    Wf (lc.tp.L.get s₁) ∧
      own (sp.ts.S (lc.tp.L.get s₁) ∗ sepAll (List.range lc.threads) sp.pre) (lc.tp.L.get s₁) := by
  have hw := (sp.setup_ok MProp.emp).le_wp o (lc.tp.L.set m s₀) []
    ⟨by rw [lc.tp.L.get_set]; exact hwf, by rw [lc.tp.L.get_set, emp_sep]; exact h⟩
  rw [FVM.SemM.wp_eq, hs] at hw
  obtain ⟨hwf', hown⟩ := hw
  rw [emp_sep] at hown
  exact ⟨hwf', hown⟩

open Lean.Order Std.WP in
/-- **The set-up's errors**: a set-up that errs, run from `S₀`, satisfies its error assertion. -/
theorem setup_err {o : Orc} {m : μ} {s₀ s₁ : σ} {l₀ : List E} {e : ε} (hwf : Wf m)
    (h : own (sp.S₀ o (lc.tp.L.set m s₀) []) m)
    (hs : lc.setup.run o (lc.tp.L.set m s₀) = .ret l₀ (.error e, s₁)) :
    ∃ a, sp.QE₀ e s₁ l₀ a := by
  have hw := (sp.setup_ok MProp.emp).le_wp o (lc.tp.L.set m s₀) []
    ⟨by rw [lc.tp.L.get_set]; exact hwf, by rw [lc.tp.L.get_set, emp_sep]; exact h⟩
  rw [FVM.SemM.wp_eq, hs] at hw
  obtain ⟨-, hown⟩ := hw
  rw [emp_sep] at hown
  exact own_elim hown fun a ha => ⟨a, by simpa using ha⟩

end AgMLaunchSpec

/-- The ghost state of a launch's start under the rule: the combined component's (`syncStart`) and
no group. -/
def agmStart (Y Blk Loc Cell Info : Type) (cy : BarCarry Blk Loc Cell Info)
    (rc : RdvCarry Blk Loc Cell Info) (ap : AgPlan Blk Loc Cell Info) :
    (agMeetGhost (σ := σ) (μ := μ) (E := E) (C := LaunchCtl C) (R := R) (LaunchIdx Y) cy rc
      ap).St :=
  (syncStart Y Blk Loc Cell Info, AgMG.empty)

section Theorems

variable [Nonempty Cell] {lc : Launch σ μ ε E C R M} {cy : BarCarry Blk Loc Cell Info}
  {rc : RdvCarry Blk Loc Cell Info} {ap : AgPlan Blk Loc Cell Info}
  (sp : AgMLaunchSpec (Blk := Blk) (Loc := Loc) (Cell := Cell) (Info := Info) lc Y cy rc ap)

/-- The start's ghost state under the rule, at the launch's types. -/
local notation "AGS" => agmStart (σ := σ) (μ := μ) (E := E) (C := C) (R := R) Y Blk Loc Cell Info
  cy rc ap

/-- **The invariant after the set-up**: the host alone at its first creation, owning the threads'
resources beside the shared resource, no group opened, whatever the set-up's events. -/
theorem agm_launch_ready (po : POrc) {m : μ} (s : σ) (h : List E) (hwf : Wf m)
    (hS : own (sp.ts.S m ∗ sepAll (List.range lc.threads) sp.pre) m) :
    AgMInv (agmLaunchSpec sp).toAgMSpec po AGS (afterSetup m s h : Cfg σ μ E (LaunchCtl C) R) := by
  have h₀ := AgMSyncSpec.init (agmLaunchSpec sp) po (s₀ := s) (c₀ := LaunchCtl.create [])
    LaunchIdx.host hwf (own_mono (fun r hr => sep_mono (fun _ ha => ⟨rfl, Nat.zero_le _,
      by simp, by simp, rfl, by rw [List.take_nil, slotView_nil],
      by rw [List.drop_nil, rdvSelView_nil], rfl, ha⟩) r hr) hS)
  obtain ⟨-, -, -, hown, hids⟩ := h₀
  unfold agmStart syncStart
  refine ⟨hwf, fun j th hj hjt => ?_, ⟨⟨fun t i ht => by simp [Ghost.start] at ht, ?_, ?_, ?_,
    ⟨fun _ _ _ _ _ _ _ _ _ hs => by simp [BarGhost.empty] at hs,
    fun _ _ _ _ _ _ _ _ _ hs => by simp [RdvGhost.empty] at hs,
    fun _ _ _ _ _ _ _ _ _ hs => by simp [RdvGhost.empty] at hs⟩, CarryOk.empty _,
    MeetCarryOk.empty⟩, AgMG.empty_ok _⟩, hown, hids⟩
  · have hm := Cfg.get_mem hj
    simp only [afterSetup, List.mem_singleton] at hm
    subst hm
    cases hjt
  · refine ⟨fun b π hb => by simp [BarGhost.empty] at hb,
      fun b s sg hs => by simp [BarGhost.empty] at hs, by simp [afterSetup],
      fun o ho => by simp [afterSetup] at ho, fun b s sg hs => by simp [BarGhost.empty] at hs,
      fun b o ho => by simp [Cfg.bar?, afterSetup] at ho,
      fun t b n hw => ?_, fun b s t n hs => by simp [BarGhost.empty] at hs,
      fun b s t n _ _ _ hs => by simp [BarGhost.empty] at hs,
      fun b s t n _ _ _ _ _ hs => by simp [BarGhost.empty] at hs,
      fun b s t n _ _ hs => by simp [BarGhost.empty] at hs,
      fun b s t n _ _ hs => by simp [BarGhost.empty] at hs,
      fun b s t n _ _ _ _ _ hs => by simp [BarGhost.empty] at hs⟩
    unfold Cfg.barWait Cfg.get at hw
    simp only [afterSetup, List.find?_cons, List.find?_nil] at hw
    split at hw <;> simp [Status.barWait] at hw
  · refine ⟨fun r => by simp [RdvGhost.empty], List.nodup_nil,
      fun r π hr => by simp [RdvGhost.empty] at hr, fun r t sg hs => by simp [RdvGhost.empty] at hs,
      by simp [afterSetup], fun o ho => by simp [afterSetup] at ho,
      fun r t sg hs => by simp [RdvGhost.empty] at hs, fun t r n _ hw => ?_,
      fun r t j _ hs => by simp [RdvGhost.empty] at hs,
      fun r t j _ π r' t' p π' hs => by simp [RdvGhost.empty] at hs,
      fun r t h' p π hr => by simp [RdvGhost.empty] at hr⟩
    unfold Cfg.rdvWait Cfg.get at hw
    simp only [afterSetup, List.find?_cons, List.find?_nil] at hw
    split at hw <;> simp [Status.rdvWait] at hw
  · intro t th hth
    have hm := Cfg.get_mem hth
    simp only [afterSetup, List.mem_singleton] at hm
    subst hm
    rfl

/-- **The launch's start** under the rule: from the host's first configuration, at its set-up,
where it owns `S₀` over a memory satisfying `Wf`, a run stays there, ends at once with the host
alone and finished at a failed check, or runs from a configuration after the set-up where the
rule's invariant holds. -/
theorem agm_launch_start (po : POrc) {m : μ} (s₀ : σ) (hwf : Wf m)
    (h : own (sp.S₀ (po.thr .root) (lc.tp.L.set m s₀) []) m)
    {k : Cfg σ μ E (LaunchCtl C) R} {l : List (Ev E M)}
    (hr : Reach (launchProg lc) po (Cfg.init m s₀ .setup) l k) :
    k = Cfg.init m s₀ .setup ∨ (∃ r th, lc.check = some r ∧ k.thr = [th] ∧ th.status = .done r) ∨
    ∃ m₁ s₁ h₁ l₁, lc.check = none ∧
      AgMInv (agmLaunchSpec sp).toAgMSpec po AGS
        (afterSetup m₁ s₁ h₁ : Cfg σ μ E (LaunchCtl C) R) ∧
      Reach (launchProg lc) po (afterSetup m₁ s₁ h₁) l₁ k := by
  rcases reach_setup hr with h₁ | h₂ | ⟨l₀, s₁, l₁, hck, hs, hr'⟩
  · exact .inl h₁
  · exact .inr (.inl h₂)
  · obtain ⟨hwf', hS⟩ := sp.setup_own hwf h hs
    exact .inr (.inr ⟨_, s₁, l₀, l₁, hck, agm_launch_ready sp po s₁ l₀ hwf' hS, hr'⟩)

/-- **No barrier or rendezvous fault in a launch** under the rule, a stuck pool's included, under
every interleaving, from the host's first configuration where it owns `S₀`. -/
theorem agm_launch_no_bar_fault (po : POrc) {m : μ} (s₀ : σ) (hwf : Wf m)
    (h : own (sp.S₀ (po.thr .root) (lc.tp.L.set m s₀) []) m)
    {k k' : Cfg σ μ E (LaunchCtl C) R} {l l' : List (Ev E M)} {i b : Tid} {why : BarFail}
    (hr : Reach (launchProg lc) po (Cfg.init m s₀ .setup) l k)
    (he : MoveFault (launchProg lc) po k i l' (.bar b why) k') : False := by
  rcases reach_setup hr with rfl | ⟨r, th, -, hk, hd⟩ | ⟨l₀, s₁, l₁, -, hs, hr'⟩
  · obtain ⟨e, -, -, hf, -⟩ := setup_moveFault he; cases hf
  · unfold MoveFault at he; rw [move_done_one hk hd] at he; cases he
  · obtain ⟨hwf', hS⟩ := sp.setup_own hwf h hs
    exact (agmLaunchSpec sp).toAgMSpec.no_bar_fault (agm_launch_ready sp po s₁ l₀ hwf' hS) hr' he

/-- **No join fault in a launch** under the rule, under every interleaving, from the host's first
configuration where it owns `S₀`. -/
theorem agm_launch_no_join_fault (po : POrc) {m : μ} (s₀ : σ) (hwf : Wf m)
    (h : own (sp.S₀ (po.thr .root) (lc.tp.L.set m s₀) []) m)
    {k k' : Cfg σ μ E (LaunchCtl C) R} {l l' : List (Ev E M)} {i t : Tid}
    (hr : Reach (launchProg lc) po (Cfg.init m s₀ .setup) l k)
    {why : JoinFail} (he : MoveFault (launchProg lc) po k i l' (.join t why) k') : False := by
  rcases reach_setup hr with rfl | ⟨r, th, -, hk, hd⟩ | ⟨l₀, s₁, l₁, -, hs, hr'⟩
  · obtain ⟨e, -, -, hf, -⟩ := setup_moveFault he; cases hf
  · unfold MoveFault at he; rw [move_done_one hk hd] at he; cases he
  · obtain ⟨hwf', hS⟩ := sp.setup_own hwf h hs
    exact (agmLaunchSpec sp).toAgMSpec.no_join_fault (agm_launch_ready sp po s₁ l₀ hwf' hS) hr' he

/-- **Safety by kind after the set-up** under the rule: when the thread specification's error
assertion is `kindQE` of the thread program's classifier at every index, view and control, a
thread error reached by any interleaving of a launch, from the configuration after the set-up
where the host owns the threads' resources, has an allowed kind. -/
theorem agm_launch_safety_kind_ready {tp : SEAssn Blk Loc Cell Info ε σ E}
    (hQE : ∀ i y v c, sp.ts.QE i y v c = kindQE lc.tp.kind tp) (po : POrc) {m : μ} (s : σ)
    (h : List E) (hwf : Wf m) (hS : own (sp.ts.S m ∗ sepAll (List.range lc.threads) sp.pre) m)
    {k k' : Cfg σ μ E (LaunchCtl C) R} {l l' : List (Ev E M)} {i : Tid} {e : ε}
    (hr : Reach (launchProg lc) po (afterSetup m s h) l k)
    (he : MoveFault (launchProg lc) po k i l' (.err e) k') : (lc.tp.kind e).allowed = true := by
  obtain ⟨g, th, c, lt, s, b, -, -, -, -, hb⟩ :=
    (agmLaunchSpec sp).toAgMSpec.safety (agm_launch_ready sp po s h hwf hS) hr he
  have hb' : sp.QE i (g.1.1.ix i) ((agMeetGhost (σ := σ) (μ := μ) (E := E) (C := LaunchCtl C)
      (R := R) (LaunchIdx Y) cy rc ap).view g i) c e s (th.hist ++ lt) b := hb
  clear hb
  revert hb'
  generalize g.1.1.ix i = x
  cases x with
  | host => intro hb; cases c <;> exact (hb : False).elim
  | thread y =>
    cases c with
    | thread c =>
      intro hb
      simp only [AgMLaunchSpec.QE, hQE] at hb
      cases hk : lc.tp.kind e <;> simp only [kindQE, hk] at hb <;> rfl
    | _ => intro hb; exact (hb : False).elim

/-- **Safety by kind in a launch** under the rule: when the thread specification's error assertion
and the set-up's are `kindQE` of the thread program's classifier, a thread error reached by any
interleaving of a launch, from the host's first configuration where it owns `S₀`, has an allowed
kind. -/
theorem agm_launch_safety_kind {tp : SEAssn Blk Loc Cell Info ε σ E}
    (hQE : ∀ i y v c, sp.ts.QE i y v c = kindQE lc.tp.kind tp)
    (hQE₀ : sp.QE₀ = kindQE lc.tp.kind tp) (po : POrc) {m : μ} (s₀ : σ) (hwf : Wf m)
    (h : own (sp.S₀ (po.thr .root) (lc.tp.L.set m s₀) []) m)
    {k k' : Cfg σ μ E (LaunchCtl C) R} {l l' : List (Ev E M)} {i : Tid} {e : ε}
    (hr : Reach (launchProg lc) po (Cfg.init m s₀ .setup) l k)
    (he : MoveFault (launchProg lc) po k i l' (.err e) k') : (lc.tp.kind e).allowed = true := by
  rcases reach_setup hr with rfl | ⟨r, th, -, hk, hd⟩ | ⟨l₀, s₁, l₁, -, hs, hr'⟩
  · obtain ⟨e', l₀, s₁, hf, -, hs⟩ := setup_moveFault he
    cases hf
    obtain ⟨a, ha⟩ := sp.setup_err hwf h hs
    rw [hQE₀] at ha
    cases hk : lc.tp.kind e <;> simp only [kindQE, hk] at ha <;> rfl
  · unfold MoveFault at he; rw [move_done_one hk hd] at he; cases he
  · obtain ⟨hwf', hS⟩ := sp.setup_own hwf h hs
    exact agm_launch_safety_kind_ready sp hQE po s₁ l₀ hwf' hS hr' he

/-- **Every fault of a launch is a thread error of an allowed kind** under the rule and `kindQE`
of the thread program's classifier, from the host's first configuration where it owns `S₀`. -/
theorem agm_launch_fault_kind {tp : SEAssn Blk Loc Cell Info ε σ E}
    (hQE : ∀ i y v c, sp.ts.QE i y v c = kindQE lc.tp.kind tp)
    (hQE₀ : sp.QE₀ = kindQE lc.tp.kind tp) (po : POrc) {m : μ} (s₀ : σ) (hwf : Wf m)
    (h : own (sp.S₀ (po.thr .root) (lc.tp.L.set m s₀) []) m)
    {k k' : Cfg σ μ E (LaunchCtl C) R} {l l' : List (Ev E M)} {i : Tid} {f : Fault ε}
    (hr : Reach (launchProg lc) po (Cfg.init m s₀ .setup) l k)
    (he : MoveFault (launchProg lc) po k i l' f k') :
    ∃ e, f = .err e ∧ (lc.tp.kind e).allowed = true := by
  cases f with
  | err e => exact ⟨e, rfl, agm_launch_safety_kind sp hQE hQE₀ po s₀ hwf h hr he⟩
  | join t => exact (agm_launch_no_join_fault sp po s₀ hwf h hr he).elim
  | bar b why => exact (agm_launch_no_bar_fault sp po s₀ hwf h hr he).elim

/-- **The scheduler-driven run of a launch is safe** under the rule: when the thread
specification's error assertion and the set-up's are `kindQE` of the thread program's classifier,
a run from the host's first configuration, where it owns `S₀`, that ends in a fault ends in a
thread error of an allowed kind, never in a join, barrier or rendezvous fault. -/
theorem agm_launch_run_safe {tp : SEAssn Blk Loc Cell Info ε σ E}
    (hQE : ∀ i y v c, sp.ts.QE i y v c = kindQE lc.tp.kind tp)
    (hQE₀ : sp.QE₀ = kindQE lc.tp.kind tp) (po : POrc) {m : μ} (s₀ : σ) (hwf : Wf m)
    (h : own (sp.S₀ (po.thr .root) (lc.tp.L.set m s₀) []) m)
    {k' : Cfg σ μ E (LaunchCtl C) R} {l : List (Ev E M)} {i : Tid} {f : Fault ε}
    (hrun : run (launchProg lc) po (Cfg.init m s₀ .setup) = .ret l (.error (i, f), k')) :
    ∃ e, f = .err e ∧ (lc.tp.kind e).allowed = true := by
  obtain ⟨k, l₁, l₂, hr, he, -⟩ := run_sound (launchProg lc) po _ hrun
  exact agm_launch_fault_kind sp hQE hQE₀ po s₀ hwf h hr he

end Theorems

/-! ## The host's end

As `FVM.GpuKit.LogicSync`'s: once the host has finished, the rule's invariant holds its
postcondition beside the shared resource, as long as no thread has joined it; no thread does, the
launch's rights naming launched threads only. -/

namespace AgMLaunchSpec

variable [Nonempty Cell] {lc : Launch σ μ ε E C R M} {cy : BarCarry Blk Loc Cell Info}
  {rc : RdvCarry Blk Loc Cell Info} {ap : AgPlan Blk Loc Cell Info}
  (sp : AgMLaunchSpec (Blk := Blk) (Loc := Loc) (Cell := Cell) (Info := Info) lc Y cy rc ap)

omit [Nonempty Cell] in
/-- A thread blocked on joining a thread it may join at the host's index has no blocked
assertion: the launch's join permissions name launched threads only. -/
theorem wt_join_host {t u : Tid} {x : LaunchIdx Y}
    {v : SyncV (LaunchIdx Y) Blk Loc Cell Info × AgMV Loc} {f : R → LaunchCtl C} {o : Orc}
    {s : σ} {h : List E} {a : Res Blk Loc Cell Info} (hW : sp.Wt t x v (.join u f) o s h a)
    (hP : v.1.1 u = some .host) : False := by
  cases x with
  | host =>
    obtain ⟨ts, k, -, hPu, -⟩ := hW
    rw [hP] at hPu; cases hPu
  | thread y =>
    obtain ⟨hL, -⟩ := hW
    rw [hL] at hP; simp [liftP] at hP

/-- **No thread of a launch waits to join the host**, in a configuration satisfying the rule's
invariant at join permissions that give the root the host's index. -/
theorem no_join_host {po : POrc}
    {g : (agMeetGhost (σ := σ) (μ := μ) (E := E) (C := LaunchCtl C) (R := R) (LaunchIdx Y) cy rc
      ap).St}
    {k : Cfg σ μ E (LaunchCtl C) R} (hk : AgMInv (agmLaunchSpec sp).toAgMSpec po g k)
    (hix : g.1.1.ix Tid.root = .host) {i : Tid} {th : Thr σ μ E (LaunchCtl C) R}
    {f : R → LaunchCtl C} (hth : k.get i = some th) (hst : th.status = .blocked (.join .root f)) :
    False := by
  obtain ⟨-, hjd, -, hown, hok⟩ := hk
  have hthj : th.joined = false := joined_false hjd hth (by rw [hst]; intro r h; cases h)
  rw [sepAll_pick _ (Cfg.mem_ids_of_get hth) hok.nodup, AgMSpec.threadAssn_of hth hthj, hst]
    at hown
  refine own_elim hown fun _ hr => sep_elim_right hr fun _ hb => sep_elim_left hb fun _ ha =>
    sep_elim_left ha fun _ hA => ?_
  obtain ⟨⟨xt, hxt⟩, hW⟩ := hA
  have hP : g.1.1.perms i Tid.root = some .host := by
    have h1 : g.1.1.perms i Tid.root = some xt := hxt
    obtain ⟨-, rfl⟩ := Ghost.perms_eq_some h1
    rw [h1, hix]
  exact sp.wt_join_host (t := i) (x := g.1.1.ix i)
    (v := (agMeetGhost (σ := σ) (μ := μ) (E := E) (C := LaunchCtl C) (R := R) (LaunchIdx Y) cy rc
      ap).view g i) hW hP

/-- **The host is never joined** along a run from a configuration satisfying the rule's
invariant, at join permissions that give the root the host's index, where the root exists and has
not been joined. -/
theorem host_not_joined {po : POrc}
    {g₀ : (agMeetGhost (σ := σ) (μ := μ) (E := E) (C := LaunchCtl C) (R := R) (LaunchIdx Y) cy rc
      ap).St}
    {k₀ k : Cfg σ μ E (LaunchCtl C) R} {l : List (Ev E M)}
    (h₀ : AgMInv (agmLaunchSpec sp).toAgMSpec po g₀ k₀) (hix : g₀.1.1.ix Tid.root = .host)
    (hroot : Tid.root ∈ k₀.thr.map Thr.id) (hj₀ : k₀.joinedB Tid.root = false)
    (hr : Reach (launchProg lc) po k₀ l k) : k.joinedB Tid.root = false := by
  induction hr with
  | refl => exact hj₀
  | @tail k₁ k₂ _ _ i hr' hs ih =>
    obtain ⟨g, hk, hixg⟩ := (agmLaunchSpec sp).toAgMSpec.adequacy h₀ hr'
    cases hb : k₂.joinedB Tid.root with
    | false => rfl
    | true =>
      rcases (hs.cases.joined_iff Tid.root).1 hb with h | ⟨u, hu⟩
      · rw [ih] at h; cases h
      · obtain ⟨th, f, hth, hst⟩ := hs.cases.join_ev hu
        exact (sp.no_join_host hk ((hixg _ hroot).trans hix) hth hst).elim

end AgMLaunchSpec

section Done

variable [Nonempty Cell] {lc : Launch σ μ ε E C R M} {cy : BarCarry Blk Loc Cell Info}
  {rc : RdvCarry Blk Loc Cell Info} {ap : AgPlan Blk Loc Cell Info}
  (sp : AgMLaunchSpec (Blk := Blk) (Loc := Loc) (Cell := Cell) (Info := Info) lc Y cy rc ap)

/-- **The host's end after the set-up** under the rule: in a launch from the configuration after
the set-up, where the host owns the threads' resources beside the shared resource, once the host
has finished, under every interleaving, its status is the launch's and the shared resource is back
together with every thread's postcondition (`AgMLaunchSpec.doneR`). -/
theorem agm_launch_done_ready (po : POrc) {m : μ} (s : σ) (h : List E) (hwf : Wf m)
    (hS : own (sp.ts.S m ∗ sepAll (List.range lc.threads) sp.pre) m)
    {k : Cfg σ μ E (LaunchCtl C) R} {l : List (Ev E M)}
    (hr : Reach (launchProg lc) po (afterSetup m s h) l k)
    {th : Thr σ μ E (LaunchCtl C) R} {r : R} (hth : k.get Tid.root = some th)
    (hd : th.status = .done r) :
    r = lc.ok ∧ own (sp.ts.S k.mem ∗ sepAll (List.range lc.threads) sp.doneR) k.mem := by
  have h₀ := agm_launch_ready sp po s h hwf hS
  have hroot : Tid.root ∈
      (afterSetup (R := R) m s h : Cfg σ μ E (LaunchCtl C) R).thr.map Thr.id := by
    simp [afterSetup]
  have hj₀ : (afterSetup (R := R) m s h : Cfg σ μ E (LaunchCtl C) R).joinedB Tid.root = false := by
    simp only [Cfg.joinedB, afterSetup, Cfg.get, List.find?_cons, List.find?_nil]
    split <;> rfl
  have hjb := sp.host_not_joined h₀ rfl hroot hj₀ hr
  have hj : th.joined = false := by simpa [Cfg.joinedB, hth] using hjb
  obtain ⟨g, ⟨-, -, -, hown, hok⟩, hix⟩ := (agmLaunchSpec sp).toAgMSpec.adequacy h₀ hr
  rw [sepAll_pick _ (Cfg.mem_ids_of_get hth) hok.nodup, AgMSpec.threadAssn_of hth hj, hd,
    pinv_out_eq, ← sep_assoc] at hown
  obtain ⟨b, c, hbc, a₁, a₂, hj12, hA, hS⟩ := own_weaken hown
  have hA' : (agmLaunchSpec sp).Post Tid.root (g.1.1.ix Tid.root) r _ _ _ a₁ := hA
  rw [show g.1.1.ix Tid.root = .host from hix _ hroot] at hA'
  obtain ⟨rfl, hsep⟩ := hA'
  exact ⟨rfl, b, c, hbc, a₂, a₁, hj12.comm, hS, hsep⟩

/-- **The host's end** under the rule: in a launch whose check passes, from the host's first
configuration where it owns `S₀`, once the host has finished, under every interleaving, its status
is the launch's and the shared resource is back together with every thread's postcondition. It
does not say that the host finishes. -/
theorem agm_launch_done (po : POrc) (hck : lc.check = none) {m : μ} (s₀ : σ) (hwf : Wf m)
    (h : own (sp.S₀ (po.thr .root) (lc.tp.L.set m s₀) []) m)
    {k : Cfg σ μ E (LaunchCtl C) R} {l : List (Ev E M)}
    (hr : Reach (launchProg lc) po (Cfg.init m s₀ .setup) l k)
    {th : Thr σ μ E (LaunchCtl C) R} {r : R} (hth : k.get Tid.root = some th)
    (hd : th.status = .done r) :
    r = lc.ok ∧ own (sp.ts.S k.mem ∗ sepAll (List.range lc.threads) sp.doneR) k.mem := by
  rcases reach_setup hr with rfl | ⟨r', th', hck', -, -⟩ | ⟨l₀, s₁, l₁, -, hs, hr'⟩
  · obtain ⟨-, rfl⟩ := init_get_some hth; cases hd
  · rw [hck] at hck'; cases hck'
  · obtain ⟨hwf', hS⟩ := sp.setup_own hwf h hs
    exact agm_launch_done_ready sp po s₁ l₀ hwf' hS hr' hth hd

/-- **The host's end, per index** under the rule: as `agm_launch_done`, each thread's
postcondition weakened to what the language reads off the thread's index, `Q i`. -/
theorem agm_launch_done_of {Q : Nat → MProp Blk Loc Cell Info}
    (hQ : ∀ i, i < lc.threads → ∀ t v o s h a, sp.ts.Post t (sp.y i) v o s h a → Q i a)
    (po : POrc) (hck : lc.check = none) {m : μ} (s₀ : σ) (hwf : Wf m)
    (h : own (sp.S₀ (po.thr .root) (lc.tp.L.set m s₀) []) m)
    {k : Cfg σ μ E (LaunchCtl C) R} {l : List (Ev E M)}
    (hr : Reach (launchProg lc) po (Cfg.init m s₀ .setup) l k)
    {th : Thr σ μ E (LaunchCtl C) R} {r : R} (hth : k.get Tid.root = some th)
    (hd : th.status = .done r) :
    r = lc.ok ∧ own (sp.ts.S k.mem ∗ sepAll (List.range lc.threads) Q) k.mem := by
  obtain ⟨hok, hown⟩ := agm_launch_done sp po hck s₀ hwf h hr hth hd
  exact ⟨hok, own_mono (sep_mono (sepAll_mono fun i hi a ⟨t, v, o, s, h, hp⟩ =>
    hQ i (List.mem_range.1 hi) t v o s h a hp)) hown⟩

end Done

end FVM.GpuKit
