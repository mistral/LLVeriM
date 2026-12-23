import FVM.Libraries.GpuKit.Logic
import FVM.Libraries.Concurrency.PoolLogic.SyncRule.Lift

/-!
# The launch rule: a launch's specification from its threads' and its objects' protocols

A launch of a GPU kernel is the pool program of `FVM.GpuKit.Logic` (`launchProg`: the host's check
and set-up, its creations of the barriers and then the rendezvous, `hostCreateAll`, its spawns,
`hostSpawnId`, and its joins, `hostJoinIds`). This module proves the host's half once, in the
combined logic of barriers and rendezvous (`SyncSpec`, `PoolLogic.SyncRule`; docs: pool logic,
"Barriers and rendezvous together"), leaving the threads' half to the language (docs: GPU kernel
launches, "The launch rule"). It is GpuKit's one launch rule: a launch that declares
no rendezvous, specified in the phase rule alone (`LaunchSpec`), is a case of it, its threads
holding no rendezvous slot (`LaunchSpec.toSync`, "A launch without rendezvous" below).

**Why the threads' ids are known.** A rendezvous names its members by thread id (`RdvProtocol`),
so the language must name the threads before they exist. The combined logic gives a spawning or
creating thread the id of what it makes, its own id's child at its count of creations
(`syncGhost`); the host's count is the number of objects it created, then of threads it spawned,
so thread `i` is `Tid.root.child (nbars + nrdvs + i)` (`Launch.tid`) and rendezvous `k` is
`Tid.root.child (nbars + k)`. A barrier's creation, at the phase rule's assertion, names no id
(the barrier is any id the creator holds no slot of), so the host learns the barriers' ids only as
distinct ones.

**What the language supplies** (`SyncLaunchSpec`): a specification of its thread program
(`SyncSpec`, its obligations at every control); one barrier protocol per barrier of the plan, of
the plan's size and strictness, with no completion or observer right (`proto_rights`,
`proto_observers`), and which slot of which barrier each thread holds (`slot`), each slot held by
exactly one thread; one rendezvous protocol per rendezvous of the launch (`rproto`),
of its strictness and exit order, whose members are threads of the launch (`rmembers`); the
resource the host hands each thread (`pre`); the threads' start; and the set-up's triple, from what
the host owns at the start (`S₀`) to the shared resource beside every thread's resource
(`setup_ok`). Thread `i` starts with its barrier slots (`slotView`) and its own slot `Launch.tid i`
of each rendezvous listing it (`rdvSlotView`), at count `0`.

**The launch rule** (`syncLaunchSpec`): the launch then has a specification in the combined logic,
at indices `LaunchIdx`: the host's (`host`) and thread `i`'s (`thread (y i)`). The host starts with
the threads' resources and no object, holds every slot of the barriers and rendezvous it creates,
hands each thread its barrier slots, its own rendezvous slots and its resource at its spawn, keeps
the permission to join it, and, having joined them all, finishes with the threads' postconditions
(`SyncLaunchSpec.doneR`). The logic starts after the set-up (`afterSetup`), where the invariant
holds (`sync_launch_start`, `sync_launch_ready`). So the logic's adequacy, safety and absence of
faults hold for the whole launch, from a start where the host owns `S₀`:
`sync_launch_no_bar_fault` (barrier and rendezvous faults, a stuck pool's included),
`sync_launch_no_join_fault`, `sync_launch_done` (no thread joins the host),
`sync_launch_safety_kind`, and the `_ready` forms of the host's end and of safety by kind, from the
configuration after the set-up.

**Over a geometry** (`GeoSyncLaunchSpec`): when the launch's barriers, rendezvous and threads are a
geometry's, the language gives, as `GeoLaunchSpec` does for barriers, one protocol per rendezvous
of each unit over the unit's members (`Geometry.members`), and
`GeoSyncLaunchSpec.toSyncLaunchSpec` proves the rest of `SyncLaunchSpec` from the geometry.

**Without rendezvous** (`LaunchSpec.toSync`, `GeoLaunchSpec.toGeoSync`): a launch that declares
none is the rule's at an empty rendezvous plan, its threads' specification lifted from the phase
rule (`BarSpec.toSyncSpec`) with every thread holding no rendezvous slot, so the theorems of a
launch without rendezvous (`launch_done`, `launch_done_of`, `launch_safety_kind`,
`launch_no_bar_fault`, `launch_no_join_fault`) are the rule's at the lifted specification. Over a
geometry, the geometry declares no rendezvous either (`Geometry.rdvPlan` empty).
-/

namespace FVM.GpuKit

open FVM FVM.Memory FVM.SemM FVM.Concurrency MemModel MProp

variable {σ μ ε E C R M : Type}

/-- **Thread `i`'s pool id** in a launch: the host's child after its barriers and its rendezvous,
`Tid.root.child (nbars + nrdvs + i)`. -/
def Launch.tid (lc : Launch σ μ ε E C R M) (i : Nat) : Tid :=
  Tid.root.child (lc.plan.length + lc.rdvs.length + i)

/-- The rendezvous slots no thread before `i` holds, as a selection (by rendezvous and slot): what
the host holds before spawning thread `i`. -/
def Launch.rleft (lc : Launch σ μ ε E C R M) (i : Nat) : Nat → Tid → Prop :=
  fun _ t => ∀ j, j < i → t ≠ lc.tid j

/-- Distinct threads have distinct ids. -/
theorem Launch.tid_inj (lc : Launch σ μ ε E C R M) {i j : Nat} (h : lc.tid i = lc.tid j) :
    i = j := by
  simp only [Launch.tid, Tid.child_inj] at h
  omega

variable {Blk Loc Cell Info Γ : Type} {Op : Type → Type} {Err : Type}
  [MemModel μ Blk Loc Cell Info Γ Op Err] {Y : Type} {hd : Option (Y → Option (Perms Y))}

/-! ## Rendezvous slots -/

open Classical in
/-- **The slots `sel` selects of the rendezvous `rids`**, at position `0`, rendezvous `rids[k]` of
protocol `rproto k`: slot `t` of rendezvous `k` when `t` is a member of `rproto k` and `sel k t`. -/
noncomputable def rdvSelView (rproto : Nat → RdvProtocol Blk Loc Cell Info)
    (sel : Nat → Tid → Prop) (rids : List Tid) : RdvView Blk Loc Cell Info := fun r t =>
  if rids.idxOf r < rids.length ∧ t ∈ (rproto (rids.idxOf r)).slots ∧ sel (rids.idxOf r) t then
    some (rproto (rids.idxOf r), 0)
  else none

/-- **Thread `t`'s own slots of the rendezvous `rids`**: slot `t` of rendezvous `rids[k]`, at
position `0`, of protocol `rproto k`, when `t` is one of its members. -/
noncomputable def rdvSlotView (rproto : Nat → RdvProtocol Blk Loc Cell Info) (rids : List Tid)
    (t : Tid) : RdvView Blk Loc Cell Info :=
  rdvSelView rproto (fun _ t' => t' = t) rids

section RdvSelView

open Classical

variable (rproto : Nat → RdvProtocol Blk Loc Cell Info)

/-- **Rendezvous `k`'s slots in a view of distinct rendezvous.** -/
theorem rdvSelView_getElem {sel : Nat → Tid → Prop} {rids : List Tid} (hnd : rids.Nodup)
    {k : Nat} (hk : k < rids.length) (t : Tid) :
    rdvSelView rproto sel rids rids[k] t =
      if t ∈ (rproto k).slots ∧ sel k t then some (rproto k, 0) else none := by
  simp only [rdvSelView, hnd.idxOf_getElem k hk, hk, true_and]

/-- **Thread `t`'s slot of rendezvous `k`** in its own view of distinct rendezvous. -/
theorem rdvSlotView_getElem {rids : List Tid} (hnd : rids.Nodup) {k : Nat}
    (hk : k < rids.length) (t t' : Tid) :
    rdvSlotView rproto rids t rids[k] t' =
      if t' ∈ (rproto k).slots ∧ t' = t then some (rproto k, 0) else none := by
  unfold rdvSlotView
  rw [rdvSelView_getElem rproto hnd hk]
  by_cases h : t' ∈ (rproto k).slots ∧ t' = t <;> simp [h]

/-- No rendezvous, no slot. -/
theorem rdvSelView_nil (sel : Nat → Tid → Prop) :
    rdvSelView rproto sel [] = (RdvView.empty : RdvView Blk Loc Cell Info) := by
  funext r t; simp [rdvSelView, RdvView.empty]

/-- No rendezvous, no slot of a thread's own. -/
theorem rdvSlotView_nil (t : Tid) :
    rdvSlotView rproto [] t = (RdvView.empty : RdvView Blk Loc Cell Info) :=
  rdvSelView_nil rproto _

/-- Views of selections that agree on the members agree. -/
theorem rdvSelView_congr {sel sel' : Nat → Tid → Prop} {rids : List Tid}
    (h : ∀ k t, k < rids.length → t ∈ (rproto k).slots → (sel k t ↔ sel' k t)) :
    rdvSelView rproto sel rids = rdvSelView rproto sel' rids := by
  funext r t
  simp only [rdvSelView]
  by_cases hk : rids.idxOf r < rids.length
  · by_cases ht : t ∈ (rproto (rids.idxOf r)).slots
    · simp only [hk, ht, true_and, h _ t hk ht]
    · simp only [hk, ht, false_and, and_false, ite_false]
  · simp only [hk, false_and, ite_false]

/-- A selection of no member is the empty view. -/
theorem rdvSelView_none {sel : Nat → Tid → Prop} {rids : List Tid}
    (h : ∀ k t, k < rids.length → t ∈ (rproto k).slots → ¬ sel k t) (r t : Tid) :
    rdvSelView rproto sel rids r t = none := by
  simp only [rdvSelView]
  split
  · rename_i hk; exact absurd hk.2.2 (h _ _ hk.1 hk.2.1)
  · rfl

/-- A smaller selection is part of the view of a larger one. -/
theorem rdvSelView_sub {sel sel' : Nat → Tid → Prop} {rids : List Tid}
    (h : ∀ k t, k < rids.length → t ∈ (rproto k).slots → sel k t → sel' k t) :
    (rdvSelView rproto sel rids).Sub (rdvSelView rproto sel' rids) := by
  intro r t y hy
  simp only [rdvSelView] at hy ⊢
  by_cases hk : rids.idxOf r < rids.length ∧ t ∈ (rproto (rids.idxOf r)).slots ∧
      sel (rids.idxOf r) t
  · have hk' : sel' (rids.idxOf r) t := h _ _ hk.1 hk.2.1 hk.2.2
    simp only [hk, hk', and_self, ↓reduceIte] at hy ⊢; exact hy
  · simp only [hk, ↓reduceIte] at hy; cases hy

/-- A view without a smaller one is the view of the difference. -/
theorem rdvSelView_without {sel sel' : Nat → Tid → Prop} {rids : List Tid} :
    (rdvSelView rproto sel' rids).without (rdvSelView rproto sel rids) =
      rdvSelView rproto (fun k t => sel' k t ∧ ¬ sel k t) rids := by
  funext r t
  simp only [RdvView.without, rdvSelView]
  by_cases hk : rids.idxOf r < rids.length
  · by_cases ht : t ∈ (rproto (rids.idxOf r)).slots
    · by_cases h1 : sel (rids.idxOf r) t
      · simp [hk, ht, h1]
      · by_cases h2 : sel' (rids.idxOf r) t <;> simp [hk, ht, h1, h2]
    · simp [hk, ht]
  · simp [hk]

/-- **A creation adds the next rendezvous's slots**: `r`, not among `rids`, of protocol
`rproto rids.length`. -/
theorem rdvSelView_add {rids : List Tid} {r : Tid} (hr : r ∉ rids) :
    (rdvSelView rproto (fun _ _ => True) rids).add r (rproto rids.length) =
      rdvSelView rproto (fun _ _ => True) (rids ++ [r]) := by
  funext r' t
  simp only [RdvView.add, rdvSelView, and_true]
  by_cases he : r' = r
  · subst he
    have : (rids ++ [r']).idxOf r' = rids.length := by
      rw [List.idxOf_append]; simp [hr]
    simp [this]
  · simp only [he, ite_false]
    rw [List.idxOf_append]
    by_cases hm : r' ∈ rids
    · have hl := List.idxOf_lt_length_iff.2 hm
      simp [hm, hl, show rids.idxOf r' < rids.length + 1 by omega]
    · have h1 : [r].idxOf r' = 1 := List.idxOf_eq_length (by simp [he])
      simp [hm, h1, List.idxOf_eq_length hm]
      intro h; omega

end RdvSelView

/-! ## Hand-overs through the launch -/

/-- Provisional: a launched thread's hand-overs as the launch's: a thread index hands over what the
thread specification's does, lifted; the host nothing. -/
def liftEs (es : Y → Option (Perms Y)) : LaunchIdx Y → Option (Perms (LaunchIdx Y))
  | .host => none
  | .thread y => (es y).map liftP

/-- **The launch's hand-overs** from the thread specification's (`liftEs`); none without.
Provisional. -/
def liftHd : Option (Y → Option (Perms Y)) → Option (LaunchIdx Y → Option (Perms (LaunchIdx Y)))
  | none => none
  | some es => some (liftEs es)

/-- Provisional: what a thread index hands over at the launch: the thread specification's, lifted.
-/
theorem estOf_lift (es : Y → Option (Perms Y)) (y : Y) :
    estOf (liftEs es) (.thread y) = liftP (estOf es y) := by
  simp only [estOf, liftEs]
  cases es y <;> rfl

/-- Provisional: lifting commutes with the joiner's view after a hand-over. -/
theorem liftP_handed (P : Perms Y) (t : Tid) (Q : Perms Y) :
    liftP (P.handed t Q) = (liftP P).handed t (liftP Q) := by
  funext u
  simp only [liftP, Perms.handed]
  split
  · rfl
  · cases P u <;> rfl

/-- Provisional: what a thread specification's view holds, lifted, the launch's view holds. -/
theorem liftP_sub_of_lower {E : Perms Y} {P : Perms (LaunchIdx Y)} (h : E.Sub (lowerP P)) :
    (liftP E).Sub P := by
  intro u x hx
  cases hE : E u with
  | none => simp [liftP, hE] at hx
  | some y' =>
    simp [liftP, hE] at hx
    subst hx
    have := h u y' hE
    simp only [lowerP] at this
    split at this
    · rename_i y'' hP; cases this; exact hP
    · cases this

/-- **The joiner's view after a join, through the launch**: a launched thread's, lifted, is the
thread specification's, lifted. Provisional. -/
theorem syncJoined_lift (hd : Option (Y → Option (Perms Y))) (P : Perms Y)
    (BV : BarView Blk Loc Cell Info) (RV : RdvView Blk Loc Cell Info) (kd : Nat) (t : Tid) :
    syncJoined (liftHd hd) (liftP P, BV, RV, kd) t =
      (liftP (syncJoined hd (P, BV, RV, kd) t).1, BV, RV, kd) := by
  cases hd with
  | none =>
    show ((liftP P).erase t, BV, RV, kd) = (liftP (P.erase t), BV, RV, kd)
    rw [liftP_erase]
  | some es =>
    show ((liftP P).handed t (((liftP P) t).elim Perms.empty (estOf (liftEs es))), BV, RV, kd) =
      (liftP (P.handed t ((P t).elim Perms.empty (estOf es))), BV, RV, kd)
    rw [liftP_handed]
    cases hP : P t with
    | none => simp [liftP, hP]
    | some y => simp [liftP, hP, estOf_lift]

/-- Provisional: a step's end condition, through the launch: what the thread specification's step
owes the hand-overs, its end mapped, the launch's step owes them. -/
theorem handEndO_lift {y : Y} {v : SyncV (LaunchIdx Y) Blk Loc Cell Info} {nx : Next σ μ C R}
    (h : HandEndO hd y (lowerP v.1, v.2) nx) :
    HandEndO (liftHd hd) (.thread y) v (nx.mapCtl (LaunchCtl.thread (C := C))) := by
  cases hd with
  | none => trivial
  | some es =>
    cases nx with
    | done r =>
      show (estOf (liftEs es) (.thread y)).Sub v.1
      rw [estOf_lift]; exact liftP_sub_of_lower h
    | cont _ => trivial
    | spawn _ _ _ _ => trivial
    | block _ => trivial

/-! ## The specification -/

/-- **A launch's specification in the combined logic**, what the language supplies: as
`LaunchSpec`, the threads' specification a `SyncSpec`, and one protocol per rendezvous of the
launch, of its strictness and exit order, whose members are threads of the launch, named by their
ids (`Launch.tid`). With hand-overs `hd` (none by default), the thread specification's: a
launched thread's index hands nothing over (`hands_launched`: the host, which joins it, holds the
permissions of the launched threads only), so a launched thread cannot leave a child to the host;
the threads it spawns may hand over to the threads that join them. Provisional: the parameter
`hd` (CONTRIBUTING, "Stability tiers"). -/
structure SyncLaunchSpec (lc : Launch σ μ ε E C R M) (Y : Type)
    (hd : Option (Y → Option (Perms Y)) := none) where
  /-- the specification of the language's thread program -/
  ts : SyncSpec (Blk := Blk) (Loc := Loc) (Cell := Cell) (Info := Info) lc.tp Y hd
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
  /-- **the threads' start**: thread `i`, at its id, spawned with its resource, no permission, its
  slots of the distinct barriers `ids.take nbars` and its own slots of the rendezvous
  `ids.drop nbars` (the host's children after the barriers), at count `0`, satisfies the thread
  specification at its first control and state -/
  start : ∀ i ids o m a, i < lc.threads → ids.length = lc.plan.length + lc.rdvs.length →
    (ids.take lc.plan.length).Nodup →
    ids.drop lc.plan.length =
      (List.range' lc.plan.length lc.rdvs.length).map Tid.root.child → pre i a →
    ts.Inv (lc.tid i) (y i)
      (Perms.empty, slotView proto (fun k s => slot i k = some s) (ids.take lc.plan.length),
        rdvSlotView rproto (ids.drop lc.plan.length) (lc.tid i), 0)
      (lc.init i ids) o (lc.tp.L.set m (lc.st i ids)) [] a
  /-- the host's resource before its set-up -/
  S₀ : SAssn Blk Loc Cell Info σ E
  /-- the set-up's error assertion -/
  QE₀ : SEAssn Blk Loc Cell Info ε σ E
  /-- **the set-up**: from `S₀`, the host's set-up ends with the shared resource beside every
  thread's resource -/
  setup_ok : LTriple lc.tp.L lc.setup S₀
    (fun _ => withS lc.tp.L ts.S fun _ _ _ => sepAll (List.range lc.threads) pre) QE₀ fun _ => True
  /-- Provisional: with hand-overs, a launched thread's index hands nothing over, so a launched
  thread cannot leave a child to the host; nothing to show without -/
  hands_launched : ∀ es i, i < lc.threads → hd = some es → estOf es (y i) = Perms.empty := by
    intro _ _ _ h; cases h

namespace SyncLaunchSpec

variable {lc : Launch σ μ ε E C R M}

/-- **What thread `i` leaves the host**: its postcondition, at some id, result and point. -/
def doneR (sp : SyncLaunchSpec (Blk := Blk) (Loc := Loc) (Cell := Cell) (Info := Info) lc Y hd)
    (i : Nat) : MProp Blk Loc Cell Info :=
  fun a => ∃ t v o s h, sp.ts.Post t (sp.y i) v o s h a

/-- The barrier slots no thread before `i` holds: what the host holds before spawning thread
`i`. -/
def left (sp : SyncLaunchSpec (Blk := Blk) (Loc := Loc) (Cell := Cell) (Info := Info) lc Y hd)
    (i k s : Nat) : Prop :=
  s < (sp.proto k).slots ∧ ∀ j, j < i → sp.slot j k ≠ some s

/-- **The launch's running assertion**: the host's at each of its controls, its id the root; a
launched thread's, with permissions of launched threads only, the thread specification's. The
host's view: at `create ids`, every slot of the barriers `ids.take nbars` and of the rendezvous
`ids.drop nbars`, its count `ids.length`; at `spawn ids i ts`, the slots of threads `i` on, its
count `nobjs + i`; at `join`, no slot. -/
def Inv (sp : SyncLaunchSpec (Blk := Blk) (Loc := Loc) (Cell := Cell) (Info := Info) lc Y hd) :
    Tid → LaunchIdx Y → SyncV (LaunchIdx Y) Blk Loc Cell Info → LaunchCtl C →
      SAssn Blk Loc Cell Info σ E
  | t, .host, v, .create ids => fun _ _ _ a => t = .root ∧
    ids.length ≤ lc.plan.length + lc.rdvs.length ∧ (ids.take lc.plan.length).Nodup ∧
    ids.drop lc.plan.length =
      (List.range' lc.plan.length (ids.length - lc.plan.length)).map Tid.root.child ∧
    v.1 = Perms.empty ∧
    v.2.1 = slotView sp.proto (fun k s => s < (sp.proto k).slots) (ids.take lc.plan.length) ∧
    v.2.2.1 = rdvSelView sp.rproto (fun _ _ => True) (ids.drop lc.plan.length) ∧
    v.2.2.2 = ids.length ∧ sepAll (List.range lc.threads) sp.pre a
  | t, .host, v, .spawn ids i ts => fun _ _ _ a => t = .root ∧ i ≤ lc.threads ∧ ts.length = i ∧
    ids.length = lc.plan.length + lc.rdvs.length ∧ (ids.take lc.plan.length).Nodup ∧
    ids.drop lc.plan.length = (List.range' lc.plan.length lc.rdvs.length).map Tid.root.child ∧
    ts.Nodup ∧ v.2.1 = slotView sp.proto (sp.left i) (ids.take lc.plan.length) ∧
    v.2.2.1 = rdvSelView sp.rproto (lc.rleft i) (ids.drop lc.plan.length) ∧
    v.2.2.2 = ids.length + i ∧ (∀ j (h : j < ts.length), v.1 ts[j] = some (.thread (sp.y j))) ∧
    sepAll (List.range' i (lc.threads - i)) sp.pre a
  | _, .host, v, .join ts k => fun _ _ _ a => ts.length + k = lc.threads ∧ ts.Nodup ∧
    (∀ b s, v.2.1 b s = none) ∧ (∀ r t, v.2.2.1 r t = none) ∧
    (∀ j (h : j < ts.length), v.1 ts[j] = some (.thread (sp.y (k + j)))) ∧
    sepAll (List.range k) sp.doneR a
  | t, .thread y, v, .thread c => fun o s h a => v.1 = liftP (lowerP v.1) ∧
    sp.ts.Inv t y (lowerP v.1, v.2) c o s h a
  | _, _, _, _ => fun _ _ _ _ => False

/-- **The launch's final assertion**: the host's, the status and every thread's postcondition; a
launched thread's, the thread specification's. -/
def Post (sp : SyncLaunchSpec (Blk := Blk) (Loc := Loc) (Cell := Cell) (Info := Info) lc Y hd) :
    Tid → LaunchIdx Y → R → SAssn Blk Loc Cell Info σ E
  | _, .host, r => fun _ _ _ a => r = lc.ok ∧ sepAll (List.range lc.threads) sp.doneR a
  | t, .thread y, r => sp.ts.Post t y r

/-- **The launch's blocked assertion**: the host's at a join of the thread of index `k`, holding no
slot; a launched thread's, at a wait of the language mapped, the thread specification's. -/
def Wt (sp : SyncLaunchSpec (Blk := Blk) (Loc := Loc) (Cell := Cell) (Info := Info) lc Y hd) :
    Tid → LaunchIdx Y → SyncV (LaunchIdx Y) Blk Loc Cell Info → Wait μ (LaunchCtl C) R →
      SAssn Blk Loc Cell Info σ E
  | _, .host, v, .join t f => fun _ _ _ a => ∃ ts k, (∀ r, f r = .join ts (k + 1)) ∧
    v.1 t = some (.thread (sp.y k)) ∧ ts.length + k + 1 = lc.threads ∧ (t :: ts).Nodup ∧
    (∀ b s, v.2.1 b s = none) ∧ (∀ r u, v.2.2.1 r u = none) ∧
    (∀ j (h : j < ts.length), v.1 ts[j] = some (.thread (sp.y (k + 1 + j)))) ∧
    sepAll (List.range k) sp.doneR a
  | _, .host, _, _ => fun _ _ _ _ => False
  | t, .thread y, v, w => fun o s h a => v.1 = liftP (lowerP v.1) ∧
    ∃ w₀ : Wait μ C R, w = w₀.mapCtl .thread ∧ sp.ts.Wt t y (lowerP v.1, v.2) w₀ o s h a

/-- **The launch's error assertion**: a launched thread's, the thread specification's; the host's
steps do not err. -/
def QE (sp : SyncLaunchSpec (Blk := Blk) (Loc := Loc) (Cell := Cell) (Info := Info) lc Y hd) :
    Tid → LaunchIdx Y → SyncV (LaunchIdx Y) Blk Loc Cell Info → LaunchCtl C →
      SEAssn Blk Loc Cell Info ε σ E
  | t, .thread y, v, .thread c => sp.ts.QE t y (lowerP v.1, v.2) c
  | _, _, _, _ => fun _ _ _ _ => False

end SyncLaunchSpec

/-! ## The host's steps and the threads' steps -/

namespace SyncLaunchSpec

open Classical

variable {lc : Launch σ μ ε E C R M}
  (sp : SyncLaunchSpec (Blk := Blk) (Loc := Loc) (Cell := Cell) (Info := Info) lc Y hd)

/-- A launched thread's assertion from the thread specification's, permissions lifted. -/
theorem inv_lift {t : Tid} {y : Y} {P : Perms Y} {BV : BarView Blk Loc Cell Info}
    {RV : RdvView Blk Loc Cell Info} {kd : Nat} {c : C} {o : Orc} {s : σ} {h : List E}
    {a : Res Blk Loc Cell Info} (hI : sp.ts.Inv t y (P, BV, RV, kd) c o s h a) :
    sp.Inv t (.thread y) (liftP P, BV, RV, kd) (.thread c) o s h a :=
  ⟨by rw [lowerP_liftP], by simp only [lowerP_liftP]; exact hI⟩

/-- A launched thread's blocked assertion from the thread specification's, its wait mapped. -/
theorem wt_lift {t : Tid} {y : Y} {P : Perms Y} {BV : BarView Blk Loc Cell Info}
    {RV : RdvView Blk Loc Cell Info} {kd : Nat} {w : Wait μ C R} {o : Orc} {s : σ} {h : List E}
    {a : Res Blk Loc Cell Info} (hW : sp.ts.Wt t y (P, BV, RV, kd) w o s h a) :
    sp.Wt t (.thread y) (liftP P, BV, RV, kd) (w.mapCtl .thread) o s h a :=
  ⟨by rw [lowerP_liftP], w, rfl, by simp only [lowerP_liftP]; exact hW⟩

/-- **A thread's step end, its controls mapped**: what the thread specification asks after a step
gives what the launch's asks after the mapped step. -/
theorem syncNextAssn_mapCtl {L : Lens σ μ} {t : Tid} {y : Y} {P : Perms Y}
    {BV : BarView Blk Loc Cell Info} {RV : RdvView Blk Loc Cell Info} {kd : Nat}
    {nx : Next σ μ C R} {o : Orc} {s : σ} {h : List E} {a : Res Blk Loc Cell Info}
    (hn : syncNextAssn sp.ts.Inv sp.ts.Post sp.ts.Wt sp.ts.carryIn sp.ts.meetIn L t y
      (P, BV, RV, kd) nx o s h a) :
    syncNextAssn sp.Inv sp.Post sp.Wt sp.ts.carryIn sp.ts.meetIn L t (.thread y)
      (liftP P, BV, RV, kd) (nx.mapCtl .thread) o s h a := by
  cases nx with
  | cont c => exact ⟨hn.1, sp.inv_lift hn.2⟩
  | done r => exact ⟨hn.1, hn.2⟩
  | spawn c₀ s₀ k dk =>
    have hPn : ∀ n, liftP P n = none → P n = none := fun n h => by simpa [liftP] using h
    cases dk
    · intro o' hP
      obtain ⟨y', Q, W, U, hQ, hW, hU, a₁, a₂, hj, h₁, h₂⟩ := hn o' (hPn _ hP)
      refine ⟨.thread y', liftP Q, W, U, liftP_sub hQ, hW, hU, a₁, a₂, hj, ?_, sp.inv_lift h₂⟩
      show sp.Inv t (.thread y) (((liftP P).without (liftP Q)).add (t.child kd) (.thread y'),
        BV.without W, RV.without U, kd + 1) (.thread (k (t.child kd))) o s h a₁
      rw [← liftP_without, ← liftP_add]
      exact sp.inv_lift h₁
    · intro o' hP
      obtain ⟨y', Q, W, U, hQ, hW, hU, h₁, h₂⟩ := hn o' (hPn _ hP)
      refine ⟨.thread y', liftP Q, W, U, liftP_sub hQ, hW, hU, ?_, sp.inv_lift h₂⟩
      show sp.Inv t (.thread y) (((liftP P).without (liftP Q)).add (t.child kd) (.thread y'),
        BV.without W, RV.without U, kd + 1) (.thread (k (t.child kd))) o s h a
      rw [← liftP_without, ← liftP_add]
      exact sp.inv_lift h₁
  | block w =>
    rcases w with ⟨t', f⟩ | ⟨q, c⟩ | r | ⟨t', c⟩
    · obtain ⟨he, ⟨xt, hxt⟩, hW⟩ := hn
      exact ⟨he, ⟨.thread xt, by
        show liftP P t' = _; simp [liftP, show P t' = some xt from hxt]⟩, sp.wt_lift hW⟩
    · exact ⟨hn.1, sp.wt_lift hn.2⟩
    · rcases r with ⟨n, st, f, eo⟩ | ⟨b, key, c, opt⟩ | ⟨b, n, c⟩ | ⟨b, dk, c⟩ | ⟨b, sel, f⟩ |
        ⟨b, c⟩ | q
      · refine ⟨hn.1, fun hb => ?_⟩
        obtain ⟨π, h1, h2, h3⟩ := hn.2 hb
        exact ⟨π, h1, h2, sp.inv_lift h3⟩
      · obtain ⟨he, hc, hn⟩ := hn
        refine ⟨he, hc, ?_⟩
        cases har : opt.arrives with
        | true =>
          simp only [barRequestAssn, har] at hn ⊢
          cases hwt : opt.wait with
          | true =>
            simp only [hwt] at hn ⊢
            obtain ⟨hopt, sl, π, m, h1, h2, h3, h4, h5, h6, hp, hk, W, hW1, hW2, hW3, a₁, a₂, hj, h7,
              h8⟩ :=
              hn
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
      · exact hn.1.elim
      · obtain ⟨he, sl, π, h1, h0, h2, h3⟩ := hn
        exact ⟨he, sl, π, h1, h0, h2, sp.inv_lift h3⟩
      · obtain ⟨he, ⟨sl, π, m, h1, h2, h3, h4⟩ | ⟨c, π, h1, h2, h3, h4⟩ |
          ⟨c, π, m, h1, h2, h3, h4, h5, h6, h7⟩⟩ := hn
        · exact ⟨he, .inl ⟨sl, π, m, h1, h2, sp.inv_lift h3, sp.wt_lift h4⟩⟩
        · exact ⟨he, .inr (.inl ⟨c, π, h1, h2, sp.inv_lift h3, sp.inv_lift h4⟩)⟩
        · exact ⟨he, .inr (.inr ⟨c, π, m, h1, h2, h3, h4, h5, sp.inv_lift h6, sp.inv_lift h7⟩)⟩
      · obtain ⟨he, hπ, h1⟩ := hn
        exact ⟨he, hπ, sp.inv_lift h1⟩
      · rcases q with ⟨st, f, eo⟩ | ⟨r, key, ms, val, dk, f⟩ | ⟨r, n, f⟩ | ⟨r, dk, c⟩
        · obtain ⟨he, π, h1, h2, h3⟩ := hn
          exact ⟨he, π, h1, h2, sp.inv_lift h3⟩
        · obtain ⟨he, hc, W, hW1, hW2, hW3, π, p, j, h1, h2, h3, h4, h5, h6, h7, h8, a₁, a₂, hj,
            h10, h11⟩ := hn
          exact ⟨he, hc, W, hW1, hW2, hW3, π, p, j, h1, h2, h3, h4, h5, h6, h7, h8, a₁, a₂, hj,
            h10, fun n => sp.wt_lift (h11 n)⟩
        · exact hn.1.elim
        · obtain ⟨he, π, p, h1, h2, h4⟩ := hn
          exact ⟨he, π, p, h1, h2, sp.inv_lift h4⟩
    · obtain ⟨he, ⟨xt, hxt⟩, hI⟩ := hn
      refine ⟨he, ⟨.thread xt, by
        show liftP P t' = _; simp [liftP, show P t' = some xt from hxt]⟩, ?_⟩
      show sp.Inv t (.thread y) ((liftP P).erase t', BV, RV, kd) (.thread c) o s h a
      rw [← liftP_erase]
      exact sp.inv_lift hI

/-- A step that returns `a` at once, by its postcondition at `a`. -/
theorem tpure {α : Type} {L : Lens σ μ} (a : α) {P : SAssn Blk Loc Cell Info σ E}
    {Q : α → SAssn Blk Loc Cell Info σ E} {QE : SEAssn Blk Loc Cell Info ε σ E} {D : DivPost E}
    (h : ∀ o s hi r, P o s hi r → Q a o s hi r) :
    LTriple L (pure a : SemM ε σ E α) P Q QE D :=
  (LTriple.pure (Q := Q) a).conseq h (fun _ _ _ _ _ h => h) (fun _ _ _ _ h => h)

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
theorem host_create (t : Tid) (v : SyncV (LaunchIdx Y) Blk Loc Cell Info) (ids : List Tid)
    {o : Orc} {s : σ} {h : List E} {a : Res Blk Loc Cell Info}
    (hI : sp.Inv t .host v (.create ids) o s h a) :
    syncNextAssn sp.Inv sp.Post sp.Wt sp.ts.carryIn sp.ts.meetIn lc.tp.L t .host v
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
    refine ⟨trivial, fun hb' => ?_⟩
    generalize Tid.root.child v.2.2.2 = b at hb' ⊢
    refine ⟨sp.proto ids.length, hsl, hst, ?_⟩
    have hnb : b ∉ ids := by
      intro hm
      have hk := List.idxOf_lt_length_iff.2 hm
      have h0 : v.2.1 b 0 = none := hb' 0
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
    · show v.2.1.add b (sp.proto ids.length) = _
      rw [hBV, List.take_of_length_le hk']
      exact slotView_add _ hnb (sp.proto_rights _) (sp.proto_observers _)
    · show v.2.2.1 = _
      rw [hRV, hdk, List.drop_of_length_le hk']
    · show v.2.2.2 + 1 = _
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
      refine ⟨trivial, sp.rproto (ids.length - lc.plan.length), hst, heo, ?_⟩
      show sp.Inv .root .host (v.1, v.2.1,
        v.2.2.1.add (Tid.root.child v.2.2.2) (sp.rproto (ids.length - lc.plan.length)),
        v.2.2.2 + 1) (.create (ids ++ [Tid.root.child v.2.2.2])) o s h a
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
      · show v.2.2.1.add _ _ = _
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
theorem host_spawn (t : Tid) (v : SyncV (LaunchIdx Y) Blk Loc Cell Info) (ids : List Tid)
    (i : Nat) (ts : List Tid) {o : Orc} {s : σ} {h : List E} {a : Res Blk Loc Cell Info}
    (hI : sp.Inv t .host v (.spawn ids i ts) o s h a) :
    syncNextAssn sp.Inv sp.Post sp.Wt sp.ts.carryIn sp.ts.meetIn lc.tp.L t .host v
      (hostSpawnId lc.threads i (.thread (lc.init i ids)) (lc.st i ids)
        (fun t => .spawn ids (i + 1) (ts ++ [t])) (.join ts 0)) o s h a := by
  obtain ⟨rfl, hi, hlen, hil, hnd, hdrop, htnd, hBV, hRV, hkd, hP, hr⟩ := hI
  unfold hostSpawnId
  by_cases hin : i < lc.threads
  · simp only [hin, ↓reduceIte]
    intro o' hPn
    have hn : Tid.root.child v.2.2.2 = lc.tid i := by
      rw [hkd, hil]; rfl
    rw [hn] at hPn
    show ∃ (x' : LaunchIdx Y) (Q : Perms (LaunchIdx Y)) (W : BarView Blk Loc Cell Info)
        (U : RdvView Blk Loc Cell Info), Q.Sub v.1 ∧ W.Sub v.2.1 ∧ U.Sub v.2.2.1 ∧
      (sp.Inv .root .host ((v.1.without Q).add (Tid.root.child v.2.2.2) x', v.2.1.without W,
          v.2.2.1.without U, v.2.2.2 + 1) (.spawn ids (i + 1) (ts ++ [Tid.root.child v.2.2.2]))
          o s h ∗
        sp.Inv (Tid.root.child v.2.2.2) x' (Q, W, U, 0) (.thread (lc.init i ids)) o'
          (lc.tp.L.set (lc.tp.L.get s) (lc.st i ids)) []) a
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
        by show v.2.2.2 + 1 = ids.length + (i + 1); omega, fun j hj' => ?_,
        hrest⟩
      · intro x hx y hy; simp at hy; subst hy; exact fun e => hnts (e ▸ hx)
      · show v.2.1.without _ = _
        rw [hBV, slotView_without]
        refine slotView_congr _ fun k s _ => ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, fun j hj e => ?_⟩,
          fun ⟨h1, h2⟩ => ⟨⟨h1, fun j hj => h2 j (by omega)⟩, h2 i (by omega)⟩⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
        · exact h2 j hj e
        · exact h3 e
      · show v.2.2.1.without _ = _
        rw [hRV]
        unfold rdvSlotView
        rw [rdvSelView_without]
        refine rdvSelView_congr _ fun k t _ _ => ⟨fun ⟨h1, h2⟩ j hj e => ?_,
          fun h2 => ⟨fun j hj => h2 j (by omega), fun e => h2 i (by omega) e⟩⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
        · exact h1 j hj e
        · exact h2 e
      · show ((v.1.without Perms.empty).add (lc.tid i) (.thread (sp.y i))) _ = _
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
theorem host_join (t : Tid) (v : SyncV (LaunchIdx Y) Blk Loc Cell Info) (ts : List Tid) (k : Nat)
    {o : Orc} {s : σ} {h : List E} {a : Res Blk Loc Cell Info}
    (hI : sp.Inv t .host v (.join ts k) o s h a) :
    syncNextAssn sp.Inv sp.Post sp.Wt sp.ts.carryIn sp.ts.meetIn lc.tp.L t .host v
      (hostJoinIds ts (fun ts' => .join ts' (k + 1)) lc.ok) o s h a := by
  obtain ⟨hlen, hnd, hBV, hRV, hP, hr⟩ := hI
  have hidle : v.2.1.Idle := fun b s π n h => by rw [hBV] at h; cases h
  have hridle : v.2.2.1.Idle := fun r t π p h => by rw [hRV] at h; cases h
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

end SyncLaunchSpec

/-! ## The launch rule -/

/-- **The host's view after it joined a launched thread**: its permissions without the thread's,
since a launched thread hands nothing over (`SyncLaunchSpec.hands_launched`). Provisional. -/
theorem SyncLaunchSpec.joined_launched {lc : Launch σ μ ε E C R M}
    (sp : SyncLaunchSpec (Blk := Blk) (Loc := Loc) (Cell := Cell) (Info := Info) lc Y hd)
    {v : SyncV (LaunchIdx Y) Blk Loc Cell Info} {t : Tid} {k : Nat} (hk : k < lc.threads)
    (hv : v.1 t = some (.thread (sp.y k))) :
    syncJoined (liftHd hd) v t = (v.1.erase t, v.2.1, v.2.2.1, v.2.2.2) := by
  cases hd with
  | none => rfl
  | some es =>
    show (v.1.handed t ((v.1 t).elim Perms.empty (estOf (liftEs es))), v.2.1, v.2.2.1, v.2.2.2) = _
    rw [hv]
    simp only [Option.elim, estOf_lift, sp.hands_launched es k hk rfl, liftP_empty,
      Perms.handed_empty]

/-- **The launch rule in the combined logic**: a launch whose language supplies its threads'
specification, its barriers' and rendezvous's protocols, its threads' slots and resources and
their start (`SyncLaunchSpec`) has a specification in the combined logic of barriers and
rendezvous, the host's steps proved here. The guarantee of a thread is the thread specification's
or no change of the memory (the host's steps). Provisional: the parameter `hd` (CONTRIBUTING,
"Stability tiers"), the thread specification's, lifted (`liftHd`); at its default `none` the
launch has no hand-overs (`liftHd none` is `none`): the result is a `SyncSpec` at its default. -/
def syncLaunchSpec {lc : Launch σ μ ε E C R M}
    (sp : SyncLaunchSpec (Blk := Blk) (Loc := Loc) (Cell := Cell) (Info := Info) lc Y hd) :
    SyncSpec (launchProg lc) (LaunchIdx Y) (liftHd hd) where
  S := sp.ts.S
  Inv := sp.Inv
  Post := sp.Post
  Wt := sp.Wt
  QE := sp.QE
  D := sp.ts.D
  G t m m' := m = m' ∨ sp.ts.G t m m'
  carryIn := sp.ts.carryIn
  carryOut := sp.ts.carryOut
  carry_split := sp.ts.carry_split
  meetIn := sp.ts.meetIn
  meetOut := sp.ts.meetOut
  meet_split := sp.ts.meet_split
  triple i x v c := by
    cases x with
    | host =>
      cases c with
      | setup => exact LTriple.of_false fun _ _ _ _ ⟨_, _, _, _, hI⟩ => hI
      | create ids => exact SyncLaunchSpec.tpure _ fun o s h a ⟨a₁, a₂, hj, hS, hI⟩ =>
          ⟨a₁, a₂, hj, hS, sp.host_create i v ids hI⟩
      | spawn ids j ts => exact SyncLaunchSpec.tpure _ fun o s h a ⟨a₁, a₂, hj, hS, hI⟩ =>
          ⟨a₁, a₂, hj, hS, sp.host_spawn i v ids j ts hI⟩
      | join ts k => exact SyncLaunchSpec.tpure _ fun o s h a ⟨a₁, a₂, hj, hS, hI⟩ =>
          ⟨a₁, a₂, hj, hS, sp.host_join i v ts k hI⟩
      | thread c => exact LTriple.of_false fun _ _ _ _ ⟨_, _, _, _, hI⟩ => hI
    | thread y =>
      cases c with
      | thread c =>
        obtain ⟨P, BV, RV, kd⟩ := v
        refine LTriple.pre (P := fun o s h a => P = liftP (lowerP P) ∧
          withS lc.tp.L sp.ts.S (sp.ts.Inv i y (lowerP P, BV, RV, kd) c) o s h a) ?_
          fun o s h a ⟨a₁, a₂, hj, hS, hP', hI⟩ => ⟨hP', a₁, a₂, hj, hS, hI⟩
        refine LTriple.pure_pre fun hP => ?_
        obtain ⟨P₀, rfl⟩ : ∃ P₀, P = liftP P₀ := ⟨_, hP⟩
        show LTriple lc.tp.L (lc.tp.step i c >>= fun nx => pure (nx.mapCtl LaunchCtl.thread)) _ _
          (sp.ts.QE i y (lowerP (liftP P₀), BV, RV, kd) c) _
        rw [lowerP_liftP]
        refine LTriple.bind_ret (sp.ts.triple i y (P₀, BV, RV, kd) c) fun nx o s h a hn => ?_
        obtain ⟨a₁, a₂, hj, hS, hB⟩ := hn
        exact ⟨a₁, a₂, hj, hS, sp.syncNextAssn_mapCtl hB⟩
      | _ => exact LTriple.of_false fun _ _ _ _ ⟨_, _, _, _, hI⟩ => hI
  guar i x v c o s h l r s' hwf hown hr := by
    cases c with
    | thread c =>
      cases x with
      | host => exact own_elim hown fun _ hr => sep_elim_right hr fun _ hb => hb.elim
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
            exact sp.ts.guar i y (lowerP v.1, v.2) c o s h l₀ r₀ s₁ hwf
              (own_mono (fun _ ⟨a₁, a₂, hj, hS, _, hI⟩ => ⟨a₁, a₂, hj, hS, hI⟩) hown) hx
        | div d => rw [SemM.run_bind, hx] at hr; cases hr
    | setup => cases x <;> exact own_elim hown fun _ hr => sep_elim_right hr fun _ hb => hb.elim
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
      rw [sp.joined_launched (by omega) hPt]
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
      obtain ⟨P, BV, RV, kd⟩ := v
      obtain ⟨P, rfl⟩ : ∃ P', P = liftP P' := ⟨_, hP⟩
      have hW' : sp.ts.Wt i y (P, BV, RV, kd) (.join t f₀) o s h a₁ := by
        simpa only [lowerP_liftP] using hW
      obtain ⟨yt, hyt, rfl⟩ := Option.map_eq_some_iff.1 hxt
      have hI := sp.ts.join i y (P, BV, RV, kd) t f₀ yt r o s h o' s' h' a hyt
        ⟨a₁, a₂, hj, hW', hpost⟩
      have e : syncJoined hd (P, BV, RV, kd) t =
          ((syncJoined hd (P, BV, RV, kd) t).1, BV, RV, kd) := by cases hd <;> rfl
      rw [e] at hI
      rw [syncJoined_lift]
      exact sp.inv_lift hI
  hands_end i x v c o s h l nx s' hwf hown hr := by
    cases x with
    | host =>
      cases hd with
      | none => trivial
      | some es => cases nx <;> first | trivial | exact Perms.empty_sub _
    | thread y =>
      cases c with
      | thread c₀ =>
        have hown' : own (withS lc.tp.L sp.ts.S (sp.ts.Inv i y (lowerP v.1, v.2) c₀) o s h)
            (lc.tp.L.get s) := own_mono (sep_mono fun _ ha => ha.2) hown
        change (lc.tp.step i c₀ >>= fun nx => pure (nx.mapCtl LaunchCtl.thread)).run o s = _ at hr
        rw [SemM.run_bind] at hr
        cases hr0 : (lc.tp.step i c₀).run o s with
        | div d => rw [hr0] at hr; cases hr
        | ret l₀ p =>
          obtain ⟨r₀, s₀⟩ := p
          cases r₀ with
          | error e => rw [hr0] at hr; simp at hr
          | ok nx₀ =>
            rw [hr0] at hr
            simp at hr
            obtain ⟨-, rfl, -⟩ := hr
            exact handEndO_lift (sp.ts.hands_end i y _ c₀ o s h l₀ nx₀ s₀ hwf hown' hr0)
      | _ => exact own_elim hown fun _ hr' => sep_elim_right hr' fun _ hb => (hb : False).elim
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

/-! ## The set-up

As in `FVM.GpuKit.Logic`: the combined logic starts after the set-up (`afterSetup`, `reach_setup`),
where its invariant holds once the set-up has run from `S₀` (`SyncLaunchSpec.setup_own`,
`sync_launch_ready`). -/

namespace SyncLaunchSpec

variable {lc : Launch σ μ ε E C R M}
  (sp : SyncLaunchSpec (Blk := Blk) (Loc := Loc) (Cell := Cell) (Info := Info) lc Y hd)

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

end SyncLaunchSpec

/-- The combined ghost state of a launch's start: the host's index for every thread, no
permission, no barrier, no rendezvous, every count `0`. -/
def syncStart (Y Blk Loc Cell Info : Type) : SyncG (LaunchIdx Y) Blk Loc Cell Info :=
  (Ghost.start fun _ => .host, BarGhost.empty, RdvGhost.empty, fun _ => 0)

/-- **The invariant after the set-up**: the host alone at its first creation, owning the threads'
resources beside the shared resource, whatever the set-up's events. At any hand-overs `hd`: the
agreement's holders start with no chain (`Ghost.start_acyclic`) and no thread has finished
(`SyncOkH.of_noDone`). Provisional: the parameter `hd` (CONTRIBUTING, "Stability tiers"); at its
default `none` the launch has no hand-overs (`liftHd none` is `none`), and the theorem is the one
without them. -/
theorem sync_launch_ready {lc : Launch σ μ ε E C R M}
    (sp : SyncLaunchSpec (Blk := Blk) (Loc := Loc) (Cell := Cell) (Info := Info) lc Y hd)
    (po : POrc) {m : μ} (s : σ) (h : List E) (hwf : Wf m)
    (hS : own (sp.ts.S m ∗ sepAll (List.range lc.threads) sp.pre) m) :
    PInv (syncLaunchSpec sp).toSyncPSpec po (syncStart Y Blk Loc Cell Info)
      (afterSetup m s h : Cfg σ μ E (LaunchCtl C) R) := by
  have h₀ := SyncSpec.init (syncLaunchSpec sp) po (s₀ := s) (c₀ := LaunchCtl.create [])
    LaunchIdx.host hwf (own_mono (fun r hr => sep_mono (fun _ ha => ⟨rfl, Nat.zero_le _,
      by simp, by simp, rfl, by rw [List.take_nil, slotView_nil],
      by rw [List.drop_nil, rdvSelView_nil], rfl, ha⟩) r hr) hS)
  obtain ⟨-, -, -, hown, hids⟩ := h₀
  unfold syncStart
  refine ⟨hwf, fun j th hj hjt => ?_, SyncOkH.of_noDone
    ⟨fun t i ht => by simp [Ghost.start] at ht, ?_, ?_, ?_,
    ⟨fun _ _ _ _ _ _ _ _ _ hs => by simp [BarGhost.empty] at hs,
    fun _ _ _ _ _ _ _ _ _ hs => by simp [RdvGhost.empty] at hs,
    fun _ _ _ _ _ _ _ _ _ hs => by simp [RdvGhost.empty] at hs⟩, CarryOk.empty _,
    MeetCarryOk.empty⟩ (Ghost.start_acyclic _) ?_, hown, hids⟩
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
  · intro t th r hth hst
    have hm := Cfg.get_mem hth
    simp only [afterSetup, List.mem_singleton] at hm
    subst hm
    cases hst

/-- **The launch's start**: from the host's first configuration, at its set-up, where it owns `S₀`
over a memory satisfying `Wf`, a run stays there, ends at once with the host alone and finished at
a failed check, or runs from a configuration after the set-up where the launch's invariant
holds. Provisional: the parameter `hd` (CONTRIBUTING, "Stability tiers"); at its default `none` the
launch has no hand-overs (`liftHd none` is `none`), and the theorem is the one without them. -/
theorem sync_launch_start {lc : Launch σ μ ε E C R M}
    (sp : SyncLaunchSpec (Blk := Blk) (Loc := Loc) (Cell := Cell) (Info := Info) lc Y hd)
    (po : POrc) {m : μ} (s₀ : σ) (hwf : Wf m)
    (h : own (sp.S₀ (po.thr .root) (lc.tp.L.set m s₀) []) m)
    {k : Cfg σ μ E (LaunchCtl C) R} {l : List (Ev E M)}
    (hr : Reach (launchProg lc) po (Cfg.init m s₀ .setup) l k) :
    k = Cfg.init m s₀ .setup ∨ (∃ r th, lc.check = some r ∧ k.thr = [th] ∧ th.status = .done r) ∨
    ∃ m₁ s₁ h₁ l₁, lc.check = none ∧
      PInv (syncLaunchSpec sp).toSyncPSpec po (syncStart Y Blk Loc Cell Info)
        (afterSetup m₁ s₁ h₁ : Cfg σ μ E (LaunchCtl C) R) ∧
      Reach (launchProg lc) po (afterSetup m₁ s₁ h₁) l₁ k := by
  rcases reach_setup hr with h₁ | h₂ | ⟨l₀, s₁, l₁, hck, hs, hr'⟩
  · exact .inl h₁
  · exact .inr (.inl h₂)
  · obtain ⟨hwf', hS⟩ := sp.setup_own hwf h hs
    exact .inr (.inr ⟨_, s₁, l₀, l₁, hck, sync_launch_ready sp po s₁ l₀ hwf' hS, hr'⟩)

/-- **No barrier or rendezvous fault in a launch**, a stuck pool's included, under every
interleaving, from the host's first configuration where it owns `S₀`. -/
theorem sync_launch_no_bar_fault {lc : Launch σ μ ε E C R M}
    (sp : SyncLaunchSpec (Blk := Blk) (Loc := Loc) (Cell := Cell) (Info := Info) lc Y hd)
    (po : POrc) {m : μ} (s₀ : σ) (hwf : Wf m)
    (h : own (sp.S₀ (po.thr .root) (lc.tp.L.set m s₀) []) m)
    {k k' : Cfg σ μ E (LaunchCtl C) R} {l l' : List (Ev E M)} {i b : Tid} {why : BarFail}
    (hr : Reach (launchProg lc) po (Cfg.init m s₀ .setup) l k)
    (he : MoveFault (launchProg lc) po k i l' (.bar b why) k') : False := by
  rcases reach_setup hr with rfl | ⟨r, th, -, hk, hd⟩ | ⟨l₀, s₁, l₁, -, hs, hr'⟩
  · obtain ⟨e, -, -, hf, -⟩ := setup_moveFault he; cases hf
  · unfold MoveFault at he; rw [move_done_one hk hd] at he; cases he
  · obtain ⟨hwf', hS⟩ := sp.setup_own hwf h hs
    exact FVM.Concurrency.no_bar_fault (syncLaunchSpec sp).toSyncPSpec
      (sync_launch_ready sp po s₁ l₀ hwf' hS) hr' he

/-- **No join fault in a launch**, under every interleaving, from the host's first configuration
where it owns `S₀`. -/
theorem sync_launch_no_join_fault {lc : Launch σ μ ε E C R M}
    (sp : SyncLaunchSpec (Blk := Blk) (Loc := Loc) (Cell := Cell) (Info := Info) lc Y hd)
    (po : POrc) {m : μ} (s₀ : σ) (hwf : Wf m)
    (h : own (sp.S₀ (po.thr .root) (lc.tp.L.set m s₀) []) m)
    {k k' : Cfg σ μ E (LaunchCtl C) R} {l l' : List (Ev E M)} {i t : Tid}
    (hr : Reach (launchProg lc) po (Cfg.init m s₀ .setup) l k)
    {why : JoinFail} (he : MoveFault (launchProg lc) po k i l' (.join t why) k') : False := by
  rcases reach_setup hr with rfl | ⟨r, th, -, hk, hd⟩ | ⟨l₀, s₁, l₁, -, hs, hr'⟩
  · obtain ⟨e, -, -, hf, -⟩ := setup_moveFault he; cases hf
  · unfold MoveFault at he; rw [move_done_one hk hd] at he; cases he
  · obtain ⟨hwf', hS⟩ := sp.setup_own hwf h hs
    exact FVM.Concurrency.no_join_fault (syncLaunchSpec sp).toSyncPSpec
      (sync_launch_ready sp po s₁ l₀ hwf' hS) hr' he

/-! ## The host's end

Once the host has finished, the pool invariant holds its postcondition beside the shared resource,
as long as no thread has joined it (`sync_launch_done`). No thread does: a join needs the right to
join the thread at its index, the host's is `host`, and the launch's rights name launched threads
only (`SyncLaunchSpec.no_join_host`, `SyncLaunchSpec.host_not_joined`, which read a join's event
by `StepCase.join_ev`). -/

namespace SyncLaunchSpec

variable {lc : Launch σ μ ε E C R M}
  (sp : SyncLaunchSpec (Blk := Blk) (Loc := Loc) (Cell := Cell) (Info := Info) lc Y hd)

/-- A thread blocked on joining a thread it may join at the host's index has no blocked
assertion: the launch's join permissions name launched threads only. -/
theorem wt_join_host {t u : Tid} {x : LaunchIdx Y} {v : SyncV (LaunchIdx Y) Blk Loc Cell Info}
    {f : R → LaunchCtl C} {o : Orc} {s : σ} {h : List E} {a : Res Blk Loc Cell Info}
    (hW : sp.Wt t x v (.join u f) o s h a) (hP : v.1 u = some .host) : False := by
  cases x with
  | host =>
    obtain ⟨ts, k, -, hPu, -⟩ := hW
    rw [hP] at hPu; cases hPu
  | thread y =>
    obtain ⟨hL, -⟩ := hW
    rw [hL] at hP; simp [liftP] at hP

/-- **No thread of a launch waits to join the host**: in a configuration satisfying the launch's
invariant, at join permissions that give the root the host's index, no thread is blocked on
joining the root. Provisional: the parameter `hd` (CONTRIBUTING, "Stability tiers"); at its default
`none` the launch has no hand-overs (`liftHd none` is `none`), and the theorem is the one without
them. -/
theorem no_join_host {po : POrc} {g : SyncG (LaunchIdx Y) Blk Loc Cell Info}
    {k : Cfg σ μ E (LaunchCtl C) R} (hk : PInv (syncLaunchSpec sp).toSyncPSpec po g k)
    (hix : g.1.ix Tid.root = .host) {i : Tid} {th : Thr σ μ E (LaunchCtl C) R}
    {f : R → LaunchCtl C} (hth : k.get i = some th) (hst : th.status = .blocked (.join .root f)) :
    False := by
  obtain ⟨-, hjd, -, hown, hok⟩ := hk
  have hthj : th.joined = false := joined_false hjd hth (by rw [hst]; intro r h; cases h)
  rw [sepAll_pick _ (Cfg.mem_ids_of_get hth) hok.nodup, threadAssn_of hth hthj, hst] at hown
  refine own_elim hown fun _ hr => sep_elim_right hr fun _ hb => sep_elim_left hb fun _ ha =>
    sep_elim_left ha fun _ hA => ?_
  obtain ⟨⟨xt, hxt⟩, hW⟩ := hA
  have hP : g.1.perms i Tid.root = some .host := by
    have h1 : g.1.perms i Tid.root = some xt := hxt
    obtain ⟨-, rfl⟩ := Ghost.perms_eq_some h1
    rw [h1, hix]
  exact sp.wt_join_host (t := i) (x := g.1.ix i) (v := g.view i) hW hP

/-- **The host is never joined** along a run from a configuration satisfying the launch's
invariant, at join permissions that give the root the host's index, where the root exists and has
not been joined. Provisional: the parameter `hd` (CONTRIBUTING, "Stability tiers"); at its default
`none` the launch has no hand-overs (`liftHd none` is `none`), and the theorem is the one without
them. -/
theorem host_not_joined {po : POrc} {g₀ : SyncG (LaunchIdx Y) Blk Loc Cell Info}
    {k₀ k : Cfg σ μ E (LaunchCtl C) R} {l : List (Ev E M)}
    (h₀ : PInv (syncLaunchSpec sp).toSyncPSpec po g₀ k₀) (hix : g₀.1.ix Tid.root = .host)
    (hroot : Tid.root ∈ k₀.thr.map Thr.id) (hj₀ : k₀.joinedB Tid.root = false)
    (hr : Reach (launchProg lc) po k₀ l k) : k.joinedB Tid.root = false := by
  induction hr with
  | refl => exact hj₀
  | @tail k₁ k₂ _ _ i hr' hs ih =>
    obtain ⟨g, hk, hixg⟩ := FVM.Concurrency.adequacy (syncLaunchSpec sp).toSyncPSpec h₀ hr'
    cases hb : k₂.joinedB Tid.root with
    | false => rfl
    | true =>
      rcases (hs.cases.joined_iff Tid.root).1 hb with h | ⟨u, hu⟩
      · rw [ih] at h; cases h
      · obtain ⟨th, f, hth, hst⟩ := hs.cases.join_ev hu
        exact (sp.no_join_host hk ((hixg _ hroot).trans hix) hth hst).elim

end SyncLaunchSpec

/-- **The host's end after the set-up**: in a launch from the configuration after the set-up,
where the host owns the threads' resources beside the shared resource, once the host has finished,
under every interleaving, its status is the launch's and the shared resource is back together with
every thread's postcondition (`SyncLaunchSpec.doneR`). -/
theorem sync_launch_done_ready {lc : Launch σ μ ε E C R M}
    (sp : SyncLaunchSpec (Blk := Blk) (Loc := Loc) (Cell := Cell) (Info := Info) lc Y hd)
    (po : POrc) {m : μ} (s : σ) (h : List E) (hwf : Wf m)
    (hS : own (sp.ts.S m ∗ sepAll (List.range lc.threads) sp.pre) m)
    {k : Cfg σ μ E (LaunchCtl C) R} {l : List (Ev E M)}
    (hr : Reach (launchProg lc) po (afterSetup m s h) l k)
    {th : Thr σ μ E (LaunchCtl C) R} {r : R} (hth : k.get Tid.root = some th)
    (hdone : th.status = .done r) :
    r = lc.ok ∧ own (sp.ts.S k.mem ∗ sepAll (List.range lc.threads) sp.doneR) k.mem := by
  have h₀ := sync_launch_ready sp po s h hwf hS
  have hroot : Tid.root ∈
      (afterSetup (R := R) m s h : Cfg σ μ E (LaunchCtl C) R).thr.map Thr.id := by
    simp [afterSetup]
  have hj₀ : (afterSetup (R := R) m s h : Cfg σ μ E (LaunchCtl C) R).joinedB Tid.root = false := by
    simp only [Cfg.joinedB, afterSetup, Cfg.get, List.find?_cons, List.find?_nil]
    split <;> rfl
  have hjb := sp.host_not_joined h₀ rfl hroot hj₀ hr
  have hj : th.joined = false := by simpa [Cfg.joinedB, hth] using hjb
  obtain ⟨g, ⟨-, -, -, hown, hok⟩, hix⟩ :=
    FVM.Concurrency.adequacy (syncLaunchSpec sp).toSyncPSpec h₀ hr
  rw [sepAll_pick _ (Cfg.mem_ids_of_get hth) hok.nodup, threadAssn_of hth hj, hdone, pinv_out_eq,
    ← sep_assoc] at hown
  obtain ⟨b, c, hbc, a₁, a₂, hj12, hA, hS⟩ := own_weaken hown
  have hA' : (syncLaunchSpec sp).Post Tid.root (g.1.ix Tid.root) r _ _ _ a₁ := hA
  rw [show g.1.ix Tid.root = .host from hix _ hroot] at hA'
  obtain ⟨rfl, hsep⟩ := hA'
  exact ⟨rfl, b, c, hbc, a₂, a₁, hj12.comm, hS, hsep⟩

/-- **The host's end**: in a launch whose check passes, from the host's first configuration where
it owns `S₀`, once the host has finished, under every interleaving, its status is the launch's and
the shared resource is back together with every thread's postcondition (`SyncLaunchSpec.doneR`).
It does not say that the host finishes: the specification bounds no thread's steps, and a thread
that runs or waits forever keeps the host at its joins (docs: GPU kernel launches, "Limits"). -/
theorem sync_launch_done {lc : Launch σ μ ε E C R M}
    (sp : SyncLaunchSpec (Blk := Blk) (Loc := Loc) (Cell := Cell) (Info := Info) lc Y hd)
    (po : POrc) (hck : lc.check = none) {m : μ} (s₀ : σ) (hwf : Wf m)
    (h : own (sp.S₀ (po.thr .root) (lc.tp.L.set m s₀) []) m)
    {k : Cfg σ μ E (LaunchCtl C) R} {l : List (Ev E M)}
    (hr : Reach (launchProg lc) po (Cfg.init m s₀ .setup) l k)
    {th : Thr σ μ E (LaunchCtl C) R} {r : R} (hth : k.get Tid.root = some th)
    (hdone : th.status = .done r) :
    r = lc.ok ∧ own (sp.ts.S k.mem ∗ sepAll (List.range lc.threads) sp.doneR) k.mem := by
  rcases reach_setup hr with rfl | ⟨r', th', hck', -, -⟩ | ⟨l₀, s₁, l₁, -, hs, hr'⟩
  · obtain ⟨-, rfl⟩ := init_get_some hth; cases hdone
  · rw [hck] at hck'; cases hck'
  · obtain ⟨hwf', hS⟩ := sp.setup_own hwf h hs
    exact sync_launch_done_ready sp po s₁ l₀ hwf' hS hr' hth hdone

/-- **The host's end, per index**: as `sync_launch_done`, each thread's postcondition weakened to
what the language reads off the thread's index, `Q i`. -/
theorem sync_launch_done_of {lc : Launch σ μ ε E C R M}
    (sp : SyncLaunchSpec (Blk := Blk) (Loc := Loc) (Cell := Cell) (Info := Info) lc Y hd)
    {Q : Nat → MProp Blk Loc Cell Info}
    (hQ : ∀ i, i < lc.threads → ∀ t v o s h a, sp.ts.Post t (sp.y i) v o s h a → Q i a)
    (po : POrc) (hck : lc.check = none) {m : μ} (s₀ : σ) (hwf : Wf m)
    (h : own (sp.S₀ (po.thr .root) (lc.tp.L.set m s₀) []) m)
    {k : Cfg σ μ E (LaunchCtl C) R} {l : List (Ev E M)}
    (hr : Reach (launchProg lc) po (Cfg.init m s₀ .setup) l k)
    {th : Thr σ μ E (LaunchCtl C) R} {r : R} (hth : k.get Tid.root = some th)
    (hdone : th.status = .done r) :
    r = lc.ok ∧ own (sp.ts.S k.mem ∗ sepAll (List.range lc.threads) Q) k.mem := by
  obtain ⟨hok, hown⟩ := sync_launch_done sp po hck s₀ hwf h hr hth hdone
  exact ⟨hok, own_mono (sep_mono (sepAll_mono fun i hi a ⟨t, v, o, s, h, hp⟩ =>
    hQ i (List.mem_range.1 hi) t v o s h a hp)) hown⟩

/-- **Safety by kind after the set-up**: when the thread specification's error assertion is
`kindQE` of the thread program's classifier at every index, view and control, a thread error
reached by any interleaving of a launch, from the configuration after the set-up where the host
owns the threads' resources, has an allowed kind. -/
theorem sync_launch_safety_kind_ready {lc : Launch σ μ ε E C R M}
    (sp : SyncLaunchSpec (Blk := Blk) (Loc := Loc) (Cell := Cell) (Info := Info) lc Y hd)
    {tp : SEAssn Blk Loc Cell Info ε σ E}
    (hQE : ∀ i y v c, sp.ts.QE i y v c = kindQE lc.tp.kind tp) (po : POrc) {m : μ} (s : σ)
    (h : List E) (hwf : Wf m) (hS : own (sp.ts.S m ∗ sepAll (List.range lc.threads) sp.pre) m)
    {k k' : Cfg σ μ E (LaunchCtl C) R} {l l' : List (Ev E M)} {i : Tid} {e : ε}
    (hr : Reach (launchProg lc) po (afterSetup m s h) l k)
    (he : MoveFault (launchProg lc) po k i l' (.err e) k') : (lc.tp.kind e).allowed = true := by
  obtain ⟨g, th, c, lt, s, b, -, -, -, -, hb⟩ :=
    FVM.Concurrency.safety (syncLaunchSpec sp).toSyncPSpec (sync_launch_ready sp po s h hwf hS)
      hr he
  have hb' : sp.QE i (g.1.ix i) (g.view i) c e s (th.hist ++ lt) b := hb
  clear hb
  revert hb'
  generalize g.1.ix i = x
  cases x with
  | host => intro hb; cases c <;> exact (hb : False).elim
  | thread y =>
    cases c with
    | thread c =>
      intro hb
      have hb₁ : sp.ts.QE i y (lowerP (g.view i).1, (g.view i).2) c e s (th.hist ++ lt) b := hb
      rw [hQE] at hb₁
      cases hk : lc.tp.kind e <;> simp only [kindQE, hk] at hb₁ <;> rfl
    | _ => intro hb; exact (hb : False).elim

/-- **Safety by kind in a launch**: when the thread specification's error assertion and the
set-up's are `kindQE` of the thread program's classifier, a thread error reached by any
interleaving of a launch, from the host's first configuration where it owns `S₀`, has an allowed
kind (`sync_launch_safety_kind_ready` after the set-up; the set-up's own errors by `QE₀`). -/
theorem sync_launch_safety_kind {lc : Launch σ μ ε E C R M}
    (sp : SyncLaunchSpec (Blk := Blk) (Loc := Loc) (Cell := Cell) (Info := Info) lc Y hd)
    {tp : SEAssn Blk Loc Cell Info ε σ E}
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
    exact sync_launch_safety_kind_ready sp hQE po s₁ l₀ hwf' hS hr' he

/-! ## A launch over a geometry

A geometry fixes a launch's barriers (`Geometry.barPlan`) and rendezvous (`Geometry.rdvPlan`), so
its threads' ids (`Geometry.tidOf`, `Launch.tid_eq_tidOf`) and the members of each of its units
(`Geometry.members`). `GeoSyncLaunchSpec` asks the language, as `GeoLaunchSpec` does for the
barriers, one protocol per rendezvous of the plan, over the members of its unit, and
`GeoSyncLaunchSpec.toSyncLaunchSpec` proves `SyncLaunchSpec`'s obligations from the geometry. The
plan's rendezvous are read per level, unit and index by `Geometry.rdvAt`, the barrier reading
(`Geometry.barAt`) of the geometry whose levels count their rendezvous as barriers
(`Geometry.rdvGeo`). -/

namespace Geometry

/-- **The launch's index of rendezvous `j` of unit `u` of level `l`** among the rendezvous the host
creates (`rdvPlan`): `rdvIdx` without the barriers before them. -/
def rdvNum (g : Geometry) (l u j : Nat) : Nat := g.rdvBase l + u * (g.level l).rdvs + j

/-- A rendezvous's index among the host's children is its index among the rendezvous, after the
barriers. -/
theorem rdvIdx_eq (g : Geometry) (l u j : Nat) : g.rdvIdx l u j = g.nbars + g.rdvNum l u j := by
  simp only [rdvIdx, rdvNum, Nat.add_assoc]

/-- **Rendezvous `j` of unit `u` of level `l` is one of the plan's.** -/
theorem rdvNum_lt (g : Geometry) {l u j : Nat} (hl : l < g.levels.length) (hu : u < g.units l)
    (hj : j < (g.level l).rdvs) : g.rdvNum l u j < g.nrdvs := by
  have h1 := g.rdvIdx_lt hu hj
  have h2 := g.rdvBase_mono (show l + 1 ≤ g.levels.length by omega)
  rw [rdvIdx_eq] at h1
  show g.rdvNum l u j < g.rdvBase g.levels.length
  omega

/-- **Rendezvous `j` of unit `u` of level `l` is the plan's entry `rdvNum l u j`**, with the
level's strictness and exit order. -/
theorem rdvPlan_rdvNum (g : Geometry) {l u j : Nat} (hl : l < g.levels.length)
    (hu : u < g.units l) (hj : j < (g.level l).rdvs) :
    g.rdvPlan[g.rdvNum l u j]? =
      some { strict := (g.level l).rdvStrict, exitOrd := (g.level l).rdvExitOrd } := by
  have hk : u * (g.level l).rdvs + j < g.units l * (g.level l).rdvs := by
    have := Nat.mul_le_mul_right (g.level l).rdvs (Nat.succ_le_of_lt hu)
    rw [Nat.succ_mul] at this
    omega
  have h := getElem?_flatMap_range (fun l => List.replicate (g.units l * (g.level l).rdvs)
    ({ strict := (g.level l).rdvStrict, exitOrd := (g.level l).rdvExitOrd } : RdvNew))
    g.levels.length l (u * (g.level l).rdvs + j) hl (by simpa using hk)
  simp only [List.length_replicate] at h
  rw [rdvPlan, rdvNum, rdvBase, Nat.add_assoc, h, List.getElem?_replicate]
  simp [hk]

/-- **The geometry whose levels count their rendezvous as barriers**: a device to read the plan's
rendezvous per level, unit and index with the barriers' lemmas (`rdvAt`). -/
def rdvGeo (g : Geometry) : Geometry :=
  ⟨g.levels.map fun lv => { lv with bars := lv.rdvs }⟩

/-- Counting the rendezvous as barriers keeps the units' sizes. -/
theorem below_take_rdvs : ∀ (ls : List Level) (l : Nat),
    below ((ls.map fun lv => { lv with bars := lv.rdvs }).take l) = below (ls.take l)
  | [], _ => by simp
  | _ :: _, 0 => rfl
  | lv :: ls, l + 1 => by
    show lv.size * below _ = lv.size * below _
    rw [below_take_rdvs ls l]

/-- Counting the rendezvous as barriers keeps the units. -/
theorem rdvGeo_units (g : Geometry) (l : Nat) : g.rdvGeo.units l = g.units l :=
  below_take_rdvs g.levels l

/-- `rdvGeo`'s levels have as many barriers per unit as `g`'s have rendezvous. -/
theorem rdvGeo_bars (g : Geometry) (l : Nat) : (g.rdvGeo.level l).bars = (g.level l).rdvs := by
  simp only [level, rdvGeo, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases g.levels[l]? <;> rfl

/-- `rdvGeo`'s level `l`'s first barrier is `g`'s level `l`'s first rendezvous. -/
theorem rdvGeo_barBase (g : Geometry) (l : Nat) : g.rdvGeo.barBase l = g.rdvBase l := by
  simp only [barBase, rdvBase, rdvGeo_units, rdvGeo_bars]

/-- `rdvGeo` has as many barriers as `g` has rendezvous. -/
theorem rdvGeo_nbars (g : Geometry) : g.rdvGeo.nbars = g.nrdvs := by
  rw [nbars, rdvGeo_barBase, nrdvs]
  simp [rdvGeo]

/-- `rdvGeo`'s barrier `barIdx l u j` is `g`'s rendezvous `rdvNum l u j`. -/
theorem rdvGeo_barIdx (g : Geometry) (l u j : Nat) : g.rdvGeo.barIdx l u j = g.rdvNum l u j := by
  simp only [barIdx, rdvNum, rdvGeo_barBase, rdvGeo_bars]

/-- **The rendezvous at the plan's entry `k`**: its level, its unit's index among that level's
units, and its index among its unit's rendezvous (`rdvAt_some`, `rdvAt_exists`); `none` past the
plan. -/
def rdvAt (g : Geometry) (k : Nat) : Option (Nat × Nat × Nat) := g.rdvGeo.barAt k

/-- **What `rdvAt` finds is a rendezvous of the geometry**, at the plan's entry it was asked. -/
theorem rdvAt_some {g : Geometry} {k l u j : Nat} (h : g.rdvAt k = some (l, u, j)) :
    l < g.levels.length ∧ u < g.units l ∧ j < (g.level l).rdvs ∧ k = g.rdvNum l u j := by
  obtain ⟨hl, hu, hj, rfl⟩ := barAt_some h
  rw [rdvGeo_units] at hu
  rw [rdvGeo_bars] at hj
  exact ⟨by simpa [rdvGeo] using hl, hu, hj, g.rdvGeo_barIdx l u j⟩

/-- **Every rendezvous of the plan is found.** -/
theorem rdvAt_exists {g : Geometry} {k : Nat} (hk : k < g.nrdvs) :
    ∃ l u j, g.rdvAt k = some (l, u, j) :=
  barAt_exists (by rw [rdvGeo_nbars]; exact hk)

/-- **A unit's first thread**: unit `u` of level `l` holds thread `u * unitThreads l`, a thread of
the grid when the grid has one. -/
theorem unit_first (g : Geometry) {l u : Nat} (hpos : 0 < g.threads) (hu : u < g.units l) :
    u * g.unitThreads l < g.threads ∧ g.unitOf l (u * g.unitThreads l) = u := by
  have hT := g.unitThreads_pos l hpos
  refine ⟨?_, by simp only [unitOf, Nat.mul_div_cancel _ hT]⟩
  have := Nat.mul_le_mul_right (g.unitThreads l) (Nat.succ_le_of_lt hu)
  rw [Nat.succ_mul] at this
  rw [g.threads_eq l]
  omega

/-- **A unit's members are threads of the grid**, by their ids. -/
theorem mem_members (g : Geometry) {l i : Nat} {t : Tid} (hi : i < g.threads)
    (ht : t ∈ g.members l i) : ∃ i', i' < g.threads ∧ t = g.tidOf i' := by
  obtain ⟨k, hk, rfl⟩ := List.mem_map.1 ht
  rw [List.mem_range] at hk
  refine ⟨g.unitOf l i * g.unitThreads l + k, ?_, rfl⟩
  have := Nat.mul_le_mul_right (g.unitThreads l) (Nat.succ_le_of_lt (g.unitOf_lt (l := l) hi))
  rw [Nat.succ_mul] at this
  rw [g.threads_eq l]
  omega

/-- **Thread `i`'s rendezvous among ids that hold the plan's rendezvous after the barriers** are
`rdvsOf i`, whatever the barriers' ids: what `rdvsIn` reads off the ids a launch hands a thread
(`SyncLaunchSpec.start`). -/
theorem rdvsIn_of_drop (g : Geometry) {ids : List Tid} {i : Nat} (hi : i < g.threads)
    (hids : ids.drop g.nbars = (List.range' g.nbars g.nrdvs).map Tid.root.child) :
    g.rdvsIn ids i = g.rdvsOf i := by
  simp only [rdvsIn, rdvsOf, List.flatMap_def]
  refine congrArg List.flatten (List.map_congr_left fun l hl =>
    List.map_congr_left fun j hj => ?_)
  rw [List.mem_range] at hl hj
  have hk := g.rdvNum_lt hl (g.unitOf_lt hi) hj
  have he : ids[g.nbars + g.rdvNum l (g.unitOf l i) j]? =
      some (Tid.root.child (g.nbars + g.rdvNum l (g.unitOf l i) j)) := by
    rw [← List.getElem?_drop, hids]
    simp [hk]
  simp [List.getD_eq_getElem?_getD, rdvIdx_eq, he, rdv]

end Geometry

/-- **A launch over a geometry names its threads as the geometry does**: when it creates the
geometry's barriers and rendezvous, thread `i`'s id is `Geometry.tidOf i`. -/
theorem Launch.tid_eq_tidOf (lc : Launch σ μ ε E C R M) {g : Geometry}
    (hp : lc.plan = g.barPlan) (hr : lc.rdvs = g.rdvPlan) (i : Nat) : lc.tid i = g.tidOf i := by
  simp only [Launch.tid, Geometry.tidOf, Geometry.nobjs, hp, hr, Geometry.barPlan_length,
    Geometry.rdvPlan_length]

/-- **Thread `i`'s slot at a rendezvous of its unit**, in the view the host hands it when the
plan's rendezvous follow the barriers (`SyncLaunchSpec.start`): of rendezvous `j` of its unit of
level `l` (`Geometry.rdv`), its own slot `tidOf i`, at position `0`, when the protocol's members
are the unit's. -/
theorem rdvSlotView_rdv (g : Geometry) (rproto : Nat → RdvProtocol Blk Loc Cell Info)
    {l i j : Nat} (hl : l < g.levels.length) (hi : i < g.threads) (hj : j < (g.level l).rdvs)
    (hm : (rproto (g.rdvNum l (g.unitOf l i) j)).slots = g.members l i) (t : Tid) :
    rdvSlotView rproto ((List.range' g.nbars g.nrdvs).map Tid.root.child) (g.tidOf i)
        (g.rdv l i j) t =
      if t = g.tidOf i then some (rproto (g.rdvNum l (g.unitOf l i) j), 0) else none := by
  have hk := g.rdvNum_lt hl (g.unitOf_lt hi) hj
  have hnd : ((List.range' g.nbars g.nrdvs).map Tid.root.child).Nodup :=
    List.Pairwise.map Tid.root.child (fun _ _ hne h => hne (Tid.child_inj.1 h).2)
      (List.nodup_range' ..)
  have hk' : g.rdvNum l (g.unitOf l i) j <
      ((List.range' g.nbars g.nrdvs).map Tid.root.child).length := by simpa using hk
  have he : g.rdv l i j =
      ((List.range' g.nbars g.nrdvs).map Tid.root.child)[g.rdvNum l (g.unitOf l i) j] := by
    simp [Geometry.rdv, Geometry.rdvIdx_eq]
  rw [he, rdvSlotView_getElem _ hnd hk', hm]
  by_cases ht : t = g.tidOf i
  · subst ht; simp [g.tidOf_mem_members l hi]
  · simp [ht]

/-- **A launch's specification over a geometry in the combined logic**, what the language supplies
when the launch's barriers, rendezvous and threads are the geometry's (`Geometry.barPlan`,
`Geometry.rdvPlan`, `Geometry.threads`): as `GeoLaunchSpec` for the barriers, at a `SyncSpec`, and
one protocol per rendezvous of the plan, asked per level, unit and index: rendezvous `j` of thread
`i`'s unit of level `l` has the unit's members (`Geometry.members`), the level's strictness and
exit order. Thread `i`, of id `Geometry.tidOf i`, starts with its own slot of each rendezvous of
its units (`rdvSlotView_rdv`), which it finds among the ids it is handed (`Geometry.rdvsIn`,
`Geometry.rdvsIn_of_drop`). With hand-overs `hd` (none by default), as `SyncLaunchSpec`'s.
Provisional: the parameter `hd` (CONTRIBUTING, "Stability tiers"). -/
structure GeoSyncLaunchSpec (lc : Launch σ μ ε E C R M) (g : Geometry) (Y : Type)
    (hd : Option (Y → Option (Perms Y)) := none) where
  /-- the launch creates the geometry's barriers -/
  plan_eq : lc.plan = g.barPlan
  /-- the launch creates the geometry's rendezvous, after its barriers -/
  rdvs_eq : lc.rdvs = g.rdvPlan
  /-- the launch spawns the geometry's threads -/
  threads_eq : lc.threads = g.threads
  /-- the grid has a thread, so that each barrier expects one -/
  threads_pos : 0 < g.threads
  /-- the specification of the language's thread program -/
  ts : SyncSpec (Blk := Blk) (Loc := Loc) (Cell := Cell) (Info := Info) lc.tp Y hd
  /-- thread `i`'s index in it -/
  y : Nat → Y
  /-- the protocol of the plan's barrier `k` -/
  proto : Nat → BarProtocol Blk Loc Cell Info
  /-- the resource the host hands thread `i` at its spawn -/
  pre : Nat → MProp Blk Loc Cell Info
  /-- barrier `j` of unit `u` of level `l` has one slot per thread of the unit and the level's
  strictness -/
  proto_ok : ∀ l u j, l < g.levels.length → u < g.units l → j < (g.level l).bars →
    (proto (g.barIdx l u j)).slots = g.unitThreads l ∧
      (proto (g.barIdx l u j)).strict = (g.level l).strict
  /-- launch barriers have no completion rights -/
  proto_rights : ∀ k, (proto k).rights = 0 := by intro _; rfl
  /-- launch barriers have no observer rights -/
  proto_observers : ∀ k, (proto k).observers = 0 := by intro _; rfl
  /-- the protocol of the plan's rendezvous `k` -/
  rproto : Nat → RdvProtocol Blk Loc Cell Info
  /-- rendezvous `j` of thread `i`'s unit of level `l` has the unit's members and the level's
  strictness and exit order -/
  rproto_ok : ∀ l i j, l < g.levels.length → i < g.threads → j < (g.level l).rdvs →
    (rproto (g.rdvNum l (g.unitOf l i) j)).slots = g.members l i ∧
      (rproto (g.rdvNum l (g.unitOf l i) j)).strict = (g.level l).rdvStrict ∧
      (rproto (g.rdvNum l (g.unitOf l i) j)).exitOrd = (g.level l).rdvExitOrd
  /-- **the threads' start**, as `SyncLaunchSpec.start` with the geometry's slots and ids: thread
  `i`, of id `tidOf i`, holds its slots of the distinct barriers `ids.take nbars` and its own slots
  of the plan's rendezvous `ids.drop nbars` -/
  start : ∀ i ids o m a, i < g.threads → ids.length = g.nobjs → (ids.take g.nbars).Nodup →
    ids.drop g.nbars = (List.range' g.nbars g.nrdvs).map Tid.root.child → pre i a →
    ts.Inv (g.tidOf i) (y i)
      (Perms.empty, slotView proto (fun k s => g.slot i k = some s) (ids.take g.nbars),
        rdvSlotView rproto (ids.drop g.nbars) (g.tidOf i), 0)
      (lc.init i ids) o (lc.tp.L.set m (lc.st i ids)) [] a
  /-- the host's resource before its set-up -/
  S₀ : SAssn Blk Loc Cell Info σ E
  /-- the set-up's error assertion -/
  QE₀ : SEAssn Blk Loc Cell Info ε σ E
  /-- **the set-up**, as `SyncLaunchSpec.setup_ok`, for the geometry's threads -/
  setup_ok : LTriple lc.tp.L lc.setup S₀
    (fun _ => withS lc.tp.L ts.S fun _ _ _ => sepAll (List.range g.threads) pre) QE₀ fun _ => True
  /-- Provisional: with hand-overs, a launched thread's index hands nothing over, as
  `SyncLaunchSpec.hands_launched`; nothing to show without -/
  hands_launched : ∀ es i, i < g.threads → hd = some es → estOf es (y i) = Perms.empty := by
    intro _ _ _ h; cases h

namespace GeoSyncLaunchSpec

variable {lc : Launch σ μ ε E C R M} {g : Geometry}
  (gs : GeoSyncLaunchSpec (Blk := Blk) (Loc := Loc) (Cell := Cell) (Info := Info) lc g Y hd)

include gs in
/-- **Thread `i`'s id is the geometry's.** -/
theorem tid_eq (i : Nat) : lc.tid i = g.tidOf i := lc.tid_eq_tidOf gs.plan_eq gs.rdvs_eq i

/-- The protocol of the plan's barrier `k`, found by `Geometry.barAt`: one slot per thread of its
unit, its level's strictness. -/
theorem proto_at {k l u j : Nat} (hb : g.barAt k = some (l, u, j)) :
    (gs.proto k).slots = g.unitThreads l ∧ (gs.proto k).strict = (g.level l).strict := by
  obtain ⟨hl, hu, hj, rfl⟩ := Geometry.barAt_some hb
  exact gs.proto_ok l u j hl hu hj

/-- **The protocol of the plan's rendezvous `k`, found by `Geometry.rdvAt`**: the members of its
unit (those of the unit's first thread, `Geometry.unit_first`), its level's strictness and exit
order. -/
theorem rproto_at {k l u j : Nat} (hb : g.rdvAt k = some (l, u, j)) :
    (gs.rproto k).slots = g.members l (u * g.unitThreads l) ∧
      (gs.rproto k).strict = (g.level l).rdvStrict ∧
      (gs.rproto k).exitOrd = (g.level l).rdvExitOrd := by
  obtain ⟨hl, hu, hj, rfl⟩ := Geometry.rdvAt_some hb
  obtain ⟨hi, hui⟩ := g.unit_first gs.threads_pos hu
  have h := gs.rproto_ok l (u * g.unitThreads l) j hl hi hj
  rw [hui] at h
  exact h

/-- **Thread `i`'s slot at rendezvous `j` of its unit of level `l`** in the view the host hands it:
its own, at position `0` (`rdvSlotView_rdv`). -/
theorem rdvView_rdv {l i j : Nat} (hl : l < g.levels.length) (hi : i < g.threads)
    (hj : j < (g.level l).rdvs) (t : Tid) :
    rdvSlotView gs.rproto ((List.range' g.nbars g.nrdvs).map Tid.root.child) (g.tidOf i)
        (g.rdv l i j) t =
      if t = g.tidOf i then some (gs.rproto (g.rdvNum l (g.unitOf l i) j), 0) else none :=
  rdvSlotView_rdv g gs.rproto hl hi hj (gs.rproto_ok l i j hl hi hj).1 t

/-- **The launch's specification in the combined logic over a geometry**: the barriers' slots and
protocols as in `GeoLaunchSpec.toLaunchSpec`; the rendezvous protocols' strictness and exit order
from the plan's entries (`Geometry.rdvPlan_rdvNum`), their members threads of the launch
(`Geometry.mem_members`, `Launch.tid_eq_tidOf`). Provisional: the parameter `hd` (CONTRIBUTING,
"Stability tiers"), the geometry specification's, with its `hands_launched`; at its default `none`
the specification is the one without hand-overs. -/
def toSyncLaunchSpec :
    SyncLaunchSpec (Blk := Blk) (Loc := Loc) (Cell := Cell) (Info := Info) lc Y hd where
  ts := gs.ts
  y := gs.y
  proto := gs.proto
  slot := g.slot
  pre := gs.pre
  proto_ok k b hb := by
    rw [gs.plan_eq] at hb
    have hk : k < g.nbars := by
      rw [← g.barPlan_length]; exact (List.getElem?_eq_some_iff.1 hb).1
    obtain ⟨l, u, j, hat⟩ := Geometry.barAt_exists hk
    obtain ⟨hl, hu, hj, rfl⟩ := Geometry.barAt_some hat
    rw [g.barPlan_barIdx hl hu hj] at hb
    cases hb
    obtain ⟨h1, h2⟩ := gs.proto_ok l u j hl hu hj
    exact ⟨h1, h2, g.unitThreads_pos l gs.threads_pos⟩
  proto_rights := gs.proto_rights
  proto_observers := gs.proto_observers
  slot_lt i k s _ h := by
    obtain ⟨l, u, j, hb, hk, hs⟩ := g.slot_lt gs.threads_pos h
    rw [gs.plan_eq, g.barPlan_length, (gs.proto_at hb).1]
    exact ⟨hk, hs⟩
  slot_inj _ _ _ _ _ _ h h' := g.slot_inj h h'
  slot_all k s hk hs := by
    rw [gs.plan_eq, g.barPlan_length] at hk
    obtain ⟨l, u, j, hb⟩ := Geometry.barAt_exists hk
    rw [(gs.proto_at hb).1] at hs
    rw [gs.threads_eq]
    exact g.slot_all hb hs
  rproto := gs.rproto
  rproto_ok k r hr := by
    rw [gs.rdvs_eq] at hr
    have hk : k < g.nrdvs := by
      rw [← g.rdvPlan_length]; exact (List.getElem?_eq_some_iff.1 hr).1
    obtain ⟨l, u, j, hat⟩ := Geometry.rdvAt_exists hk
    obtain ⟨hl, hu, hj, rfl⟩ := Geometry.rdvAt_some hat
    rw [g.rdvPlan_rdvNum hl hu hj] at hr
    cases hr
    obtain ⟨-, h2, h3⟩ := gs.rproto_at hat
    exact ⟨h2, h3⟩
  rmembers k t hk ht := by
    rw [gs.rdvs_eq, g.rdvPlan_length] at hk
    obtain ⟨l, u, j, hat⟩ := Geometry.rdvAt_exists hk
    rw [(gs.rproto_at hat).1] at ht
    obtain ⟨-, hu, -, -⟩ := Geometry.rdvAt_some hat
    obtain ⟨i, hi, rfl⟩ := g.mem_members (g.unit_first gs.threads_pos hu).1 ht
    exact ⟨i, by rw [gs.threads_eq]; exact hi, (gs.tid_eq i).symm⟩
  start i ids o m a hi hlen hnd hids ha := by
    rw [gs.tid_eq]
    rw [gs.plan_eq, gs.rdvs_eq, g.barPlan_length, g.rdvPlan_length] at hlen hids
    rw [gs.plan_eq, g.barPlan_length] at hnd ⊢
    exact gs.start i ids o m a (by rw [← gs.threads_eq]; exact hi) hlen hnd hids ha
  S₀ := gs.S₀
  QE₀ := gs.QE₀
  setup_ok := by rw [gs.threads_eq]; exact gs.setup_ok
  hands_launched es i hi h := gs.hands_launched es i (by rw [← gs.threads_eq]; exact hi) h

end GeoSyncLaunchSpec

/-! ## A launch without rendezvous

A launch that declares no rendezvous may be specified in the phase rule alone (`LaunchSpec`, a
`BarSpec` of its threads). The launch rule covers it at an empty rendezvous plan
(`LaunchSpec.toSync`): the threads' specification is lifted to the combined logic
(`BarSpec.toSyncSpec`), every thread holding no rendezvous slot, and the protocol of every
rendezvous is one no rendezvous has (`noRdvProto`). The theorems of a barrier-only launch are the
rule's at the lifted specification (`launch_done`, `launch_done_of`, `launch_safety_kind`,
`launch_no_bar_fault`, `launch_no_join_fault`). Over a geometry (`GeoLaunchSpec.toGeoSync`), the
geometry must declare no rendezvous either: a `GeoLaunchSpec` creates none, a `GeoSyncLaunchSpec`
creates those the geometry declares. -/

/-- **A rendezvous protocol with no member and no meeting**: the protocol of the rendezvous of a
launch that creates none; its levels, strictness and exit order are never read. -/
def noRdvProto : RdvProtocol Blk Loc Cell Info where
  slots := []
  meetings := 0
  level _ := 0
  strict := false
  exitOrd := false
  key _ := []
  mem _ := []
  pre _ _ _ := emp
  post _ _ _ := emp
  slots_nodup := List.nodup_nil
  mem_nodup _ h := absurd h (Nat.not_lt_zero _)
  mem_slots _ h := absurd h (Nat.not_lt_zero _)
  uniform _ _ _ _ h := absurd h (Nat.not_lt_zero _)
  level_mono _ _ _ _ h := absurd h (Nat.not_lt_zero _)
  rule _ h := absurd h (Nat.not_lt_zero _)

namespace LaunchSpec

variable {lc : Launch σ μ ε E C R M}

/-- **A launch's specification without rendezvous is one of the launch rule**, at the launch's
empty rendezvous plan (`rdvs_nil`): its threads' specification lifted (`BarSpec.toSyncSpec`), no
rendezvous protocol read (`noRdvProto`), the rest its own; thread `i` starts at its id
`Launch.tid i`, with no rendezvous slot. Provisional: the parameter `hd` of `SyncLaunchSpec`, here
at its default `none` (CONTRIBUTING, "Stability tiers"): no hand-overs, and `hands_launched` holds
by default. -/
def toSync (sp : LaunchSpec (Blk := Blk) (Loc := Loc) (Cell := Cell) (Info := Info) lc Y) :
    SyncLaunchSpec (Blk := Blk) (Loc := Loc) (Cell := Cell) (Info := Info) lc Y where
  ts := sp.ts.toSyncSpec
  y := sp.y
  proto := sp.proto
  slot := sp.slot
  pre := sp.pre
  proto_ok := sp.proto_ok
  proto_rights := sp.proto_rights
  proto_observers := sp.proto_observers
  slot_lt := sp.slot_lt
  slot_inj := sp.slot_inj
  slot_all := sp.slot_all
  rproto _ := noRdvProto
  rproto_ok k r h := by rw [sp.rdvs_nil] at h; simp at h
  rmembers k t hk := by rw [sp.rdvs_nil] at hk; simp at hk
  start i ids o m a hi hlen hnd hdrop ha := by
    have hr := sp.rdvs_nil
    simp only [hr, List.length_nil, Nat.add_zero, List.range'_zero, List.map_nil] at hlen hdrop
    have htake : ids.take lc.plan.length = ids := List.take_of_length_le (by omega)
    rw [hdrop, rdvSlotView_nil, htake]
    rw [htake] at hnd
    exact ⟨rfl, sp.start i ids (lc.tid i) o m a hi hlen hnd ha⟩
  S₀ := sp.S₀
  QE₀ := sp.QE₀
  setup_ok := sp.setup_ok

/-- The lifted specification leaves the host the same threads' postconditions. -/
theorem toSync_doneR
    (sp : LaunchSpec (Blk := Blk) (Loc := Loc) (Cell := Cell) (Info := Info) lc Y) :
    sp.toSync.doneR = sp.doneR := rfl

end LaunchSpec

/-- **The host's end in a launch without rendezvous**: in a launch whose check passes, from the
host's first configuration where it owns `S₀`, once the host has finished, under every
interleaving, its status is the launch's and the shared resource is back together with every
thread's postcondition (`LaunchSpec.doneR`); `sync_launch_done` at `LaunchSpec.toSync`. -/
theorem launch_done {lc : Launch σ μ ε E C R M}
    (sp : LaunchSpec (Blk := Blk) (Loc := Loc) (Cell := Cell) (Info := Info) lc Y) (po : POrc)
    (hck : lc.check = none) {m : μ} (s₀ : σ) (hwf : Wf m)
    (h : own (sp.S₀ (po.thr .root) (lc.tp.L.set m s₀) []) m)
    {k : Cfg σ μ E (LaunchCtl C) R} {l : List (Ev E M)}
    (hr : Reach (launchProg lc) po (Cfg.init m s₀ .setup) l k)
    {th : Thr σ μ E (LaunchCtl C) R} {r : R} (hth : k.get Tid.root = some th)
    (hd : th.status = .done r) :
    r = lc.ok ∧ own (sp.ts.S k.mem ∗ sepAll (List.range lc.threads) sp.doneR) k.mem :=
  sync_launch_done sp.toSync po hck s₀ hwf h hr hth hd

/-- **The host's end per index in a launch without rendezvous**: as `launch_done`, each thread's
postcondition weakened to what the language reads off the thread's index, `Q i`. A thread
postcondition that reads the index and not the thread's id loses nothing here: `Q i` may be it at
any id. `sync_launch_done_of` at `LaunchSpec.toSync`. -/
theorem launch_done_of {lc : Launch σ μ ε E C R M}
    (sp : LaunchSpec (Blk := Blk) (Loc := Loc) (Cell := Cell) (Info := Info) lc Y)
    {Q : Nat → MProp Blk Loc Cell Info}
    (hQ : ∀ i, i < lc.threads → ∀ t v o s h a, sp.ts.Post t (sp.y i) v o s h a → Q i a)
    (po : POrc) (hck : lc.check = none) {m : μ} (s₀ : σ) (hwf : Wf m)
    (h : own (sp.S₀ (po.thr .root) (lc.tp.L.set m s₀) []) m)
    {k : Cfg σ μ E (LaunchCtl C) R} {l : List (Ev E M)}
    (hr : Reach (launchProg lc) po (Cfg.init m s₀ .setup) l k)
    {th : Thr σ μ E (LaunchCtl C) R} {r : R} (hth : k.get Tid.root = some th)
    (hd : th.status = .done r) :
    r = lc.ok ∧ own (sp.ts.S k.mem ∗ sepAll (List.range lc.threads) Q) k.mem :=
  sync_launch_done_of sp.toSync hQ po hck s₀ hwf h hr hth hd

/-- **Safety by kind in a launch without rendezvous**: when the thread specification's error
assertion and the set-up's are `kindQE` of the thread program's classifier, a thread error reached
by any interleaving of a launch, from the host's first configuration where it owns `S₀`, has an
allowed kind; `sync_launch_safety_kind` at `LaunchSpec.toSync`. -/
theorem launch_safety_kind {lc : Launch σ μ ε E C R M}
    (sp : LaunchSpec (Blk := Blk) (Loc := Loc) (Cell := Cell) (Info := Info) lc Y)
    {tp : SEAssn Blk Loc Cell Info ε σ E}
    (hQE : ∀ i y P V c, sp.ts.QE i y P V c = kindQE lc.tp.kind tp)
    (hQE₀ : sp.QE₀ = kindQE lc.tp.kind tp) (po : POrc) {m : μ} (s₀ : σ) (hwf : Wf m)
    (h : own (sp.S₀ (po.thr .root) (lc.tp.L.set m s₀) []) m)
    {k k' : Cfg σ μ E (LaunchCtl C) R} {l l' : List (Ev E M)} {i : Tid} {e : ε}
    (hr : Reach (launchProg lc) po (Cfg.init m s₀ .setup) l k)
    (he : MoveFault (launchProg lc) po k i l' (.err e) k') : (lc.tp.kind e).allowed = true :=
  sync_launch_safety_kind sp.toSync (fun i y v c => hQE i y v.1 v.2.1 c) hQE₀ po s₀ hwf h hr he

/-- **No barrier fault in a launch without rendezvous**, a stuck pool's included, under every
interleaving, from the host's first configuration where it owns `S₀`; `sync_launch_no_bar_fault`
at `LaunchSpec.toSync`. -/
theorem launch_no_bar_fault {lc : Launch σ μ ε E C R M}
    (sp : LaunchSpec (Blk := Blk) (Loc := Loc) (Cell := Cell) (Info := Info) lc Y) (po : POrc)
    {m : μ} (s₀ : σ) (hwf : Wf m) (h : own (sp.S₀ (po.thr .root) (lc.tp.L.set m s₀) []) m)
    {k k' : Cfg σ μ E (LaunchCtl C) R} {l l' : List (Ev E M)} {i b : Tid} {why : BarFail}
    (hr : Reach (launchProg lc) po (Cfg.init m s₀ .setup) l k)
    (he : MoveFault (launchProg lc) po k i l' (.bar b why) k') : False :=
  sync_launch_no_bar_fault sp.toSync po s₀ hwf h hr he

/-- **No join fault in a launch without rendezvous**, under every interleaving, from the host's
first configuration where it owns `S₀`; `sync_launch_no_join_fault` at `LaunchSpec.toSync`. -/
theorem launch_no_join_fault {lc : Launch σ μ ε E C R M}
    (sp : LaunchSpec (Blk := Blk) (Loc := Loc) (Cell := Cell) (Info := Info) lc Y) (po : POrc)
    {m : μ} (s₀ : σ) (hwf : Wf m) (h : own (sp.S₀ (po.thr .root) (lc.tp.L.set m s₀) []) m)
    {k k' : Cfg σ μ E (LaunchCtl C) R} {l l' : List (Ev E M)} {i t : Tid}
    (hr : Reach (launchProg lc) po (Cfg.init m s₀ .setup) l k)
    {why : JoinFail} (he : MoveFault (launchProg lc) po k i l' (.join t why) k') : False :=
  sync_launch_no_join_fault sp.toSync po s₀ hwf h hr he

namespace GeoLaunchSpec

variable {lc : Launch σ μ ε E C R M} {g : Geometry}

/-- **A launch's specification without rendezvous over a geometry that declares none is one of the
launch rule over that geometry**: as `LaunchSpec.toSync`, at the geometry's empty rendezvous plan
`hg`. A geometry that declares rendezvous the launch does not create is no `GeoSyncLaunchSpec`'s,
whose launch creates the geometry's (`GeoSyncLaunchSpec.rdvs_eq`). Provisional: the parameter `hd`
of `GeoSyncLaunchSpec`, here at its default `none` (CONTRIBUTING, "Stability tiers"): no
hand-overs, and `hands_launched` holds by default. -/
def toGeoSync (gs : GeoLaunchSpec (Blk := Blk) (Loc := Loc) (Cell := Cell) (Info := Info) lc g Y)
    (hg : g.rdvPlan = []) :
    GeoSyncLaunchSpec (Blk := Blk) (Loc := Loc) (Cell := Cell) (Info := Info) lc g Y where
  plan_eq := gs.plan_eq
  rdvs_eq := gs.rdvs_nil.trans hg.symm
  threads_eq := gs.threads_eq
  threads_pos := gs.threads_pos
  ts := gs.ts.toSyncSpec
  y := gs.y
  proto := gs.proto
  pre := gs.pre
  proto_ok := gs.proto_ok
  proto_rights := gs.proto_rights
  proto_observers := gs.proto_observers
  rproto _ := noRdvProto
  rproto_ok l i j hl hi hj := by
    have := g.rdvPlan_rdvNum hl (g.unitOf_lt hi) hj
    rw [hg] at this; simp at this
  start i ids o m a hi hlen hnd hdrop ha := by
    have hn : g.nrdvs = 0 := by rw [← g.rdvPlan_length, hg]; rfl
    have hobj : g.nobjs = g.nbars := by unfold Geometry.nobjs; omega
    rw [hobj] at hlen
    rw [hn] at hdrop
    simp only [List.range'_zero, List.map_nil] at hdrop
    have htake : ids.take g.nbars = ids := List.take_of_length_le (by omega)
    rw [hdrop, rdvSlotView_nil, htake]
    rw [htake] at hnd
    exact ⟨rfl, gs.start i ids (g.tidOf i) o m a hi hlen hnd ha⟩
  S₀ := gs.S₀
  QE₀ := gs.QE₀
  setup_ok := gs.setup_ok

end GeoLaunchSpec

end FVM.GpuKit
