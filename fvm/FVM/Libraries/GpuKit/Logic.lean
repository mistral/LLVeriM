import FVM.Libraries.GpuKit.Host
import FVM.Libraries.Concurrency.PoolLogic.PhaseRule

/-!
# A GPU kernel's launch: its program, and its specification without rendezvous

A launch of a GPU kernel (docs: GPU kernel launches) is a pool program whose first thread, the
**host**, checks the launch and sets it up, creates the launch's barriers and rendezvous, spawns
its threads in linear order, joins them in the same order and finishes with the launch's status;
every other thread runs the language's thread step. This module defines the program, the indices
and slot views its specification reads, the stage before the host's creations, and the
specification of a launch without rendezvous. The launch rule, which proves the host's half once in
the combined logic of barriers and rendezvous, is `FVM.GpuKit.LogicSync`'s (`syncLaunchSpec`).

**The program** (`launchProg`). Its controls (`LaunchCtl`) are the host's (its set-up, creating the
barriers and rendezvous with the ids so far, spawning thread `i` with the ids of the threads so
far, joining the threads left) and the language's, `thread c`. The host's first step is the
launch's check, whose status ends the host at once (`Launch.check`: the launch failed), then the
set-up (`Launch.setup`: what the launch allocates and writes before its barriers and threads exist,
group memory and parameters, say). At the other host controls the step is the host's skeleton: the
barriers of a plan, then its rendezvous (`hostCreateAll`, as over a geometry's `Geometry.barPlan`
and `Geometry.rdvPlan`), then the spawns (`hostSpawnId`), then the joins (`hostJoinIds`); at
`thread c` it is the language's step from `c`, its controls mapped (`Next.mapCtl`). Thread `i`
starts in the state and at the control the language makes for it from `i` and the ids.

**A specification without rendezvous** (`LaunchSpec`): what a language supplies for a launch that
declares no rendezvous (`LaunchSpec.rdvs_nil`), in the phase rule alone: a specification of its
thread program (`BarSpec`, its obligations at every control: the steps' triples, the guarantee,
stability, the join, the wake-up, the leave); one barrier protocol per barrier of the plan, of the
plan's size and strictness, with no completion or observer right (`proto_rights`,
`proto_observers`); which slot of which barrier each thread holds (`slot`), each slot of
each barrier held by exactly one thread; the resource the host hands each thread (`pre`); that a
thread spawned with its resource, no join permission and its slots (`slotView`) satisfies the
thread specification at its first control; and the set-up's triple, from what the host owns at the
start (`S₀`) to the shared resource beside every thread's resource (`setup_ok`). Over a geometry
(`GeoLaunchSpec`), the slots are the geometry's, and `GeoLaunchSpec.toLaunchSpec` proves their
obligations. Such a specification is one of the launch rule whose threads hold no rendezvous slot
(`LaunchSpec.toSync`, in `FVM.GpuKit.LogicSync`, which also states the theorems of a launch without
rendezvous: `launch_done`, `launch_done_of`, `launch_safety_kind`, `launch_no_bar_fault`,
`launch_no_join_fault`).

**The set-up stage.** The pool logic starts after the set-up, since its invariant holds the shared
resource, which the set-up makes: a run from the host's first configuration is that one, a failed
check's end, or a run from the configuration after the set-up (`afterSetup`, `reach_setup`). A
launch with no set-up is the case `setup := pure ()`, `S₀` the shared resource beside the threads'
resources; the configuration after the set-up is `Cfg.init m s (.create [])` when the set-up emits
no event (`afterSetup_nil`).

**Why the host records the ids.** The phase rule gives a spawning thread no knowledge of its
child's id (a spawn's postcondition holds for every fresh id), so there a host that joins its
children by number (`hostJoin`, `Tid.root.child i`) has no proof of its joins; the host here
records the ids its spawns return and joins those (`hostSpawnId`, `hostJoinIds`). In every run
they are the same threads. The launch rule (`GpuKit.LogicSync`), where `launchProg` is proved,
knows a spawned thread's id from the host's count of creations; what it needs recorded are the
barriers' ids, which it knows only as distinct ones.

**What a launch fixes before the run.** A `Launch` fixes, before the run, its threads, its plans of
barriers and rendezvous, its check, and each thread's first control and state, read off its index
and the objects' ids (`Launch.init`, `Launch.st`); its set-up (`Launch.setup`) returns nothing. So
the launch rule covers a launch whose configuration is known before the host's first step. A
language that reads its launch's configuration in the host's first step, or hands its threads
values its set-up computed (the call and its arguments, tables it built, state the host holds at
the spawn), cannot state its launch as a `Launch` as it stands: it builds its own program from the
host's skeleton (`FVM.GpuKit.Host`), which the rule does not cover (docs: GPU kernel launches,
"Limits").

**Rendezvous.** A launch may declare rendezvous (`Launch.rdvs`), which the host creates after its
barriers (`hostCreateAll`), recording their ids after the barriers', so that thread `i` reads its
own off them (`Geometry.rdvsIn`). A launch that declares none (`rfl` for `LaunchSpec.rdvs_nil`
when `Launch.rdvs` keeps its default) runs the program of a launch before rendezvous
(`launchStep_create`).
-/

namespace FVM.GpuKit

open FVM FVM.Memory FVM.SemM FVM.Concurrency MemModel MProp

/-! ## The program -/

/-- **A launch's controls**: the host's (its set-up first), then a launched thread's control `c`
of the language. -/
inductive LaunchCtl (C : Type) where
  /-- the host's first step: the launch's check, then its set-up -/
  | setup
  /-- the host creates the next object of its plans, a barrier, then a rendezvous, `bars` the ids
  of those created so far -/
  | create (bars : List Tid)
  /-- the host spawns thread `i`, the ids of the barriers and rendezvous `bars`, `ts` the ids of the
  threads so far -/
  | spawn (bars : List Tid) (i : Nat) (ts : List Tid)
  /-- the host joins the threads `ts`, `k` of them joined so far -/
  | join (ts : List Tid) (k : Nat)
  /-- a launched thread at the language's control `c` -/
  | thread (c : C)

/-- **The host's spawn of thread `i` of `threads`** recording the child's id: in state `s₀` at
control `child`, the host going on at `next` of the child's id; after the last thread, at
`joining`. `hostSpawn` with the id passed on, which the host's joins need in the logic. -/
def hostSpawnId {σ μ C R : Type} (threads i : Nat) (child : C) (s₀ : σ) (next : Tid → C)
    (joining : C) : Next σ μ C R :=
  if i < threads then .spawn child s₀ next else .cont joining

/-- **The host's join of the first of the threads `ts` it spawned**, going on at `joining` of the
rest; after the last, the launch's status `ok`. `hostJoin` over the recorded ids. -/
def hostJoinIds {σ μ C R : Type} (ts : List Tid) (joining : List Tid → C) (ok : R) :
    Next σ μ C R :=
  match ts with
  | [] => .done ok
  | t :: ts => .block (.join t fun _ => joining ts)

/-- **A launch's parameters**: the barriers' plan, the number of threads, the language's thread
program, each thread's first control and state from its index and the ids of the barriers and
rendezvous, the launch's status, the host's first step (the launch's check, then its set-up, none
by default), and the rendezvous' plan (none by default). The check has no default: whether a
launch the language would refuse runs is a verdict, so every launch states it (`none`, the launch
always runs). -/
structure Launch (σ μ ε E C R M : Type) where
  /-- the barriers the host creates, in order -/
  plan : List BarNew
  /-- the number of threads the host spawns -/
  threads : Nat
  /-- the language's thread program: its lens, step, events and kinds -/
  tp : Prog σ μ ε E C R M
  /-- thread `i`'s first control, from the ids the host recorded: the barriers', then the
  rendezvous' (`Geometry.barsIn`, `Geometry.rdvsIn`) -/
  init : Nat → List Tid → C
  /-- thread `i`'s first state (its memory component is not read), from the ids the host recorded
  -/
  st : Nat → List Tid → σ
  /-- the launch's status, the host's result -/
  ok : R
  /-- **the launch's check**: a status ends the host at once (the launch failed, no thread runs);
  `none` goes on to the set-up -/
  check : Option R
  /-- **the host's set-up**, before any barrier or thread exists: what the launch allocates and
  writes first (group memory, parameters) -/
  setup : SemM ε σ E Unit := pure ()
  /-- the rendezvous the host creates after the barriers, in order (none by default) -/
  rdvs : List RdvNew := []

variable {σ μ ε E C R M : Type}

/-- **The launch's step**: the host's check and set-up, then its skeleton, at the host's
controls; the language's step with its controls mapped at `thread c`. -/
def launchStep (lc : Launch σ μ ε E C R M) :
    Tid → LaunchCtl C → SemM ε σ E (Next σ μ (LaunchCtl C) R)
  | _, .setup => match lc.check with
    | some r => pure (.done r)
    | none => lc.setup >>= fun _ => pure (.cont (.create []))
  | _, .create bars => pure (hostCreateAll lc.plan lc.rdvs bars .create (.spawn bars 0 []))
  | _, .spawn bars i ts => pure (hostSpawnId lc.threads i (.thread (lc.init i bars))
      (lc.st i bars) (fun t => .spawn bars (i + 1) (ts ++ [t])) (.join ts 0))
  | _, .join ts k => pure (hostJoinIds ts (fun ts' => .join ts' (k + 1)) lc.ok)
  | t, .thread c => lc.tp.step t c >>= fun nx => pure (nx.mapCtl .thread)

/-- **A launch that declares no rendezvous creates its barriers alone**, as `hostCreateN`: its
program is the one of a launch before rendezvous. -/
theorem launchStep_create (lc : Launch σ μ ε E C R M) (h : lc.rdvs = []) (t : Tid)
    (bars : List Tid) :
    launchStep lc t (.create bars) =
      pure (hostCreateN lc.plan bars .create (.spawn bars 0 [])) := by
  simp only [launchStep, h, hostCreateAll_nil]

/-- **The launch's program**: the thread program's lens, events and kinds, the launch's step. -/
def launchProg (lc : Launch σ μ ε E C R M) : Prog σ μ ε E (LaunchCtl C) R M where
  L := lc.tp.L
  step := launchStep lc
  ext := lc.tp.ext
  kind := lc.tp.kind
  poolKinds := lc.tp.poolKinds

/-! ## Indices, permissions and slots -/

/-- **A launch's specification indices**: the host's, and a launched thread's index `y` in the
language's specification. -/
inductive LaunchIdx (Y : Type) where
  /-- the host -/
  | host
  /-- a launched thread, of index `y` in the thread specification -/
  | thread (y : Y)

/-- Join permissions of the thread specification as the launch's. -/
def liftP {Y : Type} (P : Perms Y) : Perms (LaunchIdx Y) := fun t => (P t).map .thread

/-- The launch's join permissions of launched threads as the thread specification's. -/
def lowerP {Y : Type} (P : Perms (LaunchIdx Y)) : Perms Y := fun t =>
  match P t with
  | some (.thread y) => some y
  | _ => none

variable {μ Blk Loc Cell Info Γ : Type} {Op : Type → Type} {Err : Type}
  [MemModel μ Blk Loc Cell Info Γ Op Err] {Y : Type}

open Classical in
/-- **The slots `sel` selects of the barriers `bars`**, at phase `0`, barrier `bars[k]` of
protocol `proto k`: `sel k s` selects slot `s` of barrier `k` of the plan. -/
noncomputable def slotView (proto : Nat → BarProtocol Blk Loc Cell Info) (sel : Nat → Nat → Prop)
    (bars : List Tid) : BarView Blk Loc Cell Info := fun b s =>
  if bars.idxOf b < bars.length ∧ sel (bars.idxOf b) s then some (proto (bars.idxOf b), 0)
  else none

/-- **A launch's specification without rendezvous**, what the language supplies for a launch that
declares none: the threads' specification in the phase rule (`BarSpec`), each thread's index, one
protocol per barrier of the plan, each thread's slots and resource, the threads' start, and the
host's set-up, from its resource before it (`S₀`) to the shared resource beside every thread's. It
is a specification of the launch rule whose threads hold no rendezvous slot
(`LaunchSpec.toSync`). -/
structure LaunchSpec (lc : Launch σ μ ε E C R M) (Y : Type) where
  /-- the specification of the language's thread program -/
  ts : BarSpec (Blk := Blk) (Loc := Loc) (Cell := Cell) (Info := Info) lc.tp Y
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
  /-- **the threads' start**: thread `i`, of any id, spawned with its resource, no permission and
  its slots of the distinct barriers `bars`, satisfies the thread specification at its first
  control and state -/
  start : ∀ i bars t o m a, i < lc.threads → bars.length = lc.plan.length → bars.Nodup →
    pre i a → ts.Inv t (y i) Perms.empty (slotView proto (fun k s => slot i k = some s) bars)
      (lc.init i bars) o (lc.tp.L.set m (lc.st i bars)) [] a
  /-- the host's resource before its set-up -/
  S₀ : SAssn Blk Loc Cell Info σ E
  /-- the set-up's error assertion -/
  QE₀ : SEAssn Blk Loc Cell Info ε σ E
  /-- **the set-up**: from `S₀`, the host's set-up ends with the shared resource beside every
  thread's resource -/
  setup_ok : LTriple lc.tp.L lc.setup S₀
    (fun _ => withS lc.tp.L ts.S fun _ _ _ => sepAll (List.range lc.threads) pre) QE₀ fun _ => True
  /-- **no rendezvous**: the phase rule covers no rendezvous request (`BarEndOk`), so the
  specification covers a launch that declares none, whose threads hold no rendezvous slot in the
  launch rule (`LaunchSpec.toSync`); `rfl` for a launch that leaves `Launch.rdvs` at its default -/
  rdvs_nil : lc.rdvs = [] := by rfl

namespace LaunchSpec

variable {lc : Launch σ μ ε E C R M}

/-- **What thread `i` leaves the host**: its postcondition, at some id, result and point. -/
def doneR (sp : LaunchSpec (Blk := Blk) (Loc := Loc) (Cell := Cell) (Info := Info) lc Y)
    (i : Nat) : MProp Blk Loc Cell Info :=
  fun a => ∃ t v o s h, sp.ts.Post t (sp.y i) v o s h a

end LaunchSpec

/-! ## Permissions and slots, lemmas -/

section Lemmas

variable {Y : Type}

/-- Lowering lifted permissions gives them back. -/
@[simp] theorem lowerP_liftP (P : Perms Y) : lowerP (liftP P) = P := by
  funext t; simp only [lowerP, liftP]; cases P t <;> rfl

/-- No permission lowers to none. -/
@[simp] theorem lowerP_empty : lowerP (Perms.empty : Perms (LaunchIdx Y)) = Perms.empty := rfl

/-- No permission lifts to none. -/
@[simp] theorem liftP_empty : liftP (Perms.empty : Perms Y) = Perms.empty := rfl

/-- Lifting commutes with a join's erasure. -/
theorem liftP_erase (P : Perms Y) (t : Tid) : liftP (P.erase t) = (liftP P).erase t := by
  funext u; simp only [liftP, Perms.erase]; split <;> rfl

/-- Lifting commutes with a spawn's addition, of a launched thread's index. -/
theorem liftP_add (P : Perms Y) (n : Tid) (y : Y) :
    liftP (P.add n y) = (liftP P).add n (.thread y) := by
  funext u; simp only [liftP, Perms.add]; split <;> rfl

/-- Lifting commutes with the permissions a spawn passes on. -/
theorem liftP_without (P Q : Perms Y) : liftP (P.without Q) = (liftP P).without (liftP Q) := by
  funext u; simp only [liftP, Perms.without, Option.isSome_map]; split <;> rfl

/-- Lifting keeps a part a part. -/
theorem liftP_sub {P Q : Perms Y} (h : Q.Sub P) : (liftP Q).Sub (liftP P) := by
  intro t x hx
  simp only [liftP, Option.map_eq_some_iff] at hx ⊢
  obtain ⟨y, hy, rfl⟩ := hx
  exact ⟨y, h t y hy, rfl⟩

end Lemmas

section SlotView

open Classical

variable {Blk Loc Cell Info : Type} (proto : Nat → BarProtocol Blk Loc Cell Info)

/-- **Barrier `k`'s slots in a view of distinct barriers**: slot `s` of `bars[k]` is in the view
when `sel k s`, at phase `0`. -/
theorem slotView_getElem {sel : Nat → Nat → Prop} {bars : List Tid} (hnd : bars.Nodup) {k : Nat}
    (hk : k < bars.length) (s : Nat) :
    slotView proto sel bars bars[k] s = if sel k s then some (proto k, 0) else none := by
  simp only [slotView, hnd.idxOf_getElem k hk, hk, true_and]

/-- **A barrier not in `bars` has no slot in the view.** -/
theorem slotView_not_mem {sel : Nat → Nat → Prop} {bars : List Tid} {b : Tid} (hb : b ∉ bars)
    (s : Nat) : slotView proto sel bars b s = none := by
  simp [slotView, List.idxOf_eq_length hb]

/-- No barrier, no slot. -/
theorem slotView_nil (sel : Nat → Nat → Prop) :
    slotView proto sel [] = (BarView.empty : BarView Blk Loc Cell Info) := by
  funext b s; simp [slotView, BarView.empty]

/-- Views of selections that agree on the barriers agree. -/
theorem slotView_congr {sel sel' : Nat → Nat → Prop} {bars : List Tid}
    (h : ∀ k s, k < bars.length → (sel k s ↔ sel' k s)) :
    slotView proto sel bars = slotView proto sel' bars := by
  funext b s
  simp only [slotView]
  by_cases hk : bars.idxOf b < bars.length
  · simp only [hk, true_and, h _ s hk]
  · simp only [hk, false_and, ite_false]

/-- A selection of nothing is the empty view. -/
theorem slotView_none {sel : Nat → Nat → Prop} {bars : List Tid}
    (h : ∀ k s, k < bars.length → ¬ sel k s) (b : Tid) (s : Nat) :
    slotView proto sel bars b s = none := by
  simp only [slotView]
  by_cases hk : bars.idxOf b < bars.length
  · simp [hk, h _ s hk]
  · simp [hk]

/-- A smaller selection is part of the view of a larger one. -/
theorem slotView_sub {sel sel' : Nat → Nat → Prop} {bars : List Tid}
    (h : ∀ k s, k < bars.length → sel k s → sel' k s) :
    (slotView proto sel bars).Sub (slotView proto sel' bars) := by
  intro b s y hy
  simp only [slotView] at hy ⊢
  by_cases hk : bars.idxOf b < bars.length ∧ sel (bars.idxOf b) s
  · have hk' : sel' (bars.idxOf b) s := h _ _ hk.1 hk.2
    simp only [hk, hk', and_self, ↓reduceIte] at hy ⊢; exact hy
  · simp only [hk, ↓reduceIte] at hy; cases hy

/-- A view without a smaller one is the view of the difference. -/
theorem slotView_without {sel sel' : Nat → Nat → Prop} {bars : List Tid} :
    (slotView proto sel' bars).without (slotView proto sel bars) =
      slotView proto (fun k s => sel' k s ∧ ¬ sel k s) bars := by
  funext b s
  simp only [BarView.without, slotView]
  by_cases hk : bars.idxOf b < bars.length
  · by_cases h1 : sel (bars.idxOf b) s
    · simp [hk, h1]
    · by_cases h2 : sel' (bars.idxOf b) s <;> simp [hk, h1, h2]
  · simp [hk]

/-- **A creation adds the next barrier's slots**: `b`, not among `bars`, of protocol
`proto bars.length`, which has no completion rights and no observer rights. -/
theorem slotView_add {bars : List Tid} {b : Tid} (hb : b ∉ bars)
    (hr : (proto bars.length).rights = 0) (ho : (proto bars.length).observers = 0) :
    (slotView proto (fun k s => s < (proto k).slots) bars).add b (proto bars.length) =
      slotView proto (fun k s => s < (proto k).slots) (bars ++ [b]) := by
  have hnd' : ∀ b', b' ∈ bars → (bars ++ [b]).idxOf b' = bars.idxOf b' := by
    intro b' hm
    have hl := List.idxOf_lt_length_iff.2 hm
    have hnd : (bars ++ [b]).Nodup ∨ True := .inr trivial
    clear hnd hr ho
    induction bars with
    | nil => cases hm
    | cons c cs ih =>
      by_cases hc : c = b'
      · subst hc; simp
      · have hm' : b' ∈ cs := by
          rcases List.mem_cons.1 hm with h | h
          · exact absurd h.symm hc
          · exact h
        simp only [List.cons_append, List.idxOf_cons, beq_iff_eq, hc, ↓reduceIte]
        rw [ih (fun h => hb (List.mem_cons_of_mem _ h)) hm' (List.idxOf_lt_length_iff.2 hm')]
  funext b' s
  simp only [BarView.add, slotView]
  by_cases he : b' = b
  · subst he
    have : (bars ++ [b']).idxOf b' = bars.length := by
      clear hnd' hr ho
      induction bars with
      | nil => simp
      | cons c cs ih =>
        have hc : c ≠ b' := fun h => hb (h ▸ List.mem_cons_self)
        simp only [List.cons_append, List.idxOf_cons, beq_iff_eq, hc, ↓reduceIte,
          List.length_cons]
        rw [ih (fun h => hb (List.mem_cons_of_mem _ h))]
    simp [this, hr, ho]
  · simp only [he, ite_false]
    by_cases hm : b' ∈ bars
    · rw [hnd' b' hm]
      have hl := List.idxOf_lt_length_iff.2 hm
      simp [hl, show bars.idxOf b' < bars.length + 1 by omega]
    · have hm2 : b' ∉ bars ++ [b] := by simp [hm, he]
      simp [List.idxOf_eq_length hm, List.idxOf_eq_length hm2]

end SlotView

/-! ## The set-up

The host's first step runs the launch's check and, when it passes, the set-up (`Launch.setup`),
before any barrier or thread exists. The pool logic starts after it, since its invariant holds
the shared resource, which the set-up makes: a run of a launch is its first configuration, the
host's end at a failed check, or a run from the configuration after the set-up (`afterSetup`,
`reach_setup`), where the launch rule's invariant holds once the set-up has run from `S₀`
(`SyncLaunchSpec.setup_own`, `sync_launch_ready`). A launch with no set-up (`setup := pure ()`,
`S₀` the shared resource beside the threads' resources) is the special case: its configuration
after the set-up is `Cfg.init m s₀ (.create [])` (`afterSetup_nil`), from which the rule's `_ready`
theorems are the rule without a set-up stage. -/

/-- **The configuration after the set-up**: the host alone, at its first barrier's creation, in
state `s`, with the set-up's events `h`, over memory `m`. -/
def afterSetup (m : μ) (s : σ) (h : List E) : Cfg σ μ E (LaunchCtl C) R :=
  { mem := m, thr := [{ id := .root, st := s, status := .run (.create []), hist := h }] }

/-- With no event, the configuration after the set-up is the host's first at `create []`. -/
theorem afterSetup_nil (m : μ) (s : σ) :
    (afterSetup m s [] : Cfg σ μ E (LaunchCtl C) R) = Cfg.init m s (.create []) := rfl

/-- The only entry of a pool's first configuration is the start's thread. -/
theorem init_get_some {m : μ} {s₀ : σ} {c₀ : C} {i : Tid} {th : Thr σ μ E C R}
    (h : (Cfg.init m s₀ c₀ : Cfg σ μ E C R).get i = some th) :
    i = .root ∧ th = { id := .root, st := s₀, status := .run c₀ } := by
  have hm := Cfg.get_mem h
  have hid := Cfg.get_id h
  simp only [Cfg.init, List.mem_singleton] at hm
  subst hm
  exact ⟨hid.symm, rfl⟩

/-- No thread moves in a configuration whose only thread has finished. -/
theorem move_done_one {p : Prog σ μ ε E C R M} {po : POrc} {k : Cfg σ μ E C R}
    {th : Thr σ μ E C R} {r : R} (hk : k.thr = [th]) (hd : th.status = .done r) (i : Tid) :
    move p po k i = none := by
  unfold move
  cases hg : k.get i with
  | none => rfl
  | some u =>
    have hm := Cfg.get_mem hg
    rw [hk, List.mem_singleton] at hm
    subst hm
    simp only [hd]

/-- **The host's first move**: a failed check ends the host with its status, alone; a set-up that
returns leaves the configuration after the set-up. -/
theorem setup_moveOk {lc : Launch σ μ ε E C R M} {po : POrc} {m : μ} {s₀ : σ} {i : Tid}
    {l : List (Ev E M)} {k : Cfg σ μ E (LaunchCtl C) R}
    (hm : MoveOk (launchProg lc) po (Cfg.init m s₀ .setup) i l k) :
    (∃ r th, lc.check = some r ∧ k.thr = [th] ∧ th.status = .done r) ∨
    ∃ l₀ s₁, lc.check = none ∧
      lc.setup.run (po.thr .root) (lc.tp.L.set m s₀) = .ret l₀ (.ok (), s₁) ∧
      k = afterSetup (lc.tp.L.get s₁) s₁ l₀ := by
  cases hm.cases with
  | step hth hst hr hf =>
    obtain ⟨rfl, rfl⟩ := init_get_some hth
    cases hst
    change (launchStep lc .root .setup).run (po.thr .root) (lc.tp.L.set m s₀) = _ at hr
    cases hck : lc.check with
    | some r =>
      simp only [launchStep, hck, SemM.run_pure] at hr
      simp at hr
      obtain ⟨rfl, rfl, rfl⟩ := hr
      exact .inl ⟨r, _, rfl, rfl, rfl⟩
    | none =>
      simp only [launchStep, hck] at hr
      cases hs : lc.setup.run (po.thr .root) (lc.tp.L.set m s₀) with
      | ret l₀ p =>
        obtain ⟨e | ⟨⟩, s₁⟩ := p
        · rw [SemM.run_bind, hs] at hr; simp at hr
        · rw [SemM.run_bind, hs] at hr
          simp at hr
          obtain ⟨rfl, rfl, rfl⟩ := hr
          refine .inr ⟨l₀, s₁, rfl, rfl, ?_⟩
          simp [Cfg.after, Cfg.save, Cfg.upd, afterSetup, Cfg.init, Next.kids, Next.status,
            Next.child, launchProg]
      | div d => rw [SemM.run_bind, hs] at hr; cases hr
  | join hth hst => obtain ⟨-, rfl⟩ := init_get_some hth; cases hst
  | wake hth hst => obtain ⟨-, rfl⟩ := init_get_some hth; cases hst
  | bar hth hst => obtain ⟨-, rfl⟩ := init_get_some hth; cases hst
  | detach hth hst => obtain ⟨-, rfl⟩ := init_get_some hth; cases hst

/-- **The host's first move faults only by an error of the set-up**, after a check that passed. -/
theorem setup_moveFault {lc : Launch σ μ ε E C R M} {po : POrc} {m : μ} {s₀ : σ} {i : Tid}
    {l : List (Ev E M)} {f : Fault ε} {k : Cfg σ μ E (LaunchCtl C) R}
    (he : MoveFault (launchProg lc) po (Cfg.init m s₀ .setup) i l f k) :
    ∃ e l₀ s₁, f = .err e ∧ lc.check = none ∧
      lc.setup.run (po.thr .root) (lc.tp.L.set m s₀) = .ret l₀ (.error e, s₁) := by
  unfold MoveFault move at he
  cases hg : (Cfg.init m s₀ LaunchCtl.setup : Cfg σ μ E (LaunchCtl C) R).get i with
  | none => rw [hg] at he; cases he
  | some th =>
    obtain ⟨rfl, rfl⟩ := init_get_some hg
    rw [hg] at he
    dsimp only at he
    simp only [Option.some.injEq] at he
    change (Cfg.init m s₀ .setup).answerT (launchProg lc) .root _
      ((launchStep lc .root .setup).run (po.thr .root) (lc.tp.L.set m s₀)) = _ at he
    cases hck : lc.check with
    | some r => simp [launchStep, hck, Cfg.answerT, Cfg.answer, Next.fault] at he
    | none =>
      simp only [launchStep, hck] at he
      cases hs : lc.setup.run (po.thr .root) (lc.tp.L.set m s₀) with
      | ret l₀ p =>
        obtain ⟨e | ⟨⟩, s₁⟩ := p
        · rw [SemM.run_bind, hs] at he
          simp [Cfg.answerT, Cfg.answer] at he
          obtain ⟨-, rfl, -⟩ := he
          exact ⟨e, l₀, s₁, rfl, rfl, rfl⟩
        · rw [SemM.run_bind, hs] at he
          simp [Cfg.answerT, Cfg.answer, Next.fault] at he
      | div d => rw [SemM.run_bind, hs] at he; simp [Cfg.answerT] at he

/-- **A launch's runs**: from the host's first configuration, at its set-up, a run stays there,
ends at once with the host alone and finished at a failed check, or runs from the configuration
after a set-up that returned. -/
theorem reach_setup {lc : Launch σ μ ε E C R M} {po : POrc} {m : μ} {s₀ : σ}
    {l : List (Ev E M)} {k : Cfg σ μ E (LaunchCtl C) R}
    (hr : Reach (launchProg lc) po (Cfg.init m s₀ .setup) l k) :
    k = Cfg.init m s₀ .setup ∨ (∃ r th, lc.check = some r ∧ k.thr = [th] ∧ th.status = .done r) ∨
    ∃ l₀ s₁ l₁, lc.check = none ∧
      lc.setup.run (po.thr .root) (lc.tp.L.set m s₀) = .ret l₀ (.ok (), s₁) ∧
      Reach (launchProg lc) po (afterSetup (lc.tp.L.get s₁) s₁ l₀) l₁ k := by
  generalize hk₀ : (Cfg.init m s₀ .setup : Cfg σ μ E (LaunchCtl C) R) = k₀ at hr
  induction hr with
  | refl => subst hk₀; exact .inl rfl
  | tail _ hm ih =>
    subst hk₀
    rcases ih with rfl | ⟨r, th, hck, hk, hd⟩ | ⟨l₀, s₁, l₁, hck, hs, hr'⟩
    · rcases setup_moveOk hm with h | ⟨l₀, s₁, hck, hs, rfl⟩
      · exact .inr (.inl h)
      · exact .inr (.inr ⟨l₀, s₁, [], hck, hs, .refl _⟩)
    · exfalso
      unfold MoveOk at hm
      rw [move_done_one hk hd] at hm
      cases hm
    · exact .inr (.inr ⟨l₀, s₁, _, hck, hs, .tail hr' hm⟩)

/-! ## A launch over a geometry -/

open Classical in
/-- **Thread `i`'s slots at a barrier of its unit**, in the view the host hands it under a
geometry's slots (`Geometry.slot`): of barrier `j` of its unit of level `l`, slot
`i % unitThreads l`, at phase `0`. -/
theorem slotView_slot (g : Geometry) (proto : Nat → BarProtocol Blk Loc Cell Info)
    {bars : List Tid} (hnd : bars.Nodup) {l i j : Nat} (hl : l < g.levels.length)
    (hi : i < g.threads) (hj : j < (g.level l).bars)
    (hk : g.barIdx l (g.unitOf l i) j < bars.length) (s : Nat) :
    slotView proto (fun k s => g.slot i k = some s) bars bars[g.barIdx l (g.unitOf l i) j] s =
      if s = i % g.unitThreads l then some (proto (g.barIdx l (g.unitOf l i) j), 0) else none := by
  rw [slotView_getElem _ hnd hk, g.slot_barIdx hl hi hj]
  simp [eq_comm]

/-- **A launch's specification without rendezvous over a geometry** `g`, what the language supplies
when the launch's barriers and threads are the geometry's (`Geometry.barPlan`,
`Geometry.threads`): as `LaunchSpec`, with the geometry's slots (`Geometry.slot`: thread `i` holds
slot `i % unitThreads l` of each barrier of its unit of level `l`), whose obligations
`toLaunchSpec` proves, and each barrier's protocol asked per level, unit and index. Over a
geometry that declares no rendezvous it is a specification of the launch rule over the geometry
(`GeoLaunchSpec.toGeoSync`). -/
structure GeoLaunchSpec (lc : Launch σ μ ε E C R M) (g : Geometry) (Y : Type) where
  /-- the launch creates the geometry's barriers -/
  plan_eq : lc.plan = g.barPlan
  /-- the launch spawns the geometry's threads -/
  threads_eq : lc.threads = g.threads
  /-- the grid has a thread, so that each barrier expects one -/
  threads_pos : 0 < g.threads
  /-- the specification of the language's thread program -/
  ts : BarSpec (Blk := Blk) (Loc := Loc) (Cell := Cell) (Info := Info) lc.tp Y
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
  /-- **the threads' start**, as `LaunchSpec.start`, with the geometry's slots -/
  start : ∀ i bars t o m a, i < g.threads → bars.length = g.nbars → bars.Nodup → pre i a →
    ts.Inv t (y i) Perms.empty (slotView proto (fun k s => g.slot i k = some s) bars)
      (lc.init i bars) o (lc.tp.L.set m (lc.st i bars)) [] a
  /-- the host's resource before its set-up -/
  S₀ : SAssn Blk Loc Cell Info σ E
  /-- the set-up's error assertion -/
  QE₀ : SEAssn Blk Loc Cell Info ε σ E
  /-- **the set-up**, as `LaunchSpec.setup_ok`, for the geometry's threads -/
  setup_ok : LTriple lc.tp.L lc.setup S₀
    (fun _ => withS lc.tp.L ts.S fun _ _ _ => sepAll (List.range g.threads) pre) QE₀ fun _ => True
  /-- **no rendezvous**, as `LaunchSpec.rdvs_nil`: the geometry's rendezvous, if it declares some,
  are not created (and the launch rule over the geometry, `GeoLaunchSpec.toGeoSync`, asks it to
  declare none) -/
  rdvs_nil : lc.rdvs = [] := by rfl

namespace GeoLaunchSpec

variable {lc : Launch σ μ ε E C R M} {g : Geometry}
  (gs : GeoLaunchSpec (Blk := Blk) (Loc := Loc) (Cell := Cell) (Info := Info) lc g Y)

/-- The protocol of the plan's barrier `k`, found by `Geometry.barAt`: one slot per thread of its
unit, its level's strictness. -/
theorem proto_at {k l u j : Nat} (hb : g.barAt k = some (l, u, j)) :
    (gs.proto k).slots = g.unitThreads l ∧ (gs.proto k).strict = (g.level l).strict := by
  obtain ⟨hl, hu, hj, rfl⟩ := Geometry.barAt_some hb
  exact gs.proto_ok l u j hl hu hj

/-- **The launch's specification over a geometry**: the slots are the geometry's, their
obligations proved from it (`Geometry.slot_inj`, `Geometry.slot_all`), and the protocols' from
the plan's entries (`Geometry.barPlan_barIdx`). -/
def toLaunchSpec : LaunchSpec (Blk := Blk) (Loc := Loc) (Cell := Cell) (Info := Info) lc Y where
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
  start i bars t o m a hi hlen hnd ha := by
    rw [gs.plan_eq, g.barPlan_length] at hlen
    exact gs.start i bars t o m a (gs.threads_eq ▸ hi) hlen hnd ha
  S₀ := gs.S₀
  QE₀ := gs.QE₀
  setup_ok := by rw [gs.threads_eq]; exact gs.setup_ok
  rdvs_nil := gs.rdvs_nil

end GeoLaunchSpec

end FVM.GpuKit
