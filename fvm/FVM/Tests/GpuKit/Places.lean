import FVM.Libraries.GpuKit.Places
import FVM.Libraries.GpuKit.Host

/-!
# Tests of `FVM.Libraries.GpuKit.Places`

A launch of one level of two threads, with one barrier: the host creates the barrier (its child
`0`), spawns thread `0` (its child `1`) and thread `1` (its child `2`), and joins them. The launch
sits at the prefix `[7]`. Thread `0` writes and thread `1` reads and fences, each access stamped
with its thread's place; the log carries its threads' places, so its graph agrees with the
geometry. A log whose second thread stamps the first thread's place fails the check. A launch of
the same geometry as a pool program, whose host spawns each thread at a control carrying its place
and whose threads stamp their writes with it, keeps an invariant from which every run's graph
agrees with the geometry, under every oracle.

Over two groups of two threads, two threads agree on their first coordinates exactly when they
share a unit of that level, and no two threads share a place; a group's member of index `k` is one
of its threads for `k` below the group's size, and past it another group's thread or a thread
past the grid.
-/

open FVM.GpuKit

namespace FVM.Tests.GpuKit.Places

open FVM.Concurrency

/-- A test mode: the place it carries, nothing else. -/
structure PM where
  /-- the issuing thread's place -/
  place : Place
  deriving DecidableEq, Repr

instance : ModeClass PM where
  atomic _ := false
  rel _ := false
  acq _ := false
  sc _ := false
  place m := m.place

/-- One level of two threads, one barrier for the grid. -/
def g : Geometry :=
  ⟨[{ ext := [2], bars := 1, strict := true, exitOrd := false, rdvStrict := false,
      rdvExitOrd := false }]⟩

#guard g.threads == 2 && g.nbars == 1
#guard g.tidOf 0 == Tid.root.child 1 && g.tidOf 1 == Tid.root.child 2

/-- The run's log: the host creates the barrier and spawns the two threads, which access memory
with their places stamped, then the host joins them. -/
def L : List (Ev Unit (Access Nat Nat PM)) :=
  [(Tid.root, .newBar (Tid.root.child 0)), (Tid.root, .spawn (g.tidOf 0)),
    (Tid.root, .spawn (g.tidOf 1)), (g.tidOf 0, .mem (.write 0 5 ⟨[7, 0]⟩)),
    (g.tidOf 1, .mem (.read 0 5 ⟨[7, 1]⟩)), (g.tidOf 1, .mem (.fence ⟨[7, 1]⟩)),
    (Tid.root, .join (g.tidOf 0)), (Tid.root, .join (g.tidOf 1))]

/-- The same log, with thread `1`'s read stamped with thread `0`'s place. -/
def Lbad : List (Ev Unit (Access Nat Nat PM)) :=
  L.map fun q =>
    if q.2 == .mem (.read 0 5 ⟨[7, 1]⟩) then (q.1, .mem (.read 0 5 ⟨[7, 0]⟩)) else q

-- The place read back from each thread's number: the launched threads', after the prefix; the
-- host's and the barrier's, `other`.
#guard g.geo [7] [] (g.tidOf 0).enc == [7, 0] && g.geo [7] [] (g.tidOf 1).enc == [7, 1]
#guard g.geo [7] [] Tid.root.enc == [] && g.geo [7] [] (Tid.root.child 0).enc == []
#guard LogPlaced.check (g.geo [7] []) L
#guard !LogPlaced.check (g.geo [7] []) Lbad

example : g.geo [7] [] (g.tidOf 1).enc = [7, 1] := g.geo_enc_tidOf [7] [] (by decide)

example : (∃ i, i < g.threads ∧ Tid.root = g.tidOf i) ∨ g.geo [7] [] Tid.root.enc = [] :=
  g.geo_tid_cases [7] [] Tid.root

/-- The log carries its threads' places. -/
theorem L_placed : LogPlaced (g.geo [7] []) L := logPlaced_of_check (by decide)

/-- **The graph of the log agrees with the geometry**, over the three threads' numbers and more. -/
example (n : Nat) :
    (poolRunGraph (fun _ : Unit => (none : Option Unit)) (fun _ : PM => (none : Option Nat))
      (fun _ => none) L n).PlacesAgree (g.geo [7] []) :=
  poolRunGraph_placesAgree L_placed n

-- No axiom beyond the standard ones.
/-- info: 'FVM.Tests.GpuKit.Places.L_placed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms L_placed

/-- info: 'FVM.GpuKit.poolRunGraph_placesAgree' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms FVM.GpuKit.poolRunGraph_placesAgree

/-- info: 'FVM.GpuKit.MoveOk.mem_step' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms FVM.GpuKit.MoveOk.mem_step

/--
info: 'FVM.GpuKit.Reach.placesAgree_geo' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms FVM.GpuKit.Reach.placesAgree_geo

/-! ### A launch whose threads stamp their places

The host creates the geometry's barrier (`hostCreateAll`), spawns the two threads, each at a control
that carries its place after the prefix `[7]` (`hostSpawn`), and ends; each thread writes once, the
write stamped with the place its control carries. The invariant (`ThrOk` of every thread): the
host's count of its creations follows its control, and a thread about to write carries the place
the geometry gives its id. It holds at the start, every move keeps it, and under it every access
carries its thread's place, so every run's graph agrees with the geometry
(`Reach.placesAgree_geo`). -/

section Launch

open FVM.Memory

/-- The launch's memory: nothing but the log of its accesses (`Logged`). -/
abbrev LM := Logged Unit (Access Nat Nat PM)

/-- The launch's controls: the host creating its objects (`ids`, those created so far), spawning
thread `i`, done; a launched thread about to write, its place `pl` in hand. -/
inductive LC where
  /-- the host, creating its objects, `ids` those created so far -/
  | create (ids : List Tid)
  /-- the host, spawning thread `i` -/
  | spawn (i : Nat)
  /-- the host, done -/
  | fin
  /-- a launched thread at place `pl`, about to write -/
  | work (pl : Place)

/-- One step of the launch: the host's skeleton, which creates the geometry's objects
(`hostCreateAll`) and spawns thread `i` at a control carrying its place after the prefix `[7]`
(`hostSpawn`); a launched thread writes once, the write stamped with the place its control
carries. -/
def lstep (_ : Tid) : LC → SemM Empty LM Unit (Next LM LM LC Unit)
  | .create ids => pure (hostCreateAll g.barPlan g.rdvPlan ids .create (.spawn 0))
  | .spawn i => pure (hostSpawn g.threads g.nobjs i (.work ([7] ++ g.placeOf i)) ⟨(), []⟩
      (.spawn (i + 1)) fun _ _ => .fin)
  | .fin => pure (.done ())
  | .work pl => do
      modify fun m : LM => { m with log := m.log ++ [.write 0 1 ⟨pl⟩] }
      pure (.done ())

/-- The launch as a pool program, its accesses read off the log (`Logged.delta`). -/
def lprog : Prog LM LM Empty Unit LC Unit (Access Nat Nat PM) :=
  { L := Lens.self LM, step := lstep, ext := Logged.delta }

/-- The launch at the start: the host alone, about to create its objects. -/
def lk₀ : Cfg LM LM Unit LC Unit := Cfg.init ⟨(), []⟩ ⟨(), []⟩ (.create [])

/-- What a thread of the launch keeps, by its status: the host, creating its objects, has created
those it recorded, at most the geometry's; waiting for an object's creation, it records it next,
one of the geometry's; spawning thread `i`, it has created the objects and `i` threads. A launched
thread about to write carries the place the geometry gives its id. No thread waits for anything
else. -/
def ThrOk (v : Thr LM LM Unit LC Unit) : Prop :=
  match v.status with
  | .run (.create ids) => v.id = .root ∧ v.kids = ids.length ∧ ids.length ≤ g.nobjs
  | .run (.spawn i) => v.id = .root ∧ v.kids = g.nobjs + i
  | .run .fin => True
  | .run (.work pl) => pl = g.geo [7] [] v.id.enc
  | .done _ => True
  | .blocked (.bar (.new _ _ f _)) => v.id = .root ∧
      ∃ ids : List Tid, f = (fun b => LC.create (ids ++ [b])) ∧ v.kids = ids.length ∧
        ids.length < g.nobjs
  | .blocked _ => False

/-- An entry of a configuration after an update is one it had, or the new one. -/
theorem mem_upd {k : Cfg LM LM Unit LC Unit} {t : Tid} {w v : Thr LM LM Unit LC Unit}
    (h : v ∈ (k.upd t w).thr) : v ∈ k.thr ∨ v = w := by
  obtain ⟨u, hu, rfl⟩ := List.mem_map.1 h
  split
  · exact .inr rfl
  · exact .inl hu

/-- Every thread keeps `ThrOk` at the start. -/
theorem ok_init : ∀ v ∈ lk₀.thr, ThrOk v := by
  intro v hv
  simp only [lk₀, Cfg.init, List.mem_singleton] at hv
  subst hv
  simp [ThrOk]

/-- A step of the host leaves the memory as it was. -/
theorem lstep_run_host {t : Tid} {c : LC} (hc : ∀ pl, c ≠ .work pl) {o : Orc} {m : LM}
    {l : List Unit} {nx : Next LM LM LC Unit} {s' : LM}
    (h : (lstep t c).run o m = .ret l (.ok nx, s')) : s' = m := by
  cases c with
  | work pl => exact absurd rfl (hc pl)
  | _ => simp only [lstep, SemM.run_pure, T.ret.injEq, Prod.mk.injEq] at h; exact h.2.2.symm

/-- A launched thread's step appends its write, stamped with the place its control carries, and
ends the thread. -/
theorem lstep_run_work {t : Tid} {pl : Place} {o : Orc} {m : LM} :
    (lstep t (.work pl)).run o m =
      .ret [] (.ok (.done ()), { m with log := m.log ++ [.write 0 1 ⟨pl⟩] }) := rfl

/-- **A step of a thread that keeps `ThrOk` keeps it**: in the status the step ends in, with the
thread's count of creations after it, and in the thread it spawns. -/
theorem ok_step {th v : Thr LM LM Unit LC Unit} {t : Tid} {c : LC} {o : Orc} {m : LM}
    {l : List Unit} {nx : Next LM LM LC Unit} {s' : LM} (hok : ThrOk th) (hst : th.status = .run c)
    (hr : (lstep t c).run o m = .ret l (.ok nx, s')) :
    (v.id = th.id → v.kids = nx.kids th.kids → v.status = nx.status th.next → ThrOk v) ∧
      (v ∈ nx.child th.next → ThrOk v) := by
  cases c with
  | create ids =>
    simp only [ThrOk, hst] at hok
    obtain ⟨hroot, hkids, hle⟩ := hok
    simp only [lstep, SemM.run_pure, T.ret.injEq, Prod.mk.injEq, Except.ok.injEq] at hr
    obtain ⟨-, rfl, -⟩ := hr
    have hr0 : g.rdvPlan = [] := by decide
    have hn : g.nobjs = g.nbars := by decide
    unfold hostCreateAll
    rcases hb : g.barPlan[ids.length]? with _ | b
    · have hge : g.nbars ≤ ids.length := by
        rw [← g.barPlan_length]; exact List.getElem?_eq_none_iff.1 hb
      simp only [hr0, List.getElem?_nil]
      refine ⟨fun hid hk hs => ?_, fun hv => by simp [Next.child] at hv⟩
      simp only [Next.kids, Next.status] at hk hs
      simp only [ThrOk, hs]
      exact ⟨hid.trans hroot, by omega⟩
    · have hlt : ids.length < g.nbars := by
        rw [← g.barPlan_length]; exact (List.getElem?_eq_some_iff.1 hb).1
      refine ⟨fun hid hk hs => ?_, fun hv => by simp [Next.child] at hv⟩
      simp only [Next.kids, Next.status] at hk hs
      simp only [ThrOk, hs]
      exact ⟨hid.trans hroot, ids, rfl, hk.trans hkids, by omega⟩
  | spawn n =>
    simp only [ThrOk, hst] at hok
    obtain ⟨hroot, hkids⟩ := hok
    simp only [lstep, SemM.run_pure, T.ret.injEq, Prod.mk.injEq, Except.ok.injEq] at hr
    obtain ⟨-, rfl, -⟩ := hr
    unfold hostSpawn
    split
    · rename_i hn
      refine ⟨fun hid hk hs => ?_, fun hv => ?_⟩
      · simp only [Next.kids, Next.status] at hk hs
        simp only [ThrOk, hs]
        exact ⟨hid.trans hroot, by omega⟩
      · simp only [Next.child, List.mem_singleton] at hv
        subst hv
        have hnext : th.next = g.tidOf n := by
          simp [Thr.next, hroot, hkids, Geometry.tidOf]
        simp only [ThrOk]
        rw [hnext, g.geo_enc_tidOf [7] [] hn]
    · refine ⟨fun _ _ hs => ?_, fun hv => by simp [Next.child] at hv⟩
      simp only [Next.status] at hs
      simp [ThrOk, hs]
  | fin =>
    simp only [lstep, SemM.run_pure, T.ret.injEq, Prod.mk.injEq, Except.ok.injEq] at hr
    obtain ⟨-, rfl, -⟩ := hr
    refine ⟨fun _ _ hs => ?_, fun hv => by simp [Next.child] at hv⟩
    simp only [Next.status] at hs
    simp [ThrOk, hs]
  | work pl =>
    rw [lstep_run_work] at hr
    simp only [T.ret.injEq, Prod.mk.injEq, Except.ok.injEq] at hr
    obtain ⟨-, rfl, -⟩ := hr
    refine ⟨fun _ _ hs => ?_, fun hv => by simp [Next.child] at hv⟩
    simp only [Next.status] at hs
    simp [ThrOk, hs]

/-- **Every move keeps `ThrOk` of every thread.** -/
theorem ok_move {po : POrc} {k₁ k₂ : Cfg LM LM Unit LC Unit} {i : Tid}
    {l : List (Ev Unit (Access Nat Nat PM))} (hk : ∀ v ∈ k₁.thr, ThrOk v)
    (h : MoveOk lprog po k₁ i l k₂) : ∀ v ∈ k₂.thr, ThrOk v := by
  intro v hv
  cases h.cases with
  | @step th _ _ _ _ hth hst hr _ =>
    have hok := hk th (Cfg.get_mem hth)
    simp only [Cfg.after, Cfg.save, List.mem_append] at hv
    rcases hv with hv | hv
    · rcases mem_upd hv with hv | rfl
      · exact hk v hv
      · exact (ok_step (t := i) hok hst hr).1 rfl rfl rfl
    · exact (ok_step (t := i) hok hst hr).2 hv
  | join hth hst =>
    have hok := hk _ (Cfg.get_mem hth)
    simp [ThrOk, hst] at hok
  | wake hth hst =>
    have hok := hk _ (Cfg.get_mem hth)
    simp [ThrOk, hst] at hok
  | @bar th r _ _ hth hst hb =>
    have hok := hk th (Cfg.get_mem hth)
    cases r with
    | new n s f eo =>
      simp only [ThrOk, hst] at hok
      obtain ⟨hroot, ids, rfl, hkids, hlt⟩ := hok
      simp only [Cfg.barMove, Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at hb
      obtain ⟨-, -, rfl⟩ := hb
      rcases mem_upd hv with hv | rfl
      · exact hk v hv
      · simp only [ThrOk]
        exact ⟨hroot, by simp [hkids], by simp; omega⟩
    | _ => simp [ThrOk, hst] at hok
  | detach hth hst =>
    have hok := hk _ (Cfg.get_mem hth)
    simp [ThrOk, hst] at hok

/-- **Under `ThrOk`, every access a step appends carries the place the geometry gives its
thread**: only a launched thread's step writes, stamped with the place its control carries. -/
theorem acc_placed {po : POrc} {k₁ : Cfg LM LM Unit LC Unit} {t : Tid}
    {th : Thr LM LM Unit LC Unit} {c : LC} {l₁ : List Unit} {nx : Next LM LM LC Unit} {s' : LM}
    (hk : ∀ v ∈ k₁.thr, ThrOk v) (hth : k₁.get t = some th) (hst : th.status = .run c)
    (hr : (lprog.step t c).run (po.thr t) (k₁.stateOf lprog th) = .ret l₁ (.ok nx, s')) :
    ∀ a ∈ lprog.ext k₁.mem (lprog.L.get s'),
      ModeClass.place (accMode a) = g.geo [7] [] t.enc := by
  intro a ha
  cases c with
  | work pl =>
    have hok := hk th (Cfg.get_mem hth)
    simp only [ThrOk, hst] at hok
    change (lstep t (.work pl)).run _ _ = _ at hr
    rw [lstep_run_work] at hr
    simp only [T.ret.injEq, Prod.mk.injEq] at hr
    obtain ⟨-, -, rfl⟩ := hr
    simp [lprog, Cfg.stateOf, Lens.self, Logged.delta] at ha
    subst ha
    rw [hok, Cfg.get_id hth]
    rfl
  | _ =>
    rw [show lprog.step = lstep from rfl] at hr
    have := lstep_run_host (fun _ h => by cases h) hr
    subst this
    simp [lprog, Cfg.stateOf, Lens.self] at ha

/-- **Every run of the launch has a graph that agrees with its geometry**, under every oracle:
`ThrOk` holds at the start (`ok_init`) and every move keeps it (`ok_move`), and under it every
access carries the place the geometry gives its thread (`acc_placed`): a launched thread's after
the prefix `[7]`, any other's none (`Geometry.geo_enc_tidOf`, `Geometry.geo_tid_cases`). -/
theorem launch_placesAgree {po : POrc} {l : List (Ev Unit (Access Nat Nat PM))}
    {k : Cfg LM LM Unit LC Unit} (h : Reach lprog po lk₀ l k) (n : Nat) :
    (poolRunGraph (fun _ : Unit => (none : Option Unit)) (fun _ : PM => (none : Option Nat))
      (fun _ => none) l n).PlacesAgree (g.geo [7] []) := by
  refine Reach.placesAgree_geo g [7] [] (fun k => ∀ v ∈ k.thr, ThrOk v) ok_init
    (fun hk hm => ok_move hk hm) (fun hk hth hst hr a ha => ?_) h _ _ _ n
  rename_i t _ _ _ _ _
  have hp := acc_placed hk hth hst hr a ha
  refine ⟨fun i hi ht => by rw [hp, ht, g.geo_enc_tidOf [7] [] hi], fun hn => ?_⟩
  rw [hp]
  exact (g.geo_tid_cases [7] [] t).resolve_left fun ⟨i, hi, he⟩ => hn i hi he

-- The launch, run with the first ready thread at every step: the host creates the barrier, spawns
-- both threads and ends, then each thread writes once, stamped with its place.
#guard match run lprog (POrc.ofSeed 0) lk₀ with
  | .ret l _ => LogPlaced.check (g.geo [7] []) l &&
      l.filterMap (fun e => match e.2 with | .mem a => some (e.1, a) | _ => none) ==
        [(g.tidOf 0, .write 0 1 ⟨[7, 0]⟩), (g.tidOf 1, .write 0 1 ⟨[7, 1]⟩)]
  | .div _ => false

/--
info: 'FVM.Tests.GpuKit.Places.launch_placesAgree' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms launch_placesAgree

end Launch

/-! ### Places and units

Two groups of two threads: threads `0` and `1` share a group, threads `1` and `2` do not, and the
four places are distinct. -/

/-- Two levels: a grid of two groups, each of two threads, without barriers or rendezvous. -/
def g2 : Geometry :=
  ⟨[{ ext := [2], bars := 0, strict := true, exitOrd := false, rdvs := 0, rdvStrict := false,
      rdvExitOrd := false },
    { ext := [2], bars := 0, strict := true, exitOrd := false, rdvs := 0, rdvStrict := false,
      rdvExitOrd := false }]⟩

-- Over every pair of threads and every number of coordinates, the first coordinates agree exactly
-- when the threads share a unit of that level; and no two threads share a place.
#guard g2.threads == 4
#guard (List.range 4).all fun i => (List.range 4).all fun i' => (List.range 4).all fun s =>
  ((g2.placeOf i).take s == (g2.placeOf i').take s) == (g2.unitOf s i == g2.unitOf s i')
#guard ((List.range 4).map g2.placeOf).Nodup

example : (g2.placeOf 0).take 1 = (g2.placeOf 1).take 1 :=
  (g2.placeOf_take_eq_iff (by decide) (by decide) 1).2 (by decide)

example : (g2.placeOf 1).take 1 ≠ (g2.placeOf 2).take 1 := fun h =>
  absurd ((g2.placeOf_take_eq_iff (by decide) (by decide) 1).1 h) (by decide)

example : g2.placeOf 1 ≠ g2.placeOf 3 := fun h =>
  absurd (g2.placeOf_inj (by decide) (by decide) h) (by decide)

/-- info: 'FVM.GpuKit.Geometry.placeOf_take_eq_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms FVM.GpuKit.Geometry.placeOf_take_eq_iff

/-- info: 'FVM.GpuKit.Geometry.placeOf_inj' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms FVM.GpuKit.Geometry.placeOf_inj

-- Member `1` of thread `3`'s group is thread `3`; past the group's size, member `2` of the first
-- group is a thread of the second group, and member `2` of the second group is past the grid.
#guard g2.memberTid 1 3 1 == g2.tidOf 3
#guard g2.memberTid 1 0 2 == g2.tidOf 2 && g2.memberTid 1 3 2 == g2.tidOf 4

example : g2.memberTid 1 3 1 ∈ g2.members 1 3 := g2.memberTid_mem_members 1 3 (by decide)

example : g2.memberTid 1 0 2 ∉ g2.members 1 0 := fun h =>
  absurd ((g2.memberTid_mem_members_iff 1 0 2).1 h) (by decide)

/--
info: 'FVM.GpuKit.Geometry.memberTid_mem_members_iff' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms FVM.GpuKit.Geometry.memberTid_mem_members_iff

end FVM.Tests.GpuKit.Places
