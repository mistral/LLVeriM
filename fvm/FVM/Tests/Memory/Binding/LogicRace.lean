import FVM.Tests.Concurrency.PoolLogic.Mutex
import FVM.Libraries.Memory.Binding.LogicRace
import FVM.Libraries.Memory.Binding.Check
import FVM.Tests.Memory.Binding.DRF.Check

/-!
# Tests of `FVM.Libraries.Memory.Binding.LogicRace`: fork/join and a mutex are race-free, with
two access sizes too; the local condition is not enough

## Fork/join

The fork/join program of `Tests.Core.Concurrency.Pool.Logic` (`ForkJoin`: main spawns `A`, which
stores 10 into (0,0), and `B`, which stores 20 into (0,1), then joins both and loads both cells)
logs no memory events. Its **access-logging variant** (`ForkJoin.prog'`) has the same steps and
lens, and a hook (`extW`) that logs a plain write `Access.write y v .plain` for each cell `y` of
block 0 whose value the step changed to `v`. Its specification (`ForkJoin.spec'`) is the old one,
field by field.

* **Configuration level** (`ForkJoin.race_free`): no configuration a run reaches has two threads
  about to make conflicting accesses (`PSpec.race_free_reach`). The ownership condition (`owns`)
  comes from `changed_full`: a cell a step changes is held in full by the step's pre parts.
* **Graph level** (`ForkJoin.race_free_graph`): the graph of every run's log has no data race,
  under RC11's happens-before and SC's (`PSpec.race_free_graph`), with every cell of block 0
  outside the atomically accessed ones (`Sh`), the guard discipline from `Guarded.of_emp`, and
  `NoReuse` because no step of the program creates a cell (`no_create`).

## A mutex

The mutex of `FVM.Tests.Concurrency.PoolLogic.Mutex` (main spawns `A`; each takes the lock at (0,0),
stores into the data cell (0,1) and gives the lock back; a failed attempt blocks until the word
changes and retries), with a hook (`Mutex.extM`) that logs the lock built from updates: the
word's change to `1` as an acquiring update (the compare-and-swap that takes the lock), its change
back to `0` as a releasing update (the exchange that gives it back), and the data cell's change
as a plain write. Its specification (`Mutex.spec'`) is the mutex's, field by field: the free
lock's shared resource holds the data cell.

* **The guard discipline** (`Mutex.guarded`), with the lock word the only atomically accessed
  cell (`Mutex.Sh`) and every cell's guard: a step's data write is in a critical section, which
  owns the data cell; the data cell is taken only by the step that takes the lock (an acquiring
  update), and deposited only by the release (a releasing update, the step's last access).
* **Graph level** (`Mutex.race_free_graph`): for every run, every graph with the run's events
  whose updates read the last write before them has no data race, under RC11's happens-before
  (`rs11`) and SC's.
* **The logs** (`Mutex.accsOf`): in both orders the log is take, write, give, take, write, give.
* **The guards' modes** (`Mutex.guardModes`): every write to the lock word is atomic; **the atomic
  accesses** (`Mutex.atomIn`): the lock word's updates only. `Mutex.noReuse_map`: `NoReuse` for
  the program logging any relabelling of its accesses.

## Two sizes

The mutex logging its accesses with sizes (`Sized.prog2`, `PSpec.mapAcc`): the lock word's
updates at size 4, the data cell's writes at size 2, two modes apart when their sizes differ
(`Sized.SMode`). The global condition of `PSpec.race_free_graph` fails on the program's own modes
(`Sized.not_noApart`); the guard discipline carries over (`Sized.guarded`,
`PSpec.Guarded.mapAcc`), every write to the lock word has size 4 (`Sized.guardModes`,
`PSpec.GuardModes.mapAcc`), and every run's graph is race-free under RC11 and SC
(`Sized.race_free_graph`, `PSpec.race_free_graph_modes`). The run's log has both sizes
(`Sized.accsOf`).

## The local condition is not enough: re-publication

`LocalGuarded` is the local "transfer at synchronising accesses" condition: `PSpec.Guarded`
without its clause that every write to a guard is an update, a cell taken with any acquiring
access of its guard and deposited with any releasing write of it (`PSpec.Guarded.toLocal`: the
discipline implies it). `rfLast_of_check` decides `RfLast` on a concrete log; it is in the library
(`FVM.Libraries.Memory.Binding.Check`, namespace `FVM.Memory.Binding.LogicRace`), which this module
opens.

The program `Repub`: `t` (main) spawns `v` and `u`, writes the data cell (0,1) and stores
`flag := 1` releasing; `v` loads the flag (relaxed, not logged) and, when it is `1`, stores
`flag := 2` releasing, in one step; `u` takes the data cell with an acquiring compare-and-swap of
the flag from `2` to `3`, then writes it. Its specification (`Repub.spec`) puts the data cell in
the shared resource while the flag is `1` or `2`.

* `Repub.local_ok`: the specification keeps the local condition (`t` deposits with its releasing
  store, `u` takes with its acquiring update, `v` moves nothing).
* `Repub.local_not_enough`: with the pool invariant at the start and `NoReuse`, the run that
  schedules `t`, then `v`, then `u` (`Repub.reach`, from `runN_sound` and a kernel evaluation) has
  a graph with the run's events, whose update reads the last write before it (`RfLast`), well
  formed, that SC accepts (`Repub.G_sc`) and that is **racy under RC11** (`rs11`): `u`'s acquire
  reads `v`'s store, `v` read `t`'s release with a relaxed load, so `t`'s and `u`'s plain writes
  of the data cell are unordered.
  These are the hypotheses of `PSpec.race_free_graph` with the local condition for the guard
  discipline; the discipline excludes the program, since `t`'s and `v`'s writes to the flag are
  not updates.
-/

open FVM.Memory.Binding FVM.Memory.WeakModels

namespace FVM.Tests.Memory.Binding.LogicRace

open FVM FVM.SemM FVM.Memory FVM.Concurrency
  FVM.Tests.Core.Memory.Toy MemModel MProp
open FVM.Tests.Concurrency.Pool.Toy (mem₀ acc)
open FVM.Tests.Concurrency.PoolLogic.Logic (L MP SA)

open _root_.FVM.Memory.Binding.LogicRace (writeAtB writeAtB_iff lastW lastW_eq rfLastB
  rfLast_of_check)

/-! ## Logging the writes of block 0 -/

/-- The one access mode: a plain access. -/
inductive Pl where
  /-- a plain (non-atomic) access -/
  | plain
  deriving DecidableEq

/-- A plain access is not atomic, and neither releases, acquires nor is sequentially consistent. -/
instance : ModeClass Pl where
  atomic _ := false
  rel _ := false
  acq _ := false
  sc _ := false

/-- An access of the toy memory, in plain mode. -/
abbrev Acc := Access (Nat × Nat) Nat Pl

/-- The write of cell `y` from `m` to `m'`, when it exists in both and its value changed. -/
def chg (m m' : TM) (y : Nat × Nat) : List Acc :=
  match TM.cell m y, TM.cell m' y with
  | some u, some v => if v = u then [] else [.write y v .plain]
  | _, _ => []

/-- **The accesses a step logs**: a plain write of each cell of block 0 whose value it changed. -/
def extW (m m' : TM) : List Acc := [(0, 0), (0, 1), (0, 2), (0, 3)].flatMap (chg m m')

/-- A logged access is a write of a cell of block 0 whose value changed. -/
theorem mem_extW {m m' : TM} {w : Acc} (h : w ∈ extW m m') :
    ∃ y u v, y.1 = 0 ∧ TM.cell m y = some u ∧ TM.cell m' y = some v ∧ v ≠ u ∧
      w = .write y v .plain := by
  obtain ⟨y, hy, hw⟩ := List.mem_flatMap.mp h
  have hy0 : y.1 = 0 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl | rfl <;> rfl
  unfold chg at hw
  split at hw
  · rename_i u v hu hv
    split at hw
    · simp at hw
    · rename_i hne
      simp only [List.mem_singleton] at hw
      exact ⟨y, u, v, hy0, hu, hv, hne, hw⟩
  · simp at hw

/-- **A logged access is allowed by a step's pre parts**: it writes a cell the step changed, which
the parts `r = as ⊎ a` hold in full (`changed_full`), and that cell is in block 0. -/
theorem logged_allowed {α : Type} {x : SemM TErr TM Nat α} {S : TM → MP} {P : SA} {Q : α → SA}
    {QE : SEAssn Nat (Nat × Nat) Nat Nat TErr TM Nat} {D : DivPost Nat}
    (ht : LTriple L x (withS L S P) Q QE D) {o : Orc} {s : TM} {h : List Nat}
    {as a r : Res Nat (Nat × Nat) Nat Nat} (hwf : Wf s) (hin : ViewPart r s)
    (hasr : Res.Join as a r) (hS : S s as) (hP : P o s h a) {l : List Nat} {res : Except TErr α}
    {s' : TM} (hrun : x.run o s = .ret l (res, s')) {w : Acc} (hw : w ∈ extW s s') :
    Allows r w ∧ ∃ y, w.cell? = some y ∧ y.1 = 0 := by
  obtain ⟨y, u, v, hy0, hu, hv, hne, rfl⟩ := mem_extW hw
  obtain ⟨F, hF⟩ := hin
  have hfull : Full (r.cells y) := changed_full ht hwf hasr hF hS hP hrun (y := y) (v := u) hu
    (by show TM.cell s' y ≠ some u; rw [hv]; exact fun e => hne (Option.some.inj e))
  refine ⟨fun y' hy' => ?_, y, rfl, hy0⟩
  simp only [Access.cell?, Option.some.injEq] at hy'
  subst hy'
  obtain ⟨z, hz⟩ := hfull
  exact ⟨by rw [hz]; rfl, fun _ => ⟨z, hz⟩⟩

/-! ## Steps that keep part of the memory -/

/-- A computation whose finished runs keep `f` of the toy memory: with `f` the block lengths
(`TM.len`), it never creates or removes a cell. -/
def Keeps {β α : Type} (f : TM → β) (x : SemM TErr TM Nat α) : Prop :=
  ∀ o s l r s', x.run o s = .ret l (r, s') → f s' = f s

/-- `pure` keeps the memory. -/
theorem Keeps.pure {β α : Type} {f : TM → β} (a : α) : Keeps f (pure a : SemM TErr TM Nat α) := by
  intro o s l r s' h
  rw [run_pure] at h
  cases h; rfl

/-- A sequence of two computations that keep `f` keeps it. -/
theorem Keeps.bind {β α γ : Type} {f : TM → β} {x : SemM TErr TM Nat α}
    {g : α → SemM TErr TM Nat γ} (hx : Keeps f x) (hg : ∀ a, Keeps f (g a)) :
    Keeps f (x >>= g) := by
  intro o s l r s' h
  rw [run_bind] at h
  cases hxr : x.run o s with
  | div d => rw [hxr] at h; cases h
  | ret l₁ q =>
    rw [hxr] at h
    obtain ⟨r₁, s₁⟩ := q
    have h1 := hx o s l₁ r₁ s₁ hxr
    cases r₁ with
    | ok a =>
      simp only [T.ret_bind] at h
      cases hgr : (g a).run o s₁ with
      | div d => rw [hgr] at h; cases h
      | ret l₂ q₂ =>
        obtain ⟨r₂, s₂⟩ := q₂
        rw [hgr] at h
        cases h
        rw [hg a o s₁ l₂ _ _ hgr, h1]
    | error e =>
      simp only [T.ret_bind, T.pure_eq, T.prepend_ret] at h
      cases h; exact h1

/-- A toy operation whose successful runs keep `f` keeps it. -/
theorem Keeps.acc {β γ : Type} {f : TM → β} {op : TOp γ}
    (hop : ∀ m v m', TOp.run op m = .ok (v, m') → f m' = f m) : Keeps f (acc op) := by
  intro o s l r s' h
  rw [run_memOp] at h
  split at h
  · rename_i v m' hm
    cases h
    exact hop _ _ _ hm
  · cases h; rfl

/-- A load keeps the memory. -/
theorem keeps_load {β : Type} (f : TM → β) (y : Nat × Nat) : Keeps f (acc (.load y)) :=
  Keeps.acc fun _ _ _ h => by rw [(run_load_ok h).2]

/-- A store keeps the blocks. -/
theorem keepsLen_store (y : Nat × Nat) (v : Nat) : Keeps TM.len (acc (.store y v)) :=
  Keeps.acc fun _ _ _ h => by obtain ⟨-, rfl⟩ := run_store_ok h; rfl

/-! ## Fork/join -/

namespace ForkJoin

open FVM.Tests.Concurrency.PoolLogic.Logic.ForkJoin (K Role step k₀ g₀)

/-- **Fork/join, logging its accesses**: the same lens and steps, the writes of block 0 logged. -/
def prog' : Prog TM TM TErr Nat K Nat Acc := { L := L, step, ext := extW, kind := TErr.kind }

/-- **Fork/join's specification for the logging program**: the old one, field by field (the lens
and steps are the same). -/
def spec' : PSpec prog' Role where
  S := FVM.Tests.Concurrency.PoolLogic.Logic.ForkJoin.spec.S
  Inv := FVM.Tests.Concurrency.PoolLogic.Logic.ForkJoin.spec.Inv
  Post := FVM.Tests.Concurrency.PoolLogic.Logic.ForkJoin.spec.Post
  Wt := FVM.Tests.Concurrency.PoolLogic.Logic.ForkJoin.spec.Wt
  QE := FVM.Tests.Concurrency.PoolLogic.Logic.ForkJoin.spec.QE
  D := FVM.Tests.Concurrency.PoolLogic.Logic.ForkJoin.spec.D
  G := FVM.Tests.Concurrency.PoolLogic.Logic.ForkJoin.spec.G
  triple := FVM.Tests.Concurrency.PoolLogic.Logic.ForkJoin.spec.triple
  guar := FVM.Tests.Concurrency.PoolLogic.Logic.ForkJoin.spec.guar
  stable := FVM.Tests.Concurrency.PoolLogic.Logic.ForkJoin.spec.stable
  join := FVM.Tests.Concurrency.PoolLogic.Logic.ForkJoin.spec.join
  wake := FVM.Tests.Concurrency.PoolLogic.Logic.ForkJoin.spec.wake

/-- The invariant at the start, main alone with cells (0,0) and (0,1). -/
theorem start_inv' (po : POrc) : PInv spec' po g₀ k₀ := FVM.Tests.Concurrency.PoolLogic.Logic.ForkJoin.start_inv po

/-- The shared resource is empty. -/
theorem S_emp {m : TM} {r : Res Nat (Nat × Nat) Nat Nat} (h : spec'.S m r) : r = Res.emp := h

/-- **The ownership condition**: with no shared resource, the thread's part holds in full every
cell its step changes. -/
theorem owns : spec'.Owns := by
  intro i x P c o s h as a r hwf hin hasr hS hI l res s' hrun w hw
  have has := S_emp hS
  subst has
  obtain rfl : r = a := Res.Join.emp_left_iff.1 hasr
  have hal := (logged_allowed (spec'.triple i x P c) (s := s) hwf hin hasr hS hI hrun hw).1
  exact ⟨hal, fun _ => hal⟩

/-- **Fork/join is race-free at the configuration level**: no configuration a run reaches has
two threads about to make conflicting accesses. -/
theorem race_free (po : POrc) {l : List (Ev Nat Acc)} {k : Cfg TM TM Nat K Nat}
    (hr : Reach prog' po k₀ l k) : ¬ RacyCfg prog' po k :=
  spec'.race_free_reach owns (start_inv' po) hr

/-- The cells accessed only atomically: every cell outside block 0. -/
def Sh : Nat × Nat → Prop := fun y => y.1 ≠ 0

/-- Every cell's guard: cell (1,0), outside block 0, which no step accesses. -/
def gd : Nat × Nat → Nat × Nat := fun _ => (1, 0)

/-- **The guard discipline**: every logged access is a non-atomic write of a cell of block 0
(outside `Sh`), allowed by the thread's part, and no logged access touches the guard (1,0). -/
theorem guarded : spec'.Guarded Sh gd := by
  refine PSpec.Guarded.of_emp spec' (fun _ _ h => S_emp h) ?_
    (fun _ _ => by show (1 : Nat) ≠ 0; decide) ?_
  · rintro i x P c o s h as a ⟨hwf, ⟨r, hasr, hin⟩, hS, hI, -⟩ l res s' hrun w hw y hy
    have has := S_emp hS
    subst has
    obtain rfl : r = a := Res.Join.emp_left_iff.1 hasr
    obtain ⟨hal, y', hy', hy0⟩ :=
      logged_allowed (spec'.triple i x P c) (s := s) hwf hin hasr hS hI hrun hw
    rw [hy] at hy'
    cases hy'
    exact ⟨fun hSh => absurd hy0 hSh, fun _ => hal⟩
  · rintro i x P c o s h as a ⟨hwf, ⟨r, hasr, hin⟩, hS, hI, -⟩ l res s' hrun w hw y - hy -
    obtain ⟨-, y', hy', hy0⟩ :=
      logged_allowed (spec'.triple i x P c) (s := s) hwf hin hasr hS hI hrun hw
    rw [hy] at hy'
    cases hy'
    exact absurd hy0 (by simp [gd])

/-- Every step of fork/join keeps the blocks. -/
theorem step_keepsLen (i : Tid) (c : K) : Keeps TM.len (step i c) := by
  cases c <;> simp only [step]
  · exact Keeps.pure _
  · exact Keeps.pure _
  · exact Keeps.pure _
  · exact Keeps.pure _
  · exact (keeps_load _ _).bind fun _ => (keeps_load _ _).bind fun _ => Keeps.pure _
  · exact (keepsLen_store _ _).bind fun _ => Keeps.pure _
  · exact (keepsLen_store _ _).bind fun _ => Keeps.pure _

/-- **No move creates a cell**: a step keeps the blocks, a join, a wake-up or a barrier move
keeps the memory. -/
theorem no_create {po : POrc} {k k' : Cfg TM TM Nat K Nat} {i : Tid} {l' : List (Ev Nat Acc)}
    (hs : MoveOk prog' po k i l' k') {y : Nat × Nat} (hy : cell? k.mem y = none) :
    cell? k'.mem y = none := by
  cases hs.cases with
  | step _ _ hr _ => exact cell_none_of_len (step_keepsLen _ _ _ _ _ _ _ hr) hy
  | join => exact hy
  | wake => exact hy
  | detach => simpa using hy
  | bar _ _ hb =>
    obtain ⟨-, -, -, -, hm, -⟩ := Cfg.barMove_ok hb
    rw [hm]; exact hy

/-- **No reuse**: no move of the program creates a cell, so none reuses one. -/
theorem noReuse (po : POrc) : NoReuse prog' po k₀ := by
  intro _ k i l' k' _ hs y hy hy'
  rw [no_create hs hy] at hy'
  cases hy'

/-- No access a run logs is an update: every logged access is a write. -/
theorem no_update (po : POrc) {Lf : List (Ev Nat Acc)} {kf : Cfg TM TM Nat K Nat}
    (hr : Reach prog' po k₀ Lf kf) : ∀ x (w : Acc), (x, PoolEv.mem w) ∈ Lf → w.isUpdate = false :=
  Reach.mem_access spec' (Φ := fun w => w.isUpdate = false)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ w hw => by
      obtain ⟨_, _, _, -, -, -, -, rfl⟩ := mem_extW (w := w) hw; rfl)
    (start_inv' po) hr

/-- **The graph of a log**: thread `t`'s events are its labelled events in the log (`labsOf`,
nothing observed), for the threads below `n`, with no reads-from and no coherence. -/
def graphOf (n : Nat) (Lf : List (Ev Nat Acc)) : Graph Pl (Nat × Nat) Nat Unit :=
  ⟨(List.range n).map (labsOf (fun _ : Nat => (none : Option Unit)) Lf), fun _ => none,
    fun _ _ => False⟩

/-- **Fork/join is race-free at the graph level**: for every run, the graph of its log, `n`
bounding its thread codes, has no data race under RC11's happens-before (release sequences
`rs11`) or SC's. Its log has no update, so the condition on the updates' reads-from is vacuous. -/
theorem race_free_graph (po : POrc) {Lf : List (Ev Nat Acc)} {kf : Cfg TM TM Nat K Nat}
    (hr : Reach prog' po k₀ Lf kf) {n : Nat} (hn : ∀ e ∈ Lf, e.1.enc < n) :
    ¬ (graphOf n Lf).Racy ((RC11.hb RC11.rs11).den (graphOf n Lf)) ∧
      ¬ (graphOf n Lf).Racy ((SC.cat : Cat Pl (Nat × Nat) Nat Unit).hb.den (graphOf n Lf)) := by
  refine spec'.race_free_graph guarded (start_inv' po) (noReuse po) hr (fun _ => none) hn rfl
    ?_ rs11_chain
  intro q x l vr vw m w hq _ _ _
  have := no_update po hr x _ (mem_of_getElem? hq)
  simp [Access.isUpdate] at this

end ForkJoin

/-! ## A mutex -/

namespace Mutex

open FVM.Tests.Concurrency.PoolLogic.Mutex (K Role lk dc step lock unlock changed Iv Po Wt' anyD k₀
  g₀)

/-- The mutex's access modes: plain, an atomic acquiring access, an atomic releasing one. -/
inductive Mode where
  /-- a plain (non-atomic) access -/
  | plain
  /-- an atomic access that acquires -/
  | acq
  /-- an atomic access that releases -/
  | rel
  deriving DecidableEq, Repr

/-- `acq` and `rel` are atomic; none is sequentially consistent. -/
instance : ModeClass Mode where
  atomic m := match m with
    | .plain => false
    | _ => true
  rel m := match m with
    | .rel => true
    | _ => false
  acq m := match m with
    | .acq => true
    | _ => false
  sc _ := false

/-- An access of the toy memory, with the mutex's modes. -/
abbrev MAcc := Access (Nat × Nat) Nat Mode

/-- The lock word's change from `m` to `m'`: to `1`, an acquiring update (the compare-and-swap
that takes the lock); to another value, a releasing update (the exchange that gives it back). -/
def lkEv (m m' : TM) : List MAcc :=
  match TM.cell m lk, TM.cell m' lk with
  | some u, some v =>
    if v = u then [] else if v = 1 then [.update lk u v .acq] else [.update lk u v .rel]
  | _, _ => []

/-- The data cell's change from `m` to `m'`: a plain write. -/
def dcEv (m m' : TM) : List MAcc :=
  match TM.cell m dc, TM.cell m' dc with
  | some u, some v => if v = u then [] else [.write dc v .plain]
  | _, _ => []

/-- **The accesses a step logs**: the data cell's write, then the lock word's update. A failed
attempt at the lock changes nothing and logs nothing; its read of the lock word is atomic, so
it could take part in no race. -/
def extM (m m' : TM) : List MAcc := dcEv m m' ++ lkEv m m'

theorem mem_lkEv {m m' : TM} {w : MAcc} (h : w ∈ lkEv m m') :
    ∃ u v md, TM.cell m lk = some u ∧ TM.cell m' lk = some v ∧ md ≠ Mode.plain ∧
      w = .update lk u v md := by
  unfold lkEv at h
  split at h
  · rename_i u v hu hv
    split at h
    · simp at h
    · split at h <;> simp only [List.mem_singleton] at h <;> subst h <;>
        exact ⟨u, v, _, hu, hv, by decide, rfl⟩
  · simp at h

theorem mem_dcEv {m m' : TM} {w : MAcc} (h : w ∈ dcEv m m') :
    ∃ u v, TM.cell m dc = some u ∧ TM.cell m' dc = some v ∧ v ≠ u ∧
      w = .write dc v .plain := by
  unfold dcEv at h
  split at h
  · rename_i u v hu hv
    split at h
    · simp at h
    · rename_i hne
      simp only [List.mem_singleton] at h
      exact ⟨u, v, hu, hv, hne, h⟩
  · simp at h

/-- Taking the free lock logs an acquiring update. -/
theorem lkEv_take {m m' : TM} (h : TM.cell m lk = some 0) (h' : TM.cell m' lk = some 1) :
    lkEv m m' = [.update lk 0 1 .acq] := by
  simp [lkEv, h, h']

/-- Giving the held lock back logs a releasing update. -/
theorem lkEv_give {m m' : TM} (h : TM.cell m lk = some 1) (h' : TM.cell m' lk = some 0) :
    lkEv m m' = [.update lk 1 0 .rel] := by
  simp [lkEv, h, h']

/-- The program, logging its accesses: the mutex's lens and steps. -/
def prog' : Prog TM TM TErr Nat K Nat MAcc :=
  { L := L, step, ext := extM, kind := TErr.kind }

/-- The mutex's specification for the logging program, field by field. -/
def spec' : PSpec prog' Role where
  S := FVM.Tests.Concurrency.PoolLogic.Mutex.spec.S
  Inv := FVM.Tests.Concurrency.PoolLogic.Mutex.spec.Inv
  Post := FVM.Tests.Concurrency.PoolLogic.Mutex.spec.Post
  Wt := FVM.Tests.Concurrency.PoolLogic.Mutex.spec.Wt
  QE := FVM.Tests.Concurrency.PoolLogic.Mutex.spec.QE
  D := FVM.Tests.Concurrency.PoolLogic.Mutex.spec.D
  G := FVM.Tests.Concurrency.PoolLogic.Mutex.spec.G
  triple := FVM.Tests.Concurrency.PoolLogic.Mutex.spec.triple
  guar := FVM.Tests.Concurrency.PoolLogic.Mutex.spec.guar
  stable := FVM.Tests.Concurrency.PoolLogic.Mutex.spec.stable
  join := FVM.Tests.Concurrency.PoolLogic.Mutex.spec.join
  wake := FVM.Tests.Concurrency.PoolLogic.Mutex.spec.wake

theorem start_inv' (po : POrc) : PInv spec' po g₀ k₀ := FVM.Tests.Concurrency.PoolLogic.Mutex.start_inv po

/-! ### What the steps do -/

/-- The value a store leaves in its cell. -/
theorem cell_store {l : Nat × Nat} {w : Nat} {m m' : TM} {v : Unit}
    (h : TOp.run (.store l w) m = .ok (v, m')) : TM.cell m' l = some w := by
  obtain ⟨hs, rfl⟩ := run_store_ok h
  rw [cell_isSome] at hs
  obtain ⟨n, hn, hl⟩ := hs
  simp [TM.cell, hn, hl]

/-- A store keeps the other cells. -/
theorem cell_store_ne {l l' : Nat × Nat} {w : Nat} {m m' : TM} {v : Unit}
    (h : TOp.run (.store l w) m = .ok (v, m')) (hne : l' ≠ l) : TM.cell m' l' = TM.cell m l' := by
  obtain ⟨-, rfl⟩ := run_store_ok h
  have : ¬ (l'.1 = l.1 ∧ l'.2 = l.2) := fun ⟨h1, h2⟩ => hne (Prod.ext h1 h2)
  simp [TM.cell, this]

/-- A store into the lock word keeps the data cell. -/
theorem keeps_store_lk (v : Nat) : Keeps (TM.cell · dc) (acc (.store lk v)) :=
  Keeps.acc fun _ _ _ h => cell_store_ne h (by decide)

/-- An access followed by `f` that ends well ran the access successfully. -/
theorem run_acc_bind {β γ : Type} {op : TOp β} {f : β → SemM TErr TM Nat γ} {o : Orc}
    {s : TM} {l : List Nat} {x : γ} {s' : TM} (h : (acc op >>= f).run o s = .ret l (.ok x, s')) :
    ∃ v m, TOp.run op s = .ok (v, m) ∧ (f v).run o m = .ret l (.ok x, s') := by
  rw [run_bind, run_memOp] at h
  split at h
  · rename_i v m hm
    simp only [T.ret_bind, T.prepend_nil] at h
    exact ⟨v, m, hm, h⟩
  · simp only [T.ret_bind, T.pure_eq, T.prepend_ret] at h
    cases h

/-- A step that is `pure nx₀` ends at `nx₀`. -/
theorem run_pure_ok {C : Type} {nx₀ nx : Next TM TM C Nat} {o : Orc} {s s' : TM}
    {l : List Nat}
    (h : (pure nx₀ : SemM TErr TM Nat (Next TM TM C Nat)).run o s = .ret l (.ok nx, s')) :
    nx = nx₀ := by
  rw [run_pure] at h
  cases h; rfl

/-- **Taking the lock** either finds it free and sets it, going on at `next`, or blocks on the
word's change and retries at `c`. -/
theorem run_lock {c next : K} {o : Orc} {s s' : TM} {l : List Nat} {nx : Next TM TM K Nat}
    (h : (lock c next).run o s = .ret l (.ok nx, s')) :
    (TM.cell s lk = some 0 ∧ TM.cell s' lk = some 1 ∧ nx = .cont next) ∨
      ∃ v, nx = .block (.cond (changed v) c) := by
  obtain ⟨v, m, hm, h1⟩ := run_acc_bind h
  obtain ⟨hv, rfl⟩ := run_load_ok hm
  by_cases h0 : v = 0
  · subst h0
    simp only [↓reduceIte] at h1
    obtain ⟨u, m', hm', h2⟩ := run_acc_bind h1
    rw [run_pure] at h2
    cases h2
    exact .inl ⟨hv, cell_store hm', rfl⟩
  · simp only [h0, ↓reduceIte, run_pure] at h1
    cases h1
    exact .inr ⟨v, rfl⟩

/-- **Releasing the lock** leaves the word `0`. -/
theorem run_unlock {next : K} {o : Orc} {s s' : TM} {l : List Nat} {nx : Next TM TM K Nat}
    (h : (unlock next).run o s = .ret l (.ok nx, s')) : TM.cell s' lk = some 0 := by
  obtain ⟨u, m, hm, h⟩ := run_acc_bind h
  rw [run_pure] at h
  cases h
  exact cell_store hm

/-- A store followed by `pure nx₀` ends at `nx₀`. -/
theorem run_store_cont {C : Type} {y : Nat × Nat} {v : Nat} {nx₀ nx : Next TM TM C Nat}
    {o : Orc} {s s' : TM} {l : List Nat}
    (h : (acc (.store y v) >>= fun _ => (pure nx₀ : SemM TErr TM Nat _)).run o s =
      .ret l (.ok nx, s')) : nx = nx₀ := by
  obtain ⟨u, m, -, h⟩ := run_acc_bind h
  exact run_pure_ok h

theorem keeps_lock {β : Type} {f : TM → β} (hs : Keeps f (acc (.store lk 1))) (c next : K) :
    Keeps f (lock c next) := by
  unfold lock
  refine (keeps_load _ _).bind fun v => ?_
  split
  · exact hs.bind fun _ => Keeps.pure _
  · exact Keeps.pure _

theorem keeps_unlock {β : Type} {f : TM → β} (hs : Keeps f (acc (.store lk 0))) (next : K) :
    Keeps f (unlock next) :=
  hs.bind fun _ => Keeps.pure _

/-- The critical sections' states: the store into the data cell and the release, main's and
`A`'s. -/
def critK : K → Prop
  | .m2 _ | .m3 _ | .a1 | .a2 => True
  | _ => False

/-- **Only the two stores into the data cell change it.** -/
theorem step_keeps_dc (i : Tid) (c : K) (hc : ∀ t, c ≠ .m2 t) (hc' : c ≠ .a1) :
    Keeps (TM.cell · dc) (step i c) := by
  cases c with
  | m0 => exact Keeps.pure _
  | m1 t => exact keeps_lock (keeps_store_lk 1) _ _
  | m2 t => exact absurd rfl (hc t)
  | m3 t => exact keeps_unlock (keeps_store_lk 0) _
  | m4 t => exact Keeps.pure _
  | m5 r => exact Keeps.pure _
  | a0 => exact keeps_lock (keeps_store_lk 1) _ _
  | a1 => exact absurd rfl hc'
  | a2 => exact keeps_unlock (keeps_store_lk 0) _
  | a3 => exact Keeps.pure _

/-- Every step keeps the blocks. -/
theorem step_keepsLen (i : Tid) (c : K) : Keeps TM.len (step i c) := by
  cases c with
  | m0 => exact Keeps.pure _
  | m1 t => exact keeps_lock (keepsLen_store _ _) _ _
  | m2 t => exact (keepsLen_store _ _).bind fun _ => Keeps.pure _
  | m3 t => exact keeps_unlock (keepsLen_store _ _) _
  | m4 t => exact Keeps.pure _
  | m5 r => exact Keeps.pure _
  | a0 => exact keeps_lock (keepsLen_store _ _) _ _
  | a1 => exact (keepsLen_store _ _).bind fun _ => Keeps.pure _
  | a2 => exact keeps_unlock (keepsLen_store _ _) _
  | a3 => exact Keeps.pure _

/-! ### What the assertions hold -/

theorem pm_none {r : Res Nat (Nat × Nat) Nat Nat} {y : Nat × Nat} (h : r.cells y = none) :
    pm r y = 0 := by
  unfold pm; rw [h]

theorem pm_full {r : Res Nat (Nat × Nat) Nat Nat} {y : Nat × Nat} {v : Nat}
    (h : r.cells y = some (Perm.full, v)) : pm r y = 1 :=
  pm_eq_one_iff.2 ⟨v, h⟩

theorem emp_cells {r : Res Nat (Nat × Nat) Nat Nat} (h : emp r) (y : Nat × Nat) :
    r.cells y = none := by
  subst h; rfl

/-- A thread's assertion holds nothing but the data cell, and that only in its critical
section. -/
theorem iv_cells {i : Tid} {x : Role} {P : Perms Role} {c : K} {o : Orc} {s : TM}
    {h : List Nat} {r : Res Nat (Nat × Nat) Nat Nat} (hI : Iv i x P c o s h r) {y : Nat × Nat}
    (hy : y ≠ dc ∨ ¬ critK c) : r.cells y = none := by
  cases x <;> cases c
  case main.m0 => exact emp_cells hI y
  case main.m1 t => obtain ⟨-, he⟩ := hI; exact emp_cells he y
  case main.m2 t =>
    obtain ⟨-, v, hv⟩ := hI
    rcases hy with hy | hy
    · exact hv.2.1 y hy
    · exact (hy trivial).elim
  case main.m3 t =>
    obtain ⟨-, hv⟩ := hI
    rcases hy with hy | hy
    · exact hv.2.1 y hy
    · exact (hy trivial).elim
  case main.m4 t => obtain ⟨-, he⟩ := hI; exact emp_cells he y
  case main.m5 v => obtain ⟨-, he⟩ := hI; exact emp_cells he y
  case wa.a0 => exact emp_cells hI y
  case wa.a1 =>
    obtain ⟨v, hv⟩ := hI
    rcases hy with hy | hy
    · exact hv.2.1 y hy
    · exact (hy trivial).elim
  case wa.a2 =>
    rcases hy with hy | hy
    · exact hI.2.1 y hy
    · exact (hy trivial).elim
  case wa.a3 => exact emp_cells hI y
  all_goals exact hI.elim

/-- In its critical section a thread holds the data cell in full. -/
theorem iv_full {i : Tid} {x : Role} {P : Perms Role} {c : K} {o : Orc} {s : TM}
    {h : List Nat} {r : Res Nat (Nat × Nat) Nat Nat} (hI : Iv i x P c o s h r) (hc : critK c) :
    pm r dc = 1 := by
  cases x <;> cases c
  case main.m2 t => obtain ⟨-, v, hv⟩ := hI; exact pm_full hv.1
  case main.m3 t => obtain ⟨-, hv⟩ := hI; exact pm_full hv.1
  case wa.a1 => obtain ⟨v, hv⟩ := hI; exact pm_full hv.1
  case wa.a2 => exact pm_full hI.1
  all_goals first | exact hc.elim | exact hI.elim

/-- The step ends that hold no data cell: none of a critical section. -/
def NoCrit : Next TM TM K Nat → Prop
  | .cont c => ¬ critK c
  | .done _ => True
  | .block (.cond _ c) => ¬ critK c
  | .block (.detach _ c) => ¬ critK c
  | .block _ => True
  | .spawn c₀ _ k _ => ¬ critK c₀ ∧ ∀ n, ¬ critK (k n)

/-- **The assertion after a step's end holds nothing but the data cell**, and not that outside
a critical section, given a fresh id for a spawned child. -/
theorem nxA_cells {i : Tid} {x : Role} {P : Perms Role} {nx : Next TM TM K Nat} {o : Orc}
    {s : TM} {h : List Nat} {r : Res Nat (Nat × Nat) Nat Nat}
    (hA : nxA L Iv Po Wt' i x P nx o s h r) {n : Tid} (hn : n ≠ i) (hPn : P n = none)
    {y : Nat × Nat} (hy : y ≠ dc ∨ NoCrit nx) : r.cells y = none := by
  cases nx with
  | cont c => exact iv_cells hA hy
  | done v => obtain ⟨-, he⟩ := hA; exact emp_cells he y
  | block w =>
    cases w with
    | join t f =>
      obtain ⟨-, hW⟩ := hA
      cases x with
      | main => obtain ⟨-, -, he⟩ := hW; exact emp_cells he y
      | wa => exact hW.elim
    | cond q c => cases x <;> exact iv_cells hA hy
    | bar b => exact hA.elim
    | detach t c => exact iv_cells hA.2 hy
  | spawn c₀ s₀ k kd =>
    cases kd
    case unsync =>
      -- the parent keeps the whole resource
      obtain ⟨x', Q, -, hb, -⟩ := hA n o hn hPn
      exact iv_cells hb (y := y) (by rcases hy with hy | hy; exact .inl hy; exact .inr (hy.2 n))
    obtain ⟨x', Q, -, b, b', hj, hb, hb'⟩ := hA n o hn hPn
    have h1 := iv_cells hb (y := y) (by rcases hy with hy | hy; exact .inl hy; exact .inr (hy.2 n))
    have h2 := iv_cells hb' (y := y) (by rcases hy with hy | hy; exact .inl hy; exact .inr hy.1)
    have := hj.1 y
    rw [h1, h2] at this
    exact this

/-- The shared resource holds nothing but the lock word and the data cell. -/
theorem sh_cells {m : TM} {r : Res Nat (Nat × Nat) Nat Nat} (h : FVM.Tests.Concurrency.PoolLogic.Mutex.Sh m r)
    {y : Nat × Nat} (h1 : y ≠ lk) (h2 : y ≠ dc) : r.cells y = none := by
  rcases h with ⟨b, c, hj, hb, v, hc⟩ | h
  · have := hj.1 y
    rw [hb.2.1 y h1, hc.2.1 y h2] at this
    exact this
  · exact h.2.1 y h1

/-- The free lock's shared resource holds the data cell in full. -/
theorem free_dc {r : Res Nat (Nat × Nat) Nat Nat}
    (h : (cellPt lk Perm.full 0 ∗ anyD : MP) r) : pm r dc = 1 := by
  obtain ⟨b, c, hj, hb, v, hc⟩ := h
  have := hj.1 dc
  rw [hb.2.1 dc (by decide)] at this
  exact pm_full ((EJoin.none_left).1 this ▸ hc.1)

/-- A resource in the memory's view holds the memory's values. -/
theorem cell_of_viewPart {r : Res Nat (Nat × Nat) Nat Nat} {m : TM} (h : ViewPart r m)
    {y : Nat × Nat} {q : Perm} {v : Nat} (hr : r.cells y = some (q, v)) : TM.cell m y = some v := by
  obtain ⟨d, hd⟩ := h
  have h1 := hd.1 y
  rw [hr] at h1
  obtain ⟨q', hq'⟩ := EJoin.val_right h1
  have : (TM.cell m y).map (Perm.full, ·) = some (q', v) := hq'
  cases hc : TM.cell m y with
  | none => rw [hc] at this; cases this
  | some u => rw [hc] at this; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at this
              rw [this.2]

/-! ### The guard discipline -/

/-- The cells accessed only atomically: the lock word. -/
def Sh : Nat × Nat → Prop := (· = lk)

/-- Every cell's guard: the lock word. -/
def gd : Nat × Nat → Nat × Nat := fun _ => lk

/-- **The mutex keeps the guard discipline**: the lock word is accessed only by updates, the
data cell only by the thread holding it; the data cell is taken by the acquiring update that
takes the lock and deposited by the releasing update that gives it back, the last access of
the release's step. -/
theorem guarded : spec'.Guarded Sh gd where
  acc := by
    rintro i x P c o s h as a ⟨-, -, -, hI, -⟩ l res s' hrun w hw y hy
    rcases List.mem_append.mp hw with hw | hw
    · obtain ⟨u, v, hu, hv, hne, rfl⟩ := mem_dcEv hw
      simp only [Access.cell?, Option.some.injEq] at hy
      subst hy
      refine ⟨fun h => absurd h (show ¬ dc = lk by decide), fun _ => ?_⟩
      -- the data cell changed, so the step is a store into it, in a critical section
      have hc : critK c := by
        by_cases h2 : ∃ t, c = .m2 t
        · obtain ⟨t, rfl⟩ := h2; trivial
        · by_cases h3 : c = .a1
          · subst h3; trivial
          · have e : TM.cell s' dc = TM.cell s dc :=
              step_keeps_dc i c (fun t e => h2 ⟨t, e⟩) h3 o s l res s' hrun
            have hv' : TM.cell s' dc = some v := hv
            have hu' : TM.cell s dc = some u := hu
            rw [e, hu'] at hv'
            exact absurd (Option.some.inj hv').symm hne
      have hfull := iv_full hI hc
      obtain ⟨z, hz⟩ := pm_eq_one_iff.1 hfull
      intro y' hy'
      simp only [Access.cell?, Option.some.injEq] at hy'
      subst hy'
      exact ⟨by rw [hz]; rfl, fun _ => ⟨z, hz⟩⟩
    · obtain ⟨u, v, md, -, -, hmd, rfl⟩ := mem_lkEv hw
      simp only [Access.cell?, Option.some.injEq] at hy
      subst hy
      refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
      cases md
      · exact absurd rfl hmd
      · rfl
      · rfl
  gsh := fun _ _ => rfl
  upd := by
    rintro i x P c o s h as a - l res s' hrun w hw y - hwy hW
    rcases List.mem_append.mp hw with hw | hw
    · obtain ⟨u, v, -, -, -, rfl⟩ := mem_dcEv hw
      simp only [Access.cell?, Option.some.injEq, gd] at hwy
      exact absurd hwy (by decide)
    · obtain ⟨u, v, md, -, -, -, rfl⟩ := mem_lkEv hw
      rfl
  take := by
    rintro i x P c o s h as a ⟨-, -, -, hI, n, hn, hPn⟩ l nx s' hrun as' a' - hA' y - - - hlt
    by_cases hyd : y = dc
    · subst hyd
      by_cases hc : critK c
      · exfalso
        have := pm_le_one a' dc
        rw [iv_full hI hc] at hlt
        grind
      · have ha0 : pm a dc = 0 := pm_none (iv_cells hI (.inr hc))
        -- the step's end holds the data cell only after taking the lock
        have hnone : NoCrit nx → False := fun hnc => by
          rw [pm_none (nxA_cells hA' hn hPn (.inr hnc)), ha0] at hlt
          grind
        cases c with
        | m0 => exact (hnone (by rw [run_pure_ok hrun]; exact ⟨id, fun _ => id⟩)).elim
        | m1 t =>
          rcases run_lock hrun with ⟨h0, h1, -⟩ | ⟨v, rfl⟩
          · exact ⟨_, List.mem_append_right _
              (by show _ ∈ lkEv s s'; rw [lkEv_take h0 h1]; exact List.mem_singleton_self _),
              0, 1, .acq, rfl, rfl⟩
          · exact (hnone id).elim
        | m4 t => exact (hnone (by rw [run_pure_ok hrun]; trivial)).elim
        | m5 v => exact (hnone (by rw [run_pure_ok hrun]; trivial)).elim
        | a0 =>
          rcases run_lock hrun with ⟨h0, h1, -⟩ | ⟨v, rfl⟩
          · exact ⟨_, List.mem_append_right _
              (by show _ ∈ lkEv s s'; rw [lkEv_take h0 h1]; exact List.mem_singleton_self _),
              0, 1, .acq, rfl, rfl⟩
          · exact (hnone id).elim
        | a3 => exact (hnone (by rw [run_pure_ok hrun]; trivial)).elim
        | m2 t => exact (hc trivial).elim
        | m3 t => exact (hc trivial).elim
        | a1 => exact (hc trivial).elim
        | a2 => exact (hc trivial).elim
    · exfalso
      rw [pm_none (nxA_cells hA' hn hPn (.inl hyd))] at hlt
      have := pm_nonneg a y
      grind
  dep := by
    rintro i x P c o s h as a ⟨-, ⟨r, hasr, hin⟩, hS, hI, n, hn, hPn⟩ l nx s' hrun as' a' hS' hA'
      y hy - hle hlt
    by_cases hyd : y = dc
    · subst hyd
      -- after the step the shared resource holds the data cell: the lock is free
      have hS'1 : pm as' dc = 1 := by
        rcases hS' with hS' | hS'
        · exact free_dc hS'
        · exfalso
          rw [pm_none (hS'.2.1 dc (by decide))] at hlt
          have := pm_nonneg as dc
          grind
      -- before it, the shared resource did not: the lock was held, its word `1`
      rcases hS with hS | hS
      · exfalso
        rw [free_dc hS, hS'1] at hlt
        grind
      have has0 : pm as dc = 0 := pm_none (hS.2.1 dc (by decide))
      have hlk : TM.cell s lk = some 1 := cell_of_viewPart (ViewPart.of_join hasr hin) hS.1
      rw [hS'1, has0] at hle
      have ha'0 := pm_nonneg a' dc
      -- so the thread held the data cell: it was in a critical section
      have hc : critK c := by
        by_cases hc : critK c
        · exact hc
        · rw [pm_none (iv_cells hI (.inr hc))] at hle
          grind
      have hfull : ∀ c', critK c' → nx = .cont c' → False := fun c' hc' he => by
        subst he
        rw [iv_full hA' hc'] at hle
        have := pm_le_one a dc
        grind
      cases c with
      | m2 t =>
        exact (hfull (.m3 t) trivial (run_store_cont (C := K) (nx₀ := .cont (.m3 t)) hrun)).elim
      | a1 => exact (hfull .a2 trivial (run_store_cont (C := K) (nx₀ := .cont .a2) hrun)).elim
      | m3 t =>
        exact ⟨dcEv s s', _, [],
          by show extM s s' = _; rw [extM, lkEv_give hlk (run_unlock hrun)]; rfl,
          ⟨1, 0, .rel, rfl, rfl⟩, fun _ h => absurd h List.not_mem_nil⟩
      | a2 =>
        exact ⟨dcEv s s', _, [],
          by show extM s s' = _; rw [extM, lkEv_give hlk (run_unlock hrun)]; rfl,
          ⟨1, 0, .rel, rfl, rfl⟩, fun _ h => absurd h List.not_mem_nil⟩
      | _ => exact hc.elim
    · exfalso
      rw [pm_none (sh_cells (m := s') hS' hy hyd)] at hlt
      have := pm_nonneg as y
      grind

/-- **No move creates a cell**: a step keeps the blocks, a join, a wake-up or a barrier move
keeps the memory. -/
theorem no_create {po : POrc} {k k' : Cfg TM TM Nat K Nat} {i : Tid} {l' : List (Ev Nat MAcc)}
    (hs : MoveOk prog' po k i l' k') {y : Nat × Nat} (hy : cell? k.mem y = none) :
    cell? k'.mem y = none := by
  cases hs.cases with
  | step _ _ hr _ => exact cell_none_of_len (step_keepsLen _ _ _ _ _ _ _ hr) hy
  | join => exact hy
  | wake => exact hy
  | detach => simpa using hy
  | bar _ _ hb =>
    obtain ⟨-, -, -, -, hm, -⟩ := Cfg.barMove_ok hb
    rw [hm]; exact hy

/-- **No reuse**: no move of the program creates a cell. -/
theorem noReuse (po : POrc) : NoReuse prog' po k₀ := by
  intro _ k i l' k' _ hs y hy hy'
  rw [no_create hs hy] at hy'
  cases hy'

/-- **The mutex is race-free at the graph level**: for every run, every graph whose events are
the run's (`labsOf`, for any observation of its own events, `n` bounding its thread codes) and
whose updates read the last write before them (`RfLast`, as the sequentially consistent memory
the pool runs on gives) has no data race, under RC11's happens-before (release sequences `rs11`)
and under SC's. -/
theorem race_free_graph {O : Type} (po : POrc) {Lf : List (Ev Nat MAcc)}
    {kf : Cfg TM TM Nat K Nat} (hr : Reach prog' po k₀ Lf kf) (obs : Nat → Option O) {n : Nat}
    (hn : ∀ e ∈ Lf, e.1.enc < n) {G : Graph Mode (Nat × Nat) Nat O}
    (hthr : G.thr = (List.range n).map (labsOf obs Lf)) (hrf : RfLast obs Lf G) :
    ¬ G.Racy ((RC11.hb RC11.rs11).den G) ∧
      ¬ G.Racy ((SC.cat : Cat Mode (Nat × Nat) Nat O).hb.den G) :=
  spec'.race_free_graph guarded (start_inv' po) (noReuse po) hr obs hn hthr hrf rs11_chain

/-! ### The runs' accesses -/

/-- The accesses of the run that stops within `n` pool steps under schedule `sch`. -/
def accsOf (n : Nat) (sch : Nat → Nat) : Option (List MAcc) :=
  match runN prog' ⟨fun _ => Orc.zero, sch⟩ n (0, k₀) with
  | .ret l _ => some (l.filterMap fun e => match e.2 with
    | .mem w => some w
    | _ => none)
  | _ => none

-- main first, then `A`, which blocked on the held lock and woke
#guard accsOf 40 (fun _ => 0) = some [.update lk 0 1 .acq, .write dc 10 .plain,
  .update lk 1 0 .rel, .update lk 0 1 .acq, .write dc 20 .plain, .update lk 1 0 .rel]
-- `A` first, then main
#guard accsOf 40 (fun _ => 1) = some [.update lk 0 1 .acq, .write dc 20 .plain,
  .update lk 1 0 .rel, .update lk 0 1 .acq, .write dc 10 .plain, .update lk 1 0 .rel]

/-- **The lock word is written atomically only**: every write a step makes to the guard has an
atomic mode. -/
theorem guardModes : spec'.GuardModes Sh gd fun _ m => m ≠ .plain where
  nap _ _ _ _ _ := rfl
  wr := by
    rintro i x P c o s h as a - l res s' hrun w hw y - hwy -
    rcases List.mem_append.mp hw with hw | hw
    · obtain ⟨u, v, -, -, -, rfl⟩ := mem_dcEv hw
      simp only [Access.cell?, Option.some.injEq, gd] at hwy
      exact absurd hwy (by decide)
    · obtain ⟨u, v, md, -, -, hmd, rfl⟩ := mem_lkEv hw
      exact hmd

/-- **The mutex's atomic accesses are to the lock word**, at an atomic mode: its only atomic
accesses are the lock word's updates. -/
theorem atomIn : spec'.AtomIn fun y m => y = lk ∧ m ≠ .plain := by
  rintro i x P c o s h as a - l res s' hrun w hw y hy hat
  rcases List.mem_append.mp hw with hw | hw
  · obtain ⟨u, v, -, -, -, rfl⟩ := mem_dcEv hw
    exact absurd hat Bool.false_ne_true
  · obtain ⟨u, v, md, -, -, hmd, rfl⟩ := mem_lkEv hw
    simp only [Access.cell?, Option.some.injEq] at hy
    exact ⟨hy.symm, hmd⟩

/-- **No reuse, whatever the mutex logs**: no move of the program creates a cell, for any
relabelling of its accesses. -/
theorem noReuse_map {V' Md' : Type} [ModeClass Md'] (f : MAcc → Access (Nat × Nat) V' Md')
    (po : POrc) : NoReuse (prog'.mapAcc f) po k₀ := by
  intro _ k i l' k' _ hs y hy hy'
  have : cell? k'.mem y = none := by
    cases hs.cases with
    | step _ _ hr _ => exact cell_none_of_len (step_keepsLen _ _ _ _ _ _ _ hr) hy
    | join => exact hy
    | wake => exact hy
    | detach => simpa using hy
    | bar _ _ hb =>
      obtain ⟨-, -, -, -, hm, -⟩ := Cfg.barMove_ok hb
      rw [hm]; exact hy
  rw [this] at hy'
  cases hy'

end Mutex

/-! ## Two sizes: the per-chain condition holds, the global one fails -/

namespace Sized

open FVM.Tests.Concurrency.PoolLogic.Mutex (K Role lk dc step k₀ g₀)
open FVM.Tests.Memory.Binding.LogicRace.Mutex (Mode MAcc prog' spec' Sh gd)

/-- **Modes with an extent**: the mutex's mode and an access size; two modes are apart when their
sizes differ (accesses of different sizes to one cell do not act together). -/
structure SMode where
  /-- the access's mode -/
  md : Mode
  /-- the access's size -/
  sz : Nat
  deriving DecidableEq, Repr

/-- An access of a size classifies as its mode; two sizes are apart when they differ. -/
instance : ModeClass SMode where
  atomic m := ModeClass.atomic m.md
  rel m := ModeClass.rel m.md
  acq m := ModeClass.acq m.md
  sc m := ModeClass.sc m.md
  apart m m' := m.sz != m'.sz

/-- An access of the toy memory, with sized modes. -/
abbrev SAcc := Access (Nat × Nat) Nat SMode

/-- **The sizes**: the lock word is accessed in size 4, the data cell in size 2. -/
def sized (m : Mode) : SMode :=
  match m with
  | .plain => ⟨.plain, 2⟩
  | m => ⟨m, 4⟩

/-- **The global condition fails on the program's own modes**: its plain data write and its
acquiring update of the lock have different sizes, so they are apart. -/
theorem not_noApart : ¬ ∀ m m' : SMode, ModeClass.apart m m' = false :=
  fun h => absurd (h (sized .plain) (sized .acq)) (by decide)

/-- The mutex logging its accesses with sizes. -/
def prog2 : Prog TM TM TErr Nat K Nat SAcc := prog'.mapAcc (Access.map id sized)

/-- The mutex's specification for the sized program. -/
def spec2 : PSpec prog2 Role := spec'.mapAcc (Access.map id sized)

/-- The sized mutex keeps the guard discipline (`PSpec.Guarded.mapAcc`): a size keeps the
mode's classification. -/
theorem guarded : spec2.Guarded Sh gd :=
  Mutex.guarded.mapAcc id (fun m h => by cases m <;> exact h) (fun m h => by cases m <;> exact h)
    (fun m h => by cases m <;> exact h)

/-- **The per-chain condition holds**: every write to the lock word is atomic, so of size 4, and
two modes of size 4 are not apart. -/
theorem guardModes : spec2.GuardModes Sh gd fun _ m' => ∃ m, m ≠ Mode.plain ∧ sized m = m' :=
  Mutex.guardModes.mapAcc id fun _ m m' hm hm' => by
    cases m <;> cases m' <;> first | exact absurd rfl hm | exact absurd rfl hm' | rfl

/-- **No reuse**: no move of the sized program creates a cell. -/
theorem noReuse (po : POrc) : NoReuse prog2 po k₀ := Mutex.noReuse_map _ po

/-- **The sized mutex is race-free at the graph level** (`PSpec.race_free_graph_modes`), for an
instance with apart modes, where `PSpec.race_free_graph`'s global condition fails
(`not_noApart`). -/
theorem race_free_graph {O : Type} (po : POrc) {Lf : List (Ev Nat SAcc)}
    {kf : Cfg TM TM Nat K Nat} (hr : Reach prog2 po k₀ Lf kf) (obs : Nat → Option O) {n : Nat}
    (hn : ∀ e ∈ Lf, e.1.enc < n) {G : Graph SMode (Nat × Nat) Nat O}
    (hthr : G.thr = (List.range n).map (labsOf obs Lf)) (hrf : RfLast obs Lf G) :
    ¬ G.Racy ((RC11.hb RC11.rs11).den G) ∧
      ¬ G.Racy ((SC.cat : Cat SMode (Nat × Nat) Nat O).hb.den G) :=
  spec2.race_free_graph_modes guarded guardModes ((Mutex.start_inv' po).mapAcc _) (noReuse po) hr
    obs hn hthr hrf rs11_chain

/-- The sized accesses of the run that stops within `n` pool steps under schedule `sch`. -/
def accsOf (n : Nat) (sch : Nat → Nat) : Option (List SAcc) :=
  match runN prog2 ⟨fun _ => Orc.zero, sch⟩ n (0, k₀) with
  | .ret l _ => some (l.filterMap fun e => match e.2 with
    | .mem w => some w
    | _ => none)
  | _ => none

-- the log has accesses of both sizes: the lock word's at 4, the data cell's at 2
#guard accsOf 40 (fun _ => 0) = some [.update lk 0 1 ⟨.acq, 4⟩, .write dc 10 ⟨.plain, 2⟩,
  .update lk 1 0 ⟨.rel, 4⟩, .update lk 0 1 ⟨.acq, 4⟩, .write dc 20 ⟨.plain, 2⟩,
  .update lk 1 0 ⟨.rel, 4⟩]

end Sized

/-! ## The local condition is not enough: re-publication -/

section Local

variable {μ Blk Loc Cell Info Γ : Type} {Op : Type → Type} {Err : Type}
  [MemModel μ Blk Loc Cell Info Γ Op Err] {σ ε E C R X V Md : Type} [ModeClass Md]
  {p : Prog σ μ ε E C R (Access Loc V Md)}

/-- Access `w` touches `l` in a mode that passes `f`. -/
def AccAt (w : Access Loc V Md) (l : Loc) (f : Md → Bool) : Prop :=
  w.cell? = some l ∧ f w.mode = true

/-- **Transfer at synchronising accesses**, the local condition: `PSpec.Guarded` without its
clause on the guard's writes (`upd`), a cell taken with any acquiring access of its guard and
deposited with any releasing write of it. -/
structure LocalGuarded (sp : PSpec p X) (Sh : Loc → Prop) (gd : Loc → Loc) : Prop where
  /-- a step's access to `Sh` is atomic, to another cell allowed by the thread's part -/
  acc : ∀ i x P c o s h (as a : Res Blk Loc Cell Info), PrePart sp i x P c o s h as a →
    ∀ (l : List E) (res : Except ε (Next σ μ C R)) (s' : σ),
      (p.step i c).run o s = .ret l (res, s') →
      ∀ w ∈ p.ext (p.L.get s) (p.L.get s'), ∀ y, w.cell? = some y →
        (Sh y → w.isAtomic = true) ∧ (¬ Sh y → Allows a w)
  /-- the guard of a cell outside `Sh` is in `Sh` -/
  gsh : ∀ y, ¬ Sh y → Sh (gd y)
  /-- a resource taken from the shared one comes with an acquiring access of its guard -/
  take : ∀ i x P c o s h (as a : Res Blk Loc Cell Info), PrePart sp i x P c o s h as a →
    ∀ (l : List E) (nx : Next σ μ C R) (s' : σ), (p.step i c).run o s = .ret l (.ok nx, s') →
      ∀ as' a' : Res Blk Loc Cell Info, sp.S (p.L.get s') as' →
        nxA p.L sp.Inv sp.Post sp.Wt i x P nx o s' (h ++ l) a' →
        ∀ y, ¬ Sh y → (cell? (p.L.get s) y).isSome → pm as' y + pm a' y ≤ pm as y + pm a y →
          pm a y < pm a' y → ∃ w ∈ p.ext (p.L.get s) (p.L.get s'), AccAt w (gd y) ModeClass.acq
  /-- a resource put into the shared one comes with a releasing write of its guard, after the
  step's accesses to it -/
  dep : ∀ i x P c o s h (as a : Res Blk Loc Cell Info), PrePart sp i x P c o s h as a →
    ∀ (l : List E) (nx : Next σ μ C R) (s' : σ), (p.step i c).run o s = .ret l (.ok nx, s') →
      ∀ as' a' : Res Blk Loc Cell Info, sp.S (p.L.get s') as' →
        nxA p.L sp.Inv sp.Post sp.Wt i x P nx o s' (h ++ l) a' →
        ∀ y, ¬ Sh y → (cell? (p.L.get s) y).isSome → pm as' y + pm a' y ≤ pm as y + pm a y →
          pm as y < pm as' y → ∃ A w B, p.ext (p.L.get s) (p.L.get s') = A ++ w :: B ∧
            AccAt w (gd y) ModeClass.rel ∧ w.isWrite = true ∧ ∀ b ∈ B, b.cell? ≠ some y

/-- The guard discipline is the local condition with every write to a guard an update. -/
theorem PSpec.Guarded.toLocal {sp : PSpec p X} {Sh : Loc → Prop} {gd : Loc → Loc}
    (h : sp.Guarded Sh gd) : LocalGuarded sp Sh gd where
  acc := h.acc
  gsh := h.gsh
  take := fun i x P c o s hh as a hp l nx s' hr as' a' hS hA y hy hc hle hlt => by
    obtain ⟨w, hw, vr, vw, m, rfl, hm⟩ := h.take i x P c o s hh as a hp l nx s' hr as' a' hS hA y
      hy hc hle hlt
    exact ⟨_, hw, rfl, hm⟩
  dep := fun i x P c o s hh as a hp l nx s' hr as' a' hS hA y hy hc hle hlt => by
    obtain ⟨A, w, B, he, ⟨vr, vw, m, rfl, hm⟩, hB⟩ := h.dep i x P c o s hh as a hp l nx s' hr as'
      a' hS hA y hy hc hle hlt
    exact ⟨A, _, B, he, ⟨rfl, hm⟩, rfl, hB⟩

end Local

namespace Repub

open FVM.Tests.Concurrency.PoolLogic.Mutex (lk dc changed anyD own_free cell_excl anyD_cell
  sep_left_cell)
open FVM.Tests.Memory.Binding.LogicRace.Mutex (Mode MAcc cell_store keeps_store_lk run_acc_bind
  run_pure_ok run_store_cont pm_none pm_full emp_cells cell_of_viewPart)
open FVM.Tests.Concurrency.PoolLogic.Logic (QEk load_fr store_fr triple_of_false mem₀_wf)
open FVM.Concurrency.Check (mkG wfB_iff cons_of_check)
open _root_.FVM.Memory.Binding.DRF (racy_of_check)

/-! ### The program

`t` (the main thread) spawns `v` and `u`, writes the data cell (0,1) and publishes it with a
releasing store `flag := 1` to the flag (0,0). `v` loads the flag (relaxed) and, when it is `1`,
stores `flag := 2` releasing, in one step; otherwise it waits for the flag to change. `u` takes
the data cell with an acquiring compare-and-swap of the flag from `2` to `3`, then writes it. -/

/-- The threads' controls. -/
inductive K where
  | t0 | t1 | t2 | t3 | t4
  | v0 | v1
  | u0 | u1 | u2

/-- If the flag is `k`, set it to `k'` and go on at `next`; otherwise wait for it to change and
retry at `c`. -/
def tryF (k k' : Nat) (c next : K) : SemM TErr TM Nat (Next TM TM K Nat) :=
  acc (.load lk) >>= fun v =>
    if v = k then acc (.store lk k') >>= fun _ => pure (.cont next)
    else pure (.block (.cond (changed v) c))

def step : Tid → K → SemM TErr TM Nat (Next TM TM K Nat)
  | _, .t0 => pure (.spawn .v0 mem₀ fun _ => .t1)
  | _, .t1 => pure (.spawn .u0 mem₀ fun _ => .t2)
  | _, .t2 => acc (.store dc 5) >>= fun _ => pure (.cont .t3)
  | _, .t3 => acc (.store lk 1) >>= fun _ => pure (.cont .t4)
  | _, .t4 => pure (.done 0)
  | _, .v0 => tryF 1 2 .v0 .v1
  | _, .v1 => pure (.done 0)
  | _, .u0 => tryF 2 3 .u0 .u1
  | _, .u1 => acc (.store dc 7) >>= fun _ => pure (.cont .u2)
  | _, .u2 => pure (.done 0)

/-- The flag's change from `m` to `m'`: to `3`, an acquiring update (`u`'s compare-and-swap);
to another value, a releasing plain write (`t`'s and `v`'s stores). -/
def fEv (m m' : TM) : List MAcc :=
  match TM.cell m lk, TM.cell m' lk with
  | some u, some v =>
    if v = u then [] else if v = 3 then [.update lk u v .acq] else [.write lk v .rel]
  | _, _ => []

/-- The data cell's change from `m` to `m'`: a plain write. -/
def yEv (m m' : TM) : List MAcc :=
  match TM.cell m dc, TM.cell m' dc with
  | some u, some v => if v = u then [] else [.write dc v .plain]
  | _, _ => []

/-- **The accesses a step logs**: the data cell's write, then the flag's. `v`'s relaxed load is
not logged: a relaxed read creates no synchronisation and touches only the flag. -/
def extR (m m' : TM) : List MAcc := yEv m m' ++ fEv m m'

def prog : Prog TM TM TErr Nat K Nat MAcc := { L := L, step, ext := extR, kind := TErr.kind }

theorem mem_fEv {m m' : TM} {w : MAcc} (h : w ∈ fEv m m') :
    ∃ u v, TM.cell m lk = some u ∧ TM.cell m' lk = some v ∧
      (w = .update lk u v .acq ∨ w = .write lk v .rel) := by
  unfold fEv at h
  split at h
  · rename_i u v hu hv
    split at h
    · simp at h
    · split at h <;> simp only [List.mem_singleton] at h <;> subst h
      · exact ⟨u, v, hu, hv, .inl rfl⟩
      · exact ⟨u, v, hu, hv, .inr rfl⟩
  · simp at h

theorem mem_yEv {m m' : TM} {w : MAcc} (h : w ∈ yEv m m') :
    ∃ u v, TM.cell m dc = some u ∧ TM.cell m' dc = some v ∧ v ≠ u ∧
      w = .write dc v .plain := by
  unfold yEv at h
  split at h
  · rename_i u v hu hv
    split at h
    · simp at h
    · rename_i hne
      simp only [List.mem_singleton] at h
      exact ⟨u, v, hu, hv, hne, h⟩
  · simp at h

/-! ### The specification

The shared resource owns the flag; with the data cell while the flag is `1` or `2`. `t` deposits
the data cell with its releasing store, `u` takes it with its acquiring update, `v` moves
nothing. -/

inductive Role where
  | rt
  | rv
  | ru
  deriving DecidableEq

/-- What the shared resource holds beside the flag at `x`. -/
def Rf : Nat → MP
  | 0 => emp
  | 1 => anyD
  | 2 => anyD
  | 3 => emp
  | _ => fun _ => False

/-- **The shared resource**: the flag, at some `x`, with `Rf x`. -/
def ShR : TM → MP := fun _ r => ∃ x, (cellPt lk Perm.full x ∗ Rf x) r

def Iv : Tid → Role → Perms Role → K → SA
  | _, .rt, _, .t0 => fun _ _ _ r => anyD r
  | _, .rt, _, .t1 => fun _ _ _ r => anyD r
  | _, .rt, _, .t2 => fun _ _ _ r => anyD r
  | _, .rt, _, .t3 => fun _ _ _ r => cellPt dc Perm.full 5 r
  | _, .rt, _, .t4 => fun _ _ _ r => emp r
  | _, .rv, _, .v0 => fun _ _ _ r => emp r
  | _, .rv, _, .v1 => fun _ _ _ r => emp r
  | _, .ru, _, .u0 => fun _ _ _ r => emp r
  | _, .ru, _, .u1 => fun _ _ _ r => anyD r
  | _, .ru, _, .u2 => fun _ _ _ r => cellPt dc Perm.full 7 r
  | _, _, _, _ => fun _ _ _ _ => False

def Po : Tid → Role → Nat → SA
  | _, .ru, _ => fun _ _ _ r => cellPt dc Perm.full 7 r
  | _, _, _ => fun _ _ _ r => emp r

/-- A thread waiting on the flag has its assertion at the retry. -/
def Wt' (i : Tid) (x : Role) (P : Perms Role) : Wait TM K Nat → SA
  | .cond _ c => Iv i x P c
  | _ => fun _ _ _ _ => False

/-- The triple each step must have (`PSpec.triple`). -/
abbrev StepT (i : Tid) (x : Role) (P : Perms Role) (c : K) : Prop :=
  LTriple prog.L (prog.step i c) (withS prog.L ShR (Iv i x P c))
    (fun nx => withS prog.L ShR (nxA prog.L Iv Po Wt' i x P nx)) (QEk i) (fun _ => True)

theorem sep_emp_r {P : MP} {r : Res Nat (Nat × Nat) Nat Nat} : (P ∗ emp) r ↔ P r := by
  rw [sep_comm, emp_sep]

/-- What trying the flag ends with. -/
def tryPost (k k' : Nat) (c next : K) (R : Nat → MP) : Next TM TM K Nat → SA :=
  fun nx _ _ _ r => (nx = .cont next ∧ (cellPt lk Perm.full k' ∗ R k) r) ∨
    ∃ x, nx = .block (.cond (changed x) c) ∧ (cellPt lk Perm.full x ∗ R x) r

/-- **Trying the flag**: from the flag at `x` and `R x`, either it was `k`, now `k'`, going on
at `next`; or it is `x`, waiting. -/
theorem triple_try (k k' : Nat) (c next : K) (R : Nat → MP) (i : Tid) :
    LTriple L (tryF k k' c next) (fun _ _ _ r => ∃ x, (cellPt lk Perm.full x ∗ R x) r)
      (tryPost k k' c next R) (QEk i) (fun _ => True) := by
  refine LTriple.exists (P := fun x _ _ _ r => (cellPt lk Perm.full x ∗ R x) r) fun x => ?_
  refine LTriple.bind (Q := fun v _ _ _ r => v = x ∧ (cellPt lk Perm.full x ∗ R x) r)
    ((load_fr lk x (R x) _ _).conseq (fun _ _ _ _ h => h) (fun _ _ _ _ _ h => h)
      (fun _ _ _ _ h => h)) fun v => ?_
  by_cases hv : v = k
  · simp only [hv, ite_true]
    refine LTriple.bind (Q := fun _ _ _ _ r => (cellPt lk Perm.full k' ∗ R k) r)
      ((store_fr lk k' (R k) _ _).conseq ?_ (fun _ _ _ _ _ h => h) (fun _ _ _ _ h => h)) fun _ => ?_
    · rintro _ _ _ r ⟨rfl, h⟩
      exact ⟨_, h⟩
    · exact (LTriple.pure (Q := tryPost k k' c next R) (Next.cont next)).conseq
        (fun _ _ _ _ h => .inl ⟨rfl, h⟩) (fun _ _ _ _ _ h => h) (fun _ _ _ _ h => h)
  · simp only [hv, ite_false]
    exact (LTriple.pure (Q := tryPost k k' c next R) (Next.block (.cond (changed v) c))).conseq
      (fun _ _ _ _ ⟨hvx, h⟩ => .inr ⟨x, by rw [hvx], h⟩) (fun _ _ _ _ _ h => h)
      (fun _ _ _ _ h => h)

/-- A step that ends at once, where the precondition gives the assertion after it. -/
theorem triple_pure {i : Tid} {x : Role} {P : Perms Role} {c : K} (nx : Next TM TM K Nat)
    (hs : prog.step i c = pure nx)
    (h : ∀ o s hi r, Iv i x P c o s hi r → nxA prog.L Iv Po Wt' i x P nx o s hi r) :
    StepT i x P c := by
  unfold StepT
  rw [hs]
  exact (LTriple.pure (Q := fun nx => withS prog.L ShR (nxA prog.L Iv Po Wt' i x P nx)) nx).conseq
    (fun o s hi r hp => sep_mono (fun _ hb => h o s hi _ hb) r hp) (fun _ _ _ _ _ h => h)
    (fun _ _ _ _ h => h)

/-- A store into the data cell the thread owns, going on at `next`. -/
theorem triple_store {i : Tid} {x : Role} {P : Perms Role} {c next : K} (v : Nat)
    (hs : prog.step i c = (acc (.store dc v) >>= fun _ => pure (.cont next)))
    (hpre : ∀ o s hi r, Iv i x P c o s hi r → anyD r)
    (hpost : ∀ o s hi r, cellPt dc Perm.full v r → Iv i x P next o s hi r) : StepT i x P c := by
  unfold StepT
  rw [hs]
  refine LTriple.bind (Q := fun _ _ _ _ r => (cellPt dc Perm.full v ∗ ShR mem₀) r)
    ((store_fr dc v (ShR mem₀) _ _).conseq ?_ (fun _ _ _ _ _ h => h) (fun _ _ _ _ h => h))
    fun _ => (LTriple.pure (Q := fun nx => withS prog.L ShR (nxA prog.L Iv Po Wt' i x P nx))
      (Next.cont next)).conseq ?_ (fun _ _ _ _ _ h => h) (fun _ _ _ _ h => h)
  · rintro o s hi r ⟨b, c', hj, hS, hc⟩
    obtain ⟨z, hz⟩ := hpre _ _ _ _ hc
    exact ⟨z, c', b, hj.comm, hz, hS⟩
  · rintro o s hi r ⟨b, c', hj, hb, hc⟩
    exact ⟨c', b, hj.comm, hc, hpost _ _ _ _ hb⟩

/-- The flag's other part when the shared resource and a thread's data cell are apart: not the
data cell. -/
theorem rf_apart {x : Nat} {r : Res Nat (Nat × Nat) Nat Nat} {z : Nat}
    (h : ((cellPt lk Perm.full x ∗ Rf x) ∗ cellPt dc Perm.full z) r) :
    ((cellPt lk Perm.full x ∗ emp) ∗ cellPt dc Perm.full z) r := by
  match x, h with
  | 0, h => exact h
  | 3, h => exact h
  | 1, h =>
    exact (cell_excl (FVM.Tests.Concurrency.PoolLogic.Mutex.triple_unlock.sep_right_cell anyD_cell) (fun _ h => ⟨z, h.1⟩)
      h).elim
  | 2, h =>
    exact (cell_excl (FVM.Tests.Concurrency.PoolLogic.Mutex.triple_unlock.sep_right_cell anyD_cell) (fun _ h => ⟨z, h.1⟩)
      h).elim
  | n + 4, h => exact (sep_elim_left h fun _ h => sep_elim_right h fun _ h => h).elim

theorem triple_t3 (i : Tid) (P : Perms Role) : StepT i .rt P .t3 := by
  refine LTriple.bind (Q := fun _ _ _ _ r => (cellPt lk Perm.full 1 ∗ cellPt dc Perm.full 5) r)
    ((store_fr lk 1 (cellPt dc Perm.full 5) _ _).conseq ?_ (fun _ _ _ _ _ h => h)
      (fun _ _ _ _ h => h)) fun _ =>
    (LTriple.pure (Q := fun nx => withS prog.L ShR (nxA prog.L Iv Po Wt' i .rt P nx))
      (Next.cont K.t4)).conseq ?_ (fun _ _ _ _ _ h => h) (fun _ _ _ _ h => h)
  · rintro o s hi r ⟨b, c, hj, ⟨x, hS⟩, hc⟩
    have h := rf_apart (x := x) ⟨b, c, hj, hS, hc⟩
    rw [sep_assoc, emp_sep] at h
    exact ⟨x, h⟩
  · rintro o s hi r ⟨b, c, hj, hb, hc⟩
    refine ⟨r, Res.emp, (Res.Join.emp_left_iff.2 rfl).comm, ⟨1, b, c, hj, hb, 5, hc⟩, rfl⟩

theorem triple_v0 (i : Tid) (P : Perms Role) : StepT i .rv P .v0 := by
  refine (triple_try 1 2 .v0 .v1 (fun x => Rf x ∗ emp) i).conseq ?_ ?_ (fun _ _ _ _ h => h)
  · rintro o s hi r h
    obtain ⟨x, hx⟩ : ∃ x, ((cellPt lk Perm.full x ∗ Rf x) ∗ emp) r := by
      obtain ⟨b, c, hj, ⟨x, hS⟩, hc⟩ := h
      exact ⟨x, b, c, hj, hS, hc⟩
    rw [sep_assoc] at hx
    exact ⟨x, hx⟩
  · rintro nx o s hi r (⟨rfl, h⟩ | ⟨x, rfl, h⟩)
    · rw [← sep_assoc] at h
      obtain ⟨b, c, hj, hb, hc⟩ := h
      exact ⟨b, c, hj, ⟨2, hb⟩, hc⟩
    · rw [← sep_assoc] at h
      obtain ⟨b, c, hj, hb, hc⟩ := h
      exact ⟨b, c, hj, ⟨x, hb⟩, hc⟩

theorem triple_u0 (i : Tid) (P : Perms Role) : StepT i .ru P .u0 := by
  refine (triple_try 2 3 .u0 .u1 (fun x => Rf x ∗ emp) i).conseq ?_ ?_ (fun _ _ _ _ h => h)
  · rintro o s hi r h
    obtain ⟨x, hx⟩ : ∃ x, ((cellPt lk Perm.full x ∗ Rf x) ∗ emp) r := by
      obtain ⟨b, c, hj, ⟨x, hS⟩, hc⟩ := h
      exact ⟨x, b, c, hj, hS, hc⟩
    rw [sep_assoc] at hx
    exact ⟨x, hx⟩
  · rintro nx o s hi r (⟨rfl, h⟩ | ⟨x, rfl, h⟩)
    · -- the flag at `3` goes back to the shared resource, the data cell to `u`
      have e : (Rf 2 ∗ emp : MP) = anyD := by rw [sep_comm, emp_sep]; rfl
      have h2 : (cellPt lk Perm.full 3 ∗ anyD) r := by rw [← e]; exact h
      obtain ⟨b, c, hj, hb, hc⟩ := h2
      exact ⟨b, c, hj, ⟨3, b, Res.emp, (Res.Join.emp_left_iff.2 rfl).comm, hb, rfl⟩, hc⟩
    · rw [← sep_assoc] at h
      obtain ⟨b, c, hj, hb, hc⟩ := h
      exact ⟨b, c, hj, ⟨x, hb⟩, hc⟩

def spec : PSpec prog Role where
  S := ShR
  Inv := Iv
  Post := Po
  Wt := Wt'
  QE i _ _ _ := QEk i
  D _ _ := True
  G _ _ _ := True
  triple i x P c := by
    cases x <;> cases c
    case rt.t0 =>
      exact triple_pure (.spawn .v0 mem₀ fun _ => .t1) rfl fun _ _ _ r hr _ _ _ _ =>
        ⟨.rv, Perms.empty, Perms.empty_sub _, r, Res.emp, (Res.Join.emp_left_iff.2 rfl).comm, hr,
          rfl⟩
    case rt.t1 =>
      exact triple_pure (.spawn .u0 mem₀ fun _ => .t2) rfl fun _ _ _ r hr _ _ _ _ =>
        ⟨.ru, Perms.empty, Perms.empty_sub _, r, Res.emp, (Res.Join.emp_left_iff.2 rfl).comm, hr,
          rfl⟩
    case rt.t2 => exact triple_store 5 rfl (fun _ _ _ _ h => h) fun _ _ _ _ h => h
    case rt.t3 => exact triple_t3 i P
    case rt.t4 => exact triple_pure (.done 0) rfl fun _ _ _ _ h => h
    case rv.v0 => exact triple_v0 i P
    case rv.v1 => exact triple_pure (.done 0) rfl fun _ _ _ _ h => h
    case ru.u0 => exact triple_u0 i P
    case ru.u1 => exact triple_store 7 rfl (fun _ _ _ _ h => h) fun _ _ _ _ h => h
    case ru.u2 => exact triple_pure (.done 0) rfl fun _ _ _ _ h => h
    all_goals exact triple_of_false fun _ _ _ _ hr => sep_elim_right hr fun _ h => h
  guar _ _ _ _ _ _ _ _ _ _ _ _ _ := trivial
  wake _ _ _ _ _ _ _ _ _ _ h := h
  stable _ _ _ x _ st _ _ _ _ _ _ _ _ h := by
    rcases st with c | r | w
    · cases x <;> cases c <;> exact h
    · cases x <;> exact h
    · cases w with
      | join t f => exact ⟨h.1, h.2⟩
      | cond q c => cases x <;> cases c <;> exact h
      | bar b => exact h
      | detach t c => exact ⟨h.1, by cases x <;> cases c <;> exact h.2⟩
  join _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ha := (sep_elim_left ha fun _ h => h).elim

def k₀ : Cfg TM TM Nat K Nat := Cfg.init mem₀ mem₀ .t0

def g₀ : Ghost Role := Ghost.start fun _ => .rt

theorem start_inv (po : POrc) : PInv spec po g₀ k₀ :=
  PInv.init spec po .rt mem₀_wf
    (own_mono (fun _ ⟨b, c, hj, hb, hc⟩ =>
      ⟨b, c, hj, ⟨0, b, Res.emp, (Res.Join.emp_left_iff.2 rfl).comm, hb, rfl⟩, hc⟩) own_free)

/-! ### What the steps do -/

theorem run_try {k k' : Nat} {c next : K} {o : Orc} {s s' : TM} {l : List Nat}
    {nx : Next TM TM K Nat} (h : (tryF k k' c next).run o s = .ret l (.ok nx, s')) :
    (TM.cell s lk = some k ∧ TM.cell s' lk = some k' ∧ nx = .cont next) ∨
      ∃ v, nx = .block (.cond (changed v) c) := by
  obtain ⟨v, m, hm, h1⟩ := run_acc_bind h
  obtain ⟨hv, rfl⟩ := run_load_ok hm
  by_cases h0 : v = k
  · subst h0
    simp only [ite_true] at h1
    obtain ⟨u, m', hm', h2⟩ := run_acc_bind h1
    rw [run_pure] at h2
    cases h2
    exact .inl ⟨hv, cell_store hm', rfl⟩
  · simp only [h0, ite_false, run_pure] at h1
    cases h1
    exact .inr ⟨v, rfl⟩

theorem keeps_try {β : Type} {f : TM → β} (hs : ∀ v, Keeps f (acc (.store lk v)))
    (k k' : Nat) (c next : K) : Keeps f (tryF k k' c next) := by
  unfold tryF
  refine (keeps_load _ _).bind fun v => ?_
  split
  · exact (hs _).bind fun _ => Keeps.pure _
  · exact Keeps.pure _

/-- **Only the two stores into the data cell change it.** -/
theorem step_keeps_dc (i : Tid) (c : K) (hc : c ≠ .t2) (hc' : c ≠ .u1) :
    Keeps (TM.cell · dc) (step i c) := by
  cases c with
  | t2 => exact absurd rfl hc
  | u1 => exact absurd rfl hc'
  | t3 => exact (keeps_store_lk 1).bind fun _ => Keeps.pure _
  | v0 => exact keeps_try keeps_store_lk _ _ _ _
  | u0 => exact keeps_try keeps_store_lk _ _ _ _
  | _ => exact Keeps.pure _

/-- Every step keeps the blocks. -/
theorem step_keepsLen (i : Tid) (c : K) : Keeps TM.len (step i c) := by
  cases c with
  | t2 => exact (keepsLen_store _ _).bind fun _ => Keeps.pure _
  | u1 => exact (keepsLen_store _ _).bind fun _ => Keeps.pure _
  | t3 => exact (keepsLen_store _ _).bind fun _ => Keeps.pure _
  | v0 => exact keeps_try (keepsLen_store _) _ _ _ _
  | u0 => exact keeps_try (keepsLen_store _) _ _ _ _
  | _ => exact Keeps.pure _

/-! ### What the assertions hold -/

/-- The controls at which a thread holds the data cell. -/
def holdsK : K → Prop
  | .t0 | .t1 | .t2 | .t3 | .u1 | .u2 => True
  | _ => False

/-- A thread's assertion holds nothing but the data cell, and that only where `holdsK`. -/
theorem iv_cells {i : Tid} {x : Role} {P : Perms Role} {c : K} {o : Orc} {s : TM}
    {h : List Nat} {r : Res Nat (Nat × Nat) Nat Nat} (hI : Iv i x P c o s h r) {y : Nat × Nat}
    (hy : y ≠ dc ∨ ¬ holdsK c) : r.cells y = none := by
  have any : anyD r → (y ≠ dc ∨ ¬ True) → r.cells y = none := fun ⟨v, hv⟩ hy => by
    rcases hy with hy | hy
    · exact hv.2.1 y hy
    · exact (hy trivial).elim
  cases x <;> cases c
  case rt.t0 => exact any hI hy
  case rt.t1 => exact any hI hy
  case rt.t2 => exact any hI hy
  case rt.t3 =>
    rcases hy with hy | hy
    · exact hI.2.1 y hy
    · exact (hy trivial).elim
  case rt.t4 => exact emp_cells hI y
  case rv.v0 => exact emp_cells hI y
  case rv.v1 => exact emp_cells hI y
  case ru.u0 => exact emp_cells hI y
  case ru.u1 => exact any hI hy
  case ru.u2 =>
    rcases hy with hy | hy
    · exact hI.2.1 y hy
    · exact (hy trivial).elim
  all_goals exact hI.elim

/-- Where `holdsK`, a thread holds the data cell in full. -/
theorem iv_full {i : Tid} {x : Role} {P : Perms Role} {c : K} {o : Orc} {s : TM}
    {h : List Nat} {r : Res Nat (Nat × Nat) Nat Nat} (hI : Iv i x P c o s h r) (hc : holdsK c) :
    pm r dc = 1 := by
  cases x <;> cases c
  case rt.t0 => obtain ⟨v, hv⟩ := hI; exact pm_full hv.1
  case rt.t1 => obtain ⟨v, hv⟩ := hI; exact pm_full hv.1
  case rt.t2 => obtain ⟨v, hv⟩ := hI; exact pm_full hv.1
  case rt.t3 => exact pm_full hI.1
  case ru.u1 => obtain ⟨v, hv⟩ := hI; exact pm_full hv.1
  case ru.u2 => exact pm_full hI.1
  all_goals first | exact hc.elim | exact hI.elim

theorem po_cells {i : Tid} {x : Role} {v : Nat} {o : Orc} {s : TM} {h : List Nat}
    {r : Res Nat (Nat × Nat) Nat Nat} (hP : Po i x v o s h r) {y : Nat × Nat} (hy : y ≠ dc) :
    r.cells y = none := by
  cases x
  · exact emp_cells hP y
  · exact emp_cells hP y
  · exact hP.2.1 y hy

/-- **The assertion after a step's end holds nothing but the data cell**, given a fresh id for
a spawned child. -/
theorem nxA_cells {i : Tid} {x : Role} {P : Perms Role} {nx : Next TM TM K Nat} {o : Orc}
    {s : TM} {h : List Nat} {r : Res Nat (Nat × Nat) Nat Nat}
    (hA : nxA L Iv Po Wt' i x P nx o s h r) {n : Tid} (hn : n ≠ i) (hPn : P n = none)
    {y : Nat × Nat} (hy : y ≠ dc) : r.cells y = none := by
  cases nx with
  | cont c => exact iv_cells hA (.inl hy)
  | done v => exact po_cells hA hy
  | block w =>
    cases w with
    | join t f => exact hA.2.elim
    | cond q c => exact iv_cells hA (.inl hy)
    | bar b => exact hA.elim
    | detach t c => exact iv_cells hA.2 (.inl hy)
  | spawn c₀ s₀ k kd =>
    cases kd
    case unsync =>
      -- the parent keeps the whole resource
      obtain ⟨x', Q, -, hb, -⟩ := hA n o hn hPn
      exact iv_cells hb (.inl hy)
    obtain ⟨x', Q, -, b, b', hj, hb, hb'⟩ := hA n o hn hPn
    have := hj.1 y
    rw [iv_cells hb (.inl hy), iv_cells hb' (.inl hy)] at this
    exact this

/-- The shared resource holds nothing but the flag and the data cell; the data cell in full
while the flag is `1` or `2`, not at all while it is `0` or `3`. -/
theorem sh_cells {x : Nat} {r : Res Nat (Nat × Nat) Nat Nat}
    (h : (cellPt lk Perm.full x ∗ Rf x) r) {y : Nat × Nat} (h1 : y ≠ lk) (h2 : y ≠ dc) :
    r.cells y = none := by
  obtain ⟨b, c, hj, hb, hc⟩ := h
  have hc' : c.cells y = none := by
    match x, hc with
    | 0, hc => exact emp_cells hc y
    | 1, ⟨v, hv⟩ => exact hv.2.1 y h2
    | 2, ⟨v, hv⟩ => exact hv.2.1 y h2
    | 3, hc => exact emp_cells hc y
    | _ + 4, hc => exact hc.elim
  have := hj.1 y
  rw [hb.2.1 y h1, hc'] at this
  exact this

theorem sh_dc {x : Nat} {r : Res Nat (Nat × Nat) Nat Nat}
    (h : (cellPt lk Perm.full x ∗ Rf x) r) :
    (pm r dc = 1) ∨ ((x = 0 ∨ x = 3) ∧ pm r dc = 0) := by
  obtain ⟨b, c, hj, hb, hc⟩ := h
  have e := hj.1 dc
  rw [hb.2.1 dc (by decide)] at e
  have e' : r.cells dc = c.cells dc := (EJoin.none_left).1 e
  match x, hc with
  | 0, hc => exact .inr ⟨.inl rfl, pm_none (e'.trans (emp_cells hc dc))⟩
  | 1, ⟨v, hv⟩ => exact .inl (pm_full (e'.trans hv.1))
  | 2, ⟨v, hv⟩ => exact .inl (pm_full (e'.trans hv.1))
  | 3, hc => exact .inr ⟨.inr rfl, pm_none (e'.trans (emp_cells hc dc))⟩
  | _ + 4, hc => exact hc.elim

theorem sh_lk {x : Nat} {r : Res Nat (Nat × Nat) Nat Nat}
    (h : (cellPt lk Perm.full x ∗ Rf x) r) : ∃ q, r.cells lk = some (q, x) := by
  obtain ⟨b, c, hj, hb, hc⟩ := h
  have e := hj.1 lk
  rw [hb.1] at e
  exact EJoin.val_right (EJoin.comm e)

/-! ### The local condition -/

/-- The cells accessed only atomically: the flag. -/
def Sh : Nat × Nat → Prop := (· = lk)

/-- Every cell's guard: the flag. -/
def gd : Nat × Nat → Nat × Nat := fun _ => lk

/-- **The program keeps the local condition**: the flag is accessed atomically, the data cell
by its owner; `u` takes the data cell with its acquiring update of the flag, `t` deposits it with
its releasing store, the step's last access. -/
theorem local_ok : LocalGuarded spec Sh gd where
  acc := by
    rintro i x P c o s h as a ⟨-, -, -, hI, -⟩ l res s' hrun w hw y hy
    rcases List.mem_append.mp hw with hw | hw
    · obtain ⟨u, v, hu, hv, hne, rfl⟩ := mem_yEv hw
      simp only [Access.cell?, Option.some.injEq] at hy
      subst hy
      refine ⟨fun h => absurd h (show ¬ dc = lk by decide), fun _ => ?_⟩
      have hc : holdsK c := by
        by_cases h2 : c = .t2
        · subst h2; trivial
        · by_cases h3 : c = .u1
          · subst h3; trivial
          · have e : TM.cell s' dc = TM.cell s dc := step_keeps_dc i c h2 h3 o s l res s' hrun
            have hv' : TM.cell s' dc = some v := hv
            have hu' : TM.cell s dc = some u := hu
            rw [e, hu'] at hv'
            exact absurd (Option.some.inj hv').symm hne
      obtain ⟨z, hz⟩ := pm_eq_one_iff.1 (iv_full hI hc)
      intro y' hy'
      simp only [Access.cell?, Option.some.injEq] at hy'
      subst hy'
      exact ⟨by rw [hz]; rfl, fun _ => ⟨z, hz⟩⟩
    · obtain ⟨u, v, -, -, hw'⟩ := mem_fEv hw
      rcases hw' with rfl | rfl <;> simp only [Access.cell?, Option.some.injEq] at hy <;>
        subst hy <;>
        exact ⟨fun _ => rfl, fun h => absurd rfl h⟩
  gsh := fun _ _ => rfl
  take := by
    rintro i x P c o s h as a ⟨-, -, -, hI, n, hn, hPn⟩ l nx s' hrun as' a' - hA' y - - - hlt
    by_cases hyd : y = dc
    · subst hyd
      by_cases hc : holdsK c
      · exfalso
        have := pm_le_one a' dc
        rw [iv_full hI hc] at hlt
        grind
      · have ha0 : pm a dc = 0 := pm_none (iv_cells hI (.inr hc))
        have hz : ∀ (c' : K), ¬ holdsK c' → (nx = .cont c' ∨ ∃ q, nx = .block (.cond q c')) →
            False := fun c' hc' he => by
          have : a'.cells dc = none := by
            rcases he with rfl | ⟨q, rfl⟩
            · exact iv_cells hA' (.inr hc')
            · cases x <;> exact iv_cells hA' (.inr hc')
          rw [pm_none this, ha0] at hlt
          grind
        have hd : ∀ v, nx = .done v → x ≠ .ru → False := fun v he hx => by
          subst he
          have : a'.cells dc = none := by
            cases x
            · exact emp_cells hA' dc
            · exact emp_cells hA' dc
            · exact absurd rfl hx
          rw [pm_none this, ha0] at hlt
          grind
        cases c with
        | u0 =>
          rcases run_try hrun with ⟨h0, h1, -⟩ | ⟨v, rfl⟩
          · refine ⟨.update lk 2 3 .acq, List.mem_append_right _ ?_, rfl, rfl⟩
            show _ ∈ fEv s s'
            simp [fEv, h0, h1]
          · exact (hz .u0 id (.inr ⟨_, rfl⟩)).elim
        | v0 =>
          rcases run_try hrun with ⟨-, -, rfl⟩ | ⟨v, rfl⟩
          · exact (hz .v1 id (.inl rfl)).elim
          · exact (hz .v0 id (.inr ⟨_, rfl⟩)).elim
        | t4 => cases x <;> first | exact hI.elim | exact (hd 0 (run_pure_ok hrun) (by decide)).elim
        | v1 => cases x <;> first | exact hI.elim | exact (hd 0 (run_pure_ok hrun) (by decide)).elim
        | _ => exact (hc trivial).elim
    · exfalso
      rw [pm_none (nxA_cells hA' hn hPn hyd)] at hlt
      have := pm_nonneg a y
      grind
  dep := by
    rintro i x P c o s h as a ⟨-, ⟨r, hasr, hin⟩, ⟨xs, hS⟩, hI, n, hn, hPn⟩ l nx s' hrun as' a'
      ⟨xs', hS'⟩ hA' y hy - hle hlt
    by_cases hyd : y = dc
    · subst hyd
      -- after the step the shared resource holds the data cell, before it did not
      have hS'1 : pm as' dc = 1 := by
        rcases sh_dc hS' with h1 | ⟨-, h0⟩
        · exact h1
        · rw [h0] at hlt; have := pm_nonneg as dc; grind
      obtain ⟨hx, has0⟩ : (xs = 0 ∨ xs = 3) ∧ pm as dc = 0 := by
        rcases sh_dc hS with h1 | h0
        · rw [h1, hS'1] at hlt; grind
        · exact h0
      rw [hS'1, has0] at hle
      have ha'0 := pm_nonneg a' dc
      have hc : holdsK c := by
        by_cases hc : holdsK c
        · exact hc
        · rw [pm_none (iv_cells hI (.inr hc))] at hle
          grind
      -- so the thread held the data cell: only `t`'s release lets it go
      have hfull : pm a' dc = 1 → False := fun h1 => by
        have := pm_le_one a dc
        grind
      cases c with
      | t0 =>
        cases x <;> try exact hI.elim
        rw [run_pure_ok hrun] at hA'
        obtain ⟨x', Q, -, b, b', hj, hb, -⟩ := hA' n o hn hPn
        obtain ⟨z, hz⟩ := hb
        have e := pm_join hj dc
        rw [pm_full hz.1] at e
        have := pm_nonneg b' dc
        have := pm_le_one a' dc
        exact (hfull (by grind)).elim
      | t1 =>
        cases x <;> try exact hI.elim
        rw [run_pure_ok hrun] at hA'
        obtain ⟨x', Q, -, b, b', hj, hb, -⟩ := hA' n o hn hPn
        obtain ⟨z, hz⟩ := hb
        have e := pm_join hj dc
        rw [pm_full hz.1] at e
        have := pm_nonneg b' dc
        have := pm_le_one a' dc
        exact (hfull (by grind)).elim
      | t2 =>
        cases x <;> try exact hI.elim
        rw [run_store_cont (C := K) (nx₀ := .cont .t3) hrun] at hA'
        exact (hfull (pm_full hA'.1)).elim
      | u1 =>
        cases x <;> try exact hI.elim
        rw [run_store_cont (C := K) (nx₀ := .cont .u2) hrun] at hA'
        exact (hfull (pm_full hA'.1)).elim
      | u2 =>
        cases x <;> try exact hI.elim
        rw [run_pure_ok (C := K) (nx₀ := .done 0) hrun] at hA'
        exact (hfull (pm_full hA'.1)).elim
      | t3 =>
        -- the flag was `0` or `3`, now `1`: a releasing write, the step's last access
        obtain ⟨q, hq⟩ := sh_lk hS
        have hlk : TM.cell s lk = some xs := cell_of_viewPart (ViewPart.of_join hasr hin) hq
        obtain ⟨u, m, hm, h2⟩ := run_acc_bind hrun
        have h1 : TM.cell m lk = some 1 := cell_store hm
        rw [run_pure] at h2
        cases h2
        refine ⟨yEv s s', .write lk 1 .rel, [], ?_, ⟨rfl, rfl⟩, rfl,
          fun _ h => absurd h List.not_mem_nil⟩
        show yEv s s' ++ fEv s s' = _
        rcases hx with rfl | rfl <;> simp [fEv, hlk, h1]
      | _ => exact hc.elim
    · exfalso
      rw [pm_none (sh_cells hS' hy hyd)] at hlt
      have := pm_nonneg as y
      grind

/-- **No move creates a cell.** -/
theorem no_create {po : POrc} {k k' : Cfg TM TM Nat K Nat} {i : Tid} {l' : List (Ev Nat MAcc)}
    (hs : MoveOk prog po k i l' k') {y : Nat × Nat} (hy : cell? k.mem y = none) :
    cell? k'.mem y = none := by
  cases hs.cases with
  | step _ _ hr _ => exact cell_none_of_len (step_keepsLen _ _ _ _ _ _ _ hr) hy
  | join => exact hy
  | wake => exact hy
  | detach => simpa using hy
  | bar _ _ hb =>
    obtain ⟨-, -, -, -, hm, -⟩ := Cfg.barMove_ok hb
    rw [hm]; exact hy

theorem noReuse (po : POrc) : NoReuse prog po k₀ := by
  intro _ k i l' k' _ hs y hy hy'
  rw [no_create hs hy] at hy'
  cases hy'

/-! ### A racy run -/

/-- The schedule that always runs the first ready thread: `t` to its end, then `v`, then `u`. -/
def po₀ : POrc := ⟨fun _ => Orc.zero, fun _ => 0⟩

/-- Whether the run under `po₀` stops, within 30 pool steps, with no thread ready. -/
def stops : Bool := match runN prog po₀ 30 (0, k₀) with
  | .ret _ (.inr (.ok (), _)) => true
  | _ => false

/-- The run's log. -/
def Lf : List (Ev Nat MAcc) := match runN prog po₀ 30 (0, k₀) with
  | .ret l _ => l
  | _ => []

theorem reach : ∃ kf, Reach prog po₀ k₀ Lf kf := by
  have hok : stops = true := by decide +kernel
  unfold stops at hok
  unfold Lf
  split at hok
  · rename_i l k h
    rw [h]
    exact ⟨k, by simpa using (runN_sound prog po₀ k₀ 0 30 l _ h).1⟩
  · cases hok

/-- No observation of the program's own events (it emits none). -/
def obs : Nat → Option Empty := fun _ => none

/-- The run's threads: `t` is `0`, `v` is `1`, `u` is `2`. -/
theorem enc_lt : ∀ e ∈ Lf, e.1.enc < 3 := by decide +kernel

/-- `t`: spawn `v`, spawn `u`, the data write, the releasing store; `v`: its releasing store; `u`:
the acquiring update, then the data write. -/
theorem threads : (List.range 3).map (labsOf obs Lf) =
    [[.spawn 1, .spawn 2, .wr .plain dc 5, .wr .rel lk 1], [.wr .rel lk 2],
      [.upd .acq lk 2 3, .wr .plain dc 7]] := by decide +kernel

/-- **The run's graph**: `u`'s update reads `v`'s store, the last write before it; coherence
follows the run. -/
abbrev G : Graph Mode (Nat × Nat) Nat Empty :=
  mkG ((List.range 3).map (labsOf obs Lf)) [(⟨2, 0⟩, ⟨1, 0⟩)]
    [(⟨0, 3⟩, ⟨1, 0⟩), (⟨1, 0⟩, ⟨2, 0⟩), (⟨0, 3⟩, ⟨2, 0⟩), (⟨0, 2⟩, ⟨2, 1⟩)]

theorem G_wf : G.Wf := wfB_iff.mp (by decide +kernel)

theorem G_rfLast : RfLast obs Lf G := rfLast_of_check (by decide +kernel)

/-- **The graph is an SC execution**: SC accepts it. -/
theorem G_sc : (SC.cat : Cat Mode (Nat × Nat) Nat Empty).cons .anyValue G :=
  cons_of_check (by decide +kernel) (by decide +kernel)

/-- **The graph is racy under RC11**: `t`'s data write and `u`'s, both plain, are not ordered,
because `u`'s acquire reads `v`'s store, and `v` read `t`'s release with a relaxed load. -/
theorem G_racy : G.Racy ((RC11.hb RC11.rs11).den G) :=
  Classical.byContradiction (racy_of_check (by decide +kernel) (by decide +kernel))

/-- **The local condition does not give race freedom.** The program keeps it, from a start
satisfying the pool invariant, without reuse, and one of its runs has a graph with the run's
events whose update reads the last write before it (the hypotheses of `PSpec.race_free_graph`
but the guard discipline), an SC execution, that is racy under RC11. The guard discipline
excludes it: `t`'s and `v`'s writes to the flag are not updates. -/
theorem local_not_enough :
    LocalGuarded spec Sh gd ∧ PInv spec po₀ g₀ k₀ ∧ NoReuse prog po₀ k₀ ∧
      ∃ kf, Reach prog po₀ k₀ Lf kf ∧ (∀ e ∈ Lf, e.1.enc < 3) ∧
        G.thr = (List.range 3).map (labsOf obs Lf) ∧ RfLast obs Lf G ∧
        (SC.cat : Cat Mode (Nat × Nat) Nat Empty).cons .anyValue G ∧
        G.Racy ((RC11.hb RC11.rs11).den G) := by
  obtain ⟨kf, hr⟩ := reach
  exact ⟨local_ok, start_inv po₀, noReuse po₀, kf, hr, enc_lt, rfl, G_rfLast, G_sc, G_racy⟩

end Repub

end FVM.Tests.Memory.Binding.LogicRace
