import FVM.Tests.Memory.Binding.SyncHandoff
import FVM.Libraries.Memory.Binding.LogicRacePo

/-!
# Tests of `FVM.Libraries.Memory.Binding.LogicRacePo`: a barrier handoff with a read, race-free by
program order, one source per read

The barrier handoff of `FVM.Tests.Memory.Binding.SyncHandoff` (main writes `1` into cell `(0,0)`
and hands it in at a barrier; `B` takes it out after the phase and writes `2` into it), proved
with the combined logic at the barriers' and rendezvous' component (`SyncHandoff.spec`), makes no
atomic access: its one mode is plain (`atomIn`). So its proof gives race freedom by program order,
with no hypothesis on reads-from.

* **The handoff through the link** (`handoff_poOrdered`, `SyncPSpec.poOrdered_graph`): every graph
  whose events are a run's labelled events is race-free by program order. On one that is well
  formed and that coherence-only in its SC-per-location formulation accepts (`Coh.locCat`),
  communication runs along program order (`handoff_commPo`, `Graph.CommPo.of_locCat`): a coherence
  edge between main's write of the cell and `B`'s is a program-order edge. RC11 and SC give the
  same (`Graph.CommPo.of_rc11`, `Graph.CommPo.of_sc`).
* **A read** (`Rd`): the same program and proof with a hook (`Rd.extRW`) that logs, for each cell
  of block 0 a step changes from `u` to `v`, a plain read of `u` and then a plain write of `v`, as
  an increment does. Its specification (`Rd.spec`) is the handoff's, field by field; the guard
  discipline is re-proved for the new hook (`Rd.guarded`: a changed cell is held in full by the
  step's parts, so its read and its write are allowed, `Rd.logged_allowed`), and no reuse
  (`Rd.noReuse`) from the same steps. `Rd.one_source`: for every oracle and run, every well-formed
  graph of its log that `Coh.locCat` accepts is race-free by program order, has communication
  along it, and each read reads the latest write to its location before it in program order
  (`Graph.CommPo.rf_latest`), a read with no source having no write to its location before it
  (`Graph.CommPo.rf_none_latest`). The graph's program order is acyclic because it is that of the
  pool's graph of the run (`Rd.po_acyclic`, `poolRunGraph_po_acyclic`).
* **One run, computed** (`Rd.reach`, from `runN_sound` and a kernel evaluation): main spawns `B`,
  reads `0` and writes `1`, arrives and leaves; `B` arrives, leaves, reads `1` and writes `2`
  (`Rd.threads`). Its graph with `B`'s read reading main's write (`Rd.G`) is well formed and
  `Coh.locCat` accepts it (`Rd.G_wf`, `Rd.G_loc`), so the hypotheses of `Rd.one_source` can be
  met; and in **every** well-formed graph of the run that `Coh.locCat` accepts, `B`'s read has
  main's write as its source (`Rd.B_reads_main`, `Graph.rf_eq_of_shape`): no other source is
  accepted.
* **The SC-graph forms**: `SyncPSpec.scPoOrdered` and `SyncPSpec.drfSc_of_shape` at the read
  variant, with the program's hypotheses discharged (guard discipline, no atomic access, the
  start's invariant at every oracle, no reuse), and the realization of the SC graphs by the runs
  (`hreal`), the model's obligation (`hgr`) and the shape of the logs' graphs (`hshape`) left as
  hypotheses.
-/

open FVM.Memory.Binding FVM.Memory.WeakModels

namespace FVM.Tests.Memory.Binding.LogicRacePo

open FVM FVM.SemM FVM.Memory FVM.Concurrency FVM.Tests.Core.Memory.Toy MemModel MProp
open FVM.Tests.Concurrency.Pool.Toy (mem₀ acc)
open FVM.Tests.Concurrency.PoolLogic.Logic (L MP SA)
open FVM.Tests.Concurrency.PoolLogic.SyncRule (SG)
open FVM.Tests.Memory.Binding.LogicRace (Pl Acc)
open FVM.Tests.Memory.Binding.SyncHandoff (K step prog spec k₀ start_inv Sh gd guarded noReuse
  step_keepsLen)
open Graph

/-! ## Plain accesses only -/

/-- **No access in the plain mode is atomic.** -/
theorem acc_not_atomic (w : Acc) : w.isAtomic = false := by
  cases w <;> rfl

/-- **The handoff makes no atomic access**: its one mode is plain. -/
theorem atomIn : PSpec.AtomInK spec fun _ _ => False := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ w _ _ _ hat
  rw [acc_not_atomic] at hat
  cases hat

/-! ## The handoff through the link -/

/-- **The handoff's graphs are race-free by program order**: every graph whose events are a run's
labelled events (`SyncPSpec.poOrdered_graph`, from the guard discipline, no atomic access, the
start's invariant and no reuse). No hypothesis on reads-from. -/
theorem handoff_poOrdered {O : Type} (po : POrc) {Lf : List (Ev Nat Acc)}
    {kf : Cfg TM TM Nat K Nat} (hr : Reach prog po k₀ Lf kf) (obs : Nat → Option O) {n : Nat}
    (hn : ∀ e ∈ Lf, e.1.enc < n) {G : Graph Pl (Nat × Nat) Nat O}
    (hthr : G.thr = (List.range n).map (labsOf obs Lf)) : G.PoOrdered :=
  SyncPSpec.poOrdered_graph spec guarded atomIn (start_inv po) (noReuse po) hr obs hn hthr

/-- **On the handoff's graphs a model with SC per location accepts, communication runs along
program order** (`Graph.CommPo.of_locCat`): in particular a coherence edge between main's write of
the cell and `B`'s is a program-order edge. -/
theorem handoff_commPo {O : Type} (po : POrc) {Lf : List (Ev Nat Acc)}
    {kf : Cfg TM TM Nat K Nat} (hr : Reach prog po k₀ Lf kf) (obs : Nat → Option O) {n : Nat}
    (hn : ∀ e ∈ Lf, e.1.enc < n) {G : Graph Pl (Nat × Nat) Nat O}
    (hthr : G.thr = (List.range n).map (labsOf obs Lf)) (hW : G.Wf) {src : Sourceless}
    (hc : (Coh.locCat : Cat Pl (Nat × Nat) Nat O).cons src G) : G.CommPo :=
  CommPo.of_locCat hW hc (handoff_poOrdered po hr obs hn hthr)

/-- RC11, over either release sequence, keeps communication along program order on the handoff's
graphs it accepts (`Graph.CommPo.of_rc11`). -/
example {O : Type} (po : POrc) {Lf : List (Ev Nat Acc)} {kf : Cfg TM TM Nat K Nat}
    (hr : Reach prog po k₀ Lf kf) (obs : Nat → Option O) {n : Nat} (hn : ∀ e ∈ Lf, e.1.enc < n)
    {G : Graph Pl (Nat × Nat) Nat O} (hthr : G.thr = (List.range n).map (labsOf obs Lf))
    (hW : G.Wf) {rs : RE Pl (Nat × Nat) Nat O} {src : Sourceless}
    (hc : (RC11.cat rs : Cat Pl (Nat × Nat) Nat O).cons src G) : G.CommPo :=
  CommPo.of_rc11 hW hc (handoff_poOrdered po hr obs hn hthr)

/-- So does SC (`Graph.CommPo.of_sc`). -/
example {O : Type} (po : POrc) {Lf : List (Ev Nat Acc)} {kf : Cfg TM TM Nat K Nat}
    (hr : Reach prog po k₀ Lf kf) (obs : Nat → Option O) {n : Nat} (hn : ∀ e ∈ Lf, e.1.enc < n)
    {G : Graph Pl (Nat × Nat) Nat O} (hthr : G.thr = (List.range n).map (labsOf obs Lf))
    (hW : G.Wf) {src : Sourceless} (hc : (SC.cat : Cat Pl (Nat × Nat) Nat O).cons src G) :
    G.CommPo :=
  CommPo.of_sc hW hc (handoff_poOrdered po hr obs hn hthr)

/-! ## A read before each write -/

namespace Rd

/-- The read and the write of cell `y` from `m` to `m'`, when it exists in both and its value
changed: a read of the old value, then a write of the new. -/
def chg (m m' : TM) (y : Nat × Nat) : List Acc :=
  match TM.cell m y, TM.cell m' y with
  | some u, some v => if v = u then [] else [.read y u .plain, .write y v .plain]
  | _, _ => []

/-- **The accesses a step logs**: for each cell of block 0 whose value it changed, a plain read of
the old value, then a plain write of the new. -/
def extRW (m m' : TM) : List Acc := [(0, 0), (0, 1), (0, 2), (0, 3)].flatMap (chg m m')

/-- A logged access is the read of the old value or the write of the new of a cell of block 0
whose value changed. -/
theorem mem_extRW {m m' : TM} {w : Acc} (h : w ∈ extRW m m') :
    ∃ y u v, y.1 = 0 ∧ TM.cell m y = some u ∧ TM.cell m' y = some v ∧ v ≠ u ∧
      (w = .read y u .plain ∨ w = .write y v .plain) := by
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
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      exact ⟨y, u, v, hy0, hu, hv, hne, hw⟩
  · simp at hw

/-- **A logged access is allowed by a step's pre parts**: it reads or writes a cell the step
changed, which the parts `r = as ⊎ a` hold in full (`changed_full`), and that cell is in block 0. -/
theorem logged_allowed {α : Type} {x : SemM TErr TM Nat α} {S : TM → MP} {P : SA} {Q : α → SA}
    {QE : SEAssn Nat (Nat × Nat) Nat Nat TErr TM Nat} {D : DivPost Nat}
    (ht : LTriple L x (withS L S P) Q QE D) {o : Orc} {s : TM} {h : List Nat}
    {as a r : Res Nat (Nat × Nat) Nat Nat} (hwf : Wf s) (hin : ViewPart r s)
    (hasr : Res.Join as a r) (hS : S s as) (hP : P o s h a) {l : List Nat} {res : Except TErr α}
    {s' : TM} (hrun : x.run o s = .ret l (res, s')) {w : Acc} (hw : w ∈ extRW s s') :
    Allows r w ∧ ∃ y, w.cell? = some y ∧ y.1 = 0 := by
  obtain ⟨y, u, v, hy0, hu, hv, hne, hw'⟩ := mem_extRW hw
  obtain ⟨F, hF⟩ := hin
  have hfull : Full (r.cells y) := changed_full ht hwf hasr hF hS hP hrun (y := y) (v := u) hu
    (by show TM.cell s' y ≠ some u; rw [hv]; exact fun e => hne (Option.some.inj e))
  obtain ⟨z, hz⟩ := hfull
  rcases hw' with rfl | rfl
  · refine ⟨fun y' hy' => ?_, y, rfl, hy0⟩
    simp only [Access.cell?, Option.some.injEq] at hy'
    subst hy'
    exact ⟨by rw [hz]; rfl, fun _ => ⟨z, hz⟩⟩
  · refine ⟨fun y' hy' => ?_, y, rfl, hy0⟩
    simp only [Access.cell?, Option.some.injEq] at hy'
    subst hy'
    exact ⟨by rw [hz]; rfl, fun _ => ⟨z, hz⟩⟩

/-- **The handoff, logging a read before each write** to block 0: the same lens and steps. -/
def prog : Prog TM TM TErr Nat K Nat Acc :=
  { L := L, step, ext := extRW, kind := TErr.kind }

/-- **The handoff's specification for the program with reads**: the handoff's, field by field (no
field reads the hook). -/
def spec : SyncPSpec prog Unit where
  S := SyncHandoff.spec.S
  Inv := SyncHandoff.spec.Inv
  Post := SyncHandoff.spec.Post
  Wt := SyncHandoff.spec.Wt
  QE := SyncHandoff.spec.QE
  D := SyncHandoff.spec.D
  G := SyncHandoff.spec.G
  triple := SyncHandoff.spec.triple
  guar := SyncHandoff.spec.guar
  stable := SyncHandoff.spec.stable
  join := SyncHandoff.spec.join
  wake := SyncHandoff.spec.wake
  ends := SyncHandoff.spec.ends
  ob := SyncHandoff.spec.ob

/-- The invariant at the start: the handoff's. -/
theorem start_inv (po : POrc) : PInv spec po ((SG K).start ()) k₀ :=
  SyncHandoff.start_inv po

/-- **The guard discipline for the program with reads**, with no shared resource: every logged
access is a plain read or write of a cell of block 0, outside `Sh`, allowed by the thread's part
(`logged_allowed`), and no logged access touches the guard (1,0). -/
theorem guarded : spec.GuardedK Sh gd where
  acc := by
    rintro i x v c o s h as a ⟨hwf, ⟨r, hasr, hin⟩, hS, hI, -⟩ l res s' hrun w hw y hy
    have has : as = Res.emp := hS
    subst has
    obtain rfl : r = a := Res.Join.emp_left_iff.1 hasr
    obtain ⟨hal, y', hy', hy0⟩ :=
      logged_allowed (spec.triple i x v c) (s := s) hwf hin hasr hS hI hrun hw
    rw [hy] at hy'
    cases hy'
    exact ⟨fun hSh => absurd hy0 hSh, fun _ => hal⟩
  gsh _ _ := by show (1 : Nat) ≠ 0; decide
  upd := by
    rintro i x v c o s h as a ⟨hwf, ⟨r, hasr, hin⟩, hS, hI, -⟩ l res s' hrun w hw y - hy -
    obtain ⟨-, y', hy', hy0⟩ :=
      logged_allowed (spec.triple i x v c) (s := s) hwf hin hasr hS hI hrun hw
    rw [hy] at hy'
    cases hy'
    exact absurd hy0 (by simp [gd])
  take := fun _ _ _ _ _ _ _ _ _ hpre _ _ _ _ _ _ hS' _ y _ _ hle hlt => by
    have h1 : _ = Res.emp := hpre.2.2.1
    have h2 : _ = Res.emp := hS'
    subst h1 h2
    simp only [pm_emp] at hle
    grind
  dep := fun _ _ _ _ _ _ _ as _ _ _ _ _ _ _ _ hS' _ y _ _ _ hlt => by
    have h2 : _ = Res.emp := hS'
    subst h2
    have := pm_nonneg as y
    simp only [pm_emp] at hlt
    grind

/-- **The program with reads makes no atomic access.** -/
theorem atomIn : PSpec.AtomInK spec fun _ _ => False := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ w _ _ _ hat
  rw [acc_not_atomic] at hat
  cases hat

/-- **No move creates a cell**: a step keeps the blocks, a join, a wake-up or a barrier move keeps
the memory. -/
theorem no_create {po : POrc} {k k' : Cfg TM TM Nat K Nat} {i : Tid} {l' : List (Ev Nat Acc)}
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

/-- **No reuse**: no move of the program creates a cell, so none reuses one. -/
theorem noReuse (po : POrc) : NoReuse prog po k₀ := by
  intro _ k i l' k' _ hs y hy hy'
  rw [no_create hs hy] at hy'
  cases hy'

/-- Two graphs with the same threads have the same program order: it reads the labels only. -/
theorem po_eq_of_thr {O : Type} {G H : Graph Pl (Nat × Nat) Nat O} (h : G.thr = H.thr) :
    G.po = H.po := by
  obtain ⟨thr, rf, co⟩ := G
  obtain ⟨thr', rf', co'⟩ := H
  cases h
  rfl

/-- **A graph of a run's log has acyclic program order**: it is the program order of the pool's
graph of the run (`poolRunGraph_po_acyclic`), from the start's configuration. -/
theorem po_acyclic {O : Type} {po : POrc} {Lf : List (Ev Nat Acc)} {kf : Cfg TM TM Nat K Nat}
    (hr : Reach prog po k₀ Lf kf) (obs : Nat → Option O) {n : Nat} (hn : ∀ e ∈ Lf, e.1.enc < n)
    {G : Graph Pl (Nat × Nat) Nat O} (hthr : G.thr = (List.range n).map (labsOf obs Lf)) :
    Acyclic G.po := by
  have h0 := Cfg.init_shapeInv (R := Nat) (E := Nat) (M := Acc) mem₀ mem₀ K.m0
  have hac := FVM.Concurrency.poolRunGraph_po_acyclic obs (fun _ => (none : Option Nat))
    (fun _ => none) ((hr.toPostUB (ε := TErr) (u := .stop)).shape h0).2
    (hr.slotsFirst h0 (Cfg.init_objsOk _ _ _)) (fun q hq => by
      obtain ⟨e, he, hq⟩ := List.mem_filterMap.mp hq
      obtain ⟨lb, -, rfl⟩ := Option.map_eq_some_iff.mp hq
      obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
      exact hn e' he')
  rw [po_eq_of_thr (H := poolRunGraph obs (fun _ => (none : Option Nat)) (fun _ => none) Lf n)
    (by
      rw [hthr]
      simp only [poolRunGraph, poolGraph, LabRun.graph]
      congr 1
      funext t
      exact (labelRun_proj_numLog obs Lf t).symm)]
  exact hac

/-- **One source per read in the handoff with reads**: for every oracle and run, every well-formed
graph whose events are the run's labelled events and that a model with SC per location accepts is
race-free by program order (`SyncPSpec.poOrdered_graph`), has communication along it
(`Graph.CommPo.of_locCat`), and each read reads the latest write to its location before it in
program order (`Graph.CommPo.rf_latest`), a read with no source having no write to its location
before it (`Graph.CommPo.rf_none_latest`). So `B`'s read of the cell, after its leave of the phase
main arrived at after its write, reads main's write or a later one before it. -/
theorem one_source {O : Type} (po : POrc) {Lf : List (Ev Nat Acc)} {kf : Cfg TM TM Nat K Nat}
    (hr : Reach prog po k₀ Lf kf) (obs : Nat → Option O) {n : Nat} (hn : ∀ e ∈ Lf, e.1.enc < n)
    {G : Graph Pl (Nat × Nat) Nat O} (hthr : G.thr = (List.range n).map (labsOf obs Lf))
    (hW : G.Wf) {src : Sourceless} (hc : (Coh.locCat : Cat Pl (Nat × Nat) Nat O).cons src G) :
    G.PoOrdered ∧ G.CommPo ∧
      (∀ r w, G.rf r = some w → G.po w r ∧
        ∀ w', G.isW w' → G.sameLoc w' r → G.po w' r → w' = w ∨ G.po w' w) ∧
      (∀ r, G.isR r → G.rf r = none → ∀ w, G.isW w → G.sameLoc r w → ¬ G.po w r) := by
  have hpo : G.PoOrdered :=
    SyncPSpec.poOrdered_graph spec guarded atomIn (start_inv po) (noReuse po) hr obs hn hthr
  have hcp : G.CommPo := CommPo.of_locCat hW hc hpo
  have hpoA := po_acyclic hr obs hn hthr
  exact ⟨hpo, hcp, fun _ _ h => hcp.rf_latest hW hpoA h,
    fun _ hr' h => hcp.rf_none_latest hpoA hr' h⟩

/-! ## One run, computed -/

/-- The schedule that always runs the first ready thread. -/
def po₀ : POrc := ⟨fun _ => Orc.zero, fun _ => 0⟩

/-- Whether the run under `po₀` stops, within 30 pool steps, with no thread ready. -/
def stops : Bool := match runN prog po₀ 30 (0, k₀) with
  | .ret _ (.inr (.ok (), _)) => true
  | _ => false

/-- The run's log. -/
def Lf : List (Ev Nat Acc) := match runN prog po₀ 30 (0, k₀) with
  | .ret l _ => l
  | _ => []

/-- The run is one of the program's (`runN_sound`, the run's end decided by the kernel). -/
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

/-- The run's threads: main is `0`, the barrier `1` (no event of its own), `B` is `2`. -/
theorem enc_lt : ∀ e ∈ Lf, e.1.enc < 3 := by decide +kernel

/-- Main spawns `B`, reads the cell's start value `0`, writes `1`, arrives and leaves the phase;
`B` arrives, leaves, reads `1` and writes `2`. -/
theorem threads : (List.range 3).map (labsOf obs Lf) =
    [[.spawn 2, .rd .plain (0, 0) 0, .wr .plain (0, 0) 1, .arrive 1 0, .leave 1 0 (some 0)], [],
      [.arrive 1 0, .leave 1 0 (some 0), .rd .plain (0, 0) 1, .wr .plain (0, 0) 2]] :=
  by decide +kernel

open FVM.Concurrency.Check (mkG) in
/-- **The run's graph**: `B`'s read (`⟨2, 2⟩`) reads main's write (`⟨0, 2⟩`); main's read, of the
start's value, reads no write; main's write is coherence-before `B`'s (`⟨2, 3⟩`). -/
abbrev G : Graph Pl (Nat × Nat) Nat Empty :=
  mkG ((List.range 3).map (labsOf obs Lf)) [(⟨2, 2⟩, ⟨0, 2⟩)] [(⟨0, 2⟩, ⟨2, 3⟩)]

open FVM.Concurrency.Check (wfB_iff) in
theorem G_wf : G.Wf := wfB_iff.mp (by decide +kernel)

open FVM.Concurrency.Check (cons_of_check) in
/-- **A model with SC per location accepts the run's graph**, the start's value read by no write. -/
theorem G_loc : (Coh.locCat : Cat Pl (Nat × Nat) Nat Empty).cons .anyValue G :=
  cons_of_check (by decide +kernel) (by decide +kernel)

/-- Two graphs with the same threads have one shape and the same reads: both read the labels
only. -/
theorem sameShape_of_thr {O : Type} {G H : Graph Pl (Nat × Nat) Nat O} (h : G.thr = H.thr) :
    G.SameShape H ∧ ∀ e, G.isR e ↔ H.isR e := by
  obtain ⟨thr, rf, co⟩ := G
  obtain ⟨thr', rf', co'⟩ := H
  cases h
  exact ⟨⟨fun _ _ => Iff.rfl, fun _ => Iff.rfl, fun _ => rfl⟩, fun _ => Iff.rfl⟩

/-- **`B`'s read has main's write as its source, and no other**: in every well-formed graph of the
run that a model with SC per location accepts, at any rule for reads of no write. The run's graph
`G` is one (`G_wf`, `G_loc`); both have communication along program order (`one_source`) and one
shape, so they give each read the same source (`Graph.rf_eq_of_shape`). -/
theorem B_reads_main {src : Sourceless} {H : Graph Pl (Nat × Nat) Nat Empty}
    (hthr : H.thr = (List.range 3).map (labsOf obs Lf)) (hW : H.Wf)
    (hc : (Coh.locCat : Cat Pl (Nat × Nat) Nat Empty).cons src H) :
    H.rf ⟨2, 2⟩ = some ⟨0, 2⟩ := by
  obtain ⟨kf, hr⟩ := reach
  have hG := one_source po₀ hr obs enc_lt (G := G) rfl G_wf G_loc
  have hH := one_source po₀ hr obs enc_lt hthr hW hc
  obtain ⟨hs, hR⟩ := sameShape_of_thr (G := G) (H := H) hthr.symm
  rw [← rf_eq_of_shape G_wf hG.2.1 hW hH.2.1 hs hR (po_acyclic hr obs enc_lt rfl) ⟨2, 2⟩]
  rfl

/-! ## The SC-graph forms -/

/-- **The SC graphs the handoff with reads realizes are race-free by program order**
(`SyncPSpec.scPoOrdered`), with the program's hypotheses discharged; the realization of the SC
graphs of `P` by the program's runs is left as a hypothesis. -/
example {O : Type} (obs : Nat → Option O)
    {P : (Eid → Option (Lab Pl (Nat × Nat) Nat O)) → Prop} {src : Sourceless}
    (hreal : ∀ H : Graph Pl (Nat × Nat) Nat O, P H.lab → H.Wf →
      (SC.cat : Cat Pl (Nat × Nat) Nat O).cons src H → Realizes prog k₀ obs H) :
    ∀ H : Graph Pl (Nat × Nat) Nat O, P H.lab → H.Wf →
      (SC.cat : Cat Pl (Nat × Nat) Nat O).cons src H → H.PoOrdered :=
  SyncPSpec.scPoOrdered spec guarded atomIn (fun po => ⟨_, start_inv po⟩) noReuse obs hreal

/-- **DRF-SC by program order for the handoff with reads** (`SyncPSpec.drfSc_of_shape`): for a
binding whose logs' SC graphs the program's runs realize (`hreal`), whose model gives
communication along program order (`hgr`) and whose consistent logs have the shape of an SC graph
of the logs (`hshape`), every consistent log's graph is race-free by program order, has
communication along it, and is SC. -/
example {O : Type} (obs : Nat → Option O) {Q : Type → Type} {Err' E' : Type}
    {b : Binding Q Err' E' Pl (Nat × Nat) Nat O}
    {Logs : List (Ev E' (Access (Nat × Nat) Nat b.AMd)) → Prop} {src : Sourceless}
    {c : Cat Pl (Nat × Nat) Nat O}
    (hreal : ∀ H : Graph Pl (Nat × Nat) Nat O, b.LogLabs Logs H.lab → H.Wf →
      (SC.cat : Cat Pl (Nat × Nat) Nat O).cons src H → Realizes prog k₀ obs H)
    (hgr : ∀ L, Logs L → b.WCons L → c.cons src (b.graph L) ∧
      Acyclic (Rel.union (b.graph L).po (b.graph L).cau) ∧
      ((b.graph L).PoOrdered → (b.graph L).CommPo))
    (hshape : ∀ L, Logs L → b.WCons L → ∃ H : Graph Pl (Nat × Nat) Nat O, b.LogLabs Logs H.lab ∧
      H.Wf ∧ (SC.cat : Cat Pl (Nat × Nat) Nat O).cons src H ∧ H.SameShape (b.graph L)) :
    ∀ L, Logs L → b.WCons L → (b.graph L).PoOrdered ∧ (b.graph L).CommPo ∧
      (SC.cat : Cat Pl (Nat × Nat) Nat O).cons src (b.graph L) :=
  SyncPSpec.drfSc_of_shape spec guarded atomIn (fun po => ⟨_, start_inv po⟩) noReuse obs hreal hgr
    hshape

end Rd

end FVM.Tests.Memory.Binding.LogicRacePo
