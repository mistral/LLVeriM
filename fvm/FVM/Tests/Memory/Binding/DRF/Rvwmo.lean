import FVM.Libraries.Memory.Binding.DRF.Rvwmo
import FVM.Tests.Concurrency.Model.Check
import FVM.Tests.Memory.WeakModels.Rvwmo.PorfAcyclic
import FVM.Tests.Memory.Binding.DRF.Lift

/-!
# Tests of `FVM.Libraries.Memory.Binding.DRF.Rvwmo`: DRF-SC for RVWMO on litmus graphs

**Message passing through a releasing write and an acquiring read is SC by the theorem**
(`mpG_sc`): in the run where the flag read reads the releasing write and the data read reads the
data write (`mpG`), the graph is RVWMO-consistent (`mpG_rv`), its program order is acyclic
(`mpG_po`), and the measure orders every two conflicting accesses (`mpG_raceFree`). The flag's
accesses are not sequentially consistent, so they do not act together: the synchronisation edge
between them orders them, and, with program order, the data write before the data read. Only that
run is race-free: in the run where the flag read reads `0`, before the releasing write, nothing
orders the two flag accesses (`mp0G_racy`), so synchronisation through release and acquire
accesses that are not sequentially consistent leaves the program racy. With sequentially
consistent flags (a releasing
read-modify-write and an acquiring exclusive read), that run is race-free through `together` alone,
and SC (`mp0S_sc`).

**The measure leaves racy what RVWMO allows and SC forbids**, as graph-level DRF-SC needs:
* **store buffering** (`Lift.sbG`) is racy (`sbG_racy`): a write and a read of one location in
  two threads, neither synchronising. A measure that contains coherence leaves it race-free
  (`Lift.not_graphDrfSc_com`).
* **load buffering** (`lbG`) is racy (`lbG_racy`): a read and a write of one location in two
  threads. RVWMO's own order `(ppo ∪ rfe)⁺` leaves it race-free (`Lift.not_graphDrfSc_rvHb`).

Zalasr's store-release and load-acquire act together, as sequentially consistent accesses; herd's
reading of `sw.rl` and `lw.aq` does not (two `example`s).

**Acting together only when sequentially consistent is needed** (`not_graphDrfSc_ann`): store
buffering whose writes release and whose reads acquire, none of them sequentially consistent (herd's
reading of `sw.rl` and `lw.aq`), is
RVWMO-consistent (`sbRAG_rv`) and not SC; a measure under which every two annotated accesses act
together leaves it race-free, so graph-level DRF-SC fails under it.

**Acyclic program order is needed** (`not_graphDrfSc_cyclicPo`): in a graph whose two threads
spawn each other (`spawnG`), program order has a cycle (`spawnG_cycle`) that no axiom of RVWMO
excludes (`spawnG_rv`); the graph has no access, so no race under any measure
(`spawnG_raceFree`), and is not SC (`spawnG_not_sc`). Without the hypothesis, graph-level DRF-SC
fails.

`Rvwmo.graphDrfSc` applies at the modes of the RVWMO tests (an `example`).

**Programs: load buffering through a control dependency.** `lbProg wm` is
`x = 0; r = x; if r = 1 then y = 1 ‖ y = 0; r = y; if r = 1 then x = 1`, every read receptive, each
write in mode `wm`. Its SC graphs are race-free whatever `wm` (`lb_scRaceFree`): a write after a
read needs the read to have read `1` from the other thread's write, a `po ∪ rf` cycle
(`lb_noW_sc`), so each location is accessed by one thread.
* **Uncited** (`lbcProg`, a binding whose modes do not cite control dependencies): RVWMO accepts
  the graph where both reads read `1` (`lbcG_rv`), racy (`lbcG_racy`) and not SC. So the program
  has no race witness (`lbc_not_raceWitness`), program-level DRF-SC fails under such a binding
  (`not_drf_sc_uncited`), and the prefix route gives RVWMO no race witness, whichever reads it may
  revalue (`not_prefixWitness`; the route fails on plain load buffering already, `lbG`). No RISC-V
  program has that graph: every branch on a loaded value is a syntactic control dependency.
* **Cited** (`lbdProg`, as RISC-V's are): `ppo` rule 11 forbids that graph (`lbcGD_not_rv`) and
  every graph of the program RVWMO accepts writes nothing after its reads (`lbd_noW`), so none is
  racy, H2 holds (`lbd_witness`) and the lift gives DRF-SC (`lbd_drf_sc`). For one program that is
  no more than `Rvwmo.graphDrfSc`: H2 there is the race-freedom half of the conclusion.
-/

open FVM.Memory.Binding FVM.Memory.WeakModels

open FVM.Concurrency.Check (holds_of_check not_holds_of_check)

namespace FVM.Tests.Memory.Binding.DRF.Rvwmo

open FVM.Concurrency Graph RE FVM.Tests.Memory.WeakModels.Rvwmo FVM.Tests.Concurrency.Model
open FVM.Concurrency.Check

/-! ## Edges and races, decided -/

theorem edge {G : Graph RvMd Nat Nat Empty} (r : RE RvMd Nat Nat Empty) (a b : Eid)
    (h : ¬ (Ax.empty (inter r (stat fun x _ y _ => decide (x = a ∧ y = b)))).holds G) :
    r.den G a b := by
  simp only [Ax.holds] at h
  obtain ⟨x, hx⟩ := Classical.not_forall.mp h
  obtain ⟨y, hy⟩ := Classical.not_forall.mp hx
  obtain ⟨hxy, la, lb, -, -, hd⟩ := Classical.not_not.mp hy
  simp only [decide_eq_true_eq] at hd
  obtain ⟨rfl, rfl⟩ := hd
  exact hxy

theorem not_edge {G : Graph RvMd Nat Nat Empty} (r : RE RvMd Nat Nat Empty) {a b : Eid}
    (h : (Ax.empty (inter r (stat fun x _ y _ => decide (x = a ∧ y = b)))).holds G)
    (ha : G.mem a) (hb : G.mem b) : ¬ r.den G a b := by
  intro hr
  obtain ⟨la, hla⟩ := Option.isSome_iff_exists.mp ha
  obtain ⟨lb, hlb⟩ := Option.isSome_iff_exists.mp hb
  exact h a b ⟨hr, la, lb, hla, hlb, by simp⟩

/-- the conflicting pairs (distinct, one location, a write among them) that do not act together
by `tog` and that `L` orders in neither direction -/
def unordered (tog : RL → RL → Bool) (L : List (Eid × Eid)) : RE RvMd Nat Nat Empty :=
  stat fun x la y lb => decide (x ≠ y) && la.loc?.isSome && decide (la.loc? = lb.loc?) &&
    (la.isW || lb.isW) && !tog la lb && !(decide ((x, y) ∈ L) || decide ((y, x) ∈ L))

/-- no race under `r`: the pairs `L` are ordered by `r.hb`, and every other conflicting pair acts
together by `tog`, which acts together only where `r` does (`fun _ _ => false` for any rule) -/
theorem raceFree_of_pairs {G : Graph RvMd Nat Nat Empty} {r : RaceRule RvMd Nat Nat Empty}
    (tog : RL → RL → Bool) (htog : ∀ t la t' lb, tog la lb = true → r.together t la t' lb = true)
    (L : List (Eid × Eid)) (hL : ∀ p ∈ L, r.hb G p.1 p.2)
    (hu : (Ax.empty (unordered tog L)).holds G) : G.RaceFreeR r := by
  rintro a b ⟨hne, ⟨x, hxa, hxb⟩, hw, ⟨la, lb, hla, hlb, ht⟩, hab, hba⟩
  have ht' : tog la lb = false := by
    cases h : tog la lb
    · rfl
    · rw [htog _ _ _ _ h] at ht; cases ht
  have hxa' : la.loc? = some x := by simpa [Graph.loc?, hla] using hxa
  have hxb' : lb.loc? = some x := by simpa [Graph.loc?, hlb] using hxb
  have hw' : la.isW = true ∨ lb.isW = true := by
    rcases hw with ⟨l, hl, hl'⟩ | ⟨l, hl, hl'⟩
    · rw [hla] at hl; cases hl; exact .inl hl'
    · rw [hlb] at hl; cases hl; exact .inr hl'
  by_cases h1 : (a, b) ∈ L
  · exact hab (hL _ h1)
  by_cases h2 : (b, a) ∈ L
  · exact hba (hL _ h2)
  refine hu a b ⟨la, lb, hla, hlb, ?_⟩
  rcases hw' with h | h <;> simp [hne, hxa', hxb', h1, h2, h, ht']

/-- the measure's program-order edges, decided -/
theorem po_drfHb {G : Graph RvMd Nat Nat Empty} {a b : Eid}
    (h : ¬ (Ax.empty (inter po (stat fun x _ y _ => decide (x = a ∧ y = b))) :
      Ax RvMd Nat Nat Empty).holds G) :
    (Rvwmo.drfHb : RE RvMd Nat Nat Empty).den G a b :=
  .single (.inl (edge po a b h))

/-! ## Message passing through release and acquire -/

/-- message passing whose flag `y` is written by a releasing write and read by an acquiring read,
neither sequentially consistent; the data read reads `x = 1` -/
def mpRA : KThr := [rinit 2, [.wr .plain 0 1, .wr (.acc false true) 1 1],
  [.rd (.acc true false) 1 1, .rd .plain 0 1]]
def mpRf : List (Eid × Eid) := [(⟨2, 0⟩, ⟨1, 1⟩), (⟨2, 1⟩, ⟨1, 0⟩)]
def mpCo : List (Eid × Eid) := [(⟨0, 0⟩, ⟨1, 0⟩), (⟨0, 1⟩, ⟨1, 1⟩)]
/-- the flag read reads the releasing write, the data read the data write -/
abbrev mpG : Graph RvMd Nat Nat Empty := mkG (annot mpRA) mpRf mpCo

theorem mpG_wf : mpG.Wf := wfB_iff.mp (by decide +kernel)

theorem mpG_rv : rv.cons .forbidden mpG := cons_of_check (by decide +kernel) (by decide +kernel)

theorem mpG_po : Acyclic mpG.po := by
  have h : (Ax.acyclic po : Ax RvMd Nat Nat Empty).holds mpG :=
    holds_of_check (by decide +kernel) (by decide +kernel)
  simpa only [Ax.holds, den_po] using h

/-- the ordered pairs of `mpG` that the measure relates: the initial writes before the threads,
by program order; the releasing write before the acquiring read, by synchronisation; the data
write before the data read, through both -/
def mpHb : List (Eid × Eid) :=
  [(⟨0, 0⟩, ⟨1, 0⟩), (⟨0, 0⟩, ⟨2, 1⟩), (⟨0, 1⟩, ⟨1, 1⟩), (⟨0, 1⟩, ⟨2, 0⟩), (⟨1, 1⟩, ⟨2, 0⟩),
    (⟨1, 0⟩, ⟨2, 1⟩)]

theorem mpHb_hb : ∀ p ∈ mpHb, (RaceRule.rvwmo : RaceRule RvMd Nat Nat Empty).hb mpG p.1 p.2 := by
  have e1 := po_drfHb (G := mpG) (a := ⟨0, 0⟩) (b := ⟨1, 0⟩)
    (not_holds_of_check (by decide +kernel) (by decide +kernel))
  have e2 := po_drfHb (G := mpG) (a := ⟨0, 0⟩) (b := ⟨2, 1⟩)
    (not_holds_of_check (by decide +kernel) (by decide +kernel))
  have e3 := po_drfHb (G := mpG) (a := ⟨0, 1⟩) (b := ⟨1, 1⟩)
    (not_holds_of_check (by decide +kernel) (by decide +kernel))
  have e4 := po_drfHb (G := mpG) (a := ⟨0, 1⟩) (b := ⟨2, 0⟩)
    (not_holds_of_check (by decide +kernel) (by decide +kernel))
  have e5 := po_drfHb (G := mpG) (a := ⟨1, 0⟩) (b := ⟨1, 1⟩)
    (not_holds_of_check (by decide +kernel) (by decide +kernel))
  have e6 := po_drfHb (G := mpG) (a := ⟨2, 0⟩) (b := ⟨2, 1⟩)
    (not_holds_of_check (by decide +kernel) (by decide +kernel))
  have s : (Rvwmo.drfHb : RE RvMd Nat Nat Empty).den mpG ⟨1, 1⟩ ⟨2, 0⟩ :=
    .single (.inr (edge Rvwmo.sw _ _ (not_holds_of_check (by decide +kernel) (by decide +kernel))))
  intro p hp
  simp only [mpHb, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · exact e1
  · exact e2
  · exact e3
  · exact e4
  · exact s
  · exact (e5.trans s).trans e6

/-- **The run of message passing where the flag read reads the releasing write is race-free under
the measure**: every two conflicting accesses are ordered by program order, synchronisation, or
both. The other run is racy (`mp0G_racy`). -/
theorem mpG_raceFree : mpG.RaceFreeR RaceRule.rvwmo :=
  raceFree_of_pairs (fun _ _ => false) (fun _ _ _ _ h => nomatch h) mpHb mpHb_hb
    (holds_of_check (by decide +kernel) (by decide +kernel))

/-- **DRF-SC applies to message passing through release and acquire**: RVWMO-consistent, with
acyclic program order and no race under the measure, the graph is SC. -/
theorem mpG_sc : (SC.cat : Cat RvMd Nat Nat Empty).cons .forbidden mpG :=
  Rvwmo.sc_of_raceFree mpG_wf mpG_rv mpG_po mpG_raceFree

/-- message passing's run where the acquiring flag read reads `y = 0`, before the releasing write -/
def mp0RA : KThr := [rinit 2, [.wr .plain 0 1, .wr (.acc false true) 1 1],
  [.rd (.acc true false) 1 0]]
def mp0Rf : List (Eid × Eid) := [(⟨2, 0⟩, ⟨0, 1⟩)]
def mp0Co : List (Eid × Eid) := [(⟨0, 0⟩, ⟨1, 0⟩), (⟨0, 1⟩, ⟨1, 1⟩)]
abbrev mp0G : Graph RvMd Nat Nat Empty := mkG (annot mp0RA) mp0Rf mp0Co

theorem mp0G_wf : mp0G.Wf := wfB_iff.mp (by decide +kernel)

theorem mp0G_rv : rv.cons .forbidden mp0G := cons_of_check (by decide +kernel) (by decide +kernel)

/-- **Synchronisation through release and acquire that are not sequentially consistent leaves the
program racy**: in the run where the flag read comes first, the releasing write and the acquiring
read of the flag race. -/
theorem mp0G_racy : ¬ mp0G.RaceFreeR RaceRule.rvwmo := fun hf => hf ⟨1, 1⟩ ⟨2, 0⟩
  ⟨by decide, ⟨1, rfl, rfl⟩, .inl ⟨_, rfl, rfl⟩, ⟨_, _, rfl, rfl, rfl⟩,
    not_edge Rvwmo.drfHb (holds_of_check (by decide +kernel) (by decide +kernel)) rfl rfl,
    not_edge Rvwmo.drfHb (holds_of_check (by decide +kernel) (by decide +kernel)) rfl rfl⟩

/-- the same run with sequentially consistent flags: a releasing read-modify-write, an acquiring
exclusive read -/
def mp0SK : KThr := [rinit 2, [.wr .plain 0 1, .upd (.amo false true) 1 0 1],
  [.rd (.lr true false) 1 0]]
def mp0SRf : List (Eid × Eid) := [(⟨1, 1⟩, ⟨0, 1⟩), (⟨2, 0⟩, ⟨0, 1⟩)]
abbrev mp0S : Graph RvMd Nat Nat Empty := mkG (annot mp0SK) mp0SRf mp0Co

theorem mp0S_wf : mp0S.Wf := wfB_iff.mp (by decide +kernel)

theorem mp0S_rv : rv.cons .forbidden mp0S := cons_of_check (by decide +kernel) (by decide +kernel)

theorem mp0S_po : Acyclic mp0S.po := by
  have h : (Ax.acyclic po : Ax RvMd Nat Nat Empty).holds mp0S :=
    holds_of_check (by decide +kernel) (by decide +kernel)
  simpa only [Ax.holds, den_po] using h

/-- the pairs of `mp0S` that program order orders: the initial writes before the threads -/
def mp0SHb : List (Eid × Eid) := [(⟨0, 0⟩, ⟨1, 0⟩), (⟨0, 1⟩, ⟨1, 1⟩), (⟨0, 1⟩, ⟨2, 0⟩)]

/-- **Sequentially consistent flags act together**: the run is race-free, the flag accesses
unordered but acting together. -/
theorem mp0S_raceFree : mp0S.RaceFreeR RaceRule.rvwmo := by
  refine raceFree_of_pairs
    (fun l l' => (l.isMem && l.md ModeClass.sc) && (l'.isMem && l'.md ModeClass.sc))
    (fun _ _ _ _ h => h) mp0SHb ?_ (holds_of_check (by decide +kernel) (by decide +kernel))
  have e1 := po_drfHb (G := mp0S) (a := ⟨0, 0⟩) (b := ⟨1, 0⟩)
    (not_holds_of_check (by decide +kernel) (by decide +kernel))
  have e2 := po_drfHb (G := mp0S) (a := ⟨0, 1⟩) (b := ⟨1, 1⟩)
    (not_holds_of_check (by decide +kernel) (by decide +kernel))
  have e3 := po_drfHb (G := mp0S) (a := ⟨0, 1⟩) (b := ⟨2, 0⟩)
    (not_holds_of_check (by decide +kernel) (by decide +kernel))
  intro p hp
  simp only [mp0SHb, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact e1
  · exact e2
  · exact e3

/-- **DRF-SC through `together`**: with sequentially consistent flags, the run where the flag read
comes first is SC. -/
theorem mp0S_sc : (SC.cat : Cat RvMd Nat Nat Empty).cons .forbidden mp0S :=
  Rvwmo.sc_of_raceFree mp0S_wf mp0S_rv mp0S_po mp0S_raceFree

/-- Zalasr's store-release and load-acquire act together -/
example : (RaceRule.rvwmo : RaceRule RvMd Nat Nat Empty).together 1
    (.wr ⟨.lasr false true, [], none⟩ 1 1) 2 (.rd ⟨.lasr true false, [], none⟩ 1 0) = true := by
  decide

/-- herd's reading of `sw.rl` and `lw.aq` does not act together -/
example : (RaceRule.rvwmo : RaceRule RvMd Nat Nat Empty).together 1
    (.wr ⟨.acc false true, [], none⟩ 1 1) 2 (.rd ⟨.acc true false, [], none⟩ 1 0) = false := by
  decide

/-! ## Acting together only when sequentially consistent -/

/-- store buffering whose writes release and whose reads acquire, none sequentially consistent -/
def sbRA : KThr := [rinit 2, [.wr (.acc false true) 0 1, .rd (.acc true false) 1 0],
  [.wr (.acc false true) 1 1, .rd (.acc true false) 0 0]]
abbrev sbRAG : Graph RvMd Nat Nat Empty := mkG (annot sbRA) Lift.sbRf Lift.sbCo

theorem sbRAG_wf : sbRAG.Wf := wfB_iff.mp (by decide +kernel)

theorem sbRAG_rv : rv.cons .forbidden sbRAG := cons_of_check (by decide +kernel) (by decide +kernel)

theorem sbRAG_po : Acyclic sbRAG.po := by
  have h : (Ax.acyclic po : Ax RvMd Nat Nat Empty).holds sbRAG :=
    holds_of_check (by decide +kernel) (by decide +kernel)
  simpa only [Ax.holds, den_po] using h

theorem sbRAG_not_sc : ¬ (SC.cat : Cat RvMd Nat Nat Empty).cons .forbidden sbRAG := fun h =>
  not_holds_of_check (ax := .acyclic (union po com)) (by decide +kernel) (by decide +kernel)
    (h.2.2 _ (by simp [SC.cat]))

/-- the measure, every two annotated accesses acting together -/
def annRule : RaceRule RvMd Nat Nat Empty where
  hb := (Rvwmo.drfHb : RE RvMd Nat Nat Empty).den
  together _ l _ l' := (l.isMem && (l.md ModeClass.acq || l.md ModeClass.rel)) &&
    (l'.isMem && (l'.md ModeClass.acq || l'.md ModeClass.rel))
  read := .model
  err _ _ := none

/-- the pairs of `sbRAG` that program order orders: the initial writes before the threads -/
def sbRAHb : List (Eid × Eid) :=
  [(⟨0, 0⟩, ⟨1, 0⟩), (⟨0, 0⟩, ⟨2, 1⟩), (⟨0, 1⟩, ⟨2, 0⟩), (⟨0, 1⟩, ⟨1, 1⟩)]

theorem sbRAG_raceFree_ann : sbRAG.RaceFreeR annRule := by
  refine raceFree_of_pairs
    (fun l l' => (l.isMem && (l.md ModeClass.acq || l.md ModeClass.rel)) &&
      (l'.isMem && (l'.md ModeClass.acq || l'.md ModeClass.rel)))
    (fun _ _ _ _ h => h) sbRAHb ?_ (holds_of_check (by decide +kernel) (by decide +kernel))
  have e1 := po_drfHb (G := sbRAG) (a := ⟨0, 0⟩) (b := ⟨1, 0⟩)
    (not_holds_of_check (by decide +kernel) (by decide +kernel))
  have e2 := po_drfHb (G := sbRAG) (a := ⟨0, 0⟩) (b := ⟨2, 1⟩)
    (not_holds_of_check (by decide +kernel) (by decide +kernel))
  have e3 := po_drfHb (G := sbRAG) (a := ⟨0, 1⟩) (b := ⟨2, 0⟩)
    (not_holds_of_check (by decide +kernel) (by decide +kernel))
  have e4 := po_drfHb (G := sbRAG) (a := ⟨0, 1⟩) (b := ⟨1, 1⟩)
    (not_holds_of_check (by decide +kernel) (by decide +kernel))
  intro p hp
  simp only [sbRAHb, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact e1
  · exact e2
  · exact e3
  · exact e4

/-- **Two annotated accesses must not act together unless both are sequentially consistent**:
under a measure where they do, release/acquire store buffering is race-free, RVWMO-consistent and
not SC, so graph-level DRF-SC fails. -/
theorem not_graphDrfSc_ann :
    ¬ GraphDrfSc (fun G => Acyclic G.po ∧ rv.cons .forbidden G) annRule .forbidden := fun h =>
  sbRAG_not_sc (h sbRAG sbRAG_wf ⟨sbRAG_po, sbRAG_rv⟩ sbRAG_raceFree_ann)

/-! ## Store and load buffering are racy -/

/-- **Store buffering is racy under the measure**: thread `1`'s write of `x` and thread `2`'s read
of it, plain accesses of threads that never synchronise. A measure with coherence orders them
(`Lift.not_graphDrfSc_com`). -/
theorem sbG_racy : ¬ Lift.sbG.RaceFreeR RaceRule.rvwmo := fun hf => hf ⟨1, 0⟩ ⟨2, 1⟩
  ⟨by decide, ⟨0, rfl, rfl⟩, .inl ⟨_, rfl, rfl⟩, ⟨_, _, rfl, rfl, rfl⟩,
    not_edge Rvwmo.drfHb (holds_of_check (by decide +kernel) (by decide +kernel)) rfl rfl,
    not_edge Rvwmo.drfHb (holds_of_check (by decide +kernel) (by decide +kernel)) rfl rfl⟩

/-- **Load buffering is racy under the measure**: thread `1`'s read of `x` and thread `2`'s write
of it. RVWMO's own order `(ppo ∪ rfe)⁺` orders them, through reads-from between plain accesses
(`Lift.not_graphDrfSc_rvHb`). -/
theorem lbG_racy : ¬ lbG.RaceFreeR RaceRule.rvwmo := fun hf => hf ⟨1, 0⟩ ⟨2, 1⟩
  ⟨by decide, ⟨0, rfl, rfl⟩, .inr ⟨_, rfl, rfl⟩, ⟨_, _, rfl, rfl, rfl⟩,
    not_edge Rvwmo.drfHb (holds_of_check (by decide +kernel) (by decide +kernel)) rfl rfl,
    not_edge Rvwmo.drfHb (holds_of_check (by decide +kernel) (by decide +kernel)) rfl rfl⟩

/-! ## Acyclic program order is needed -/

/-- two threads, each spawning the other: a cycle of program order and no access -/
abbrev spawnG : Graph RvMd Nat Nat Empty := mkG [[.spawn 1], [.spawn 0]] [] []

theorem spawnG_wf : spawnG.Wf := wfB_iff.mp (by decide +kernel)

theorem spawnG_rv : rv.cons .forbidden spawnG :=
  cons_of_check (by decide +kernel) (by decide +kernel)

theorem spawnG_cycle : ¬ Acyclic spawnG.po := by
  have h : ¬ (Ax.acyclic po : Ax RvMd Nat Nat Empty).holds spawnG :=
    not_holds_of_check (by decide +kernel) (by decide +kernel)
  simpa only [Ax.holds, den_po] using h

theorem spawnG_not_sc : ¬ (SC.cat : Cat RvMd Nat Nat Empty).cons .forbidden spawnG := fun h =>
  not_holds_of_check (ax := .acyclic (union po com)) (by decide +kernel) (by decide +kernel)
    (h.2.2 _ (by simp [SC.cat]))

theorem spawnG_raceFree (r : RaceRule RvMd Nat Nat Empty) : spawnG.RaceFreeR r :=
  raceFree_of_pairs (fun _ _ => false) (fun _ _ _ _ h => nomatch h) [] (by simp)
    (holds_of_check (by decide +kernel) (by decide +kernel))

/-- **Without acyclic program order, graph-level DRF-SC fails for RVWMO** under its measure: the
graph of two threads that spawn each other is RVWMO-consistent, has no race, and is not SC. -/
theorem not_graphDrfSc_cyclicPo :
    ¬ GraphDrfSc (rv.cons .forbidden) (RaceRule.rvwmo : RaceRule RvMd Nat Nat Empty) .forbidden :=
  fun h => spawnG_not_sc (h spawnG spawnG_wf spawnG_rv (spawnG_raceFree _))

/-! ## Graph-level DRF-SC -/

example : GraphDrfSc (fun G => Acyclic G.po ∧ rv.cons .forbidden G)
    (RaceRule.rvwmo : RaceRule RvMd Nat Nat Empty) .forbidden :=
  FVM.Memory.Binding.Rvwmo.graphDrfSc .forbidden

/-! ## Programs: load buffering through a control dependency -/

/-- the plain mode, citing nothing -/
abbrev pl : RvMd := ⟨.plain, [], none⟩

/-- the plain mode citing position `1` of its thread as a control dependency -/
abbrev cd : RvMd := ⟨.plain, [(.ctrl, 1)], none⟩

/-- the labels of `lbProg wm`, by event, in the labels `L`: thread `t` (`0` or `1`) writes `0` to
location `t`, reads it, and writes `1` to location `1 - t` in mode `wm` when it read `1` -/
def lbOk (wm : RvMd) (L : Eid → Option RL) : Eid → RL → Prop
  | ⟨t, 0⟩, l => t < 2 ∧ l = .wr pl t 0
  | ⟨t, 1⟩, l => t < 2 ∧ ∃ v, l = .rd pl t v
  | ⟨t, 2⟩, l => t < 2 ∧ l = .wr wm (1 - t) 1 ∧ L ⟨t, 1⟩ = some (.rd pl t 1)
  | _, _ => False

/-- **Load buffering through a control dependency**, as a program:
`x = 0; r = x; if r = 1 then y = 1 ‖ y = 0; r = y; if r = 1 then x = 1`, each thread initialising
the location it reads, every read receptive; each write in mode `wm`, which cites the control
dependency (`cd`, as every RISC-V branch on a loaded value does) or not (`pl`). -/
def lbProg (wm : RvMd) : GraphProg RvMd Nat Nat Empty where
  runs L := ∀ e l, L e = some l → lbOk wm L e l
  closed G _ h n _ e l hl := by
    obtain ⟨hlt, hl⟩ := lab_of_restrict hl
    have h' := h e l hl
    obtain ⟨t, _ | _ | _ | i⟩ := e
    · exact h'
    · exact h'
    · obtain ⟨ht, hw, hr⟩ := h'
      refine ⟨ht, hw, ?_⟩
      rw [lab_restrict_of_lt (show 1 < n t by simp at hlt; omega)]
      exact hr
    · exact h'.elim
  rcv l := l.isR = true
  plain_rcv _ h _ := h
  recv L m l hL hlm hnone _ hR _ v := by
    have h := hL m l hlm
    obtain ⟨t, _ | _ | _ | i⟩ := m
    · obtain ⟨-, rfl⟩ := h; cases hR
    · obtain ⟨ht, v0, rfl⟩ := h
      refine ⟨.rd pl t v, ⟨rfl, rfl, rfl⟩, fun e l' he => ?_⟩
      by_cases hem : e = ⟨t, 0 + 1⟩
      · subst hem
        simp only [↓reduceIte, Option.some.injEq] at he
        subst he
        exact ⟨ht, v, rfl⟩
      · simp only [hem, ↓reduceIte] at he
        have h' := hL e l' he
        obtain ⟨u, _ | _ | _ | j⟩ := e
        · exact h'
        · exact h'
        · obtain ⟨hu, hw, hr⟩ := h'
          refine ⟨hu, hw, ?_⟩
          have hut : u ≠ t := by
            rintro rfl
            rw [hnone] at he
            cases he
          have hne : (⟨u, 1⟩ : Eid) ≠ ⟨t, 0 + 1⟩ := fun h => hut (by cases h; rfl)
          simp only [hne, ↓reduceIte]
          exact hr
        · exact h'.elim
    · obtain ⟨-, rfl, -⟩ := h; cases hR
    · exact h.elim

/-- the program with its control dependencies uncited: a binding whose modes do not cite them -/
abbrev lbcProg : GraphProg RvMd Nat Nat Empty := lbProg pl

/-- the program with its control dependencies cited, as RISC-V's are -/
abbrev lbdProg : GraphProg RvMd Nat Nat Empty := lbProg cd

/-- In a graph of `lbProg wm` whose reads take their sources' values, a read of `1` reads the other
thread's last write, whose read read `1` too. -/
theorem lb_src {wm : RvMd} {H : Graph RvMd Nat Nat Empty} (hP : (lbProg wm).runs H.lab)
    (hW : H.Wf) (hval : H.ValOk) (hsrc : Sourceless.forbidden.ok H) {t : Nat}
    (h : H.lab ⟨t, 1⟩ = some (.rd pl t 1)) :
    H.rf ⟨t, 1⟩ = some ⟨1 - t, 2⟩ ∧ H.lab ⟨1 - t, 1⟩ = some (.rd pl (1 - t) 1) := by
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (hsrc _ ⟨_, h, rfl⟩)
  have hv := hval _ _ hw
  obtain ⟨-, ⟨lw, hlw, hW'⟩, x, hx1, hx2⟩ := hW.rf_dom _ _ hw
  rw [h, hlw] at hv
  simp only [Graph.loc?, h, hlw, Option.bind_some] at hx1 hx2
  have hl := hP _ _ hlw
  obtain ⟨u, _ | _ | _ | i⟩ := w
  · obtain ⟨-, rfl⟩ := hl
    simp [Lab.rval?, Lab.wval?] at hv
  · obtain ⟨-, v, rfl⟩ := hl
    cases hW'
  · obtain ⟨hu, rfl, hr⟩ := hl
    simp [Lab.loc?] at hx1 hx2
    have hut : u = 1 - t := by omega
    subst hut
    exact ⟨hw, hr⟩
  · exact hl.elim

/-- A write of thread `t` in a graph of `lbProg wm` whose reads take their sources' values closes a
cycle through both threads: `t`'s read, its write, the other thread's read of it, the other
thread's write, read by `t`'s read. -/
theorem lb_cycle {wm : RvMd} {H : Graph RvMd Nat Nat Empty} (hP : (lbProg wm).runs H.lab)
    (hW : H.Wf) (hval : H.ValOk) (hsrc : Sourceless.forbidden.ok H) {t : Nat} {l : RL}
    (hl : H.lab ⟨t, 2⟩ = some l) :
    t < 2 ∧ l = .wr wm (1 - t) 1 ∧ H.lab ⟨t, 1⟩ = some (.rd pl t 1) ∧
      H.lab ⟨1 - t, 1⟩ = some (.rd pl (1 - t) 1) ∧ H.lab ⟨1 - t, 2⟩ = some (.wr wm t 1) ∧
      H.rf ⟨t, 1⟩ = some ⟨1 - t, 2⟩ ∧ H.rf ⟨1 - t, 1⟩ = some ⟨t, 2⟩ := by
  obtain ⟨ht, hw, hr⟩ := hP _ _ hl
  obtain ⟨hrf1, hr'⟩ := lb_src hP hW hval hsrc hr
  obtain ⟨hrf2, -⟩ := lb_src hP hW hval hsrc hr'
  rw [show 1 - (1 - t) = t by omega] at hrf2
  obtain ⟨l2, hl2⟩ := Option.isSome_iff_exists.mp (mem_of_rf hW hrf1).2
  obtain ⟨-, rfl, -⟩ := hP _ _ hl2
  rw [show 1 - (1 - t) = t by omega] at hl2
  exact ⟨ht, hw, hr, hr', hl2, hrf1, hrf2⟩

/-- **An SC graph of `lbProg wm` writes nothing after its reads**: a write would close a cycle of
`po ∪ rf` through both threads. -/
theorem lb_noW_sc {wm : RvMd} {H : Graph RvMd Nat Nat Empty} (hP : (lbProg wm).runs H.lab)
    (hW : H.Wf) (hsc : (SC.cat : Cat RvMd Nat Nat Empty).cons .forbidden H) (t : Nat) :
    H.lab ⟨t, 2⟩ = none := by
  cases hl : H.lab ⟨t, 2⟩ with
  | none => rfl
  | some l =>
    exfalso
    obtain ⟨-, -, -, -, hl2, hrf1, hrf2⟩ := lb_cycle hP hW hsc.1 hsc.2.1 hl
    have hac : Acyclic ((union po com : RE RvMd Nat Nat Empty).den H) :=
      hsc.2.2 _ (List.Mem.head _)
    have sb : ∀ u, H.mem ⟨u, 2⟩ → (union po com : RE RvMd Nat Nat Empty).den H ⟨u, 1⟩ ⟨u, 2⟩ :=
      fun u hm => .inl (by
        rw [den_po]; exact .single (poStep_iff_union.mpr (.inl ⟨rfl, Nat.lt_succ_self 1, hm⟩)))
    exact hac ⟨t, 1⟩ (.tail (.tail (.tail (.single (sb t (mem_of_lab hl))) (.inr (.inl hrf2)))
      (sb _ (mem_of_lab hl2))) (.inr (.inl hrf1)))

/-- `ppo` rule 11, `[M] ; ctrl ; [W]`, at a write that cites its thread's read, as an edge of the
main axiom -/
theorem main_ctrl {H : Graph RvMd Nat Nat Empty} {t y : Nat} {l1 : RL}
    (h1 : H.lab ⟨t, 1⟩ = some l1) (hm : l1.isMem = true) (h2 : H.lab ⟨t, 2⟩ = some (.wr cd y 1)) :
    (Rvwmo.main : RE RvMd Nat Nat Empty).den H ⟨t, 1⟩ ⟨t, 2⟩ :=
  .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl
    ⟨⟨t, 1⟩, den_filt.mpr ⟨rfl, ⟨l1, h1, hm⟩⟩, ⟨t, 2⟩,
      den_dep.mpr ⟨mem_of_lab h1, rfl, Nat.lt_succ_self 1, _, cd, h2, rfl,
        show (DepKind.ctrl, 1) ∈ ModeClass.deps cd by decide⟩,
      den_filt.mpr ⟨rfl, ⟨_, h2, rfl⟩⟩⟩))))))))))))

/-- reads-from between threads, as an edge of the main axiom -/
theorem main_rfe {H : Graph RvMd Nat Nat Empty} {a b : Eid} (hrf : H.rf b = some a)
    (ht : a.tid ≠ b.tid) (ha : H.mem a) (hb : H.mem b) :
    (Rvwmo.main : RE RvMd Nat Nat Empty).den H a b := by
  obtain ⟨la, hla⟩ := Option.isSome_iff_exists.mp ha
  obtain ⟨lb, hlb⟩ := Option.isSome_iff_exists.mp hb
  exact .inr (.inl ⟨hrf, la, lb, hla, hlb, decide_eq_true ht⟩)

/-- **A graph of `lbdProg` that RVWMO accepts writes nothing after its reads**: with the control
dependencies cited, the cycle through both threads is a cycle of the main axiom (`ppo` rule 11
and reads-from between threads). -/
theorem lbd_noW {H : Graph RvMd Nat Nat Empty} (hP : lbdProg.runs H.lab) (hW : H.Wf)
    (hc : rv.cons .forbidden H) (t : Nat) : H.lab ⟨t, 2⟩ = none := by
  cases hl : H.lab ⟨t, 2⟩ with
  | none => rfl
  | some l =>
    exfalso
    obtain ⟨ht, rfl, hr, hr', hl2, hrf1, hrf2⟩ := lb_cycle hP hW hc.1 hc.2.1 hl
    have hmain : Acyclic ((Rvwmo.main : RE RvMd Nat Nat Empty).den H) :=
      hc.2.2 _ (.tail _ (List.Mem.head _))
    exact hmain ⟨t, 1⟩ (.tail (.tail (.tail (.single (main_ctrl hr rfl hl))
      (main_rfe hrf2 (by simp; omega) (mem_of_lab hl) (mem_of_lab hr')))
      (main_ctrl hr' rfl hl2)) (main_rfe hrf1 (by simp; omega) (mem_of_lab hl2) (mem_of_lab hr)))

/-- **A graph of `lbProg wm` that writes nothing after its reads is race-free under the measure**:
thread `t` alone accesses location `t`, and program order orders its accesses. -/
theorem lb_raceFree_of_noW {wm : RvMd} {H : Graph RvMd Nat Nat Empty}
    (hP : (lbProg wm).runs H.lab) (hn : ∀ t, H.lab ⟨t, 2⟩ = none) :
    H.RaceFreeR RaceRule.rvwmo := by
  rintro a b ⟨hne, ⟨x, hxa, hxb⟩, -, -, hab, hba⟩
  have own : ∀ e, H.loc? e = some x → e.tid = x := fun e he => by
    unfold Graph.loc? at he
    cases hl : H.lab e with
    | none => simp [hl] at he
    | some l =>
      rw [hl] at he
      have h := hP _ _ hl
      obtain ⟨u, _ | _ | _ | i⟩ := e
      · obtain ⟨-, rfl⟩ := h; simpa [Lab.loc?] using he
      · obtain ⟨-, v, rfl⟩ := h; simpa [Lab.loc?] using he
      · rw [hn u] at hl; cases hl
      · exact h.elim
  have hta := own a hxa
  have htb := own b hxb
  have hpo : ∀ c d, c.tid = d.tid → c.idx < d.idx → H.mem d →
      (RaceRule.rvwmo : RaceRule RvMd Nat Nat Empty).hb H c d := fun c d ht hi hm =>
    .single (.inl (by rw [den_po]; exact .single (poStep_iff_union.mpr (.inl ⟨ht, hi, hm⟩))))
  have hma : H.mem a := by unfold Graph.loc? at hxa; cases h : H.lab a <;> simp_all [Graph.mem]
  have hmb : H.mem b := by unfold Graph.loc? at hxb; cases h : H.lab b <;> simp_all [Graph.mem]
  rcases Nat.lt_trichotomy a.idx b.idx with hi | hi | hi
  · exact hab (hpo a b (hta.trans htb.symm) hi hmb)
  · exact hne (Rvwmo.eid_ext (hta.trans htb.symm) hi)
  · exact hba (hpo b a (htb.trans hta.symm) hi hma)

/-- **The SC graphs of `lbProg wm` are race-free under RVWMO's measure**, cited or not. -/
theorem lb_scRaceFree (wm : RvMd) : (lbProg wm).ScRaceFreeR RaceRule.rvwmo .forbidden :=
  fun _ hP hW hsc => lb_raceFree_of_noW hP (lb_noW_sc hP hW hsc)

/-! ### Uncited: no race witness -/

/-- the load-buffering graph of `lbcProg`: each read reads `1` from the other thread's write -/
def lbcThr : RThr := [[.wr pl 0 0, .rd pl 0 1, .wr pl 1 1], [.wr pl 1 0, .rd pl 1 1, .wr pl 0 1]]
def lbcRf : List (Eid × Eid) := [(⟨0, 1⟩, ⟨1, 2⟩), (⟨1, 1⟩, ⟨0, 2⟩)]
def lbcCo : List (Eid × Eid) := [(⟨0, 0⟩, ⟨1, 2⟩), (⟨1, 0⟩, ⟨0, 2⟩)]
abbrev lbcG : Graph RvMd Nat Nat Empty := mkG lbcThr lbcRf lbcCo

theorem lbcG_wf : lbcG.Wf := wfB_iff.mp (by decide +kernel)

theorem lbcG_rv : rv.cons .forbidden lbcG := cons_of_check (by decide +kernel) (by decide +kernel)

theorem lbcG_po : Acyclic lbcG.po := by
  have h : (Ax.acyclic po : Ax RvMd Nat Nat Empty).holds lbcG :=
    holds_of_check (by decide +kernel) (by decide +kernel)
  simpa only [Ax.holds, den_po] using h

theorem lbcG_not_sc : ¬ (SC.cat : Cat RvMd Nat Nat Empty).cons .forbidden lbcG := fun h =>
  not_holds_of_check (ax := .acyclic (union po com)) (by decide +kernel) (by decide +kernel)
    (h.2.2 _ (by simp [SC.cat]))

theorem lbcG_runs : lbcProg.runs lbcG.lab := by
  rintro ⟨t, i⟩ l h
  rcases t with _ | _ | t <;> rcases i with _ | _ | _ | i <;>
    simp [mkG, Graph.lab, lbcThr] at h <;> subst h <;> simp [lbOk, mkG, Graph.lab, lbcThr]

/-- **The load-buffering graph is racy under the measure**: thread `0`'s read of `x` and thread
`1`'s write of it, plain accesses that no synchronisation orders. -/
theorem lbcG_racy : ¬ lbcG.RaceFreeR RaceRule.rvwmo := fun hf => hf ⟨0, 1⟩ ⟨1, 2⟩
  ⟨by decide, ⟨0, rfl, rfl⟩, .inr ⟨_, rfl, rfl⟩, ⟨_, _, rfl, rfl, rfl⟩,
    not_edge Rvwmo.drfHb (holds_of_check (by decide +kernel) (by decide +kernel)) rfl rfl,
    not_edge Rvwmo.drfHb (holds_of_check (by decide +kernel) (by decide +kernel)) rfl rfl⟩

/-- **`lbcProg` has no race witness under RVWMO** (H2 fails): its racy load-buffering graph, which
RVWMO accepts, would need a racy SC graph of the program, and it has none. -/
theorem lbc_not_raceWitness :
    ¬ lbcProg.RaceWitness (fun G => Acyclic G.po ∧ rv.cons .forbidden G) RaceRule.rvwmo
      .forbidden := fun h => by
  obtain ⟨H, hP, hW, hsc, hr⟩ := h lbcG lbcG_wf lbcG_runs ⟨lbcG_po, lbcG_rv⟩ lbcG_racy
  exact hr (lb_scRaceFree pl H hP hW hsc)

/-- **Program-level DRF-SC fails for RVWMO under a binding whose modes do not cite control
dependencies**: `lbcProg`'s SC graphs are race-free, and RVWMO accepts its load-buffering graph,
which is not SC. No RISC-V program has that graph: every branch on a loaded value is a control
dependency, and cited, it forbids the graph (`lbcGD_not_rv`). -/
theorem not_drf_sc_uncited :
    ¬ ∀ P : GraphProg RvMd Nat Nat Empty, P.ScRaceFreeR RaceRule.rvwmo .forbidden →
      ∀ G, P.runs G.lab → G.Wf → Acyclic G.po → rv.cons .forbidden G →
        (SC.cat : Cat RvMd Nat Nat Empty).cons .forbidden G :=
  fun h => lbcG_not_sc (h lbcProg (lb_scRaceFree pl) lbcG lbcG_runs lbcG_wf lbcG_po lbcG_rv)

/-- **The prefix route gives RVWMO no race witness**, whichever reads it may revalue: it would give
one to `lbcProg`, whose reads are all receptive. The route fails before any program is involved:
on plain load buffering (`lbG`), every closed prefix that keeps an event of thread `1` or `2` keeps
all four (`Lift.lb_closed`), and no SC graph has the whole graph's labels; this theorem shows the
failure through `lbcProg`, whose graphs the property ranges over too. -/
theorem not_prefixWitness (rcv : RL → Prop) :
    ¬ PrefixWitness (fun G => Acyclic G.po ∧ rv.cons .forbidden G) RaceRule.rvwmo .forbidden
      rcv :=
  fun h => lbc_not_raceWitness (GraphProg.raceWitness_of_prefix h lbcProg fun _ hR _ => hR)

/-! ### Cited: a race witness, and DRF-SC -/

/-- the same graph with each write citing its thread's read as a control dependency -/
def lbcThrD : RThr :=
  [[.wr pl 0 0, .rd pl 0 1, .wr cd 1 1], [.wr pl 1 0, .rd pl 1 1, .wr cd 0 1]]

/-- **Cited, the control dependencies forbid the graph**: `ppo` rule 11 puts each read before its
thread's write, closing a cycle of the main axiom. -/
theorem lbcGD_not_rv : ¬ rv.cons .forbidden (mkG lbcThrD lbcRf lbcCo) := fun h =>
  not_holds_of_check (ax := .acyclic Rvwmo.main) (by decide +kernel) (by decide +kernel)
    (h.2.2 _ (.tail _ (.head _)))

/-- the cited graph has `lbdProg`'s labels -/
theorem lbcGD_runs : lbdProg.runs (mkG lbcThrD lbcRf lbcCo).lab := by
  rintro ⟨t, i⟩ l h
  rcases t with _ | _ | t <;> rcases i with _ | _ | _ | i <;>
    simp [mkG, Graph.lab, lbcThrD] at h <;> subst h <;> simp [lbOk, mkG, Graph.lab, lbcThrD]

/-- **`lbdProg` has a race witness under RVWMO**: none of the graphs RVWMO accepts of it is racy,
so H2 holds, with nothing to witness. -/
theorem lbd_witness :
    lbdProg.RaceWitness (fun G => Acyclic G.po ∧ rv.cons .forbidden G) RaceRule.rvwmo
      .forbidden := fun _ hG hP hc hr => absurd (lb_raceFree_of_noW hP (lbd_noW hP hG hc.2)) hr

/-- **The lift at RVWMO, on `lbdProg`**: every graph of it RVWMO accepts with acyclic program order
is race-free and SC. -/
theorem lbd_drf_sc {G : Graph RvMd Nat Nat Empty} (hP : lbdProg.runs G.lab) (hG : G.Wf)
    (hpo : Acyclic G.po) (hc : rv.cons .forbidden G) :
    G.RaceFreeR RaceRule.rvwmo ∧ (SC.cat : Cat RvMd Nat Nat Empty).cons .forbidden G :=
  Rvwmo.drf_sc_of_witness lbd_witness (lb_scRaceFree cd) hP hG hpo hc

end FVM.Tests.Memory.Binding.DRF.Rvwmo
