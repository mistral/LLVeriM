import FVM.Libraries.Memory.Binding.DRF.Agreed
import FVM.Tests.Memory.Binding.DRF.Check
import FVM.Tests.Memory.Binding.Safe

/-!
# Tests of `FVM.Libraries.Memory.Binding.DRF.Agreed`: races that agree

The order `ord` of each graph is a list of pairs (`ofL`) holding program order (`po_sub_of_events`,
its immediate edges and its closure checked) and going forward in the rank, the positions in a list
of the events (`List.idxOf`).

* **Two writes that agree, then a reader after joining both** (`join2`): thread `0` spawns threads
  `1` and `2`, each writing `x := 1` (plain); it joins both and reads `x`, from thread `1`'s write,
  which coherence puts last. RC11 accepts the graph (`join2_rc11`), and the two writes race
  (`join2_racy`). Program order orders every other conflict and the read is coherent with it, so
  along the rank that puts thread `2`'s write last, the re-choice is SC and the read returns `1`
  (`join2_sc`), now reading from thread `2`'s write (`join2_rechoose_rf`). The same with thread
  `2`'s write relaxed (`join2M`): writes of other modes agree too (`join2M_agreedW`, `join2M_sc`).
* **2+2W with values that agree** (`w22`): thread `0` writes `x := 1` then `y := 1`; thread `1`
  writes `y := 1` then `x := 1`; coherence puts each location's first write in program order last.
  RC11 accepts it and SC does not (`w22_rc11_not_sc`); program order orders every conflict but
  the writes that agree, so its re-choice along a sequential run is SC (`w22_sc`), and program order
  is an order under which its races are only between accesses that agree (`w22_order`), which
  alone gives an SC re-choice (`w22_exists_sc`).
* **A read racing with a write of its source's value** (`rwG`): thread `0` writes `x := 1` and
  spawns threads `1` and `2`; thread `1` writes `x := 1`; thread `2` reads `x`, from thread `0`'s
  write. The read and thread `1`'s write race (`rw_racy`), program order leaves them unordered, and
  they agree: the re-choice along the run in which thread `1` writes first is SC (`rw_sc`).
* **A log** (`join2R`, `logR`): `join2` with a second read of `x` by thread `0`, both reads from
  thread `1`'s write, and the log in which thread `2` writes last. Every read reads the latest write
  before it in the log (`join2R_last`, `Graph.valLast_of_agreed`), so the second read returns the
  value of thread `2`'s write (`join2R_val`).
* **A log whose agreement comes from earlier reads** (`copyG`): thread `0` writes `x := v`; threads
  `1` and `2` each read `x` and copy what they read into `y`; thread `0` joins both and reads `y`.
  For every `v` and every pair of values the reads return, in a graph with its values, every read
  reads the latest write before it in the log (`copy_last`): the two copies agree because the reads
  of `x`, earlier in the log, read the latest write, which is the induction's hypothesis. So the
  re-choice is SC (`copy_sc`, `Graph.sc_rechoose_of_valLast`).
* **What the order cannot give: load buffering of one value** (`lbG`): threads `1` and `2` each read
  a location the other writes, from that write, then write `1`, after thread `0` wrote `1` to both.
  The coherence-only model accepts it (`lb_coh`), RC11 does not (`lb_not_rc11`). No order holding
  program order and coherent with the reads goes forward in any rank (`lb_never`), yet along the
  sequential run every read reads the latest write, so the exact form gives an SC re-choice
  (`lb_sc`, `Graph.sc_rechoose_of_readsLatest`).
* **A binding's consistent runs** (`toy_agreedSC`): on the toy binding to SC and the program of one
  thread that traps (`FVM.Tests.Memory.Binding.Safe`), every consistent run has an SC re-choice
  (`Binding.consRF_of_agreed`), and the transfer concludes the safety judgement with that property
  of the runs (`Binding.safe_of_sim`). As in that test the instance is degenerate: the only judged
  log is empty.
* **Values that differ: the hypothesis fails at program order.** The same two shapes with `2` in
  place of one value of each location (`join2D`, `w22D`): program order does not order every
  conflict but between accesses that agree (`join2D_not`, `w22D_not`).
-/

open FVM.Memory.Binding FVM.Memory.WeakModels

namespace FVM.Tests.Memory.Binding.DRF.Agreed

open FVM.Concurrency Graph
open FVM.Tests.Concurrency.Model FVM.Tests.Memory.WeakModels
open FVM.Concurrency.Check
open _root_.FVM.Memory.Binding.DRF (racy_of_check)

/-- the relation of a list of pairs -/
abbrev ofL (L : List (Eid × Eid)) : Rel := fun a b => (a, b) ∈ L

/-- a list of pairs closed under composition is a transitive relation -/
theorem ofL_trans {L : List (Eid × Eid)} (h : ∀ p ∈ L, ∀ q ∈ L, p.2 = q.1 → (p.1, q.2) ∈ L) :
    ∀ a b c, ofL L a b → ofL L b c → ofL L a c :=
  fun _ _ _ hab hbc => h _ hab _ hbc rfl

/-- the positions in `l` order a list's pairs when each pair's first comes first -/
theorem ofL_rank {L : List (Eid × Eid)} {l : List Eid} (h : ∀ p ∈ L, l.idxOf p.1 < l.idxOf p.2) :
    ∀ a b, ofL L a b → l.idxOf a < l.idxOf b :=
  fun _ _ hab => h _ hab

/-- the positions in `l` tell the events of `G` apart when they do so on `G.events` -/
theorem rank_inj {G : Gr} {l : List Eid}
    (h : ∀ a ∈ G.events, ∀ b ∈ G.events, l.idxOf a = l.idxOf b → a = b) :
    ∀ a b, G.mem a → G.mem b → l.idxOf a = l.idxOf b → a = b :=
  fun a b ha hb => h a ((mem_events a).mpr ha) b ((mem_events b).mpr hb)

/-- the latest write before `r` in `l`, from checks on the graph's events -/
theorem latest_of {G : Gr} {l : List Eid} {r w : Eid}
    (hinj : ∀ a ∈ G.events, ∀ b ∈ G.events, l.idxOf a = l.idxOf b → a = b)
    (h : G.isW w ∧ G.sameLoc r w ∧ l.idxOf w < l.idxOf r ∧ ∀ w' ∈ G.events, G.isW w' →
      G.sameLoc r w' → l.idxOf w < l.idxOf w' → ¬ l.idxOf w' < l.idxOf r) :
    G.latestW l.idxOf r = some w :=
  latestW_eq (rank_inj hinj) ⟨h.1, h.2.1, h.2.2.1,
    fun w' hw' hl => h.2.2.2 w' ((mem_events w').mpr (mem_of_has hw')) hw' hl⟩

/-! ## Two writes that agree, then a reader after joining both -/

/-- thread `0` spawns threads `1` and `2`, joins them and reads `x`; each writes `x := v` -/
def join2Thr (v : Nat) : Thr :=
  [[.spawn 1, .spawn 2, .join 1, .join 2, .rd .na 0 1], [.wr .na 0 1], [.wr .na 0 v]]

/-- the read reads from thread `1`'s write, which coherence puts after thread `2`'s -/
abbrev join2 : Gr := mkG (join2Thr 1) [(⟨0, 4⟩, ⟨1, 0⟩)] [(⟨2, 0⟩, ⟨1, 0⟩)]

/-- program order of `join2`, closed: thread `0`'s order, the spawns and the joins -/
def ordJ : List (Eid × Eid) :=
  [(⟨0, 0⟩, ⟨0, 1⟩), (⟨0, 0⟩, ⟨0, 2⟩), (⟨0, 0⟩, ⟨0, 3⟩), (⟨0, 0⟩, ⟨0, 4⟩), (⟨0, 1⟩, ⟨0, 2⟩),
    (⟨0, 1⟩, ⟨0, 3⟩), (⟨0, 1⟩, ⟨0, 4⟩), (⟨0, 2⟩, ⟨0, 3⟩), (⟨0, 2⟩, ⟨0, 4⟩), (⟨0, 3⟩, ⟨0, 4⟩),
    (⟨0, 0⟩, ⟨1, 0⟩), (⟨0, 0⟩, ⟨2, 0⟩), (⟨0, 1⟩, ⟨2, 0⟩), (⟨1, 0⟩, ⟨0, 2⟩), (⟨1, 0⟩, ⟨0, 3⟩),
    (⟨1, 0⟩, ⟨0, 4⟩), (⟨2, 0⟩, ⟨0, 3⟩), (⟨2, 0⟩, ⟨0, 4⟩)]

/-- a run of `join2` in which thread `2` writes after thread `1` -/
def linJ : List Eid := [⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨0, 2⟩, ⟨0, 3⟩, ⟨0, 4⟩]

theorem join2_wf : join2.Wf := wfB_iff.mp (by decide +kernel)
theorem join2_rc11 : rc11.cons .forbidden join2 :=
  cons_of_check (by decide +kernel) (by decide +kernel)

/-- **The two writes race.** -/
theorem join2_racy : ¬ join2.RaceFree RC11.rs11 :=
  racy_of_check (by decide +kernel) (by decide +kernel)

theorem join2_po : Rel.Sub join2.po (ofL ordJ) :=
  po_sub_of_events (by decide +kernel) (ofL_trans (by decide +kernel))

/-- **The re-choice of `join2` is SC, the read returning the same value.** -/
theorem join2_sc :
    (join2.rechoose linJ.idxOf).Wf ∧
      (SC.cat : Cat Mo Nat Nat Empty).cons .forbidden (join2.rechoose linJ.idxOf) ∧
      ∀ r, ((join2.rechoose linJ.idxOf).rf r).bind (fun w => (join2.lab w).bind Lab.wval?) =
        (join2.rf r).bind (fun w => (join2.lab w).bind Lab.wval?) :=
  sc_rechoose_agreed join2_wf join2_rc11.1 join2_rc11.2.1 (rank_inj (by decide +kernel))
    (ofL_rank (by decide +kernel)) join2_po (cau_sub_of_events (by decide +kernel))
    (CohWith.of_events join2_wf (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (orderedBut_iff.mpr (by decide +kernel))

/-- **The re-choice reads from the other write**: along `linJ` thread `2`'s write is the latest. -/
theorem join2_rechoose_rf : (join2.rechoose linJ.idxOf).rf ⟨0, 4⟩ = some ⟨2, 0⟩ := by
  have key : ∀ w ∈ join2.events, join2.isW w → linJ.idxOf ⟨2, 0⟩ < linJ.idxOf w →
      ¬ linJ.idxOf w < linJ.idxOf ⟨0, 4⟩ := by decide +kernel
  show (if join2.isR ⟨0, 4⟩ then join2.latestW linJ.idxOf ⟨0, 4⟩ else none) = _
  rw [ite_eq_left (by decide +kernel)]
  exact latestW_eq (rank_inj (by decide +kernel)) ⟨by decide +kernel, by decide +kernel,
    by decide +kernel, fun w hw _ => key w ((mem_events w).mpr (mem_of_has hw)) hw⟩

/-- `join2` with thread `2`'s write relaxed -/
abbrev join2M : Gr :=
  mkG [[.spawn 1, .spawn 2, .join 1, .join 2, .rd .na 0 1], [.wr .na 0 1], [.wr .rlx 0 1]]
    [(⟨0, 4⟩, ⟨1, 0⟩)] [(⟨2, 0⟩, ⟨1, 0⟩)]

theorem join2M_wf : join2M.Wf := wfB_iff.mp (by decide +kernel)
theorem join2M_rc11 : rc11.cons .forbidden join2M :=
  cons_of_check (by decide +kernel) (by decide +kernel)

/-- **A plain write and a relaxed one agree.** -/
theorem join2M_agreedW : join2M.AgreedW ⟨1, 0⟩ ⟨2, 0⟩ := by decide +kernel

/-- **The re-choice of `join2M` is SC.** -/
theorem join2M_sc :
    (join2M.rechoose linJ.idxOf).Wf ∧
      (SC.cat : Cat Mo Nat Nat Empty).cons .forbidden (join2M.rechoose linJ.idxOf) :=
  (sc_rechoose_agreed (ord := ofL ordJ) join2M_wf join2M_rc11.1 join2M_rc11.2.1
    (rank_inj (by decide +kernel)) (ofL_rank (by decide +kernel))
    (po_sub_of_events (by decide +kernel) (ofL_trans (by decide +kernel)))
    (cau_sub_of_events (by decide +kernel))
    (CohWith.of_events join2M_wf (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (orderedBut_iff.mpr (by decide +kernel))).imp_right And.left

/-! ## 2+2W with values that agree -/

/-- thread `0` writes `x := 1`, then `y := v`; thread `1` writes `y := 1`, then `x := v` -/
def w22Thr (v : Nat) : Thr := [[.wr .rlx 0 1, .wr .rlx 1 v], [.wr .rlx 1 1, .wr .rlx 0 v]]

/-- each location's first write in program order is last in coherence -/
def w22Co : List (Eid × Eid) := [(⟨1, 1⟩, ⟨0, 0⟩), (⟨0, 1⟩, ⟨1, 0⟩)]

/-- 2+2W with values that agree -/
abbrev w22 : Gr := mkG (w22Thr 1) [] w22Co

/-- program order of `w22` -/
def ordW : List (Eid × Eid) := [(⟨0, 0⟩, ⟨0, 1⟩), (⟨1, 0⟩, ⟨1, 1⟩)]

/-- a sequential run of `w22`: thread `0`, then thread `1` -/
def linW : List Eid := [⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨1, 1⟩]

theorem w22_wf : w22.Wf := wfB_iff.mp (by decide +kernel)

/-- **RC11 accepts 2+2W, SC does not.** -/
theorem w22_rc11_not_sc :
    rc11.cons .forbidden w22 ∧ ¬ (SC.cat : Cat Mo Nat Nat Empty).cons .forbidden w22 :=
  ⟨cons_of_check (by decide +kernel) (by decide +kernel),
    not_cons_of_checkPair (by decide +kernel) (by decide +kernel)⟩

theorem w22_po : Rel.Sub w22.po (ofL ordW) :=
  po_sub_of_events (by decide +kernel) (ofL_trans (by decide +kernel))

/-- **The re-choice of 2+2W with values that agree is SC.** -/
theorem w22_sc :
    (w22.rechoose linW.idxOf).Wf ∧
      (SC.cat : Cat Mo Nat Nat Empty).cons .forbidden (w22.rechoose linW.idxOf) :=
  (sc_rechoose_agreed w22_wf w22_rc11_not_sc.1.1 w22_rc11_not_sc.1.2.1
    (rank_inj (by decide +kernel)) (ofL_rank (by decide +kernel)) w22_po
    (cau_sub_of_events (by decide +kernel))
    (CohWith.of_events w22_wf (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (orderedBut_iff.mpr (by decide +kernel))).imp_right And.left

/-- **Program order is an order under which the races of 2+2W are only between writes that
agree.** -/
theorem w22_order : w22.AgreedOrder (ofL ordW) where
  acyclic := acyclic_of_rank linW.idxOf (ofL_rank (by decide +kernel))
  dom a b h := by
    have key : ∀ p ∈ ordW, w22.mem p.1 ∧ w22.mem p.2 := by decide +kernel
    exact key (a, b) h
  po := w22_po
  cau := cau_sub_of_events (by decide +kernel)
  coh := CohWith.of_events w22_wf (by decide +kernel) (by decide +kernel) (by decide +kernel)
  ordered := orderedBut_iff.mpr (by decide +kernel)

/-- **Some re-choice of 2+2W is SC, from the order alone.** -/
theorem w22_exists_sc : ∃ G' : Gr, G'.thr = w22.thr ∧ G'.Wf ∧
    (SC.cat : Cat Mo Nat Nat Empty).cons .forbidden G' ∧
    ∀ r, (G'.rf r).bind (fun w => (w22.lab w).bind Lab.wval?) =
      (w22.rf r).bind (fun w => (w22.lab w).bind Lab.wval?) :=
  exists_sc_agreed w22_wf w22_rc11_not_sc.1.1 w22_rc11_not_sc.1.2.1 w22_order.acyclic
    w22_order.dom w22_order.po w22_order.cau w22_order.coh w22_order.ordered

/-! ## A read racing with a write of its source's value -/

/-- thread `0` writes `x := 1`, spawns `1` and `2`; thread `1` writes `x := 1`; thread `2` reads
`x` from thread `0`'s write -/
abbrev rwG : Gr :=
  mkG [[.wr .na 0 1, .spawn 1, .spawn 2], [.wr .na 0 1], [.rd .na 0 1]] [(⟨2, 0⟩, ⟨0, 0⟩)]
    [(⟨0, 0⟩, ⟨1, 0⟩)]

/-- program order of `rwG`, closed -/
def ordRW : List (Eid × Eid) :=
  [(⟨0, 0⟩, ⟨0, 1⟩), (⟨0, 0⟩, ⟨0, 2⟩), (⟨0, 1⟩, ⟨0, 2⟩), (⟨0, 0⟩, ⟨1, 0⟩), (⟨0, 1⟩, ⟨1, 0⟩),
    (⟨0, 0⟩, ⟨2, 0⟩), (⟨0, 1⟩, ⟨2, 0⟩), (⟨0, 2⟩, ⟨2, 0⟩)]

/-- a run of `rwG` in which thread `1` writes before thread `2` reads -/
def linRW : List Eid := [⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨1, 0⟩, ⟨2, 0⟩]

theorem rw_wf : rwG.Wf := wfB_iff.mp (by decide +kernel)
theorem rw_rc11 : rc11.cons .forbidden rwG := cons_of_check (by decide +kernel) (by decide +kernel)

/-- **The read races with thread `1`'s write.** -/
theorem rw_racy : ¬ rwG.RaceFree RC11.rs11 := racy_of_check (by decide +kernel) (by decide +kernel)

/-- **At program order, the read and thread `1`'s write agree, and the re-choice is SC.** -/
theorem rw_sc :
    (rwG.rechoose linRW.idxOf).Wf ∧
      (SC.cat : Cat Mo Nat Nat Empty).cons .forbidden (rwG.rechoose linRW.idxOf) :=
  (sc_rechoose_agreed (ord := ofL ordRW) rw_wf rw_rc11.1 rw_rc11.2.1
    (rank_inj (by decide +kernel)) (ofL_rank (by decide +kernel))
    (po_sub_of_events (by decide +kernel) (ofL_trans (by decide +kernel)))
    (cau_sub_of_events (by decide +kernel))
    (CohWith.of_events rw_wf (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (orderedBut_iff.mpr (by decide +kernel))).imp_right And.left

/-! ## A log: every read returns the latest write's value -/

/-- `join2` with a second read of `x` by thread `0`, both reads from thread `1`'s write -/
abbrev join2R : Gr :=
  mkG [[.spawn 1, .spawn 2, .join 1, .join 2, .rd .na 0 1, .rd .na 0 1], [.wr .na 0 1],
    [.wr .na 0 1]] [(⟨0, 4⟩, ⟨1, 0⟩), (⟨0, 5⟩, ⟨1, 0⟩)] [(⟨2, 0⟩, ⟨1, 0⟩)]

/-- program order of `join2R`, closed: `ordJ` and the edges into the second read -/
def ordR : List (Eid × Eid) :=
  ordJ ++ [(⟨0, 0⟩, ⟨0, 5⟩), (⟨0, 1⟩, ⟨0, 5⟩), (⟨0, 2⟩, ⟨0, 5⟩), (⟨0, 3⟩, ⟨0, 5⟩),
    (⟨0, 4⟩, ⟨0, 5⟩), (⟨1, 0⟩, ⟨0, 5⟩), (⟨2, 0⟩, ⟨0, 5⟩)]

/-- the log of `join2R`: thread `2` writes after thread `1` -/
def logR : List Eid := linJ ++ [⟨0, 5⟩]

theorem join2R_wf : join2R.Wf := wfB_iff.mp (by decide +kernel)
theorem join2R_rc11 : rc11.cons .forbidden join2R :=
  cons_of_check (by decide +kernel) (by decide +kernel)

/-- **Every read of `join2R` reads the latest write before it in the log.** Program order orders
every conflict up to each read but between the two writes, which agree. -/
theorem join2R_last : ∀ r, join2R.isR r → join2R.ReadsLatest logR.idxOf r := by
  have key : ∀ r ∈ join2R.events, ∀ a ∈ join2R.events, ∀ b ∈ join2R.events, a ≠ b →
      join2R.sameLoc r a → join2R.sameLoc a b → (join2R.isW a ∨ join2R.isW b) →
      logR.idxOf a ≤ logR.idxOf r → logR.idxOf b ≤ logR.idxOf r →
      ofL ordR a b ∨ ofL ordR b a ∨ join2R.Agreed a b := by decide +kernel
  exact valLast_of_agreed join2R_wf (rank_inj (by decide +kernel)) (ofL_rank (by decide +kernel))
    (CohWith.of_events join2R_wf (by decide +kernel) (by decide +kernel) (by decide +kernel))
    fun r hr _ => orderedButUpTo_iff.mpr (key r ((mem_events r).mpr (mem_of_has hr)))

/-- **The second read returns the value of thread `2`'s write**, the latest before it in the log,
though it reads from thread `1`'s. -/
theorem join2R_val : (join2R.lab ⟨0, 5⟩).bind Lab.rval? = (join2R.lab ⟨2, 0⟩).bind Lab.wval? := by
  have key : ∀ w ∈ join2R.events, join2R.isW w → logR.idxOf ⟨2, 0⟩ < logR.idxOf w →
      ¬ logR.idxOf w < logR.idxOf ⟨0, 5⟩ := by decide +kernel
  exact (join2R_last ⟨0, 5⟩ (by decide +kernel)).rval join2R_rc11.1
    (latestW_eq (rank_inj (by decide +kernel)) ⟨by decide +kernel, by decide +kernel,
      by decide +kernel, fun w hw _ => key w ((mem_events w).mpr (mem_of_has hw)) hw⟩)

/-! ## A log whose agreement comes from earlier reads -/

/-- thread `0` writes `x := v`, spawns threads `1` and `2`, joins them and reads `y`, returning `a`;
thread `1` reads `x`, returning `a`, and writes it to `y`; thread `2` reads `x`, returning `b`, and
writes it to `y`; the read of `y` reads from thread `1`'s write, which coherence puts last -/
abbrev copyG (v a b : Nat) : Gr :=
  mkG [[.wr .na 0 v, .spawn 1, .spawn 2, .join 1, .join 2, .rd .na 1 a],
    [.rd .na 0 a, .wr .na 1 a], [.rd .na 0 b, .wr .na 1 b]]
    [(⟨1, 0⟩, ⟨0, 0⟩), (⟨2, 0⟩, ⟨0, 0⟩), (⟨0, 5⟩, ⟨1, 1⟩)] [(⟨2, 1⟩, ⟨1, 1⟩)]

/-- the log of `copyG`: the two copies one after the other, thread `2`'s last -/
def logC : List Eid :=
  [⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨1, 1⟩, ⟨2, 1⟩, ⟨0, 3⟩, ⟨0, 4⟩, ⟨0, 5⟩]

/-- the log's order but between the two copies, which race -/
def ordC (e e' : Eid) : Prop := logC.idxOf e < logC.idxOf e' ∧ ¬ (e = ⟨1, 1⟩ ∧ e' = ⟨2, 1⟩)

instance : DecidableRel ordC := fun _ _ => inferInstanceAs (Decidable (_ ∧ _))

/-- the two copies, either way round -/
def copies (e e' : Eid) : Prop := e = ⟨1, 1⟩ ∧ e' = ⟨2, 1⟩ ∨ e = ⟨2, 1⟩ ∧ e' = ⟨1, 1⟩

instance : DecidableRel copies := fun _ _ => inferInstanceAs (Decidable (_ ∨ _))

/-- `ordC` is transitive: nothing comes between the two copies in the log -/
theorem ordC_trans : ∀ e₁ e₂ e₃, ordC e₁ e₂ → ordC e₂ e₃ → ordC e₁ e₃ := by
  rintro e₁ e₂ e₃ ⟨h1, -⟩ ⟨h2, -⟩
  refine ⟨by omega, ?_⟩
  rintro ⟨rfl, rfl⟩
  have i1 : logC.idxOf ⟨1, 1⟩ = 5 := by decide
  have i2 : logC.idxOf ⟨2, 1⟩ = 6 := by decide
  omega

/-- **Every read of `copyG` reads the latest write before it in the log**, for every value `v`
written and every pair of values `a`, `b` the reads of `x` return, when the graph has its values.
At the read of `y`, the two copies agree only because the reads of `x`, earlier in the log, read
the latest write `x := v`, so returned `v`: the induction's hypothesis. -/
theorem copy_last (v a b : Nat) (hval : (copyG v a b).ValOk) :
    ∀ r, (copyG v a b).isR r → (copyG v a b).ReadsLatest logC.idxOf r := by
  have hwf : (copyG v a b).Wf := wfB_iff.mp (by rfl)
  have hinj : ∀ e ∈ (copyG v a b).events, ∀ e' ∈ (copyG v a b).events,
      logC.idxOf e = logC.idxOf e' → e = e' := of_decide_eq_true (by rfl)
  have hx : ∀ e ∈ ([⟨1, 0⟩, ⟨2, 0⟩] : List Eid), (copyG v a b).isR e ∧ logC.idxOf e < 5 ∧
      ((copyG v a b).isW ⟨0, 0⟩ ∧ (copyG v a b).sameLoc e ⟨0, 0⟩ ∧
        logC.idxOf ⟨0, 0⟩ < logC.idxOf e ∧ ∀ w' ∈ (copyG v a b).events, (copyG v a b).isW w' →
          (copyG v a b).sameLoc e w' → logC.idxOf ⟨0, 0⟩ < logC.idxOf w' →
            ¬ logC.idxOf w' < logC.idxOf e) := of_decide_eq_true (by rfl)
  have key : ∀ r ∈ (copyG v a b).events, (copyG v a b).isR r → ∀ e ∈ (copyG v a b).events,
      ∀ e' ∈ (copyG v a b).events, e ≠ e' → (copyG v a b).sameLoc r e →
      (copyG v a b).sameLoc e e' → ((copyG v a b).isW e ∨ (copyG v a b).isW e') →
      logC.idxOf e ≤ logC.idxOf r → logC.idxOf e' ≤ logC.idxOf r →
      ordC e e' ∨ ordC e' e ∨ (r = ⟨0, 5⟩ ∧ copies e e') := of_decide_eq_true (by rfl)
  have hcoh : (copyG v a b).CohWith ordC := CohWith.of_events (ord := ordC) hwf
    (of_decide_eq_true (by rfl))
    (of_decide_eq_true (by rfl)) (of_decide_eq_true (by rfl))
  refine valLast_of_agreed hwf (rank_inj hinj) (fun _ _ h => h.1) hcoh fun r hr hlast => ?_
  refine orderedButUpTo_iff.mpr fun e he e' he' hne hre hl hw her he'r => ?_
  rcases key r ((mem_events r).mpr (mem_of_has hr)) hr e he e' he' hne hre hl hw her he'r with
    h | h | ⟨rfl, hcp⟩
  · exact .inl h
  · exact .inr (.inl h)
  · -- the copies agree: each read of `x` returned `v`, by the induction's hypothesis
    have hv : ∀ e ∈ ([⟨1, 0⟩, ⟨2, 0⟩] : List Eid), ((copyG v a b).lab e).bind Lab.rval? = some v :=
      fun e hm => by
        obtain ⟨hrx, h5, hl⟩ := hx e hm
        have h9 : logC.idxOf ⟨0, 5⟩ = 9 := by decide
        exact (hlast e hrx (by omega)).rval hval (latest_of hinj hl)
    have ha : some a = some v := hv ⟨1, 0⟩ (by decide)
    have hb : some b = some v := hv ⟨2, 0⟩ (by decide)
    cases ha; cases hb
    rcases (show copies e e' from hcp) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      exact .inr (.inr (.inl ⟨.na, .na, 1, _, rfl, rfl⟩))

/-- **The re-choice of `copyG` along the log is SC**, for every value, when the graph has its
values and obeys the rule for sourceless reads (`Graph.sc_rechoose_of_valLast`, through
`copy_last`). -/
theorem copy_sc (v a b : Nat) (hval : (copyG v a b).ValOk) :
    ((copyG v a b).rechoose logC.idxOf).Wf ∧
      (SC.cat : Cat Mo Nat Nat Empty).cons .anyValue ((copyG v a b).rechoose logC.idxOf) := by
  have hwf : (copyG v a b).Wf := wfB_iff.mp (by rfl)
  have hinj : ∀ e ∈ (copyG v a b).events, ∀ e' ∈ (copyG v a b).events,
      logC.idxOf e = logC.idxOf e' → e = e' := of_decide_eq_true (by rfl)
  exact (sc_rechoose_of_readsLatest (src := .anyValue) hwf hval trivial (rank_inj hinj)
    (fun e e' h => po_sub_of_events (r := fun e e' => logC.idxOf e < logC.idxOf e')
      (of_decide_eq_true (by rfl)) (fun _ _ _ => Nat.lt_trans) e e' h)
    (fun e e' h => cau_sub_of_events (r := fun e e' => logC.idxOf e < logC.idxOf e')
      (of_decide_eq_true (by rfl)) e e' h)
    (copy_last v a b hval)).imp_right And.left

/-! ## What the order cannot give: load buffering of one value -/

/-- thread `0` writes `x := 1` and `y := 1` and spawns threads `1` and `2`; thread `1` reads `x`,
from thread `2`'s write, then writes `y := 1`; thread `2` reads `y`, from thread `1`'s write, then
writes `x := 1` -/
abbrev lbG : Gr :=
  mkG [[.wr .na 0 1, .wr .na 1 1, .spawn 1, .spawn 2], [.rd .rlx 0 1, .wr .rlx 1 1],
    [.rd .rlx 1 1, .wr .rlx 0 1]] [(⟨1, 0⟩, ⟨2, 1⟩), (⟨2, 0⟩, ⟨1, 1⟩)]
    [(⟨0, 0⟩, ⟨2, 1⟩), (⟨0, 1⟩, ⟨1, 1⟩)]

/-- a sequential run of `lbG`: thread `0`, thread `1`, then thread `2` -/
def linLB : List Eid := [⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 3⟩, ⟨1, 0⟩, ⟨1, 1⟩, ⟨2, 0⟩, ⟨2, 1⟩]

theorem lb_wf : lbG.Wf := wfB_iff.mp (by decide +kernel)

/-- **The coherence-only model accepts load buffering.** -/
theorem lb_coh : coh.cons .forbidden lbG := cons_of_check (by decide +kernel) (by decide +kernel)

/-- **RC11 does not.** -/
theorem lb_not_rc11 : ¬ rc11.cons .forbidden lbG :=
  not_cons_of_checkPair (by decide +kernel) (by decide +kernel)

/-- **No order serves**: an order holding program order, in which each read's source comes before
it (`Graph.CohWith`), goes forward in no rank, so neither `Graph.sc_rechoose_agreed` nor
`Graph.valLast_of_agreed` applies, nor an `AgreedOrder`. -/
theorem lb_never (ord : Rel) (τ : Eid → Nat) (hτ : ∀ a b, ord a b → τ a < τ b)
    (hpo : Rel.Sub lbG.po ord) (hcoh : lbG.CohWith ord) : False := by
  have h1 := hτ _ _ (hpo _ _ (.single (by decide +kernel : lbG.poStep ⟨1, 0⟩ ⟨1, 1⟩)))
  have h2 := hτ _ _ (hcoh.rf_ord ⟨2, 0⟩ ⟨1, 1⟩ (by decide +kernel))
  have h3 := hτ _ _ (hpo _ _ (.single (by decide +kernel : lbG.poStep ⟨2, 0⟩ ⟨2, 1⟩)))
  have h4 := hτ _ _ (hcoh.rf_ord ⟨1, 0⟩ ⟨2, 1⟩ (by decide +kernel))
  omega

/-- **Yet along the sequential run every read reads the latest write**, `x := 1` and `y := 1`
before the read of `x`, so the exact form gives an SC re-choice, every read's source writing what
it wrote (`Graph.sc_rechoose_of_readsLatest`). -/
theorem lb_sc :
    (lbG.rechoose linLB.idxOf).Wf ∧
      (SC.cat : Cat Mo Nat Nat Empty).cons .forbidden (lbG.rechoose linLB.idxOf) ∧
      ∀ r, ((lbG.rechoose linLB.idxOf).rf r).bind (fun w => (lbG.lab w).bind Lab.wval?) =
        (lbG.rf r).bind (fun w => (lbG.lab w).bind Lab.wval?) := by
  have hinj : ∀ e ∈ lbG.events, ∀ e' ∈ lbG.events, linLB.idxOf e = linLB.idxOf e' → e = e' := by
    decide +kernel
  have hR : ∀ r ∈ lbG.events, lbG.isR r → r = ⟨1, 0⟩ ∨ r = ⟨2, 0⟩ := by decide +kernel
  refine sc_rechoose_of_readsLatest lb_wf lb_coh.1 lb_coh.2.1 (rank_inj hinj)
    (fun e e' h => po_sub_of_events (r := fun e e' => linLB.idxOf e < linLB.idxOf e')
      (by decide +kernel) (fun _ _ _ => Nat.lt_trans) e e' h)
    (fun e e' h => cau_sub_of_events (r := fun e e' => linLB.idxOf e < linLB.idxOf e')
      (by decide +kernel) e e' h) fun r hr => ?_
  rcases hR r ((mem_events r).mpr (mem_of_has hr)) hr with rfl | rfl
  · show (lbG.latestW linLB.idxOf ⟨1, 0⟩).bind _ = _
    rw [latest_of (w := ⟨0, 0⟩) hinj (by decide +kernel)]
    decide +kernel
  · show (lbG.latestW linLB.idxOf ⟨2, 0⟩).bind _ = _
    rw [latest_of (w := ⟨1, 1⟩) hinj (by decide +kernel)]
    decide +kernel

/-! ## Values that differ: the hypothesis fails at program order -/

/-- `join2` with thread `2` writing `x := 2` -/
abbrev join2D : Gr := mkG (join2Thr 2) [(⟨0, 4⟩, ⟨1, 0⟩)] [(⟨2, 0⟩, ⟨1, 0⟩)]

/-- **Two writes of different values, unordered**: program order leaves a conflict unordered,
though a larger order, putting thread `2`'s write before thread `1`'s, orders it. -/
theorem join2D_not : ¬ join2D.OrderedBut join2D.po := fun h =>
  absurd (orderedBut_iff.mp (h.mono (po_sub_of_events (r := ofL ordJ) (by decide +kernel)
    (ofL_trans (by decide +kernel))))) (by decide +kernel)

/-- 2+2W with values that differ -/
abbrev w22D : Gr := mkG (w22Thr 2) [] w22Co

/-- **2+2W with values that differ**: program order leaves a conflict unordered. -/
theorem w22D_not : ¬ w22D.OrderedBut w22D.po := fun h =>
  absurd (orderedBut_iff.mp (h.mono (po_sub_of_events (r := ofL ordW) (by decide +kernel)
    (ofL_trans (by decide +kernel))))) (by decide +kernel)

/-! ## A binding's consistent runs -/

section Toy
open FVM.Tests.Memory.Binding.Safe
open FVM.Tests.Memory.Binding.Toy (TB)

/-- **The toy's consistent runs have an SC re-choice**: its only judged log is empty, and the graph
of the empty log has no event, so the empty order makes its races only between writes that
agree. -/
theorem toy_agreedSC :
    ConsRF Binding.notWrite Binding.notAccess TB.wholeModel toyQ trapK (TB.AgreedSC .forbidden) :=
  Binding.consRF_of_agreed fun L hL _ => by
    obtain rfl := toy_safeLogs hL
    have hnm := TB.graph_nil_mem
    have hW := TB.graph_nil_wf
    have hR : ∀ r, ¬ (TB.graph []).isR r := fun r hr => hnm r (mem_of_has hr)
    refine ⟨fun r w h => (hR r (hW.rf_dom r w h).1).elim, fun r hr => (hR r hr).elim,
      fun _ _ => False, ⟨fun a h => ?_, fun _ _ h => h.elim,
      fun a _ h => (hnm a (mem_of_po h).1).elim, fun a _ h => ?_, ⟨fun r w h => (hR r (hW.rf_dom r w h).1).elim,
      fun r w _ h => (hR r (hW.rf_dom r w h).1).elim, fun r _ hr => (hR r hr).elim⟩,
      fun a _ _ hl => ?_⟩⟩
    · cases h with
      | single h => exact h
      | tail _ h => exact h
    · obtain ⟨la, lb, ha, -, -⟩ := h
      exact (hnm a (mem_of_lab ha)).elim
    · obtain ⟨x, ha, -⟩ := hl
      exact (hnm a (mem_of_loc? ha)).elim

/-- **The transfer with that property of the runs** (`Binding.safe_of_sim`): the toy is safe. -/
example : TB.Safe toyQ trapK :=
  Binding.safe_of_sim (p := toyP) (k₀' := trapK) (keep' := fun _ => true) (drop' := fun _ => true)
    (Mdl' := fun _ => True) (RF := TB.AgreedSC .forbidden) (fun _ => trap_no_reports_ubAlways)
    trap_noFault (SimUB.of_no_ub fun _ _ _ hr _ _ => trap_no_ub hr)
    (SimFault.of_none fun _ _ _ hr _ _ => trap_no_unsupported hr) toy_agreedSC
    (Binding.NoGraphErr.of_allowed (fun _ _ _ h => nomatch h) fun _ _ h => h.elim)

end Toy

end FVM.Tests.Memory.Binding.DRF.Agreed
