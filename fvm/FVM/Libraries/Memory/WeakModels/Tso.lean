import FVM.Libraries.Memory.WeakModels.Rvwmo

/-!
# TSO, total store order

TSO as a model of the cat fragment (`Model.Cat`), over any mode type `Md` classified by
`ModeClass` (docs: weak memory models, "TSO, total store order"): RVWMO
(`FVM.Libraries.Memory.WeakModels.Rvwmo`) with a wider preserved program order, every load before
every later access and every access before every later store, as if every load acquired and every
store released. A store then a load of its thread stays unordered, as if the store waited in a
buffer while the load went ahead: store buffering is allowed, and message passing, load buffering
and independent reads of independent writes are not.

* **Preserved program order** `ppo`: RVWMO's (`Rvwmo.ppo`) with `[R] ; po ; [M]` and
  `[M] ; po ; [W]`.
* **Axioms** (`cat`): RVWMO's, with the main axiom `acyclic (co ∪ rfe ∪ fr ∪ ppo)` over the wider
  `ppo`.
* **Every graph TSO accepts RVWMO accepts** (`cons_rvwmo`): a wider `ppo` only adds edges to the
  main axiom's relation, so what is proved of RVWMO's graphs holds of TSO's.
* **No `po ∪ rf` cycle** in a consistent graph whose program order has none (`acyclic_porf`).
  Reads-from within a thread follows program order, by coherence; with those edges folded into
  program order, a cycle that keeps a reads-from edge between threads runs, between two such edges,
  from a read to a write in program order, an edge of `ppo`, so it is a cycle of the main axiom.
  Program order holds spawn and join edges, and the two new rules order accesses through them (load
  buffering through a spawned thread is forbidden), but a cycle of spawns and joins alone, with no
  access on it, breaks no axiom. So the hypothesis is needed: two threads that spawn each other are
  consistent and form a cycle of program order (`FVM.Tests.Memory.WeakModels.Tso`,
  `spawnG_cycle`).

**Two instruction sets.** TSO is RISC-V's Ztso extension, under which every load is acquire-RCpc
and every store release-RCpc, as herdtools7 7.58 writes it (`herd/libdir/riscv-tso.cat` with
`herd/libdir/riscv-tso-defs.cat`: RVWMO's rules and `r14 = [R];po;[M]`, `r15 = [M];po;[W]`), rule
2 left out as in RVWMO: `Rvwmo.rule2_sub` puts its pairs in `fr ; rfe`, which TSO's main axiom
contains too, but no theorem states that TSO with the rule accepts the same graphs. On graphs whose
modes carry no annotation, dependency or pairing, it orders the pairs x86-TSO orders (herdtools7
7.58's `herd/libdir/x86tso.cat`: `ghb = mfence ∪ implied ∪ WW(po) ∪ RM(po) ∪ rfe ∪ fr ∪ co`, with
`po-loc ∪ com` acyclic and locked read-modify-writes atomic), with `mfence` the fence that orders
every pair (rule 4) and a locked instruction an update (`Lab.upd`): it reads and writes, so the
two new rules order it with every access of its thread, as x86-TSO's implied barriers do.

**Credits.** x86-TSO is the model of Owens, Sarkar and Sewell (TPHOLs 2009); Ztso is an extension
of the RISC-V unprivileged specification; both here as herdtools7 writes them (docs: credits, "Weak
memory models"). herdtools7 (version 7.58) is copyright 2013-present Institut National de
Recherche en Informatique et en Automatique and the authors (Jade Alglave, Luc Maranget), under the
CeCILL-B licence (`fvm/LICENSES/CeCILL-B.txt`).
-/

namespace FVM.Memory.WeakModels

open FVM.Concurrency

namespace Tso
open Graph RE

variable {Md X V O : Type} [ModeClass Md] [DecidableEq X]

/-- **TSO's preserved program order**: RVWMO's (`Rvwmo.ppo`), with every load before every later
access, `[R] ; po ; [M]` (herd's `r14`), and every access before every later store,
`[M] ; po ; [W]` (`r15`). A store then a load stays unordered unless a fence, an annotation or an
update orders them. -/
def ppo : RE Md X V O :=
  union Rvwmo.ppo
    (union (seq (acc .read) (seq po Rvwmo.isM)) (seq Rvwmo.isM (seq po (acc .write))))

/-- the relation of the main axiom: `co ∪ rfe ∪ fr ∪ ppo` -/
def main : RE Md X V O := union co (union rfe (union frAll ppo))

/-- **TSO**: RVWMO's axioms (`Rvwmo.cat`), the main axiom over TSO's preserved program order. -/
def cat : Cat Md X V O where
  axs := [.acyclic Rvwmo.coh, .acyclic main, .empty (inter rmw (seq fre coe)), .irrefl atomicity,
    Cat.causalAx]
  hb := plus (union ppo rfe)

variable {G : Graph Md X V O}

/-- RVWMO's main relation is in TSO's. -/
theorem main_sub {a b : Eid} (h : (Rvwmo.main : RE Md X V O).den G a b) :
    (main : RE Md X V O).den G a b := by
  rcases h with h | h | h | h
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr (.inl h)))

/-- **Every graph TSO accepts RVWMO accepts**: TSO's main axiom is RVWMO's over a wider relation,
and its other axioms are RVWMO's. -/
theorem cons_rvwmo {src : Sourceless} (hc : (cat : Cat Md X V O).cons src G) :
    (Rvwmo.cat : Cat Md X V O).cons src G := by
  refine ⟨hc.1, hc.2.1, fun ax hm => ?_⟩
  simp only [Rvwmo.cat, List.mem_cons, List.mem_nil_iff, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact hc.2.2 _ (by simp [cat])
  · exact Acyclic.mono (fun _ _ h => main_sub h) (hc.2.2 (.acyclic main) (by simp [cat]))
  · exact hc.2.2 _ (by simp [cat])
  · exact hc.2.2 _ (by simp [cat])
  · exact hc.2.2 _ (by simp [cat])

/-- A load, then an access of its thread in program order: an edge of the main relation. -/
theorem main_of_po_read {a b : Eid} (ha : G.isR a) (hb : G.has Lab.isMem b) (h : G.po a b) :
    (main : RE Md X V O).den G a b :=
  .inr (.inr (.inr (.inr (.inl ⟨a, den_filt.mpr ⟨rfl, ha⟩, b, by rw [den_po]; exact h,
    den_filt.mpr ⟨rfl, hb⟩⟩))))

omit [ModeClass Md] [DecidableEq X] in
/-- A write is a memory access. -/
theorem isMem_of_isW {a : Eid} (h : G.isW a) : G.has Lab.isMem a :=
  let ⟨l, hl, hw⟩ := h; ⟨l, hl, by simp [Lab.isMem, hw]⟩

omit [ModeClass Md] in
/-- **Reads-from within a thread follows program order**, under coherence: a read before its
source in its thread would close a cycle of `po-loc ∪ com`. -/
theorem po_of_rf_int (hG : G.Wf) (hc : Acyclic ((Rvwmo.coh : RE Md X V O).den G)) {w r : Eid}
    (hrf : G.rf r = some w) (ht : w.tid = r.tid) : G.po w r := by
  obtain ⟨hr, hw, hl⟩ := hG.rf_dom r w hrf
  have hcom : (com : RE Md X V O).den G w r := .inl hrf
  rcases Nat.lt_trichotomy w.idx r.idx with h | h | h
  · exact .single (Graph.poStep_iff_union.mpr (.inl ⟨ht, h, mem_of_has hr⟩))
  · obtain rfl : w = r := Rvwmo.eid_ext ht h
    exact absurd (.single (.inr hcom)) (hc w)
  · have hpo : G.po r w := .single (Graph.poStep_iff_union.mpr (.inl ⟨ht.symm, h, mem_of_has hw⟩))
    have hpl : (poLoc : RE Md X V O).den G r w := ⟨by rw [den_po]; exact hpo, den_loc.mpr hl⟩
    exact absurd (.tail (.single (.inl hpl)) (.inr hcom)) (hc r)

/-- **A `po ∪ rf` path is program order, or it leaves its first event in program order towards a
write, follows the main relation to a read, and reaches its last event in program order**, under
coherence. -/
theorem porf_path (hG : G.Wf) (hc : Acyclic ((Rvwmo.coh : RE Md X V O).den G)) {a b : Eid}
    (h : Relation.TransGen G.porfStep a b) :
    G.po a b ∨ ∃ c d, (c = a ∨ G.po a c) ∧ G.isW c ∧
      Relation.TransGen ((main : RE Md X V O).den G) c d ∧ G.isR d ∧ (d = b ∨ G.po d b) := by
  have step : ∀ x y, G.porfStep x y →
      G.po x y ∨ ((main : RE Md X V O).den G x y ∧ G.isW x ∧ G.isR y) := by
    intro x y hxy
    rcases hxy with hpo | hrf
    · exact .inl (.single hpo)
    · obtain ⟨hr, hw, -⟩ := hG.rf_dom y x hrf
      by_cases ht : x.tid = y.tid
      · exact .inl (po_of_rf_int hG hc hrf ht)
      · obtain ⟨lx, hlx, -⟩ := hw
        obtain ⟨ly, hly, -⟩ := hr
        exact .inr ⟨.inr (.inl ⟨hrf, lx, ly, hlx, hly, by simpa using ht⟩),
          (hG.rf_dom y x hrf).2.1, (hG.rf_dom y x hrf).1⟩
  induction h with
  | single hxy =>
    rcases step _ _ hxy with h | ⟨hm, hw, hr⟩
    · exact .inl h
    · exact .inr ⟨_, _, .inl rfl, hw, .single hm, hr, .inl rfl⟩
  | tail _ hxy ih =>
    rcases step _ _ hxy with h | ⟨hm, hw, hr⟩
    · rcases ih with ih | ⟨c, d, hc', hwc, hcd, hrd, hdb⟩
      · exact .inl (.trans ih h)
      · refine .inr ⟨c, d, hc', hwc, hcd, hrd, .inr ?_⟩
        rcases hdb with rfl | hdb
        · exact h
        · exact .trans hdb h
    · rcases ih with ih | ⟨c, d, hc', hwc, hcd, hrd, hdb⟩
      · exact .inr ⟨_, _, .inr ih, hw, .single hm, hr, .inl rfl⟩
      · refine .inr ⟨c, _, hc', hwc, ?_, hr, .inl rfl⟩
        rcases hdb with rfl | hdb
        · exact .tail hcd hm
        · exact .tail (.tail hcd (main_of_po_read hrd (isMem_of_isW hw) hdb)) hm

/-- **No `po ∪ rf` cycle** in a well-formed graph TSO accepts whose program order has none: a cycle
with a reads-from edge between threads is a cycle of the main axiom (`porf_path`). A cycle of spawns
and joins alone, with no access on it, breaks no axiom of TSO, hence the hypothesis. -/
theorem acyclic_porf {src : Sourceless} (hG : G.Wf) (hc : (cat : Cat Md X V O).cons src G)
    (hpo : Acyclic G.po) : Acyclic G.porfStep := by
  have hcoh : Acyclic ((Rvwmo.coh : RE Md X V O).den G) :=
    hc.2.2 (.acyclic Rvwmo.coh) (by simp [cat])
  have hmain : Acyclic ((main : RE Md X V O).den G) := hc.2.2 (.acyclic main) (by simp [cat])
  intro a h
  rcases porf_path hG hcoh h with h | ⟨c, d, hac, hwc, hcd, hrd, hda⟩
  · exact hpo a (.single h)
  · have hdc : d = c ∨ G.po d c := by
      rcases hda with rfl | hda <;> rcases hac with rfl | hac
      · exact .inl rfl
      · exact .inr hac
      · exact .inr hda
      · exact .inr (.trans hda hac)
    rcases hdc with rfl | hdc
    · exact hmain d hcd
    · exact hmain c (.tail hcd (main_of_po_read hrd (isMem_of_isW hwc) hdc))

end Tso

end FVM.Memory.WeakModels
