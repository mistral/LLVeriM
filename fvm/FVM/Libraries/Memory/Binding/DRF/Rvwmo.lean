import FVM.Libraries.Memory.Binding.DRF.Lift
import FVM.Libraries.Memory.WeakModels.Rvwmo

/-!
# DRF-SC on one graph for RVWMO

RVWMO meets the five laws of a race measure (`FVM.Libraries.Memory.Binding.DRF.Laws`; docs:
bindings, "DRF-SC for any race measure"), so a graph RVWMO accepts with no race under that measure
is SC-consistent (`Rvwmo.sc_of_raceFree`, `Rvwmo.graphDrfSc`).

**The measure** (`Rvwmo.drfHb`) is `(po ∪ [RL] ; rfe ; [AQ])⁺`: program order, and a releasing
write read by an acquiring read of another thread. Two accesses act together when both are
sequentially consistent (`ModeClass.sc`: annotated, and exclusive or a read-modify-write;
`RaceRule.rvwmo`). The measure holds program order and synchronisation, never coherence nor a
reads-from edge between accesses that do not synchronise: RVWMO's own happens-before
`(ppo ∪ rfe)⁺` leaves load buffering race-free, and a measure that contains coherence leaves store
buffering race-free, and RVWMO allows both.

**The laws**, with the sequentially consistent accesses as `sync` and the main axiom's relation
`co ∪ rfe ∪ fr ∪ ppo`, transitively closed and restricted to them, as `so` (`Rvwmo.drfLaws`). A path
of the measure is program order alone, or goes through a synchronisation edge, and then
(`Rvwmo.drfHb_cases`) it leaves its first event in program order towards a releasing write (`ppo`
rule 6, `[M] ; po ; [RL]`), follows the main axiom's relation from there to the last acquiring read
(each synchronisation edge is `rfe`, and an acquiring read is ordered before the next releasing
write by rule 5, `[AQ] ; po ; [M]`), then reaches its last event in program order (rule 5 again).
So the measure between two accesses is program order or a path of the main relation
(`Rvwmo.drfHb_main`), and between two sequentially consistent accesses always a path of it (rule 7,
`[RCsc] ; po ; [RCsc]`, for program order alone). A communication edge is an edge of the main
relation, or reads-from within a thread, which coherence puts in program order
(`Rvwmo.com_main_or_po`). Law 3 needs program order acyclic: in a graph whose threads spawn each
other the measure, which holds program order, has a cycle, and RVWMO does not exclude it, since
none of its axioms orders a spawn; well-formed thread creation does (`Graph.SyncWf.po_acyclic`).

**What the theorem covers.** A graph is race-free when every two conflicting accesses are both
sequentially consistent or are ordered by program order and synchronisation. Synchronisation through
release and acquire accesses that are not sequentially consistent leaves the program racy: in
message passing, the run where the acquiring read of the flag reads before the releasing write
leaves the two flag accesses unordered (`FVM.Tests.Memory.Binding.DRF.Rvwmo`), much as RC11's
theorem covers only graphs whose synchronising accesses are SC. Code that orders plain accesses with
fences (`fence rw,w` before a store, `fence r,rw` after a load, the fence-based mapping of release
and acquire) stays racy too, since `together` sees two labels and not the fences around them. And
which accesses are sequentially consistent is `ModeClass.sc`'s to say: derived from access strengths
(`FVM.Libraries.Memory.WeakModels.Rvwmo`), it holds of annotated read-modify-writes, exclusive
accesses and the Zalasr extension's load-acquire and store-release; herd7's model reads the litmus
suite's `lw.aq` and `sw.rl` as release-consistent only, and code synchronised through accesses
classified so counts as racy.

**Programs.** The lift of `FVM.Libraries.Memory.Binding.DRF.Lift` takes this graph-level theorem
(H1) to a program that has a race witness (H2, `GraphProg.RaceWitness`): its SC graphs race-free,
every graph of it RVWMO accepts with acyclic program order is race-free and SC
(`Rvwmo.drf_sc_of_witness`). For one program this adds nothing to `Rvwmo.graphDrfSc`: H2 with
race-free SC graphs is the race-freedom half of the conclusion (`GraphProg.raceWitness_iff`).
Program-level DRF-SC for RVWMO needs H2 for a whole class of programs from a property of RVWMO's
graphs, and the prefix route gives none: on plain load buffering, a closed prefix that keeps an
event of either reading thread keeps all four of their events, and no SC graph has their labels. The
library proves no other route. Under a binding whose modes do not cite control dependencies, the
theorem is false: in `x = 0; r = x; if r = 1 then y = 1 ‖ y = 0; r = y; if r = 1 then x = 1` every
SC graph is race-free, since the reads return `0` and no thread writes the other's location, and
RVWMO accepts a racy load-buffering graph. No RISC-V program has that graph: every branch on a
loaded value is a syntactic control dependency, and `ppo` rule 11 orders the store after it. With
the dependencies cited, the same program has a race witness and is DRF-SC
(`FVM.Tests.Memory.Binding.DRF.Rvwmo`); whether every program whose modes cite their dependencies
has one, the library does not prove.
-/

namespace FVM.Concurrency.Graph

open RE

variable {Md X V O : Type} {G : Graph Md X V O}

/-! ## Memory accesses and program order -/

/-- An event whose label is a memory access passing a mode test is a memory access. -/
theorem has_isMem {p : Md → Bool} {a : Eid} (h : G.has (fun l => l.isMem && l.md p) a) :
    G.has Lab.isMem a :=
  let ⟨l, hl, hp⟩ := h
  ⟨l, hl, ((Bool.and_eq_true _ _).mp hp).1⟩

/-- An event with a location is a memory access. -/
theorem isMem_of_loc {a : Eid} {x : X} (h : G.loc? a = some x) : G.has Lab.isMem a := by
  unfold Graph.loc? at h
  cases hl : G.lab a with
  | none => simp [hl] at h
  | some l =>
    rw [hl] at h
    refine ⟨l, hl, ?_⟩
    cases l <;> simp_all [Lab.loc?, Lab.isMem, Lab.isR, Lab.isW]

/-- A communication edge joins two memory accesses. -/
theorem isMem_of_com (hG : G.Wf) {a b : Eid} (h : (com : RE Md X V O).den G a b) :
    G.has Lab.isMem a ∧ G.has Lab.isMem b :=
  let ⟨_, ha, hb⟩ := (com_conflict hG h).1
  ⟨isMem_of_loc ha, isMem_of_loc hb⟩

/-- Program order or equality, composed. -/
theorem po_opt_trans {a b c : Eid} (h1 : a = b ∨ G.po a b) (h2 : b = c ∨ G.po b c) :
    a = c ∨ G.po a c := by
  rcases h1 with rfl | h1
  · exact h2
  · rcases h2 with rfl | h2
    · exact .inr h1
    · exact .inr (Relation.TransGen.trans h1 h2)

end FVM.Concurrency.Graph

namespace FVM.Memory.Binding.Rvwmo

open FVM.Concurrency FVM.Memory.WeakModels FVM.Memory.WeakModels.Rvwmo
open Graph RE

variable {Md X V O : Type} [ModeClass Md]

/-- **Synchronisation** under RVWMO's DRF measure, `[RL] ; rfe ; [AQ]`: a releasing write read by
an acquiring read of another thread. -/
def sw : RE Md X V O := seq (accM ModeClass.rel) (seq rfe (accM ModeClass.acq))

/-- **RVWMO's DRF measure**, `(po ∪ [RL] ; rfe ; [AQ])⁺`: program order and synchronisation. It is
not the model's own happens-before `(ppo ∪ rfe)⁺` (`cat`), which contains reads-from between plain
accesses. -/
def drfHb : RE Md X V O := plus (union po sw)

end FVM.Memory.Binding.Rvwmo

namespace FVM.Memory.Binding

open FVM.Concurrency FVM.Memory.WeakModels

variable {Md X V O : Type} [ModeClass Md]

/-- **RVWMO's DRF measure as a race rule** (`Rvwmo.drfHb`): races measured with program order and
synchronisation, two accesses acting together when both are sequentially consistent. It measures
which graphs are race-free for DRF-SC (`Rvwmo.graphDrfSc`), not what a race does: an instruction
set gives every race a defined outcome, so a racing read reads the model's value and no race is an
error. -/
def RaceRule.rvwmo : RaceRule Md X V O where
  hb := (Rvwmo.drfHb : RE Md X V O).den
  together _ l _ l' := (l.isMem && l.md ModeClass.sc) && (l'.isMem && l'.md ModeClass.sc)
  read := .model
  err _ _ := Option.none

end FVM.Memory.Binding

namespace FVM.Memory.Binding.Rvwmo

open FVM.Concurrency FVM.Memory.WeakModels FVM.Memory.WeakModels.Rvwmo
open Graph RE

variable {Md X V O : Type} [ModeClass Md] [DecidableEq X] {G : Graph Md X V O}

/-! ## The measure's paths -/

/-- `ppo` rule 5, `[AQ] ; po ; [M]`, as an edge of the main axiom. -/
theorem main_of_acq_po {a b : Eid} (ha : G.has (fun l => l.isMem && l.md ModeClass.acq) a)
    (h : G.po a b) (hb : G.has Lab.isMem b) : (main : RE Md X V O).den G a b :=
  .inr (.inr (.inr (.inr (.inr (.inr (.inl
    ⟨a, den_filt.mpr ⟨rfl, ha⟩, b, den_po ▸ h, den_filt.mpr ⟨rfl, hb⟩⟩))))))

/-- `ppo` rule 6, `[M] ; po ; [RL]`, as an edge of the main axiom. -/
theorem main_of_po_rel {a b : Eid} (ha : G.has Lab.isMem a) (h : G.po a b)
    (hb : G.has (fun l => l.isMem && l.md ModeClass.rel) b) : (main : RE Md X V O).den G a b :=
  .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl
    ⟨a, den_filt.mpr ⟨rfl, ha⟩, b, den_po ▸ h, den_filt.mpr ⟨rfl, hb⟩⟩)))))))

/-- `ppo` rule 7, `[RCsc] ; po ; [RCsc]`, as an edge of the main axiom. -/
theorem main_of_sc_po {a b : Eid} (ha : G.has (fun l => l.isMem && l.md ModeClass.sc) a)
    (h : G.po a b) (hb : G.has (fun l => l.isMem && l.md ModeClass.sc) b) :
    (main : RE Md X V O).den G a b :=
  .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl
    ⟨a, den_filt.mpr ⟨rfl, ha⟩, b, den_po ▸ h, den_filt.mpr ⟨rfl, hb⟩⟩))))))))

/-- A synchronisation edge joins a releasing write to an acquiring read by an edge of the main
axiom (`rfe`). -/
theorem sw_main {a b : Eid} (h : (sw : RE Md X V O).den G a b) :
    G.has (fun l => l.isMem && l.md ModeClass.rel) a ∧ (main : RE Md X V O).den G a b ∧
      G.has (fun l => l.isMem && l.md ModeClass.acq) b := by
  obtain ⟨a', ha, b', hrfe, hb⟩ := h
  obtain ⟨rfl, hr⟩ := (den_filt (p := fun l => l.isMem && l.md ModeClass.rel)).mp ha
  obtain ⟨rfl, hq⟩ := (den_filt (p := fun l => l.isMem && l.md ModeClass.acq)).mp hb
  exact ⟨hr, .inr (.inl hrfe), hq⟩

/-- **A path of the measure is program order, or leaves its first event in program order towards
a releasing write, follows the main axiom's relation to an acquiring read, and reaches its last
event in program order.** -/
theorem drfHb_cases {a b : Eid} (h : (drfHb : RE Md X V O).den G a b) :
    G.po a b ∨ ∃ r q, (a = r ∨ G.po a r) ∧ G.has (fun l => l.isMem && l.md ModeClass.rel) r ∧
      Relation.TransGen ((main : RE Md X V O).den G) r q ∧
      G.has (fun l => l.isMem && l.md ModeClass.acq) q ∧ (q = b ∨ G.po q b) := by
  induction h with
  | single h =>
    rcases h with h | h
    · exact .inl (den_po ▸ h)
    · obtain ⟨hr, hm, hq⟩ := sw_main h
      exact .inr ⟨_, _, .inl rfl, hr, .single hm, hq, .inl rfl⟩
  | tail _ h ih =>
    rcases h with h | h
    · have h : G.po _ _ := den_po ▸ h
      rcases ih with ih | ⟨r, q, h1, hr, hrq, hq, h2⟩
      · exact .inl (Relation.TransGen.trans ih h)
      · exact .inr ⟨r, q, h1, hr, hrq, hq, po_opt_trans h2 (.inr h)⟩
    · obtain ⟨hr', hm, hq'⟩ := sw_main h
      rcases ih with ih | ⟨r, q, h1, hr, hrq, hq, h2⟩
      · exact .inr ⟨_, _, .inr ih, hr', .single hm, hq', .inl rfl⟩
      · refine .inr ⟨r, _, h1, hr, ?_, hq', .inl rfl⟩
        rcases h2 with rfl | h2
        · exact .tail hrq hm
        · exact .tail (.tail hrq (main_of_acq_po hq h2 (has_isMem hr'))) hm

/-- **The measure between two memory accesses is program order, or a path of the main axiom's
relation.** -/
theorem drfHb_main {a b : Eid} (h : (drfHb : RE Md X V O).den G a b) (ha : G.has Lab.isMem a)
    (hb : G.has Lab.isMem b) :
    G.po a b ∨ Relation.TransGen ((main : RE Md X V O).den G) a b := by
  rcases drfHb_cases h with h | ⟨r, q, h1, hr, hrq, hq, h2⟩
  · exact .inl h
  · refine .inr ?_
    have h1' : Relation.TransGen ((main : RE Md X V O).den G) a q := by
      rcases h1 with rfl | h1
      · exact hrq
      · exact (Relation.TransGen.single (main_of_po_rel ha h1 hr)).trans hrq
    rcases h2 with rfl | h2
    · exact h1'
    · exact .tail h1' (main_of_acq_po hq h2 hb)

/-- **The measure is irreflexive** when program order is acyclic and the main axiom holds: a cycle
through a synchronisation edge is a cycle of the main axiom's relation. -/
theorem drfHb_irrefl (hpo : Acyclic G.po) (hm : Acyclic ((main : RE Md X V O).den G)) (a : Eid) :
    ¬ (drfHb : RE Md X V O).den G a a := fun h => by
  rcases drfHb_cases h with h | ⟨r, q, h1, hr, hrq, hq, h2⟩
  · exact hpo a (.single h)
  · rcases po_opt_trans h2 h1 with rfl | hqr
    · exact hm q hrq
    · exact hm r (.tail hrq (main_of_acq_po hq hqr (has_isMem hr)))

/-! ## Communication -/

/-- **A communication edge is an edge of the main axiom, or reads-from in program order**, on a
graph that meets the coherence axiom: reads-from within a thread goes forward in it (a read that
reads its own write, or a later write of its thread, closes a cycle of `po-loc ∪ com`). -/
theorem com_main_or_po (hG : G.Wf) (hc : Acyclic ((coh : RE Md X V O).den G)) {a b : Eid}
    (h : (com : RE Md X V O).den G a b) :
    (main : RE Md X V O).den G a b ∨ (G.rf b = some a ∧ G.po a b) := by
  rcases h with hrf | hco | hfr
  · obtain ⟨hmb, hma⟩ := mem_of_rf hG hrf
    by_cases ht : a.tid = b.tid
    · refine .inr ⟨hrf, ?_⟩
      rcases Nat.lt_trichotomy a.idx b.idx with hi | hi | hi
      · exact .single (poStep_iff_union.mpr (.inl ⟨ht, hi, hmb⟩))
      · obtain rfl := eid_ext ht hi
        exact absurd (.single (.inr (.inl hrf))) (hc a)
      · exfalso
        have hpo : (po : RE Md X V O).den G b a := by
          rw [den_po]; exact .single (poStep_iff_union.mpr (.inl ⟨ht.symm, hi, hma⟩))
        exact hc b (.tail (.single (.inl ⟨hpo, den_loc.mpr (hG.rf_dom b a hrf).2.2⟩))
          (.inr (.inl hrf)))
    · obtain ⟨la, hla⟩ := Option.isSome_iff_exists.mp hma
      obtain ⟨lb, hlb⟩ := Option.isSome_iff_exists.mp hmb
      exact .inl (.inr (.inl ⟨hrf, la, lb, hla, hlb, decide_eq_true ht⟩))
  · exact .inl (.inl hco)
  · exact .inl (.inr (.inr (.inl hfr)))

/-! ## The five laws -/

/-- **RVWMO meets the five laws** with its DRF measure, on a well-formed graph it accepts whose
program order is acyclic and that has no race under the measure: the sequentially consistent
accesses are `sync`, and the main axiom's relation, transitively closed and restricted to them, is
`so`. -/
theorem drfLaws {src : Sourceless} (hG : G.Wf) (hc : (cat : Cat Md X V O).cons src G)
    (hpo : Acyclic G.po) (hfree : G.RaceFreeR (RaceRule.rvwmo : RaceRule Md X V O)) :
    DrfLaws G.po ((com : RE Md X V O).den G) ((drfHb : RE Md X V O).den G)
      (fun a b => G.has (fun l => l.isMem && l.md ModeClass.sc) a ∧
        G.has (fun l => l.isMem && l.md ModeClass.sc) b ∧
        Relation.TransGen ((main : RE Md X V O).den G) a b)
      (G.has fun l => l.isMem && l.md ModeClass.sc) := by
  have hcoh : Acyclic ((coh : RE Md X V O).den G) := hc.2.2 _ (List.Mem.head _)
  have hm : Acyclic ((main : RE Md X V O).den G) := hc.2.2 _ (.tail _ (List.Mem.head _))
  have hirr := drfHb_irrefl hpo hm
  refine DrfLaws.ofParts (fun a b h => .single (.inl (den_po ▸ h))) (fun a b h => ?_)
    (fun a b h hba => ?_) (fun a b h ha hb => ⟨ha, hb, ?_⟩) (fun _ _ _ => Relation.TransGen.trans)
    hirr (fun _ _ h => ⟨h.1, h.2.1⟩) (fun a b ha hb h => .single ⟨ha, hb, ?_⟩)
    (fun a h => hm a (transGen_flatten (transGen_mono (fun _ _ h => h.2.2) h)))
  · -- race freedom
    have hne : a ≠ b := fun e => by subst e; exact hcoh a (.single (.inr h))
    rcases hfree.com hG h hne with ⟨la, lb, hla, hlb, ht⟩ | h' | h'
    · have ht := (Bool.and_eq_true _ _).mp ht
      exact .inl ⟨⟨la, hla, ht.1⟩, ⟨lb, hlb, ht.2⟩⟩
    · exact .inr (.inl h')
    · exact .inr (.inr h')
  · -- coherence agreement
    obtain ⟨ma, mb⟩ := isMem_of_com hG h
    rcases drfHb_main hba mb ma with hp | hp
    · exact hcoh a (.tail (.single (.inr h)) (.inl ⟨by rw [den_po]; exact hp,
        den_loc.mpr (sameLoc_symm (com_conflict hG h).1)⟩))
    · rcases com_main_or_po hG hcoh h with h' | ⟨-, h'⟩
      · exact hm a ((Relation.TransGen.single h').trans hp)
      · exact hirr a ((Relation.TransGen.single (.inl (den_po ▸ h'))).trans hba)
  · -- `so` contains communication between synchronising accesses
    rcases com_main_or_po hG hcoh h with h' | ⟨-, h'⟩
    · exact .single h'
    · exact .single (main_of_sc_po ha h' hb)
  · -- the measure between synchronising accesses is in `so`
    rcases drfHb_main h (has_isMem ha) (has_isMem hb) with h | h
    · exact .single (main_of_sc_po ha h hb)
    · exact h

/-- **DRF-SC on one graph for RVWMO**: a well-formed graph RVWMO accepts, whose program order is
acyclic and that has no race under RVWMO's DRF measure, is SC-consistent. -/
theorem sc_of_raceFree {src : Sourceless} (hG : G.Wf) (hc : (cat : Cat Md X V O).cons src G)
    (hpo : Acyclic G.po) (hfree : G.RaceFreeR (RaceRule.rvwmo : RaceRule Md X V O)) :
    (SC.cat : Cat Md X V O).cons src G :=
  (drfLaws hG hc hpo hfree).sc_cons hc.1 hc.2.1 (hc.2.2 _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (hc.2.2 _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))

/-- **Graph-level DRF-SC for RVWMO** (H1, `GraphDrfSc`) under its DRF measure, for the graphs
whose program order is acyclic. -/
theorem graphDrfSc (src : Sourceless) :
    GraphDrfSc (fun G => Acyclic G.po ∧ (cat : Cat Md X V O).cons src G) RaceRule.rvwmo src :=
  fun _ hG hc hfree => sc_of_raceFree hG hc.2 hc.1 hfree

/-- **DRF-SC for a program under RVWMO, given its race witness**: if the SC graphs of `P` are
race-free under RVWMO's DRF measure, and every racy graph of `P` that RVWMO accepts with acyclic
program order has a racy SC graph of `P` (H2), every graph of `P` that RVWMO accepts with acyclic
program order is race-free and SC-consistent (`GraphProg.drf_sc_of_witness` with `graphDrfSc`).
For one program this adds nothing to `graphDrfSc`: H2 with race-free SC graphs is the
race-freedom half of the conclusion (`GraphProg.raceWitness_iff`), so the theorem has content only
where H2 comes for a class of programs from a property of RVWMO's graphs, which the library does
not give. H2 holds for load buffering whose writes cite their control dependencies, and fails when
they do not (`FVM.Tests.Memory.Binding.DRF.Rvwmo`). -/
theorem drf_sc_of_witness {P : GraphProg Md X V O} {src : Sourceless}
    (h2 : P.RaceWitness (fun G => Acyclic G.po ∧ (cat : Cat Md X V O).cons src G)
      RaceRule.rvwmo src)
    (hdrf : P.ScRaceFreeR RaceRule.rvwmo src) {G : Graph Md X V O} (hP : P.runs G.lab)
    (hG : G.Wf) (hpo : Acyclic G.po) (hc : (cat : Cat Md X V O).cons src G) :
    G.RaceFreeR RaceRule.rvwmo ∧ (SC.cat : Cat Md X V O).cons src G :=
  GraphProg.drf_sc_of_witness (graphDrfSc src) h2 hdrf hP hG ⟨hpo, hc⟩

end FVM.Memory.Binding.Rvwmo
