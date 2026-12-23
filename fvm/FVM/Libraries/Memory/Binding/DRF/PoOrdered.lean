import FVM.Libraries.Memory.Binding.DRF.Lift
import FVM.Libraries.Memory.WeakModels.Coh

/-!
# Race freedom by program order

A program whose only synchronisation is program order (thread creation, joins and barriers
included) and whose conflicting accesses are all ordered by it has, under a model that keeps
communication along program order, sequentially consistent executions in which every read's
source is fixed by the event set (docs: bindings, "Race freedom by program order"). Provisional:
this module has no language user yet, so a release may change or remove it without an alias (docs:
building a language on FVM, "Keeping in step with FVM").

* **Race freedom by program order** (`Graph.PoOrdered`): two distinct accesses to one location,
  one a write, are related by program order. It reads the events' kinds, locations and program
  order only, never a value or a source, so it is a property of the event set
  (`Graph.PoOrdered.of_shape`, for graphs of one shape, `Graph.SameShape`). It is race freedom
  under a measure whose order is program order and in which no two accesses act together
  (`Graph.raceFreeR_iff_poOrdered`, `RaceRule.po`); the race witness of DRF-SC for any race
  measure holds for that measure on a program whose accepted graphs have the shapes of its SC
  graphs (`GraphProg.raceWitness_of_shape`).
* **The model's obligation** (`Graph.CommPo`): reads-from, coherence and from-reads, of sourceless
  reads too, run along program order. A model gives it on the well-formed graphs it accepts that
  are race-free by program order when no communication edge goes against program order
  (`Graph.CommPo.of_back`): every model with SC per location does (`Graph.CommPo.of_locCat`,
  `Graph.CommPo.of_sc`), and every model whose happens-before contains program order and that keeps
  RC11's coherence axiom `irrefl (hb ; eco?)` (`Graph.CommPo.of_hb`): RC11
  (`Graph.CommPo.of_rc11`) and coherence-only in its happens-before formulation
  (`Graph.CommPo.of_cohHb`).
* **Sequential consistency** (`Graph.CommPo.sc_cons_iff`): with communication along program order,
  SC accepts a graph exactly when it takes its sources' values, meets the rule for sourceless
  reads, has acyclic program order and meets the causal axiom; acyclic `po ∪ cau` gives the last
  two (`Graph.CommPo.causalAx_holds`), and a graph any model accepts is then SC
  (`Graph.CommPo.sc_of_cons`).
* **One source per read** (`Graph.CommPo.rf_latest`, `Graph.CommPo.rf_none_latest`): a read reads
  the latest write to its location before it in program order, or no write when there is none, so
  two such graphs of one shape and with the same reads give every read the same source
  (`Graph.rf_eq_of_shape`).

The link to a binding's logs, the `hdrf` link of the chain, is
`FVM.Libraries.Memory.Binding.DRF.PoOrderedLogs`.

**Credits.** That race-free programs have only sequentially consistent executions is the DRF-SC
property (S. V. Adve, M. D. Hill, "Weak Ordering — A New Definition", ISCA 1990), and SC per
location is the uniproc condition of herd's models (J. Alglave, L. Maranget, M. Tautschnig,
"Herding Cats", TOPLAS 36(2), 2014) (docs: credits, "Bindings").
-/

namespace FVM.Concurrency

open FVM.Memory.Binding FVM.Memory.WeakModels RE

variable {Md X V O : Type}

namespace Graph

/-- **Conflicting accesses are ordered by program order**: two distinct events at one location,
one of them a write, are related by program order one way. Provisional. Program order carries the
edges of thread creation, joins and barriers, so this is race freedom for a program whose only
synchronisation they are. -/
def PoOrdered (G : Graph Md X V O) : Prop :=
  ∀ a b, a ≠ b → G.sameLoc a b → (G.isW a ∨ G.isW b) → G.po a b ∨ G.po b a

/-- **Two graphs of one shape**: the same program order, the same writes and the same locations.
Provisional. The values read and written, and the sources, may differ. -/
def SameShape (H G : Graph Md X V O) : Prop :=
  (∀ a b, H.po a b ↔ G.po a b) ∧ (∀ e, H.isW e ↔ G.isW e) ∧ (∀ e, H.loc? e = G.loc? e)

/-- **Communication runs along program order**: a read's source comes before it, coherence and
from-reads follow program order, and a read of no write precedes every write to its location.
Provisional. It is what a model must give, on the graphs it accepts that are race-free by program
order, for them to be sequentially consistent (`CommPo.sc_cons_iff`) with one source per read
(`CommPo.rf_latest`). -/
structure CommPo (G : Graph Md X V O) : Prop where
  /-- a read's source precedes it in program order -/
  rf : ∀ r w, G.rf r = some w → G.po w r
  /-- coherence runs along program order -/
  co : ∀ a b, G.co a b → G.po a b
  /-- a read precedes in program order every write after its source in coherence -/
  fr : ∀ r w, G.fr r w → G.po r w
  /-- a read of no write precedes in program order every write to its location -/
  frNone : ∀ r w, G.frNone r w → G.po r w

/-- The two events of a pair at one location have labels. -/
private theorem labs_of_sameLoc {G : Graph Md X V O} {a b : Eid} (h : G.sameLoc a b) :
    (∃ la, G.lab a = some la) ∧ ∃ lb, G.lab b = some lb := by
  obtain ⟨x, ha, hb⟩ := h
  refine ⟨?_, ?_⟩
  · cases hl : G.lab a with
    | none => simp [Graph.loc?, hl] at ha
    | some l => exact ⟨l, rfl⟩
  · cases hl : G.lab b with
    | none => simp [Graph.loc?, hl] at hb
    | some l => exact ⟨l, rfl⟩

/-- **Race freedom by program order is a property of the event set**: it reads program order,
writes and locations only. Provisional. -/
theorem PoOrdered.of_shape {H G : Graph Md X V O} (hs : H.SameShape G) (h : H.PoOrdered) :
    G.PoOrdered := by
  obtain ⟨hpo, hw, hl⟩ := hs
  intro a b hne hab hab'
  have hab₁ : H.sameLoc a b := by
    obtain ⟨x, ha, hb⟩ := hab
    exact ⟨x, (hl a).trans ha, (hl b).trans hb⟩
  exact (h a b hne hab₁ (hab'.imp (hw a).mpr (hw b).mpr)).imp (hpo a b).mp (hpo b a).mp

/-- **Conflicting pairs of one thread are ordered by program order**: a graph whose conflicting
pairs are each one thread's, as a program's whose threads each write only what no other thread
accesses, is race-free by program order. Provisional. -/
theorem PoOrdered.of_sameThread {G : Graph Md X V O}
    (h : ∀ a b, a ≠ b → G.sameLoc a b → (G.isW a ∨ G.isW b) → a.tid = b.tid) : G.PoOrdered := by
  intro a b hne hl hw
  have ht := h a b hne hl hw
  obtain ⟨⟨la, ha⟩, ⟨lb, hb⟩⟩ := labs_of_sameLoc hl
  have hidx : a.idx ≠ b.idx := fun hi => hne (by cases a; cases b; simp_all)
  rcases Nat.lt_or_gt_of_ne hidx with hlt | hgt
  · exact .inl (Relation.TransGen.single ⟨la, lb, ha, hb, .inl ⟨ht, hlt⟩⟩)
  · exact .inr (Relation.TransGen.single ⟨lb, la, hb, ha, .inl ⟨ht.symm, hgt⟩⟩)

/-- **Race freedom by program order is race freedom under a measure** whose order is program order
and in which no two accesses act together. Provisional. -/
theorem raceFreeR_iff_poOrdered {G : Graph Md X V O} {r : RaceRule Md X V O} (hhb : r.hb G = G.po)
    (htog : ∀ t l t' l', r.together t l t' l' = false) : G.RaceFreeR r ↔ G.PoOrdered := by
  constructor
  · intro h a b hne hl hw
    refine Classical.byContradiction fun hn => h a b ⟨hne, hl, hw, ?_, ?_, ?_⟩
    · obtain ⟨⟨la, ha⟩, ⟨lb, hb⟩⟩ := labs_of_sameLoc hl
      exact ⟨la, lb, ha, hb, htog _ _ _ _⟩
    · rw [hhb]; exact fun h' => hn (.inl h')
    · rw [hhb]; exact fun h' => hn (.inr h')
  · rintro h a b ⟨hne, hl, hw, -, hab, hba⟩
    rw [hhb] at hab hba
    exact (h a b hne hl hw).elim hab hba

namespace CommPo

variable {G : Graph Md X V O}

/-- **Communication along program order from its back edges**: on a well-formed graph race-free by
program order, it holds when no read reads from itself and no communication edge between two
accesses to one location goes against program order. Provisional. -/
theorem of_back (hW : G.Wf) (hpo : G.PoOrdered) (hrf : ∀ a, G.rf a ≠ some a)
    (hback : ∀ a b, (com : RE Md X V O).den G a b → G.sameLoc a b → ¬ G.po b a) : G.CommPo := by
  have along : ∀ a b, (com : RE Md X V O).den G a b → a ≠ b → G.sameLoc a b →
      (G.isW a ∨ G.isW b) → G.po a b := fun a b hc hne hl hw =>
    (hpo a b hne hl hw).resolve_right (hback a b hc hl)
  refine ⟨fun r w h => ?_, fun a b h => ?_, fun r w h => ?_, fun r w h => ?_⟩
  · obtain ⟨-, hw, hl⟩ := hW.rf_dom r w h
    exact along w r (.inl h) (fun e => hrf r (e ▸ h)) (sameLoc_symm hl) (.inl hw)
  · obtain ⟨ha, -, hl⟩ := hW.co_dom a b h
    exact along a b (.inr (.inl h)) (fun e => hW.co_irrefl a (e ▸ h)) hl (.inl ha)
  · obtain ⟨hne, w0, h0, hco⟩ := h
    have hl : G.sameLoc r w := sameLoc_trans (hW.rf_dom r w0 h0).2.2 (hW.co_dom w0 w hco).2.2
    exact along r w (.inr (.inr (.inl ⟨hne, w0, h0, hco⟩))) hne hl
      (.inr (hW.co_dom w0 w hco).2.1)
  · obtain ⟨hne, -, -, hw, hl⟩ := id h
    exact along r w (.inr (.inr (.inr h))) hne hl (.inr hw)

/-- **A model with SC per location keeps communication along program order** on the well-formed
graphs it accepts that are race-free by program order (`Coh.locCat`). Provisional. -/
theorem of_locCat [DecidableEq X] {src : Sourceless} (hW : G.Wf)
    (hc : (Coh.locCat : Cat Md X V O).cons src G) (hpo : G.PoOrdered) : G.CommPo := by
  have hac : Acyclic ((Coh.locOrd : RE Md X V O).den G) :=
    hc.2.2 (.acyclic _) (by simp [Coh.locCat])
  refine of_back hW hpo (fun a h => hac a (.single (.inr (.inl h)))) fun a b h hl hba => ?_
  exact hac a (.tail (.single (.inr h)) (.inl ⟨den_po ▸ hba, den_loc.mpr (sameLoc_symm hl)⟩))

/-- **SC keeps communication along program order** on the well-formed graphs it accepts that are
race-free by program order. Provisional. -/
theorem of_sc {src : Sourceless} (hW : G.Wf) (hc : (SC.cat : Cat Md X V O).cons src G)
    (hpo : G.PoOrdered) : G.CommPo := by
  have hac := SC.acyclic_of_cons hc
  refine of_back hW hpo (fun a h => hac a (.single (.inr (.inl h)))) fun a b h _ hba => ?_
  exact hac a (.tail (.single (.inr h)) (SC.po_sub_ord _ _ hba))

/-- **Coherence against happens-before keeps communication along program order**: on a
well-formed graph race-free by program order in which no read reads from itself, a happens-before
that contains program order and RC11's coherence axiom `irrefl (hb ; eco?)` give it, a
communication edge against program order closing `hb ; eco`. Provisional. -/
theorem of_hb (hW : G.Wf) (hpo : G.PoOrdered) (hrf : ∀ a, G.rf a ≠ some a) {hb : RE Md X V O}
    (hsub : Rel.Sub G.po (hb.den G)) (hcoh : Irrefl ((seq hb (opt eco) : RE Md X V O).den G)) :
    G.CommPo :=
  of_back hW hpo hrf fun a b h _ hba => hcoh b ⟨a, hsub b a hba, .inr (.single h)⟩

/-- **RC11 keeps communication along program order** on the well-formed graphs it accepts that
are race-free by program order, over either release sequence: its coherence axiom
`irrefl (hb ; eco?)` with program order inside happens-before, and no read reads from itself since
`po ∪ rf` is acyclic. Provisional. -/
theorem of_rc11 [ModeClass Md] [DecidableEq X] {rs : RE Md X V O} {src : Sourceless} (hW : G.Wf)
    (hc : (RC11.cat rs : Cat Md X V O).cons src G) (hpo : G.PoOrdered) : G.CommPo := by
  have hporf : Acyclic ((RE.union RE.po RE.rf : RE Md X V O).den G) :=
    hc.2.2 (.acyclic _) (by simp [RC11.cat])
  exact of_hb hW hpo (fun a h => hporf a (.single (.inr h))) (RC11.po_sub_hb rs)
    (hc.2.2 (.irrefl _) (by simp [RC11.cat, RC11.cohAxs]))

/-- **Coherence-only in its happens-before formulation keeps communication along program order**
on the well-formed graphs it accepts that are race-free by program order: RC11's coherence axiom,
and no read reads from itself (`Coh.rf_irrefl`). Provisional. -/
theorem of_cohHb [ModeClass Md] [DecidableEq X] {rs : RE Md X V O} {src : Sourceless}
    (hW : G.Wf) (hc : (Coh.cat rs : Cat Md X V O).cons src G) (hpo : G.PoOrdered) : G.CommPo :=
  of_hb hW hpo (fun a h => Coh.rf_irrefl hW hc a h) (RC11.po_sub_hb rs)
    (hc.2.2 (.irrefl _) (by simp [Coh.cat, RC11.cohAxs]))

variable (hcp : G.CommPo)
include hcp

/-- **SC's order lies inside program order.** Provisional. -/
theorem ord_sub : Rel.Sub ((SC.ord : RE Md X V O).den G) G.po := by
  intro a b h
  rcases h with h | h | h | h | h
  · rwa [den_po] at h
  · exact hcp.rf _ _ h
  · exact hcp.co _ _ h
  · exact hcp.fr _ _ h
  · exact hcp.frNone _ _ h

/-- **The causal axiom from acyclic `po ∪ cau`**: reads-from lies inside program order, so a cycle
of `po ∪ rf ∪ cau` is one of `po ∪ cau`. Provisional. -/
theorem causalAx_holds (hpc : Acyclic (Rel.union G.po G.cau)) :
    (Cat.causalAx : Ax Md X V O).holds G := by
  rw [Graph.causalAx_iff]
  intro a b hcau hback
  have hsub : Rel.Sub G.porfc (Rel.union G.po G.cau) := by
    intro x y hxy
    rcases hxy with (hxy | hxy) | hxy
    · exact .inl hxy
    · exact .inl (hcp.rf _ _ hxy)
    · exact .inr hxy
  rcases hback with rfl | hT
  · exact hpc _ (.single (.inr hcau))
  · exact hpc a ((Relation.TransGen.single (.inr hcau)).trans (transGen_mono hsub hT))

/-- **Sequential consistency under communication along program order**: SC accepts the graph
exactly when it takes its sources' values, meets the rule for sourceless reads, has acyclic program
order and meets the causal axiom. Provisional. -/
theorem sc_cons_iff {src : Sourceless} :
    (SC.cat : Cat Md X V O).cons src G ↔
      G.ValOk ∧ src.ok G ∧ Acyclic G.po ∧ (Cat.causalAx : Ax Md X V O).holds G := by
  constructor
  · intro h
    exact ⟨h.1, h.2.1, Acyclic.mono SC.po_sub_ord (SC.acyclic_of_cons h),
      h.2.2 Cat.causalAx (by simp [SC.cat])⟩
  · rintro ⟨hval, hsrc, hpoA, hcau⟩
    refine ⟨hval, hsrc, fun ax hax => ?_⟩
    simp only [SC.cat, List.mem_cons, List.not_mem_nil, or_false] at hax
    rcases hax with rfl | rfl | rfl
    · exact Acyclic.mono hcp.ord_sub hpoA
    · rintro a ⟨m, hm, n, hfr, hco⟩
      obtain ⟨rfl, -⟩ := den_filt.mp hm
      exact hpoA a (.tail (.single (hcp.ord_sub a n (.inr (.inr (.inr hfr))))) (hcp.co _ _ hco))
    · exact hcau

/-- **A graph a model accepts, with communication along program order and acyclic `po ∪ cau`, is
SC**: the model gives the sources' values and the rule for sourceless reads, and acyclic `po ∪ cau`
the rest (`sc_cons_iff`, `causalAx_holds`). Provisional. Its axioms are not read: communication
along program order is what a model must give, on its own graphs. -/
theorem sc_of_cons {c : Cat Md X V O} {src : Sourceless} (hc : c.cons src G)
    (hpc : Acyclic (Rel.union G.po G.cau)) : (SC.cat : Cat Md X V O).cons src G :=
  hcp.sc_cons_iff.mpr ⟨hc.1, hc.2.1, Acyclic.mono (fun _ _ h => .inl h) hpc, hcp.causalAx_holds hpc⟩

/-- **One source per read**: a read with a source reads a write before it in program order, and
every other write to its location before it in program order comes before that write. Provisional.
-/
theorem rf_latest (hW : G.Wf) (hpoA : Acyclic G.po) {r w : Eid} (h : G.rf r = some w) :
    G.po w r ∧ ∀ w', G.isW w' → G.sameLoc w' r → G.po w' r → w' = w ∨ G.po w' w := by
  refine ⟨hcp.rf r w h, fun w' hw' hl hpr => ?_⟩
  by_cases hne : w' = w
  · exact .inl hne
  · rcases hW.co_total w' w hw' (hW.rf_dom r w h).2.1
      (sameLoc_trans hl (hW.rf_dom r w h).2.2) hne with hco | hco
    · exact .inr (hcp.co _ _ hco)
    · have hrw : r ≠ w' := by
        rintro rfl
        exact hpoA _ (.single hpr)
      exact absurd (.tail (.single hpr) (hcp.fr r w' ⟨hrw, w, h, hco⟩)) (hpoA w')

/-- **A read of no write has no write to its location before it** in program order. Provisional. -/
theorem rf_none_latest (hpoA : Acyclic G.po) {r : Eid} (hr : G.isR r) (h : G.rf r = none) :
    ∀ w, G.isW w → G.sameLoc r w → ¬ G.po w r := by
  intro w hw hl hpr
  have hrw : r ≠ w := by
    rintro rfl
    exact hpoA _ (.single hpr)
  exact hpoA w (.tail (.single hpr) (hcp.frNone r w ⟨hrw, h, hr, hw, hl⟩))

end CommPo

/-- **The source of a read is fixed by the event set**: two well-formed graphs of one shape with
the same reads, with communication along acyclic program order, give each read the same source.
Provisional. -/
theorem rf_eq_of_shape {G H : Graph Md X V O} (hWG : G.Wf) (hcpG : G.CommPo) (hWH : H.Wf)
    (hcpH : H.CommPo) (hs : G.SameShape H) (hR : ∀ e, G.isR e ↔ H.isR e) (hpoA : Acyclic G.po)
    (r : Eid) : G.rf r = H.rf r := by
  obtain ⟨hpoS, hwS, hlS⟩ := hs
  have hpoA' : Acyclic H.po := fun a h => hpoA a (transGen_mono (fun x y => (hpoS x y).mpr) h)
  have hlocS : ∀ a b, G.sameLoc a b ↔ H.sameLoc a b := fun a b =>
    ⟨fun ⟨x, ha, hb⟩ => ⟨x, (hlS a).symm.trans ha, (hlS b).symm.trans hb⟩,
      fun ⟨x, ha, hb⟩ => ⟨x, (hlS a).trans ha, (hlS b).trans hb⟩⟩
  cases hG : G.rf r with
  | none =>
    cases hH : H.rf r with
    | none => rfl
    | some w =>
      have hrH := hWH.rf_dom r w hH
      exact absurd ((hpoS w r).mpr (hcpH.rf r w hH))
        (hcpG.rf_none_latest hpoA ((hR r).mpr hrH.1) hG w ((hwS w).mpr hrH.2.1)
          ((hlocS r w).mpr hrH.2.2))
  | some w =>
    have hrG := hWG.rf_dom r w hG
    cases hH : H.rf r with
    | none =>
      exact absurd ((hpoS w r).mp (hcpG.rf r w hG))
        (hcpH.rf_none_latest hpoA' ((hR r).mp hrG.1) hH w ((hwS w).mp hrG.2.1)
          ((hlocS r w).mp hrG.2.2))
    | some w' =>
      have hrH := hWH.rf_dom r w' hH
      have h1 := (hcpG.rf_latest hWG hpoA hG).2 w' ((hwS w').mpr hrH.2.1)
        ((hlocS w' r).mpr (sameLoc_symm hrH.2.2)) ((hpoS w' r).mpr (hcpH.rf r w' hH))
      have h2 := (hcpH.rf_latest hWH hpoA' hH).2 w ((hwS w).mp hrG.2.1)
        ((hlocS w r).mp (sameLoc_symm hrG.2.2)) ((hpoS w r).mp (hcpG.rf r w hG))
      rcases h1 with rfl | h1
      · rfl
      · rcases h2 with rfl | h2
        · rfl
        · exact absurd (.tail (.single h1) ((hpoS w w').mpr h2)) (hpoA w')

end Graph

end FVM.Concurrency

namespace FVM.Memory.Binding

open FVM.Concurrency

variable {Md X V O : Type}

/-- **The race measure of program order**: races measured with program order, no two accesses
acting together; the model decides every read and no race is an error. Provisional. Under it race
freedom is race freedom by program order (`raceFreeR_po_iff`). -/
def RaceRule.po : RaceRule Md X V O where
  hb G := (RE.po : RE Md X V O).den G
  together _ _ _ _ := false
  read := .model
  err _ _ := Option.none

/-- **Race freedom under the measure of program order is race freedom by program order.**
Provisional. -/
theorem raceFreeR_po_iff {G : Graph Md X V O} : G.RaceFreeR RaceRule.po ↔ G.PoOrdered :=
  Graph.raceFreeR_iff_poOrdered RE.den_po fun _ _ _ _ => rfl

/-- **The race witness (H2) for the measure of program order, from shapes**: when every
well-formed graph of the program that the model accepts has the shape of an SC graph of the
program, a racy one has a racy SC graph, since race freedom by program order is a property of the
shape (`Graph.PoOrdered.of_shape`). Provisional. Without the shapes it may fail: load buffering
whose writes depend on the values read has accepted graphs that race and SC graphs that write
nothing. -/
theorem GraphProg.raceWitness_of_shape [ModeClass Md] {P : GraphProg Md X V O}
    {cons : Graph Md X V O → Prop} {src : Sourceless}
    (hshape : ∀ G : Graph Md X V O, G.Wf → P.runs G.lab → cons G → ∃ H : Graph Md X V O,
      P.runs H.lab ∧ H.Wf ∧ (SC.cat : Cat Md X V O).cons src H ∧ H.SameShape G) :
    P.RaceWitness cons RaceRule.po src := by
  intro G hW hP hc hr
  obtain ⟨H, hPH, hHW, hHsc, hsh⟩ := hshape G hW hP hc
  exact ⟨H, hPH, hHW, hHsc, fun hH =>
    hr (raceFreeR_po_iff.mpr (Graph.PoOrdered.of_shape hsh (raceFreeR_po_iff.mp hH)))⟩

end FVM.Memory.Binding
