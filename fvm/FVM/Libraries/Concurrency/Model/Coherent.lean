import FVM.Libraries.Concurrency.Model.Cat

/-!
# Accesses outside coherence, and bookkeeping accesses

Some languages have atomic accesses that take no part in coherence (docs: graphs and models,
"Accesses outside coherence"): their writes are in no coherence order that the program can observe,
and their reads obey no read-read or write-read coherence. They obey only the rules of what a read
may see, over the model's happens-before: a read does not see a write it happens before, nor a write
hidden by a write to its location that happens after it and before the read. A mode says whether
its accesses take part (`ModeClass.coherent`, every mode by default), and a model keeps the others
in two steps:

* **Coherence, filtered.** Reads-from, coherence and from-reads count in the coherence axioms only
  between coherent events (`RE.coherentOn`): `RE.ecoCoherent` in place of the extended coherence
  order `RE.eco`, `RE.atomicityCoherent` in place of update atomicity `RE.atomicity`.
  Happens-before is not filtered: an access outside coherence synchronises as its mode says.
* **What a read may see** (`Cat.visibilityAxioms hb`): no read of a write it happens before, and
  no read of a write hidden by a write to its location between them in happens-before. Without
  them the filter makes a hidden write readable. The second is stated over happens-before, not as
  "from-reads then happens-before is irreflexive" for these reads: from-reads puts a read before
  every write coherence-after its source, also one that does not happen after the source, and when
  such a write happens before the read, the language still lets the read see its source.

With every mode coherent (`Graph.AllCoherent`), as for every language that leaves the classifier
at its default, the filtered relations are the unfiltered ones on a well-formed graph
(`RE.den_ecoCoherent`, `RE.den_atomicityCoherent`): the filtered model is the model. The visibility
axioms follow from a coherence axiom `irrefl (hb ; eco?)` (`Cat.visibilityAxioms_holds`), so adding
them to a model that has one changes nothing (`Cat.cons_append_visibilityAxioms`). The graphs need
no change: coherence stays total over the writes to a location (`Graph.Wf`), and no filtered edge
starts or ends at an access outside coherence. A filtered from-reads edge from a coherent read that
reads a write outside coherence still reads that write's place in the coherence order.

**Bookkeeping accesses** (`ModeClass.bookkeeping`) are the accesses a language emits to encode an
order of its model at a location the program cannot name: a write to one reserved location for
every fence of a kind, say, whose coherence order is then an order of those fences. A binding's
race rule exempts them, and a model's relations about the program's accesses leave them out through
`RE.programEvents`, the identity on every other event; `RE.bookkeepingEvents` is the identity on
them. With no bookkeeping mode, the default, `RE.programEvents` is the identity on events
(`RE.den_programEvents_of`).

**Credits.** The rules of what a read outside coherence may see are those of LLVM's `unordered`
accesses (LLVM Language Reference Manual, "Memory Model for Concurrent Operations", and "Atomic
Memory Ordering Constraints", where `unordered` has none of `monotonic`'s coherence), which the
unordered accesses of WebAssembly's relaxed memory model share (C. Watt, A. Rossberg,
J. Pichon-Pharabod, "Weakening WebAssembly", OOPSLA 2019). The order of fences that a bookkeeping
location encodes is PTX's Fence-SC order (D. Lustig, S. Sahasrabuddhe, O. Giroux, "A Formal
Analysis of the NVIDIA PTX Memory Consistency Model", ASPLOS 2019) (docs: credits, "Graphs and
models").
-/

namespace FVM.Concurrency
open Graph

variable {Md X V O : Type}

/-- A memory access has a mode. -/
theorem Lab.mode?_isSome_of_isMem {l : Lab Md X V O} (h : l.isMem = true) : l.mode?.isSome := by
  cases l <;> simp_all [Lab.isMem, Lab.isR, Lab.isW, Lab.mode?]

section Classified
variable [ModeClass Md]

namespace Graph

/-- **Every mode of the graph takes part in coherence** (`ModeClass.coherent`), as on every graph
of a language that leaves the classifier at its default (`allCoherent_of`). -/
def AllCoherent (G : Graph Md X V O) : Prop :=
  ∀ e l m, G.lab e = some l → l.mode? = some m → ModeClass.coherent m = true

/-- With every mode coherent, every graph is. -/
theorem allCoherent_of (h : ∀ m : Md, ModeClass.coherent m = true) (G : Graph Md X V O) :
    G.AllCoherent :=
  fun _ _ m _ _ => h m

variable {G : Graph Md X V O}

/-- With every mode of the graph coherent, every memory access of it is coherent. -/
theorem AllCoherent.of_isMem (hC : G.AllCoherent) {e : Eid} (h : G.has Lab.isMem e) :
    G.has Lab.isCoherent e := by
  obtain ⟨l, hl, hmem⟩ := h
  obtain ⟨m, hm⟩ := Option.isSome_iff_exists.mp (Lab.mode?_isSome_of_isMem hmem)
  exact ⟨l, hl, by simp [Lab.isCoherent, Lab.md, hm, hC e l m hl hm]⟩

theorem AllCoherent.of_isR (hC : G.AllCoherent) {e : Eid} (h : G.isR e) :
    G.has Lab.isCoherent e :=
  let ⟨l, hl, hr⟩ := h
  hC.of_isMem ⟨l, hl, by simp [Lab.isMem, hr]⟩

theorem AllCoherent.of_isW (hC : G.AllCoherent) {e : Eid} (h : G.isW e) :
    G.has Lab.isCoherent e :=
  let ⟨l, hl, hw⟩ := h
  hC.of_isMem ⟨l, hl, by simp [Lab.isMem, hw]⟩

end Graph

namespace RE

/-- **`[C]`, the coherent events**: the identity on the events whose mode takes part in coherence
(`Lab.isCoherent`; none for an event without a mode). -/
def coherentEvents : RE Md X V O := filt Lab.isCoherent

/-- **`r` between coherent events**: `[C] ; r ; [C]`. -/
def coherentOn (r : RE Md X V O) : RE Md X V O := seq coherentEvents (seq r coherentEvents)

/-- **Extended coherence among coherent events**: `eco` with reads-from, coherence and from-reads
each between coherent events, so that an access outside coherence is in no edge of it. -/
def ecoCoherent : RE Md X V O :=
  plus (union (coherentOn rf) (union (coherentOn co) (coherentOn frAll)))

/-- **Update atomicity among coherent events**: `atomicity` with from-reads and coherence between
coherent events: no coherent write comes, in coherence, between a coherent update's source and the
update. -/
def atomicityCoherent : RE Md X V O :=
  seq (filt Lab.isU) (seq (coherentOn frAll) (coherentOn co))

/-- `[B]`: the identity on the bookkeeping accesses (`Lab.isBookkeeping`) -/
def bookkeepingEvents : RE Md X V O := filt Lab.isBookkeeping

/-- **`[¬B]`, the program's events**: the identity on every event but a bookkeeping access
(`Lab.isBookkeeping`), fences and events without a location included. A model's relations about
the program's accesses go through it, so that the accesses a language emits for its own
bookkeeping are in none of them. -/
def programEvents : RE Md X V O := filt fun l => !l.isBookkeeping

variable {G : Graph Md X V O}

theorem den_coherentOn {r : RE Md X V O} {a b : Eid} :
    (coherentOn r).den G a b ↔ G.has Lab.isCoherent a ∧ r.den G a b ∧ G.has Lab.isCoherent b := by
  constructor
  · rintro ⟨a', ha, b', hr, hb⟩
    obtain ⟨rfl, hca⟩ := den_filt.mp ha
    obtain ⟨rfl, hcb⟩ := den_filt.mp hb
    exact ⟨hca, hr, hcb⟩
  · rintro ⟨ha, hr, hb⟩
    exact ⟨a, den_filt.mpr ⟨rfl, ha⟩, b, hr, den_filt.mpr ⟨rfl, hb⟩⟩

/-- **`r` between coherent events is in `r`.** -/
theorem coherentOn_sub {r : RE Md X V O} {a b : Eid} (h : (coherentOn r).den G a b) :
    r.den G a b :=
  (den_coherentOn.mp h).2.1

/-- **The filter keeps a relation whose ends are coherent events.** -/
theorem den_coherentOn_of {r : RE Md X V O}
    (h : ∀ a b, r.den G a b → G.has Lab.isCoherent a ∧ G.has Lab.isCoherent b) :
    (coherentOn r).den G = r.den G := by
  funext a b
  exact propext ⟨coherentOn_sub, fun hr => den_coherentOn.mpr ⟨(h a b hr).1, hr, (h a b hr).2⟩⟩

theorem den_coherentOn_rf (hG : G.Wf) (hC : G.AllCoherent) :
    (coherentOn rf : RE Md X V O).den G = rf.den G :=
  den_coherentOn_of fun w r h =>
    have ⟨hr, hw, _⟩ := hG.rf_dom r w h
    ⟨hC.of_isW hw, hC.of_isR hr⟩

theorem den_coherentOn_co (hG : G.Wf) (hC : G.AllCoherent) :
    (coherentOn co : RE Md X V O).den G = co.den G :=
  den_coherentOn_of fun a b h =>
    have ⟨ha, hb, _⟩ := hG.co_dom a b h
    ⟨hC.of_isW ha, hC.of_isW hb⟩

theorem den_coherentOn_frAll (hG : G.Wf) (hC : G.AllCoherent) :
    (coherentOn frAll : RE Md X V O).den G = frAll.den G :=
  den_coherentOn_of fun r w h => by
    rcases h with ⟨-, w0, hrf, hco⟩ | ⟨-, -, hr, hw, -⟩
    · exact ⟨hC.of_isR (hG.rf_dom r w0 hrf).1, hC.of_isW (hG.co_dom w0 w hco).2.1⟩
    · exact ⟨hC.of_isR hr, hC.of_isW hw⟩

/-- **Extended coherence among coherent events is in extended coherence.** -/
theorem ecoCoherent_sub : Rel.Sub ((ecoCoherent : RE Md X V O).den G) (eco.den G) :=
  fun _ _ => transGen_mono fun _ _ h => by
    rcases h with h | h | h
    · exact .inl (coherentOn_sub h)
    · exact .inr (.inl (coherentOn_sub h))
    · exact .inr (.inr (coherentOn_sub h))

/-- **With every mode coherent, extended coherence among coherent events is extended coherence**,
on a well-formed graph: a model that filters coherence is the model. -/
theorem den_ecoCoherent (hG : G.Wf) (hC : G.AllCoherent) :
    (ecoCoherent : RE Md X V O).den G = eco.den G := by
  simp only [ecoCoherent, eco, com, den, den_coherentOn_rf hG hC, den_coherentOn_co hG hC,
    den_coherentOn_frAll hG hC]

/-- **With every mode coherent, update atomicity among coherent events is update atomicity**, on a
well-formed graph. -/
theorem den_atomicityCoherent (hG : G.Wf) (hC : G.AllCoherent) :
    (atomicityCoherent : RE Md X V O).den G = atomicity.den G := by
  simp only [atomicityCoherent, atomicity, den, den_coherentOn_co hG hC,
    den_coherentOn_frAll hG hC]

/-- **With no bookkeeping mode, the program's events are every event**: `[¬B]` is the identity on
events. -/
theorem den_programEvents_of (h : ∀ m : Md, ModeClass.bookkeeping m = false) :
    (programEvents : RE Md X V O).den G = (RE.id : RE Md X V O).den G := by
  funext a b
  refine propext ⟨fun hp => ?_, fun hi => ?_⟩
  · obtain ⟨rfl, hhas⟩ := den_filt.mp hp
    exact den_id.mpr ⟨rfl, mem_of_has hhas⟩
  · obtain ⟨rfl, hmem⟩ := den_id.mp hi
    obtain ⟨l, hl⟩ := Option.isSome_iff_exists.mp hmem
    exact den_filt.mpr ⟨rfl, l, hl, by cases l <;> simp [Lab.isBookkeeping, Lab.md, Lab.mode?, h]⟩

end RE

end Classified

/-! ### What a read may see -/

/-- **What a read may see**, over the happens-before `hb`: no read of a write it happens before
(`rf ; hb` is irreflexive), and no read of a write hidden by a write to its location that happens
after it and before the read (`rf⁻¹ ; ((hb ; [W]) ∩ loc) ; hb` is irreflexive). A model that
filters coherence (`RE.ecoCoherent`) adds them, so that a read outside coherence still obeys
them. -/
def Cat.visibilityAxioms [DecidableEq X] (hb : RE Md X V O) : List (Ax Md X V O) :=
  [.irrefl (.seq .rf hb),
   .irrefl (.seq (.inv .rf) (.seq (.inter (.seq hb (.filt Lab.isW)) .loc) hb))]

/-- **A coherence axiom `irrefl (hb ; eco?)` implies the visibility axioms**, on a well-formed
graph: a read of a write it happens before, or of a hidden write, closes a cycle of
happens-before and extended coherence. -/
theorem Cat.visibilityAxioms_holds [DecidableEq X] {G : Graph Md X V O} {hb : RE Md X V O}
    (hG : G.Wf) (h : Irrefl ((RE.seq hb (RE.opt RE.eco)).den G)) :
    ∀ ax ∈ Cat.visibilityAxioms hb, ax.holds G := by
  intro ax hax
  simp only [Cat.visibilityAxioms, List.mem_cons, List.not_mem_nil, or_false] at hax
  rcases hax with rfl | rfl
  · exact fun w ⟨r, hrf, hrw⟩ => h r ⟨w, hrw, .inr (.single (.inl hrf))⟩
  · rintro r ⟨w1, hrf, w2, ⟨⟨w2', h12, hW⟩, hl⟩, h2r⟩
    obtain ⟨heq, hW⟩ := RE.den_filt.mp hW
    rw [heq] at h12 hW
    have hl := RE.den_loc.mp hl
    have hrf : G.rf r = some w1 := hrf
    by_cases he : w1 = w2
    · subst he
      exact h _ ⟨_, h12, .inl (RE.den_id.mpr ⟨rfl, (mem_of_rf hG hrf).2⟩)⟩
    rcases hG.co_total w1 w2 (hG.rf_dom r w1 hrf).2.1 hW hl he with hco | hco
    · by_cases hr : r = w2
      · subst hr
        exact h _ ⟨_, h2r, .inl (RE.den_id.mpr ⟨rfl, (mem_of_rf hG hrf).1⟩)⟩
      exact h w2 ⟨r, h2r, .inr (.single (.inr (.inr (.inl ⟨hr, w1, hrf, hco⟩))))⟩
    · exact h w1 ⟨w2, h12, .inr (.single (.inr (.inl hco)))⟩

/-- **Adding the visibility axioms to a model with the coherence axiom `irrefl (hb ; eco?)` changes
nothing** on a well-formed graph: they matter only in a model that filters coherence. -/
theorem Cat.cons_append_visibilityAxioms [DecidableEq X] (src : Sourceless) (c : Cat Md X V O)
    {hb : RE Md X V O} (hc : Ax.irrefl (RE.seq hb (RE.opt RE.eco)) ∈ c.axs)
    {G : Graph Md X V O} (hG : G.Wf) :
    ({ c with axs := c.axs ++ Cat.visibilityAxioms hb } : Cat Md X V O).cons src G ↔
      c.cons src G := by
  constructor
  · rintro ⟨hv, hs, h⟩
    exact ⟨hv, hs, fun ax hax => h ax (List.mem_append_left _ hax)⟩
  · rintro ⟨hv, hs, h⟩
    refine ⟨hv, hs, fun ax hax => ?_⟩
    rcases List.mem_append.mp hax with hax | hax
    · exact h ax hax
    · exact Cat.visibilityAxioms_holds hG (h _ hc) ax hax

end FVM.Concurrency
