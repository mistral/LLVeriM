import FVM.Libraries.Memory.WeakModels.RC11

/-!
# Coherence-only models

RC11 without its no-thin-air axiom `acyclic (po ∪ rf)`, in two formulations
(docs: weak memory models, "RC11 and coherence-only"):

* `Coh.cat rs`, the **happens-before formulation**: RC11's coherence (`irrefl (hb ; eco?)`),
  update atomicity and `acyclic psc`, over either release sequence. It forbids load buffering
  through release and acquire (a cycle through `sw` is an `hb ; rf` cycle), and admits relaxed
  load buffering. RC11 is exactly this model plus no-thin-air (`rc11_iff`).
* `Coh.locCat`, the **SC-per-location formulation**: `acyclic (po|loc ∪ rf ∪ co ∪ fr)`, update
  atomicity and the causal axiom (`Cat.causalAx`; docs: graphs and models, "The causal order"). It
  reads no mode and has no synchronisation; its happens-before is program order.

No event reads from itself in a graph the happens-before formulation accepts (`Coh.rf_irrefl`): it
would be an update, and update atomicity's axiom `irrefl ([U] ; eco)` forbids it. On graphs where,
for every reads-from edge `w → r` outside happens-before, no read reads from `r` itself (when `r`
is an update) or from an event after `r` in program order (`Graph.CohFrag`), the happens-before
formulation and RC11 agree (`FVM.Libraries.Memory.WeakModels.CohFrag`).

Neither is porf-acyclic: both admit load buffering, a graph with a `po ∪ rf` cycle, which the
step-by-step construction never builds (`Coh.built_iff_porf`, `Coh.built_iff_porf_loc`: the built
graphs are the consistent ones with no `po ∪ rf` cycle). Consistency under them needs the whole run
(docs: pool, "Truncation and arbitrary continuation"), and neither is truncation-exact
(`FVM.Tests.Memory.WeakModels.Coh`).

Both keep the thread-creation edges as synchronisation: `Coh.sees_of_hb` (through `RC11.po_sub_hb`)
and `Coh.sees_of_po_loc`. The happens-before formulation shares RC11's SC order (`RC11.psc`), which
orders SC accesses across a spawn or a join by program order (strong happens-before;
`FVM.Memory.WeakModels.RC11`), so it forbids store buffering with SC accesses across a spawn as RC11
does.
-/

namespace FVM.Memory.WeakModels

open FVM.Concurrency
open Graph RE

variable {Md X V O : Type} [DecidableEq X]

namespace Coh

section HB
variable [ModeClass Md]

/-- **Coherence only, happens-before formulation**: RC11 without `acyclic (po ∪ rf)`. -/
def cat (rs : RE Md X V O) : Cat Md X V O where
  axs := RC11.cohAxs rs ++ [Cat.causalAx]
  hb := RC11.hb rs

/-- with the release sequence `rs11` -/
abbrev cat11 : Cat Md X V O := cat RC11.rs11
/-- with the release sequence `rs20` -/
abbrev cat20 : Cat Md X V O := cat RC11.rs20

variable {G : Graph Md X V O}

/-- **RC11 is coherence-only plus no-thin-air.** -/
theorem rc11_iff {src : Sourceless} {rs : RE Md X V O} :
    (RC11.cat rs).cons src G ↔ (cat rs).cons src G ∧ Acyclic ((union po rf).den G) := by
  simp only [Cat.cons, RC11.cat, cat, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro ⟨hv, hs, hax⟩
    exact ⟨⟨hv, hs, fun ax hm => hm.elim (fun h => hax ax (.inl h))
      fun h => hax ax (.inr (.inr h))⟩, hax _ (.inr (.inl rfl))⟩
  · rintro ⟨⟨hv, hs, hax⟩, hp⟩
    exact ⟨hv, hs, fun ax hm => hm.elim (fun h => hax ax (.inl h))
      fun h => h.elim (fun h => h ▸ hp) fun h => hax ax (.inr h)⟩

/-- The construction builds exactly the consistent graphs with no `po ∪ rf` cycle. -/
theorem built_iff_porf (src : Sourceless) (rs : RE Md X V O) (G : Graph Md X V O) :
    Built ((cat rs).toModel src) G ↔ G.Wf ∧ (cat rs).cons src G ∧ Acyclic G.porf :=
  FVM.Concurrency.built_iff_porf G

/-- **Every RC11-consistent graph is coherence-only consistent.** -/
theorem of_rc11 {src : Sourceless} {rs : RE Md X V O} (h : (RC11.cat rs).cons src G) :
    (cat rs).cons src G :=
  (rc11_iff.mp h).1

/-- Coherence-only's coherence axiom: `hb ; eco?` is irreflexive. -/
theorem irrefl_hb_eco {rs : RE Md X V O} {src : Sourceless} (hc : (cat rs).cons src G) :
    Irrefl ((seq (RC11.hb rs) (opt eco)).den G) :=
  hc.2.2 (.irrefl _) (by simp [cat, RC11.cohAxs])

/-- A write that happens before a read, thread creation and joins included, is visible to it. -/
theorem sees_of_hb {src : Sourceless} {rs : RE Md X V O} (hG : G.Wf) (hc : (cat rs).cons src G)
    {r w : Eid} (hhb : (RC11.hb rs).den G w r) (hr : G.isR r) (hw : G.isW w)
    (hl : G.sameLoc r w) : G.Sees r w :=
  RC11.sees_of_hb hG (hc.2.2 (.irrefl _) (by simp [cat, RC11.cohAxs])) hhb hr hw hl

/-- **No event reads from itself** in a consistent graph: such an event reads and writes, so it is
an update, and its reads-from edge to itself is a cycle of extended coherence at an update, which
the axiom `irrefl ([U] ; eco)` forbids. RC11 has it from no-thin-air as well. -/
theorem rf_irrefl {src : Sourceless} {rs : RE Md X V O} (hG : G.Wf) (hc : (cat rs).cons src G) :
    Irrefl ((rf : RE Md X V O).den G) := by
  intro a ha
  obtain ⟨⟨l, hl, hR⟩, ⟨l', hl', hW⟩, -⟩ := hG.rf_dom a a ha
  rw [hl] at hl'; cases hl'
  have hU : l.isU = true := by cases l <;> simp_all [Lab.isR, Lab.isW, Lab.isU]
  exact hc.2.2 (.irrefl (seq (filt Lab.isU) eco)) (by simp [cat, RC11.cohAxs]) a
    ⟨a, den_filt.mpr ⟨rfl, l, hl, hU⟩, .single (.inl ha)⟩

/-- Coherence-only with the release sequence `rs20` is weaker than with `rs11`. -/
theorem cons20_of_cons11 {src : Sourceless} (h : (cat11 : Cat Md X V O).cons src G) :
    (cat20 : Cat Md X V O).cons src G :=
  ⟨h.1, h.2.1, fun ax hm => (List.mem_append.mp hm).elim
    (RC11.cohAxs_of_sw (RC11.sw_sub (RC11.rs20_sub G))
      (fun ax hm => h.2.2 ax (List.mem_append_left _ hm)) ax)
    fun hm => h.2.2 ax (List.mem_append_right _ hm)⟩

end HB

/-! ## SC per location -/

/-- the acyclic relation of the SC-per-location formulation -/
def locOrd : RE Md X V O := union poLoc com

/-- **Coherence only, SC-per-location formulation.** -/
def locCat : Cat Md X V O where
  axs := [.acyclic locOrd, .irrefl atomicity, Cat.causalAx]
  hb := po

variable {G : Graph Md X V O}

theorem built_iff_porf_loc (src : Sourceless) (G : Graph Md X V O) :
    Built ((locCat : Cat Md X V O).toModel src) G ↔ G.Wf ∧ locCat.cons src G ∧ Acyclic G.porf :=
  FVM.Concurrency.built_iff_porf G

/-- A write before a read at its location in program order, thread creation and joins included,
is visible to it. -/
theorem sees_of_po_loc {src : Sourceless} (hG : G.Wf) (hc : (locCat : Cat Md X V O).cons src G)
    {r w : Eid} (hpo : G.po w r) (hr : G.isR r) (hw : G.isW w) (hl : G.sameLoc r w) :
    G.Sees r w := by
  have hac : Acyclic ((locOrd : RE Md X V O).den G) := hc.2.2 (.acyclic _) (by simp [locCat])
  have hpl : (locOrd : RE Md X V O).den G w r :=
    .inl ⟨den_po ▸ hpo, den_loc.mpr (sameLoc_symm hl)⟩
  have hne : r ≠ w := by rintro rfl; exact hac r (.single hpl)
  refine hG.sees_of_not_fr hr hw hl hne (fun h => ?_) (fun h => ?_)
  · exact hac w (.tail (.single hpl) (.inr (.inr (.inr (.inl h)))))
  · exact hac w (.tail (.single hpl) (.inr (.inr (.inr (.inr h)))))

end Coh

end FVM.Memory.WeakModels
