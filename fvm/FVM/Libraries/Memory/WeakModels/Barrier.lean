import FVM.Libraries.Memory.WeakModels.Coh
import FVM.Libraries.Concurrency.Model.Barrier

/-!
# The barrier's order under RC11 and coherence-only

A completed phase of a barrier adds program-order edges from its arrivals to its leaves
(`Graph.barE`, `FVM.Libraries.Concurrency.Model.Barrier`), so the models see a barrier through
program order (docs: weak memory models, "RC11 and coherence-only"): barrier edges are in
happens-before (`RC11.bar_sub_hb`), so a write before an arrival happens before a read after a leave
of the same phase (`RC11.hb_across_bar`), and, under the coherence axiom, the read sees that write
or a later one (`Coh.sees_across_bar`, `RC11.sees_across_bar`). Two accesses of the members on
either side of a phase are therefore ordered by happens-before, so a binding that defines races by
it finds none between them. This is release-acquire synchronisation among the phase's members, every
access and every location.
-/

namespace FVM.Memory.WeakModels

open FVM.Concurrency
open Graph RE

variable {Md X V O : Type}

section HB
variable [ModeClass Md] {G : Graph Md X V O}

/-- **Barrier edges are happens-before**, under RC11 and coherence-only (whose happens-before is
RC11's), whatever the release sequence. -/
theorem RC11.bar_sub_hb (rs : RE Md X V O) : Rel.Sub G.barE ((RC11.hb rs).den G) :=
  fun a b h => RC11.po_sub_hb rs a b (barE_sub_po a b h)

/-- **Message passing across a barrier**: an event before an arrival at a phase, in program
order, happens before an event after a leave of that phase. -/
theorem RC11.hb_across_bar (rs : RE Md X V O) {w a c r : Eid} (hw : G.po w a ∨ w = a)
    (hbar : G.barE a c) (hr : G.po c r ∨ c = r) : (RC11.hb rs).den G w r := by
  have hwc : G.po w c := by
    rcases hw with hw | rfl
    · exact hw.tail (Graph.poStep_iff_union.mpr (.inr (.inr (.inr (.inr (.inr hbar))))))
    · exact barE_sub_po _ _ hbar
  rcases hr with hr | rfl
  · exact RC11.po_sub_hb rs w r (hwc.trans hr)
  · exact RC11.po_sub_hb rs w c hwc

variable [DecidableEq X]

/-- **A read after a barrier sees a write before it**, under coherence-only: the write before an
arrival at a phase, the read after a leave of it, the read reads from that write or from one
coherence-after it. -/
theorem Coh.sees_across_bar {src : Sourceless} {rs : RE Md X V O} (hG : G.Wf)
    (hc : (Coh.cat rs).cons src G) {w a c r : Eid} (hw : G.po w a ∨ w = a) (hbar : G.barE a c)
    (hr : G.po c r ∨ c = r) (hR : G.isR r) (hW : G.isW w) (hl : G.sameLoc r w) : G.Sees r w :=
  Coh.sees_of_hb hG hc (RC11.hb_across_bar rs hw hbar hr) hR hW hl

/-- **A read after a barrier sees a write before it**, under RC11. -/
theorem RC11.sees_across_bar {src : Sourceless} {rs : RE Md X V O} (hG : G.Wf)
    (hc : (RC11.cat rs).cons src G) {w a c r : Eid} (hw : G.po w a ∨ w = a) (hbar : G.barE a c)
    (hr : G.po c r ∨ c = r) (hR : G.isR r) (hW : G.isW w) (hl : G.sameLoc r w) : G.Sees r w :=
  Coh.sees_across_bar hG (Coh.rc11_iff.mp hc).1 hw hbar hr hR hW hl

end HB

end FVM.Memory.WeakModels
