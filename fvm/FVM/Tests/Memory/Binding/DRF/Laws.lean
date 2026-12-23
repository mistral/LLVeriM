import FVM.Libraries.Memory.Binding.DRF.Laws
import FVM.Tests.Memory.Binding.DRF.Graph

/-!
# Tests of `FVM.Libraries.Memory.Binding.DRF.Laws`: the five laws, met by RC11

**RC11 meets the five laws** (`rc11_drfLaws`): on an RC11-consistent graph whose synchronising
events are SC, with no data race and no reads-from edge that is an apart race, happens-before is
the measure, the SC events are `sync` and the partial SC order `psc` is `so`. So the graph-level
theorem of RC11 (`sc_of_rc11A`) is an instance of the abstract one (`rc11_sc_of_laws`), and
message passing with an SC flag is SC through the laws (`mp_sc_laws`).
-/

open FVM.Memory.Binding FVM.Memory.WeakModels

namespace FVM.Tests.Memory.Binding.DRF.Laws

open FVM.Concurrency Graph RE

section RC11
variable {Md X V O : Type} [ModeClass Md] [ScLaws Md] [DecidableEq X] {G : Graph Md X V O}
  {rs : RE Md X V O} {src : Sourceless}

/-- **RC11 meets the five laws** with happens-before, the SC events and `psc`. -/
theorem rc11_drfLaws (hrs : RsOk rs) (hG : G.Wf) (hc : (RC11.cat rs).cons src G)
    (hsync : G.ScModes) (hfree : G.RaceFree rs) (hrfa : G.RfApartFree rs) :
    DrfLaws G.po ((com : RE Md X V O).den G) ((RC11.hb rs).den G) ((RC11.psc rs).den G)
      G.IsSc := by
  have hirr := hb_irrefl hrs.back hG hc
  refine ⟨fun a b h => RC11.po_sub_hb rs _ _ h, fun a b h => ?_,
    fun _ _ _ => Relation.TransGen.trans, hirr, fun _ _ => psc_ends, fun a b ha hb h => ?_,
    hc.2.2 (.acyclic (RC11.psc rs)) (by simp [RC11.cat, RC11.cohAxs])⟩
  · rcases h with h | h | h
    · exact .inl (rf_sub_hbA hrs hG hc hsync hfree hrfa h)
    all_goals
      have hf : a ≠ b ∧ G.sameLoc a b ∧ G.isW b := by
        first
          | exact ⟨fun e => hG.co_irrefl a (e ▸ h), (hG.co_dom a b h).2.2, (hG.co_dom a b h).2.1⟩
          | exact frAll_facts hG h
      have hscb : (RC11.scb rs).den G a b ∧ (eco : RE Md X V O).den G a b := by
        first
          | exact ⟨.inr (.inr (.inr (.inl h))), .single (.inr (.inl h))⟩
          | exact ⟨.inr (.inr (.inr (.inr h))), .single (.inr (.inr h))⟩
      rcases atomic_or_hb (Coh.of_rc11 hc) hfree hf.1 hf.2.1 (.inr hf.2.2) hscb.2 with
        ⟨ha, hb⟩ | hab
      · have ha' := hsync.isSc_of_atomic ha
        have hb' := hsync.isSc_of_atomic hb
        exact .inr ⟨ha', hb', psc_of_scb ha' hb' hscb.1⟩
      · exact .inl hab
  · rcases psc_of_hbA hrs hG hc hsync hfree hrfa ha hb h with rfl | h'
    · exact absurd h (hirr a)
    · exact h'

/-- **RC11's graph-level DRF-SC through the laws** (`sc_of_rc11A`'s statement). -/
theorem rc11_sc_of_laws (hrs : RsOk rs) (hG : G.Wf) (hc : (RC11.cat rs).cons src G)
    (hsync : G.ScModes) (hfree : G.RaceFree rs) (hrfa : G.RfApartFree rs) :
    (SC.cat : Cat Md X V O).cons src G :=
  (rc11_drfLaws hrs hG hc hsync hfree hrfa).sc_cons hc.1 hc.2.1
    (hc.2.2 (.irrefl atomicity) (by simp [RC11.cat, RC11.cohAxs]))
    (hc.2.2 Cat.causalAx (by simp [RC11.cat]))

end RC11

open FVM.Tests.Concurrency.Model FVM.Tests.Memory.WeakModels FVM.Tests.Memory.Binding.DRF

/-- **Message passing with an SC flag is SC through the laws.** -/
theorem mp_sc_laws : sc.cons .forbidden mp :=
  rc11_sc_of_laws rs11_ok mp_wf mp_rc11 mp_sync.scModes mp_free (mp_free.rfApartFree mp_sync.nap)

theorem transGen_false {a b : Nat} (h : Relation.TransGen (fun _ _ : Nat => False) a b) :
    False := by
  induction h with
  | single h => exact h
  | tail _ h => exact h

/-- the abstract theorem at a small order: `<` on numbers as program order and measure, no
communication -/
example : ¬ Relation.TransGen (fun x y : Nat => x < y ∨ False) 3 3 :=
  (DrfLaws.acyclic (po := (· < ·)) (com := fun _ _ => False) (hb := (· < ·))
    (so := fun _ _ => False) (sync := fun _ => False)
    ⟨fun _ _ h => h, fun _ _ h => h.elim, fun _ _ _ => Nat.lt_trans, Nat.lt_irrefl,
      fun _ _ h => h.elim, fun _ _ h => h.elim, fun _ h => transGen_false h⟩) 3

end FVM.Tests.Memory.Binding.DRF.Laws
