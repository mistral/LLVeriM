import FVM.Core.Logic.Admissible
import FVM.Core.Trace.WP

/-!
# The trace base provides partial-correctness admissibility

`T E` provides `PartialWP` (`FVM.Core.Logic.Admissible`; docs: program-logic layer, "Admissible
triples"). Its divergence postcondition reads the whole trace of a diverging run, history included,
so the side condition asks it to be admissible on streams after every history the precondition
allows (`T.adm_wp`; docs: bases, "Admissibility decides the proof method"). Partial correctness
meets it (`divOK_partial`), and so does an event predicate on every event, after a history that
meets it (`divOK_always`); total correctness and eventful divergence do not (`T.not_adm_wp_total`,
`T.not_adm_wp_eventful`).

**Credits.** `PartialWP` follows Velvet's `WPPartial`, from Loom; its side condition is what gives
the trace base an instance, which Velvet's form cannot express
(docs: credits, "The program-logic layer").
-/

open Lean.Order Std.WP

namespace FVM

/-- The trace base: a triple with precondition `P` is admissible when, after each history that `P`
allows, its divergence postcondition is admissible on streams (`T.adm_wp`, `FVM.Core.Trace.WP`). -/
instance T.instPartialWP {E : Type} : PartialWP (T E) (List E → Prop) (DivPost E)
    (fun P D => ∀ h, P h → admissible (fun s => D (Str.prepend h s))) where
  admissible_wp {_} P post D hD := admissible_pi _ fun h => by
    by_cases hP : P h
    · exact fun c hc hall hPh => T.adm_wp post D h (hD h hP) c hc fun x hx => hall x hx hPh
    · exact fun _ _ _ hPh => absurd hPh hP

/-- Partial correctness meets the side condition of `T` from every history. -/
theorem divOK_partial {E : Type} (h : List E) :
    admissible (fun s => (DivPost.partial : DivPost E) (Str.prepend h s)) :=
  admissible_const_true

/-- `DivPost.always G` meets the side condition of `T` from every history that meets `G`. -/
theorem divOK_always {E : Type} (G : Nat → E → Prop) (h : List E) (hh : SafeHist G h) :
    admissible (fun s => DivPost.always G (Str.prepend h s)) :=
  T.adm_always_prepend G h hh

end FVM
