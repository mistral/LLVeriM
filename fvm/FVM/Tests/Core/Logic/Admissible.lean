import FVM.Core.Logic.Admissible
import FVM.Core.Logic.Jumps
import FVM.Tests.Core.Logic.Support

/-!
# Tests for `FVM.Core.Logic.Admissible`

* `PartialWP` is found by instance search at the monad built from transformers over `Option`, with
  and without the reader, and at the block monad over it, and its side condition computes to the
  expected predicate;
* partial-correctness triples are admissible there, the side condition discharged by `trivial`;
* `wp_stack_eq` reads a `wp` off the run, and a diverging run violates every total triple.
-/

open Lean.Order Std.WP

namespace FVM.Tests.Core.Logic.Admissible

open FVM FVM.Tests.Core.Logic

/-! ## Instances and their side conditions -/

example : PartialWP SM Assn EP (fun P E => ∀ r s, P r s → E.2 ()) := inferInstance

example : PartialWP (BM Nat (List Nat) SM) Assn ((Nat × List Nat → Assn) × EP)
    (fun P E => ∀ r s, P r s → E.2.2 ()) :=
  inferInstance

example : PartialWP (ExceptT Out (StateT St Option)) (St → Prop) ((Out → St → Prop) × (Unit → Prop))
    (fun P E => ∀ s, P s → E.2 ()) :=
  inferInstance

example : PartialWP Option Prop (Unit → Prop) (fun P E => P → E ()) := inferInstance

/-! ## Admissibility of partial triples -/

example (P : Assn) (Q : Nat → Assn) :
    admissible (fun x : SM Nat => Triple x P Q partialEP) :=
  admissible_triple P Q _ fun _ _ _ => trivial

/-- Without the reader: the side condition is pointwise in the state. -/
example (P : St → Prop) (Q : Nat → St → Prop) :
    admissible (fun x : ExceptT Out (StateT St Option) Nat =>
      Triple x P Q ((fun _ _ => False, fun _ => True) : (Out → St → Prop) × (Unit → Prop))) :=
  admissible_triple P Q _ fun _ _ => trivial

/-- At the block monad: the side condition reads the divergence part under the jump component. -/
example (P : Assn) (Q : Nat → Assn) (J : Nat × List Nat → Assn) :
    admissible (fun x : BM Nat (List Nat) SM Nat => Triple x P Q (J, partialEP)) :=
  admissible_triple P Q _ fun _ _ _ => trivial

/-- A family of triples, the motive of a fixpoint induction, is admissible. -/
example (P : Nat → Assn) (Q : Nat → Nat → Assn) :
    admissible (fun f : Nat → SM Nat => ∀ c, Triple (f c) (P c) (Q c) partialEP) :=
  admissible_triple_fun P Q _ fun _ _ _ _ => trivial

/-! ## Reading a `wp`; divergence violates total triples -/

example : wp (pure 3 : SM Nat) (fun r _ _ => r = 3) partialEP (fun _ => 0) ⟨fun _ => 0, 0⟩ := by
  rw [wp_stack_eq]; rfl

example : wp (throw .ub : SM Nat) (fun _ _ _ => False) (fun e _ => e = .ub, fun _ => False)
    (fun _ => 0) ⟨fun _ => 0, 0⟩ := by
  rw [wp_stack_eq]; rfl

example (Q : Nat → Assn) (r : Rd) (s : St) :
    ¬ wp (show SM Nat from fun _ _ => none) Q totalEP r s :=
  not_wp_total_of_diverges (x := show SM Nat from fun _ _ => none) rfl Q _

end FVM.Tests.Core.Logic.Admissible
