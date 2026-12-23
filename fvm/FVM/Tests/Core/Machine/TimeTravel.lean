import FVM.Core.Machine.TimeTravel

/-!
# Tests for `FVM.Core.Machine.TimeTravel`

Two bases other than the trace base, both with a view and a logic:
* `M := SemB Out Nat Option` (positions `Unit`, `holds P ()` is `P`);
* `MS := SemB Out Nat (LogBase Ev)`, with the event log in the base (positions
  `List Ev × Unit`, `holds P (h, ())` is `P h` through the `StateT` lift), where UB comes after an
  event.

The internal choice is a `Bool`: `prog c` is the program with that choice resolved to `c`.
Checked: runs (`#guard`, an outcome keeps the state and the log at the throw), `ReachesUB` (UB is
reached; a trap, a result and a divergence are not UB), the behaviours under the any-behaviour
reading against a non-trivial specification at both bases (`not_behAny_of_reachesUB`,
`SemB.behAny_iff_exc`), and the `wp` reading at both bases (`SemB.behAny_iff_wp`,
`SemB.forall_noUB_iff_wp`, `SemB.ub_post_true_unsound` on `Option`; `SemB.forall_noUB_iff_wp`,
`SemB.behAny_iff_wp` on `MS`; the two `SemB.holds_wp_of_view_*` lemmas).

`#guard` compares through `obs`/`obsS`, which state the positions' type (instance search does not
unfold `ResultView.Pos`) and turn `Except` (no `DecidableEq`) into a `Sum`.
-/

open Lean.Order Std.WP

namespace FVM.Tests.Core.Machine.TimeTravel

open FVM

inductive Out where
  | ub
  | trap
  deriving DecidableEq, Repr

inductive Ev where
  | puts
  deriving DecidableEq, Repr

/-- Only `ub` is UB; `trap` is defined termination. -/
abbrev isUB : Out → Prop := (· = .ub)

/-- `Except` has no `DecidableEq`: compare through `Sum` (outcome left, value right). -/
def ofExcept {ε α : Type} : Except ε α → ε ⊕ α
  | .ok a => .inr a
  | .error e => .inl e

/-! ## The `Option` base -/

abbrev M := SemB Out Nat Option

/-- The run from state `s`, read through the view (positions `Unit`). -/
def obs {α : Type} (x : M α) (s : Nat) : Option ((Out ⊕ α) × Nat) :=
  (view (x.run s) ()).map fun p => (ofExcept p.1.1, p.1.2)

/-- The choice resolved to `c`; UB when it is `false`. Counts a step first. -/
def prog (c : Bool) : M Nat := do
  modify (· + 1)
  if c then pure 5 else throw Out.ub

/-- The same, with a trap instead of UB. -/
def trapping (c : Bool) : M Nat := do
  modify (· + 1)
  if c then pure 6 else throw Out.trap

/-- `L0: br L0`: no result. -/
def spin : M Nat := stuck

#guard obs (prog true) 0 = some (.inr 5, 1)
#guard obs (prog false) 0 = some (.inl .ub, 1)
#guard obs (trapping false) 0 = some (.inl .trap, 1)
#guard obs spin 0 = none

/-- UB is reached at the choice `false`, with the state at the throw. -/
theorem prog_reachesUB : SemB.ReachesUB isUB (prog false) 0 () := ⟨.ub, 1, (), rfl, rfl⟩

example : ¬ SemB.ReachesUB isUB (prog true) 0 () := by rintro ⟨_, _, _, h, _⟩; cases h

/-- A trap is an outcome, but not UB. -/
example : ¬ SemB.ReachesUB isUB (trapping false) 0 () := by
  rintro ⟨_, _, _, h, hu⟩; cases h; cases hu

theorem spin_view : view (spin.run 0) () = none := by
  rw [spin, SemB.run_stuck, ResultView.view_stuck]

/-- A run without a result does not reach UB (a silent divergence is not `ReachesUB`). -/
theorem spin_noUB : ¬ SemB.ReachesUB isUB spin 0 () := by
  rintro ⟨_, _, _, h, _⟩; rw [spin_view] at h; cases h

example : SemB.ReachesUB isUB (throw Out.ub : M Nat) 3 () :=
  (SemB.reachesUB_throw isUB _ 3 ()).mpr rfl

/-- The specification: terminate with a positive result, or trap; never diverge (the base's
exception postcondition `fun _ => False`). -/
abbrev spec : Option (Except Out Nat × Nat) → Prop :=
  SemB.spec (B := Option) (fun (a _ : Nat) => 0 < a) (fun e _ => e = Out.trap) (fun _ => False) ()

theorem spec_nontrivial : ∃ b, ¬ spec b := ⟨none, fun h => h⟩

/-- UB at one choice: the behaviours in the any-behaviour reading meet no non-trivial
specification... -/
example : ¬ ∀ b, SemB.behAny isUB prog 0 () b → spec b :=
  not_behAny_of_reachesUB _ _ _ spec_nontrivial false prog_reachesUB

/-- ...and the exception reading fails at that choice: `SemB.behAny_iff_exc`... -/
example : ¬ ∀ c, ¬ SemB.ReachesUB isUB (prog c) 0 () ∧ spec ((prog c).run 0) := by
  rw [← SemB.behAny_iff_exc isUB prog 0 () spec spec_nontrivial]
  exact not_behAny_of_reachesUB _ _ _ spec_nontrivial false prog_reachesUB

/-- ...and so does the `wp` with `ub ↦ False` (`SemB.behAny_iff_wp`). -/
example : ¬ ∀ c, wp (prog c) (fun a _ => 0 < a) (fun e _ => ¬ isUB e ∧ e = Out.trap,
    fun _ => False) 0 := fun h =>
  not_behAny_of_reachesUB _ _ _ spec_nontrivial false prog_reachesUB
    ((SemB.behAny_iff_wp isUB prog 0 () (fun a _ => 0 < a) (fun e _ => e = Out.trap)
      (fun e _ => ¬ isUB e ∧ e = Out.trap) (fun _ => False) (fun _ _ _ => Iff.rfl)
      spec_nontrivial).mpr h)

/-- Trapping is a behaviour, not UB: the behaviours in the any-behaviour reading meet the
specification, read off the terminated runs (`SemB.holds_wp_of_view_some`). -/
example : ∀ b, SemB.behAny isUB trapping 0 () b → spec b := by
  rw [SemB.behAny_iff_wp isUB trapping 0 () _ _ (fun e _ => ¬ isUB e ∧ e = Out.trap) _
    (fun _ _ _ => Iff.rfl) spec_nontrivial]
  intro c
  cases c
  · exact (SemB.holds_wp_of_view_some (r := .error Out.trap) (s' := 1) (j := ()) _ _ _ _ rfl).mpr
      (⟨by decide, rfl⟩ : ¬ isUB Out.trap ∧ Out.trap = Out.trap)
  · exact (SemB.holds_wp_of_view_some (r := .ok 6) (s' := 1) (j := ()) _ _ _ _ rfl).mpr
      (by decide : 0 < 6)

/-- On `Option`, `holds P ()` is `P`: the exception reading as a `wp`, without `holds`. -/
example (x : M Nat) (post : Nat → Nat → Prop) (EU : Out → Nat → Prop) (Q : Unit → Prop) :
    (¬ SemB.ReachesUB isUB x 0 () ∧ wp x post (EU, Q) 0) ↔
      wp x post (fun e s => ¬ isUB e ∧ EU e s, Q) 0 :=
  SemB.forall_noUB_iff_wp isUB x 0 () post EU _ Q fun _ _ _ => Iff.rfl

/-- Accepting UB in the outcome postcondition is unsound under the any-behaviour reading. -/
example : wp (throw Out.ub : M Nat) (fun _ _ => False) (fun _ _ => True, fun _ => False) 0 ∧
    ¬ ∀ b, SemB.behAny isUB (fun _ : Bool => (throw Out.ub : M Nat)) 0 () b → spec b :=
  SemB.ub_post_true_unsound isUB .ub rfl 0 () _ _ _ trivial spec spec_nontrivial true

/-- A divergence's `wp` reads only the base's exception postcondition. -/
example (post post' : Nat → Nat → Prop) (EU EU' : Out → Nat → Prop) (Q : Unit → Prop) :
    wp spin post (EU, Q) 0 ↔ wp spin post' (EU', Q) 0 :=
  SemB.holds_wp_of_view_none spin_view _ _ _ _ Q

/-- It never reaches UB, so its behaviours in the any-behaviour reading are its runs: the
specification, which excludes divergence, rejects them, while partial correctness (`fun _ => True`)
accepts them. -/
example : ¬ ∀ b, SemB.behAny isUB (fun _ : Bool => spin) 0 () b → spec b := fun h =>
  h _ (.inr ⟨true, spin_noUB, rfl⟩)

example : ∀ b, SemB.behAny isUB (fun _ : Bool => spin) 0 () b →
    SemB.spec (B := Option) (fun (a _ : Nat) => 0 < a) (fun e _ => e = Out.trap)
      (fun _ => True) () b := by
  rintro b (⟨_, hub⟩ | ⟨_, _, rfl⟩)
  · exact absurd hub spin_noUB
  · trivial

/-! ## The log base `LogBase Ev`: UB after an event -/

abbrev MS := SemB Out Nat (LogBase Ev)

/-- The run from state `s` after the log `h`, read through the lifted view. -/
def obsS {α : Type} (x : MS α) (s : Nat) (h : List Ev) :
    Option ((Out ⊕ α) × Nat × List Ev × Unit) :=
  (view (x.run s) (h, ())).map fun p => (ofExcept p.1.1, p.1.2, p.2)

/-- Log an event in the base. -/
def emitS (e : Ev) : MS Unit := monadLift (modify (· ++ [e]) : LogBase Ev Unit)

/-- `call @puts(); if c then ret 5 else UB`, with the choice resolved to `c`. -/
def progS (c : Bool) : MS Nat := do
  emitS .puts
  if c then pure 5 else throw Out.ub

#guard obsS (progS true) 0 [] = some (.inr 5, 0, [.puts], ())
#guard obsS (progS false) 0 [] = some (.inl .ub, 0, [.puts], ())

/-- UB is reached after `puts` was logged. -/
theorem progS_reachesUB : SemB.ReachesUB isUB (progS false) 0 (([] : List Ev), ()) :=
  ⟨.ub, 0, ([.puts], ()), rfl, rfl⟩

/-- So the behaviours in the any-behaviour reading, including those whose log lacks `puts` (time
travel), meet no non-trivial specification, at any history. -/
example (Q : LogBase Ev (Except Out Nat × Nat) → Prop) (hQ : ∃ b, ¬ Q b) :
    ¬ ∀ b, SemB.behAny isUB progS 0 (([] : List Ev), ()) b → Q b :=
  not_behAny_of_reachesUB _ _ Q hQ false progS_reachesUB

example (Q : LogBase Ev (Except Out Nat × Nat) → Prop) (hQ : ∃ b, ¬ Q b) :
    (∀ b, SemB.behAny isUB progS 0 (([] : List Ev), ()) b → Q b) ↔
      ∀ c, ¬ SemB.ReachesUB isUB (progS c) 0 (([] : List Ev), ()) ∧ Q ((progS c).run 0) :=
  SemB.behAny_iff_exc isUB progS 0 _ Q hQ

example (s : Nat) (i : ResultView.Pos (LogBase Ev)) :
    SemB.ReachesUB isUB (throw Out.ub : MS Nat) s i :=
  (SemB.reachesUB_throw isUB _ s i).mpr rfl

/-! ### The `wp` reading, through the lifted logic -/

/-- The exception reading as a `wp`, at every log: "no UB and the specification" is the `wp` with
`ub ↦ False` (`holds P (h, ())` is `P h`, so `hEU'` holds by `Iff.rfl`). -/
example (x : MS Nat) (post : Nat → Nat → List Ev → Prop) (EU : Out → Nat → List Ev → Prop)
    (Q : Unit → Prop) (h : List Ev) :
    (¬ SemB.ReachesUB isUB x 0 (h, ()) ∧ wp x post (EU, Q) 0 h) ↔
      wp x post (fun e s h' => ¬ isUB e ∧ EU e s h', Q) 0 h :=
  SemB.forall_noUB_iff_wp isUB x 0 (h, ()) post EU _ Q fun _ _ _ => Iff.rfl

/-- At the choice `false` the `wp` with `ub ↦ False` fails: the run ends with `ub` after `puts`
(`SemB.holds_wp_of_view_some` at the lifted positions). -/
theorem progS_not_wp : ¬ wp (progS false) (fun a _ _ => 0 < a)
    (fun e _ (_ : List Ev) => ¬ isUB e, fun _ => False) 0 [] := fun hw =>
  (SemB.holds_wp_of_view_some (B := LogBase Ev) (progS false) (fun a _ _ => 0 < a)
    (fun e _ (_ : List Ev) => ¬ isUB e) (fun _ => False) (s := 0) (i := ([], ()))
    (r := .error Out.ub) (s' := 0) (j := ([.puts], ())) rfl).mp hw rfl

/-- The specification "a positive result or any outcome, never diverge", read off by `wp` from
the empty log: a diverging behaviour fails it. -/
abbrev specS : LogBase Ev (Except Out Nat × Nat) → Prop :=
  SemB.spec (B := LogBase Ev) (fun (a _ : Nat) (_ : List Ev) => 0 < a)
    (fun _ _ _ => True) (fun _ => False) ([], ())

theorem specS_nontrivial : ∃ b, ¬ specS b := ⟨fun _ => none, fun h => h⟩

/-- UB as any behaviour against the `wp`, at this base (`SemB.behAny_iff_wp`): the behaviours of
`progS` in this reading do not meet `specS`, because the `wp` with `ub ↦ False` fails at the choice
`false`. -/
example : ¬ ∀ b, SemB.behAny isUB progS 0 (([] : List Ev), ()) b → specS b := fun h =>
  progS_not_wp
    (((SemB.behAny_iff_wp isUB progS 0 (([] : List Ev), ()) (fun a _ _ => 0 < a) (fun _ _ _ => True)
      (fun e _ (_ : List Ev) => ¬ isUB e) (fun _ => False)
      (fun _ _ _ => ⟨fun h => ⟨h, trivial⟩, fun h => h.1⟩) specS_nontrivial).mp h) false)

end FVM.Tests.Core.Machine.TimeTravel
