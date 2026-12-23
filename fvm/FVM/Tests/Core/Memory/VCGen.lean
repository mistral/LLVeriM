import FVM.Tests.Core.Memory.Bridge
import FVM.Core.Memory.VCGen

/-!
# Tests for `FVM.Core.Memory.VCGen`

The executor `lvcgen` on the toy memory, at the identity lens: no language state around the
memory.

* the toy's store and load as `@[lspec]` specifications, each with the assertion beside it as an
  argument (`store_fr`, `load_fr`, from the requests' `LocalG`s);
* a store then a load of the same cell beside another cell: both requests run through their
  specifications, the other cell beside them, and the loaded value is substituted (`store_load`);
* a conditional on the loaded value (`load_branch`), and a precondition that never holds;
* two stores in a row, the second after a result no fact constrains (`store_store`);
* a swap of two cells, two loads then two stores, each loaded value substituted into a store
  (`swap_cells`), and the same walk taking the whole context apart at every step
  (`lvcgen.elimNew` off);
* the precondition's rules: a disjunction, case by case (`store_or`), and an existential
  (`store_exists`);
* the program's rules: a dependent conditional, alone (`load_dite`) and before the rest of the
  program (`dite_bind`), and a `match` (`load_match`);
* a specification whose precondition is not entailed is skipped, and the request unfolded: the
  goal is left to the caller (`load_half_skipped`);
* an atom that mentions the state, left for the assertion that a specification leaves open, is
  unfolded one step (`store_beside_state`);
* an assertion former tagged `@[lvcgen_unfold]` is seen through without being passed to
  `lvcgen` (`store_load_at`); a local fact passed to `lvcgen` decides a branch
  (`branch_local_fact`);
* a fact on the state passes two loads, steps that keep the state (`@[lkeeps] keeps_load`), whose
  specifications own the cell only (`load_load_keep`, `vc_spec_bind_keep`, `vc_spec_keep`); without
  the keep lemma the fact is lost and the walk leaves the goal (the control); a keep lemma with a
  hypothesis, proved from the context (`peek_peek_keep`), and the control that without it the
  lemma is not used;
* a `do` block's join point (`join_point`) and a program of an exception layer, run
  (`except_run`), with a dependent conditional (`except_run_dite`, `vc_run_dite`);
* a pure leaf only `grind` proves, within its budget (`store_square`), and left to the caller, not
  raised, when the budget is too small (`sep_entail.grindHeartbeats`); a leaf on which a solver
  reaches the recursion depth, proved by the next solver, the walk not aborted (`deep_leaf`); the
  same for a lemma of `using`, the next lemma proving the leaf (`deep_lemma`); the declaration's
  heartbeat limit, which no solver's failure hides (`starved_pure_solvers`);
* the goals of the program's end tagged by what the end is (`Config.endTag`, `store_ret_tagged`
  at a return, `store_raise_tagged` at a raise), and the side condition a step's specification
  leaves by the step (`Config.stepTag`, `store_side_tagged`);
* two specifications of one step function at two commands, passed together, each step taking its
  own (`run_two_cmds`: the other is skipped by its constructor, `specMisses`, `ctorClash`), and
  the control that a specification generic in the command serves both (`run_two_cmds_generic`);
* the cost the skip saves: a step function whose two commands run six binds before they differ
  (`runDeep`); with the two specifications passed together the walk ends within a small budget
  (`deep_two_cmds`), and without the skip the unifier, comparing the two bodies bind by bind and
  retrying each failed comparison with the bind unfolded, runs out of a budget ten times larger
  (`deep_two_cmds_unskipped`, `exhausts`);
* `ctorClash` on terms: constructors and `Nat` and `Int` literals compared, numerals at a type
  where two of them can be equal (`Fin 3`, `BitVec 8`) not.
-/

namespace FVM.Tests.Core.Memory.VCGen

open FVM FVM.SemM FVM.Memory FVM.Tests.Core.Memory.Toy FVM.Tests.Core.Memory.Bridge
  MemModel MProp

abbrev L : Lens TM TM := Lens.self TM
abbrev MP := MProp Nat (Nat × Nat) Nat Nat
abbrev QA := SEAssn Nat (Nat × Nat) Nat Nat TErr TM Unit

/-- A request of the toy on the whole state. -/
abbrev op {β : Type} (o : TOp β) : SemM TErr TM Unit β := memOp L id o

/-! ## Specifications -/

/-- A store into a fully owned cell, with an assertion `F` beside it. -/
@[lspec] theorem store_fr (l : Nat × Nat) (w : Nat) (F : MP) (QE : QA) (D : DivPost Unit) :
    LTriple L (op (.store l w)) (fun _ _ _ r => ∃ x, (cellPt l Perm.full x ∗ F) r)
      (fun _ _ _ _ r => (cellPt l Perm.full w ∗ F) r) QE D := by
  refine LTriple.exists fun x => ?_
  have h := (LTriple.memOp (L := L) (ι := id) (E := Unit) (D := D)
    (QE := fun _ _ _ _ => False) (store_localG l x w) (fun _ _ _ => True) (fun _ _ _ _ => True)
    (fun _ _ _ _ => trivial) (fun _ _ _ _ _ _ _ => trivial) (fun _ h => h.elim)).frame F
  refine h.conseq ?_ ?_ (fun _ _ _ _ h => ?_)
  · intro _ _ _ r h
    rw [sep_comm] at h
    exact sep_mono (fun _ hc => ⟨trivial, hc⟩) r h
  · intro _ _ _ _ r h
    have := sep_mono (fun _ (hc : True ∧ _) => hc.2) r h
    rwa [sep_comm] at this
  · obtain ⟨_, _, _, _, h⟩ := h; exact h.elim

/-- A load of a fully owned cell, with an assertion `F` beside it. -/
@[lspec] theorem load_fr (l : Nat × Nat) (x : Nat) (F : MP) (QE : QA) (D : DivPost Unit) :
    LTriple L (op (.load l)) (fun _ _ _ r => (cellPt l Perm.full x ∗ F) r)
      (fun v _ _ _ r => v = x ∧ (cellPt l Perm.full x ∗ F) r) QE D := by
  have h := (LTriple.memOp (L := L) (ι := id) (E := Unit) (D := D)
    (QE := fun _ _ _ _ => False) (load_localG l Perm.full x) (fun _ _ _ => True)
    (fun _ _ _ _ => True) (fun _ _ _ _ => trivial) (fun _ _ _ _ _ _ _ => trivial)
    (fun _ h => h.elim)).frame F
  refine h.conseq ?_ ?_ (fun _ _ _ _ h => ?_)
  · intro _ _ _ r h
    rw [sep_comm] at h
    exact sep_mono (fun _ hc => ⟨trivial, hc⟩) r h
  · rintro v _ _ _ r ⟨a, b, hab, hF, -, hv, hc⟩
    exact ⟨hv, b, a, hab.comm, hc, hF⟩
  · obtain ⟨_, _, _, _, h⟩ := h; exact h.elim

/-! ## The executor -/

/-- **A store then a load of the same cell**, another cell beside it: both run through their
specifications, with the other cell beside them, and the load returns what was stored. -/
theorem store_load (l l' : Nat × Nat) (x y : Nat) (QE : QA) (D : DivPost Unit) :
    LTriple L (op (.store l 5) >>= fun _ => op (.load l))
      (fun _ _ _ r => (cellPt l Perm.full x ∗ cellPt l' Perm.full y) r)
      (fun v _ _ _ r => v = 5 ∧ (cellPt l Perm.full 5 ∗ cellPt l' Perm.full y) r) QE D := by
  lvcgen

/-- **A conditional on a loaded value**: the loaded value is substituted into the condition, each
branch runs under it, and the store of the branch taken runs through its specification. -/
theorem load_branch (l : Nat × Nat) (QE : QA) (D : DivPost Unit) :
    LTriple L (op (.load l) >>= fun v => if v = 0 then op (.store l 1) else pure ())
      (fun _ _ _ r => cellPt l Perm.full 0 r)
      (fun _ _ _ _ r => ∃ w, cellPt l Perm.full w r) QE D := by
  lvcgen

/-- **Two stores in a row**, each through its specification, the other cell beside it. -/
theorem store_store (l l' : Nat × Nat) (x y : Nat) (QE : QA) (D : DivPost Unit) :
    LTriple L (op (.store l 5) >>= fun _ => op (.store l' 6))
      (fun _ _ _ r => (cellPt l Perm.full x ∗ cellPt l' Perm.full y) r)
      (fun _ _ _ _ r => (cellPt l Perm.full 5 ∗ cellPt l' Perm.full 6) r) QE D := by
  lvcgen

/-- Two cells swapped: two loads, then two stores of the loaded values. -/
def swapCells (l l' : Nat × Nat) : SemM TErr TM Unit Unit := do
  let a ← op (.load l)
  let b ← op (.load l')
  op (.store l b)
  op (.store l' a)

/-- **A swap of two cells**: `lvcgen` unfolds `swapCells`, runs each request through its
specification with the other cell beside it, and substitutes each loaded value into the store
that uses it. -/
theorem swap_cells (l l' : Nat × Nat) (x y : Nat) (QE : QA) (D : DivPost Unit) :
    LTriple L (swapCells l l')
      (fun _ _ _ r => (cellPt l Perm.full x ∗ cellPt l' Perm.full y) r)
      (fun _ _ _ _ r => (cellPt l Perm.full y ∗ cellPt l' Perm.full x) r) QE D := by
  lvcgen

/-- **The swap, its walk taking the whole context apart at every step** (`lvcgen.elimNew` off,
`elimCore` at every step), as before the option: the walk that takes each hypothesis apart once
(`elimStep`, the default) and this one prove the same triple. -/
example (l l' : Nat × Nat) (x y : Nat) (QE : QA) (D : DivPost Unit) :
    LTriple L (swapCells l l')
      (fun _ _ _ r => (cellPt l Perm.full x ∗ cellPt l' Perm.full y) r)
      (fun _ _ _ _ r => (cellPt l Perm.full y ∗ cellPt l' Perm.full x) r) QE D := by
  set_option lvcgen.elimNew false in lvcgen

/-- A precondition that never holds proves any triple. -/
example (l : Nat × Nat) (QE : QA) (D : DivPost Unit) :
    LTriple L (op (.load l)) (fun _ _ _ _ => False) (fun _ _ _ _ _ => False) QE D := by
  lvcgen

/-! ## The precondition's rules -/

/-- **A disjunctive precondition**, case by case (`vc_or`): either cell holds `x`, the other `y`;
the store runs through its specification in both cases. -/
theorem store_or (l l' : Nat × Nat) (x y : Nat) (QE : QA) (D : DivPost Unit) :
    LTriple L (op (.store l 5))
      (fun _ _ _ r => (cellPt l Perm.full x ∗ cellPt l' Perm.full y) r ∨
        (cellPt l Perm.full y ∗ cellPt l' Perm.full x) r)
      (fun _ _ _ _ r => ∃ v, (cellPt l Perm.full 5 ∗ cellPt l' Perm.full v) r) QE D := by
  lvcgen

/-- **An existential precondition** (`LTriple.exists`): the cell holds some value. -/
theorem store_exists (l : Nat × Nat) (QE : QA) (D : DivPost Unit) :
    LTriple L (op (.store l 5)) (fun _ _ _ r => ∃ x, cellPt l Perm.full x r)
      (fun _ _ _ _ r => cellPt l Perm.full 5 r) QE D := by
  lvcgen

/-! ## The program's rules -/

/-- **A dependent conditional on a loaded value** (`vc_dite`): the loaded value is substituted, and
each branch runs. -/
theorem load_dite (l : Nat × Nat) (QE : QA) (D : DivPost Unit) :
    LTriple L (op (.load l) >>= fun v => if _h : v = 0 then op (.store l 1) else pure ())
      (fun _ _ _ r => cellPt l Perm.full 0 r)
      (fun _ _ _ _ r => ∃ w, cellPt l Perm.full w r) QE D := by
  lvcgen

/-- **A dependent conditional before the rest of the program** (`vc_bind_dite`): each branch
stores, then the same store follows. -/
theorem dite_bind (l : Nat × Nat) (b : Bool) (QE : QA) (D : DivPost Unit) :
    LTriple L ((if _h : b = true then op (.store l 1) else op (.store l 2)) >>= fun _ =>
        op (.store l 3))
      (fun _ _ _ r => ∃ x, cellPt l Perm.full x r)
      (fun _ _ _ _ r => cellPt l Perm.full 3 r) QE D := by
  lvcgen

/-- **A `match` on a loaded value** (`splitMatch`): one goal per pattern, each run through. -/
theorem load_match (l : Nat × Nat) (x : Nat) (QE : QA) (D : DivPost Unit) :
    LTriple L (op (.load l) >>= fun v => match v with
        | 0 => op (.store l 1)
        | _ + 1 => pure ())
      (fun _ _ _ r => cellPt l Perm.full x r)
      (fun _ _ _ _ r => ∃ w, cellPt l Perm.full w r) QE D := by
  lvcgen

/-! ## What `lvcgen` leaves -/

/-- **A specification whose precondition is not entailed is skipped** (`trySpecs`): `load_fr` asks
for the cell in full, and the precondition owns half of it. `lvcgen` unfolds the request instead,
finds no rule for what it unfolds to, and leaves the goal, which the request rule closes from the
load's `LocalG` at half permission. -/
theorem load_half_skipped (l : Nat × Nat) (QE : QA) (D : DivPost Unit) :
    LTriple L (op (.load l)) (fun _ _ _ r => cellPt l Perm.half 7 r)
      (fun v _ _ _ r => v = 7 ∧ cellPt l Perm.half 7 r) QE D := by
  lvcgen
  exact (LTriple.memOp (L := L) (ι := id) (QE := QE) (D := D) (load_localG l Perm.half 7)
    (fun _ _ _ => True) (fun _ _ _ _ => True) (fun _ _ _ _ => trivial)
    (fun _ _ _ _ _ _ _ => trivial) (fun _ h => h.elim)).conseq
    (fun _ _ _ _ h => ⟨trivial, h⟩) (fun _ _ _ _ _ h => h.2) (fun _ _ _ _ h => h)

/-- An assertion on the state that ignores it: the cell `l` holding `0`, owned in full. -/
def zeroAt (_ : TM) (l : Nat × Nat) : MP := cellPt l Perm.full 0

/-- **An atom that mentions the state, left for the assertion a specification leaves open**: that
assertion is a metavariable fixed before the state is introduced, so the atom `zeroAt s l'` is
unfolded one step, which drops the state. -/
theorem store_beside_state (l l' : Nat × Nat) (x : Nat) (QE : QA) (D : DivPost Unit) :
    LTriple L (op (.store l 5)) (fun _ s _ r => (cellPt l Perm.full x ∗ zeroAt s l') r)
      (fun _ _ s _ r => (cellPt l Perm.full 5 ∗ zeroAt s l') r) QE D := by
  lvcgen

/-! ## Definitions unfolded in every entailment -/

/-- Cell `l` holding `v`, owned in full, as an assertion on the state. -/
def cellAt (l : Nat × Nat) (v : Nat) : SAssn Nat (Nat × Nat) Nat Nat TM Unit :=
  fun _ _ _ r => cellPt l Perm.full v r

attribute [lvcgen_unfold] cellAt

/-- **An assertion former tagged `@[lvcgen_unfold]`** is seen through without being passed. -/
theorem store_load_at (l : Nat × Nat) (x : Nat) (QE : QA) (D : DivPost Unit) :
    LTriple L (op (.store l 5) >>= fun _ => op (.load l)) (cellAt l x)
      (fun v o s h r => v = 5 ∧ cellAt l 5 o s h r) QE D := by
  lvcgen

/-! ## Facts on the state across steps that keep it -/

/-- A load keeps the state: it returns the memory it ran on (`fixes_memOp`). -/
@[lkeeps] theorem keeps_load (l : Nat × Nat) {γ : Type} (f : TM → γ) : Fixes f (op (.load l)) :=
  fixes_memOp fun _ _ _ h => (run_load_ok h).2

/-- **A fact on the state passes two loads**: the loads' specifications own the cell only, and the
fact `G s` of the precondition is in the postcondition (`vc_spec_bind_keep`, then
`vc_spec_keep`). -/
theorem load_load_keep (l : Nat × Nat) (G : TM → Prop) (QE : QA) (D : DivPost Unit) :
    LTriple L (op (.load l) >>= fun _ => op (.load l))
      (fun _ s _ r => G s ∧ cellPt l Perm.full 3 r)
      (fun v _ s _ r => v = 3 ∧ G s ∧ cellPt l Perm.full 3 r) QE D := by
  lvcgen

-- The control: without the keep lemma, the fact is lost at the first load and the walk leaves
-- the postcondition's `G s`.
attribute [-lkeeps] keeps_load in
example (l : Nat × Nat) (G : TM → Prop) (QE : QA) (D : DivPost Unit) :
    LTriple L (op (.load l) >>= fun _ => op (.load l))
      (fun _ s _ r => G s ∧ cellPt l Perm.full 3 r)
      (fun v _ s _ r => v = 3 ∧ G s ∧ cellPt l Perm.full 3 r) QE D := by
  fail_if_success (lvcgen; done)
  exact load_load_keep l G QE D

/-- **A local fact in the walk's normal form** (`lvcgen [hn]`): the branch it decides against is
closed at the split. Without it the walk takes that branch too, and its store leaves a goal. -/
theorem branch_local_fact (l : Nat × Nat) (n : Nat) (hn : n % 2 = 0) (QE : QA) (D : DivPost Unit) :
    LTriple L (if n % 2 = 0 then op (.store l 1) else op (.store l 2))
      (fun _ _ _ r => cellPt l Perm.full 0 r) (fun _ _ _ _ r => cellPt l Perm.full 1 r) QE D := by
  fail_if_success (lvcgen; done)
  lvcgen [hn]

/-- **A `do` block's join point** after a step: the `if` without `else` that updates a variable
makes the rest a local function (`let`/`have`), which the walk substitutes. -/
theorem join_point (l : Nat × Nat) (c : Bool) (QE : QA) (D : DivPost Unit) :
    LTriple L (op (.load l) >>= fun v => do
        let mut x := v
        if c then x := x + 1
        op (.store l x))
      (fun _ _ _ r => cellPt l Perm.full 0 r)
      (fun _ _ _ _ r => ∃ w, cellPt l Perm.full w r) QE D := by
  lvcgen

/-- **A program of an exception layer, run** (`ExceptT.run`): its `lift`, bind, conditional,
`throw` and `pure` become the program underneath. -/
theorem except_run (l : Nat × Nat) (QE : QA) (D : DivPost Unit) :
    LTriple L (ExceptT.run (do
        let v ← ExceptT.lift (op (.load l))
        if v = 0 then throw 7 else pure v : ExceptT Nat (SemM TErr TM Unit) Nat))
      (fun _ _ _ r => cellPt l Perm.full 3 r)
      (fun e _ _ _ r => e = .ok 3 ∧ cellPt l Perm.full 3 r) QE D := by
  lvcgen

set_option linter.unusedVariables false in
/-- **A dependent conditional in a program of an exception layer, run** (`vc_run_dite`): the run
passes the `if h : …`, each branch under its hypothesis. -/
theorem except_run_dite (l : Nat × Nat) (QE : QA) (D : DivPost Unit) :
    LTriple L (ExceptT.run (do
        let v ← ExceptT.lift (op (.load l))
        if h : v = 0 then throw 7 else pure v : ExceptT Nat (SemM TErr TM Unit) Nat))
      (fun _ _ _ r => cellPt l Perm.full 3 r)
      (fun e _ _ _ r => e = .ok 3 ∧ cellPt l Perm.full 3 r) QE D := by
  lvcgen

-- its proof goes through `vc_run_dite`
open Lean Meta in
#eval show MetaM Unit from do
  let some v := ((← getEnv).find? ``except_run_dite).bind (·.value? (allowOpaque := true))
    | throwError "except_run_dite: no proof term"
  unless v.getUsedConstantsAsSet.contains ``FVM.Memory.vc_run_dite do
    throwError "except_run_dite: its proof does not use vc_run_dite"

/-! ## Hypotheses of a keep lemma -/

/-- A load behind its own name, so that its keep lemma is its own. Irreducible: the walk takes it
by its specification. -/
@[irreducible] def peek (l : Nat × Nat) : SemM TErr TM Unit Nat := op (.load l)

@[lspec] theorem peek_fr (l : Nat × Nat) (x : Nat) (F : MP) (QE : QA) (D : DivPost Unit) :
    LTriple L (peek l) (fun _ _ _ r => (cellPt l Perm.full x ∗ F) r)
      (fun v _ _ _ r => v = x ∧ (cellPt l Perm.full x ∗ F) r) QE D := by
  unfold peek; exact load_fr l x F QE D

/-- `peek` keeps the state, stated under a hypothesis on its argument: a keep lemma with a side
condition. -/
@[lkeeps] theorem keeps_peek (l : Nat × Nat) (_h : l.1 = 0) {γ : Type} (f : TM → γ) :
    Fixes f (peek l) := by
  unfold peek; exact keeps_load l f

/-- **A keep lemma's hypothesis, proved from the context**: `l.1 = 0` by `hl`, and the fact `G s`
passes both steps. -/
theorem peek_peek_keep (l : Nat × Nat) (hl : l.1 = 0) (G : TM → Prop) (QE : QA)
    (D : DivPost Unit) :
    LTriple L (peek l >>= fun _ => peek l)
      (fun _ s _ r => G s ∧ cellPt l Perm.full 3 r)
      (fun v _ s _ r => v = 3 ∧ G s ∧ cellPt l Perm.full 3 r) QE D := by
  lvcgen

/-- The control: without `hl`, the keep lemma's hypothesis is not proved, the lemma is not used,
and the walk leaves `G s`. -/
example : True := by
  fail_if_success
    have : ∀ (l : Nat × Nat) (G : TM → Prop) (QE : QA) (D : DivPost Unit),
        LTriple L (peek l >>= fun _ => peek l)
          (fun _ s _ r => G s ∧ cellPt l Perm.full 3 r)
          (fun v _ s _ r => v = 3 ∧ G s ∧ cellPt l Perm.full 3 r) QE D := by
      intro l G QE D; lvcgen; done
  trivial

/-! ## The budget of `grind` -/

/-- **A pure leaf only `grind` proves** (a polynomial identity: `omega` and `simp_all` do not):
within the default budget, the walk proves it. -/
theorem store_square (l : Nat × Nat) (a b x : Nat) (QE : QA) (D : DivPost Unit) :
    LTriple L (op (.store l 5)) (fun _ _ _ r => cellPt l Perm.full x r)
      (fun _ _ _ _ r => (a + b) * (a + b) = a * a + 2 * a * b + b * b ∧ cellPt l Perm.full 5 r)
      QE D := by
  lvcgen

-- At a budget `grind` cannot meet (a thousand heartbeats), the leaf is left to the caller, not
-- raised: the walk ends with it as the goal left.
set_option sep_entail.grindHeartbeats 1 in
example (l : Nat × Nat) (a b x : Nat) (QE : QA) (D : DivPost Unit) :
    LTriple L (op (.store l 5)) (fun _ _ _ r => cellPt l Perm.full x r)
      (fun _ _ _ _ r => (a + b) * (a + b) = a * a + 2 * a * b + b * b ∧ cellPt l Perm.full 5 r)
      QE D := by
  lvcgen
  grind

/-! ## The goals of the program's end, tagged -/

/-- A fact on an answer the walk cannot prove (irreducible): a goal it is in is left. -/
@[irreducible] def Good (v : Nat) : Prop := v = 1

theorem good_one : Good 1 := by unfold Good; rfl

open Lean Meta Elab Tactic in
/-- `lvcgen` with an end tag (`Config.endTag`, set on `Config.make`'s configuration): the goals left
at a `pure` are tagged `at_return`, at a `throw` `at_raise`. -/
elab "lvcgen_tagged" : tactic => withMainContext do
  let cfg ← FVM.Memory.VCGen.Config.make (← labelled `lvcgen_unfold) #[] #[] #[] []
  let tag : Expr → MetaM (Option Name) := fun x => pure <|
    if x.isAppOf ``Pure.pure then some `at_return
    else if x.isAppOf ``MonadExcept.throw then some `at_raise else none
  let cfg := { cfg with endTag := tag }
  let (_, g) ← (← getMainGoal).intros
  setGoals (← FVM.Memory.VCGen.extract cfg g)

/-- **The end's tag on the goals left there**: the leaf `Good 1` that the return's entailment
leaves is found by the tag `at_return` (`case`, which matches a tag's prefix). -/
theorem store_ret_tagged (l : Nat × Nat) (x : Nat) (QE : QA) (D : DivPost Unit) :
    LTriple L (op (.store l 5) >>= fun _ => pure 1) (fun _ _ _ r => cellPt l Perm.full x r)
      (fun v _ _ _ r => Good v ∧ cellPt l Perm.full 5 r) QE D := by
  lvcgen_tagged
  case at_return => exact good_one

/-- **The end's tag on the goals left at a raise**: the leaf `Good 1` that the error assertion's
entailment leaves after a `throw` is found by the tag `at_raise`. -/
theorem store_raise_tagged (l : Nat × Nat) (x : Nat) (D : DivPost Unit) :
    LTriple L (op (.store l 5) >>= fun _ => (throw .trap : SemM TErr TM Unit Nat))
      (fun _ _ _ r => cellPt l Perm.full x r) (fun _ _ _ _ _ => False)
      (fun e _ _ r => e = .trap ∧ Good 1 ∧ cellPt l Perm.full 5 r) D := by
  lvcgen_tagged
  case at_raise => exact good_one

open Lean Elab Tactic in
/-- `lvcgen` with specifications given as terms and a step tag (`Config.stepTag`): the goals a
step's specification leaves are tagged `at_step`, each goal's own tag after it. -/
elab "lvcgen_step_tagged" " [" hs:term,* "]" : tactic => withMainContext do
  let cfg ← FVM.Memory.VCGen.Config.make (← labelled `lvcgen_unfold) #[]
    (← FVM.Memory.SepTactic.elabLemmas (hs.getElems.map (·.raw))) #[] []
  let cfg := { cfg with stepTag := fun _ => pure (some `at_step) }
  let (_, g) ← (← getMainGoal).intros
  let left ← FVM.Memory.VCGen.extract cfg g
  FVM.Memory.VCGen.uniqueTags left
  setGoals left

/-- **The step's tag on the side condition its specification leaves**: a store specified only for
a `Good` value leaves `Good 1`, found by the tag `at_step` (`case`). -/
theorem store_side_tagged (l : Nat × Nat) (x : Nat) (QE : QA) (D : DivPost Unit)
    (hst : ∀ (v : Nat) (F : MP), Good v → LTriple L (op (.store l v))
      (fun _ _ _ r => ∃ y, (cellPt l Perm.full y ∗ F) r)
      (fun _ _ _ _ r => (cellPt l Perm.full v ∗ F) r) QE D) :
    LTriple L (op (.store l 1)) (fun _ _ _ r => cellPt l Perm.full x r)
      (fun _ _ _ _ r => cellPt l Perm.full 1 r) QE D := by
  lvcgen_step_tagged [hst]
  case at_step => exact good_one

/-! ## Specifications of one step function at two commands -/

/-- Two commands of a toy step function. -/
inductive Cmd where
  | inc
  | dbl

/-- A command's answer from a value. -/
def Cmd.ans : Cmd → Nat → Nat
  | .inc, v => v + 1
  | .dbl, v => 2 * v

/-- The toy step function: a load, then the command's answer. -/
def runCmd (c : Cmd) (l : Nat × Nat) : SemM TErr TM Unit Nat :=
  op (.load l) >>= fun v => pure (c.ans v)

/-- **Two specifications of one step function, at two commands, passed together**: for each step,
the walk skips the specification of the other command by its constructor (`specMisses`) and
takes its own, whatever the order. -/
theorem run_two_cmds (l : Nat × Nat) (QE : QA) (D : DivPost Unit)
    (hinc : ∀ x (F : MP), LTriple L (runCmd .inc l)
      (fun _ _ _ r => (cellPt l Perm.full x ∗ F) r)
      (fun v _ _ _ r => v = Cmd.ans .inc x ∧ (cellPt l Perm.full x ∗ F) r) QE D)
    (hdbl : ∀ x (F : MP), LTriple L (runCmd .dbl l)
      (fun _ _ _ r => (cellPt l Perm.full x ∗ F) r)
      (fun v _ _ _ r => v = Cmd.ans .dbl x ∧ (cellPt l Perm.full x ∗ F) r) QE D) :
    LTriple L (runCmd .inc l >>= fun a => runCmd .dbl l >>= fun b => pure (a + b))
      (fun _ _ _ r => cellPt l Perm.full 3 r)
      (fun v _ _ _ r => v = 10 ∧ cellPt l Perm.full 3 r) QE D := by
  lvcgen specs [hdbl, hinc]

/-- The control: a specification generic in the command has no constructor to clash with, and
serves both steps. -/
theorem run_two_cmds_generic (l : Nat × Nat) (QE : QA) (D : DivPost Unit)
    (hrun : ∀ c x (F : MP), LTriple L (runCmd c l)
      (fun _ _ _ r => (cellPt l Perm.full x ∗ F) r)
      (fun v _ _ _ r => v = Cmd.ans c x ∧ (cellPt l Perm.full x ∗ F) r) QE D) :
    LTriple L (runCmd .inc l >>= fun a => runCmd .dbl l >>= fun b => pure (a + b))
      (fun _ _ _ r => cellPt l Perm.full 3 r)
      (fun v _ _ _ r => v = 10 ∧ cellPt l Perm.full 3 r) QE D := by
  lvcgen specs [hrun]

/-- The toy step function with six loads before the command is read: unifying it at two commands
compares the two bodies bind by bind. -/
def runDeep (c : Cmd) (l : Nat × Nat) : SemM TErr TM Unit Nat := do
  let a ← op (.load l); let b ← op (.load l); let d ← op (.load l)
  let e ← op (.load l); let f ← op (.load l); let g ← op (.load l)
  pure (c.ans (a + b + d + e + f + g))

set_option maxHeartbeats 5000 in
/-- **Two specifications of a deeper step function, passed together, within a small budget**: the
walk skips the other command's specification (`specMisses`) instead of unifying it. -/
theorem deep_two_cmds (l : Nat × Nat) (QE : QA) (D : DivPost Unit)
    (hinc : ∀ x (F : MP), LTriple L (runDeep .inc l)
      (fun _ _ _ r => (cellPt l Perm.full x ∗ F) r)
      (fun v _ _ _ r => v = Cmd.ans .inc x ∧ (cellPt l Perm.full x ∗ F) r) QE D)
    (hdbl : ∀ x (F : MP), LTriple L (runDeep .dbl l)
      (fun _ _ _ r => (cellPt l Perm.full x ∗ F) r)
      (fun v _ _ _ r => v = Cmd.ans .dbl x ∧ (cellPt l Perm.full x ∗ F) r) QE D) :
    LTriple L (runDeep .inc l >>= fun a => runDeep .dbl l >>= fun b => pure (a + b))
      (fun _ _ _ r => cellPt l Perm.full 3 r)
      (fun v _ _ _ r => v = 10 ∧ cellPt l Perm.full 3 r) QE D := by
  lvcgen specs [hinc, hdbl]

open Lean Elab Tactic in
/-- `exhausts n => t`: the tactic `t` runs out of a runtime limit (`n` thousand heartbeats, or the
recursion depth), not an error it reports; the goal is left as it was. -/
elab "exhausts " n:num " => " t:tactic : tactic => do
  let s ← saveState
  let ended ← tryCatchRuntimeEx
    (withTheReader Core.Context (fun c => { c with maxHeartbeats := n.getNat * 1000 })
      (withCurrHeartbeats do evalTactic t; pure true))
    fun e => if e.isRuntime then pure false else throw e
  s.restore
  if ended then throwError "exhausts: the tactic ended within {n} thousand heartbeats"

/-- The control: without the skip (`lvcgen.skipClashing` off), the same walk runs out of ten times
`deep_two_cmds`'s budget, in the unification of the second step with the first specification. -/
theorem deep_two_cmds_unskipped (l : Nat × Nat) (QE : QA) (D : DivPost Unit)
    (hinc : ∀ x (F : MP), LTriple L (runDeep .inc l)
      (fun _ _ _ r => (cellPt l Perm.full x ∗ F) r)
      (fun v _ _ _ r => v = Cmd.ans .inc x ∧ (cellPt l Perm.full x ∗ F) r) QE D)
    (hdbl : ∀ x (F : MP), LTriple L (runDeep .dbl l)
      (fun _ _ _ r => (cellPt l Perm.full x ∗ F) r)
      (fun v _ _ _ r => v = Cmd.ans .dbl x ∧ (cellPt l Perm.full x ∗ F) r) QE D) :
    LTriple L (runDeep .inc l >>= fun a => runDeep .dbl l >>= fun b => pure (a + b))
      (fun _ _ _ r => cellPt l Perm.full 3 r)
      (fun v _ _ _ r => v = 10 ∧ cellPt l Perm.full 3 r) QE D := by
  exhausts 50000 => (set_option lvcgen.skipClashing false in lvcgen specs [hinc, hdbl])
  lvcgen specs [hinc, hdbl]

/-! ## A solver's runtime failure stays its own -/

/-- The control: on this leaf, `assumption` reaches the recursion depth (comparing `3000` with the
length, it evaluates `List.replicate 3000 0`), a runtime failure that `first` does not catch;
`omega` proves the leaf, the length an atom. -/
example (x : Nat) (hl : (List.replicate 3000 0).length = 3000) (hx : x = 3000) :
    x = (List.replicate 3000 0).length := by
  exhausts 200000 => (first | assumption | omega)
  omega

/-- **A pure leaf on which `assumption` reaches the recursion depth**: each solver's failure is
its own (`pureSolvers`), so `omega` proves the leaf after it and the walk ends, where the depth
error used to abort it. -/
theorem deep_leaf (l : Nat × Nat) (x y : Nat) (hl : (List.replicate 3000 0).length = 3000)
    (hx : x = 3000) (QE : QA) (D : DivPost Unit) :
    LTriple L (op (.store l 5)) (fun _ _ _ r => cellPt l Perm.full y r)
      (fun _ _ _ _ r => x = (List.replicate 3000 0).length ∧ cellPt l Perm.full 5 r) QE D := by
  lvcgen

/-- A fact on a number the walk cannot prove (irreducible). -/
@[irreducible] def Fine (_n : Nat) : Prop := True

/-- `Fine` at the literal `3000`: on `Fine` of the length below, the unifier compares `3000` with
the length and evaluates `List.replicate 3000 0`, which reaches the recursion depth. -/
theorem fine_3000 : Fine 3000 := by unfold Fine; trivial

theorem fine_any (n : Nat) : Fine n := by unfold Fine; trivial

/-- The control: `fine_3000` on the leaf reaches the recursion depth. -/
example : Fine (List.replicate 3000 0).length := by
  exhausts 200000 => exact fine_3000
  exact fine_any _

/-- **A lemma of `using` that reaches the recursion depth, then one that proves the leaf**: each
lemma's failure is its own (`lemmaSolvers`), so `fine_any` proves the leaf after `fine_3000`. -/
theorem deep_lemma (l : Nat × Nat) (y : Nat) (QE : QA) (D : DivPost Unit) :
    LTriple L (op (.store l 5)) (fun _ _ _ r => cellPt l Perm.full y r)
      (fun _ _ _ _ r => Fine (List.replicate 3000 0).length ∧ cellPt l Perm.full 5 r) QE D := by
  lvcgen using fine_3000, fine_any

open Lean Elab Tactic in
/-- `starved_pure_solvers`: the pure solvers on the main goal at a budget of one heartbeat raise
the heartbeat limit; the goal is left as it was. -/
elab "starved_pure_solvers" : tactic => do
  let s ← saveState
  let hb ← tryCatchRuntimeEx
    (withTheReader Core.Context (fun c => { c with maxHeartbeats := 1 })
      (withCurrHeartbeats do FVM.Memory.SepTactic.pureSolvers #[]; pure false))
    fun e => pure e.isMaxHeartbeat
  s.restore
  unless hb do throwError "starved_pure_solvers: the solvers did not raise the heartbeat limit"

/-- **The declaration's heartbeat limit is not a solver's failure** (`ownFailure`): at a budget of
one heartbeat the pure solvers raise it. Caught as a solver's own failure, each cheap solver would
fail and `grind`, whose budget is its own, would prove the leaf. -/
example (x : Nat) : x = x := by
  starved_pure_solvers
  rfl

-- `ctorClash`: different constructors, nested or not, and different literals clash; equal ones,
-- and a metavariable, do not.
open Lean Meta Elab Term in
#eval show TermElabM Unit from do
  let clash (a b : Expr) : TermElabM Unit := do
    unless ← FVM.Memory.VCGen.ctorClash a b do throwError "no clash: {a}, {b}"
  let same (a b : Expr) : TermElabM Unit := do
    if ← FVM.Memory.VCGen.ctorClash a b then throwError "a clash: {a}, {b}"
  let e (t : TSyntax `term) : TermElabM Expr := do
    instantiateMVars (← elabTermAndSynthesize t none)
  clash (← e (← `(Cmd.inc))) (← e (← `(Cmd.dbl)))
  clash (← e (← `((some Cmd.inc : Option Cmd)))) (← e (← `((some Cmd.dbl : Option Cmd))))
  clash (← e (← `((5 : Nat)))) (← e (← `((6 : Nat))))
  same (← e (← `(Cmd.inc))) (← e (← `(Cmd.inc)))
  same (← e (← `((5 : Nat)))) (← e (← `((5 : Nat))))
  same (← e (← `(Cmd.inc))) (← mkFreshExprMVar (mkConst ``Cmd))
  clash (← e (← `((5 : Int)))) (← e (← `((6 : Int))))
  -- numerals at a type where two of them can be equal are not compared: `(2 : Fin 3) = 5`
  same (← e (← `((2 : Fin 3)))) (← e (← `((5 : Fin 3))))
  same (← e (← `((5 : BitVec 8)))) (← e (← `((261 : BitVec 8))))

end FVM.Tests.Core.Memory.VCGen
