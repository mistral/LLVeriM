import Lean
import FVM.Core.Memory.Prog

/-!
# Concrete states: a local triple applies

A local triple whose precondition no state meets says nothing. A test shows that the precondition
holds at one concrete state (`Applies`). This module is the generic half of such tests; a language
adds its own memory builder and closers (docs: memory layer, "A triple that applies").

- **`Applies h s`**: `h`'s precondition is owned at `s`, at every oracle and history, with no
  assertion beside it, in a memory that meets the invariant; the run from `s` then meets the
  postcondition (`Applies.toWp`).
- **A memory built in steps** (`buildFrom`): from a start, each step a partial update (an
  allocation, a write); it keeps any invariant every step keeps (`buildFrom_keep`), so a concrete
  memory's invariant follows from the start's and from evaluating its build.
- **Guards by evaluation**: a lookup and a property of what it finds (`∃ k, o = some k ∧ P k`) is
  decided by evaluating `o` (`decExistsSomeAnd`), a run's success and its answer by evaluating
  the run (`decExistsOk`, `decEqOk`).
- **Side facts** (`Sides.close`): a goal is split into its side facts (binders introduced,
  hypotheses' conjunctions taken apart and their equations whose side is a variable substituted,
  conjunctions and existentials of the goal split, a pure fact beside an owned resource taken out),
  and each is closed by a given closer tactic; what no closer proves is left.
- **`concrete_applies`** proves `Applies h s` that way, each side fact by `concrete_leaf`: a
  language's closer added by `macro_rules`, `decide` (by the kernel, which unfolds a concrete
  state's definitions, irreducible ones included, though not a `partial` or `opaque` one), `True`,
  `rfl`, or a hypothesis. A language's closer must close its fact or fail: one that leaves goals
  stops the search.
-/

open Lean.Order Std.WP

namespace FVM.Memory

open FVM.SemM MemModel MProp

section

variable {μ Blk Loc Cell Info Γ : Type} {Op : Type → Type} {Err : Type}
  [MemModel μ Blk Loc Cell Info Γ Op Err] {σ ε E : Type}

/-- **A local triple applies at `s`**: its precondition is owned there, at every oracle and
history, with no assertion beside it, in a memory that meets the invariant. -/
def Applies {L : Lens σ μ} {α : Type} {x : SemM ε σ E α} {P : SAssn Blk Loc Cell Info σ E}
    {Q : α → SAssn Blk Loc Cell Info σ E} {QE : SEAssn Blk Loc Cell Info ε σ E} {D : DivPost E}
    (_ : LTriple L x P Q QE D) (s : σ) : Prop :=
  ∀ o hi, Wf (L.get s) ∧ own (P o s hi) (L.get s)

/-- What a triple that applies at `s` gives: the run from `s` meets its postcondition. -/
theorem Applies.toWp {L : Lens σ μ} {α : Type} {x : SemM ε σ E α}
    {P : SAssn Blk Loc Cell Info σ E} {Q : α → SAssn Blk Loc Cell Info σ E}
    {QE : SEAssn Blk Loc Cell Info ε σ E} {D : DivPost E} {h : LTriple L x P Q QE D} {s : σ}
    (ha : Applies h s) (o : Orc) (hi : List E) :
    wp x (fun v o s hi => Wf (L.get s) ∧ own (Q v o s hi) (L.get s))
      (fun e s hi => Wf (L.get s) ∧ own (QE e s hi) (L.get s), D) o s hi :=
  h.toTriple.le_wp o s hi (ha o hi)

/-- A pure fact beside an owned resource. -/
theorem own_pure_and {φ : Prop} {R : MProp Blk Loc Cell Info} {m : μ} (hφ : φ) (h : own R m) :
    own (fun r => φ ∧ R r) m :=
  own_mono (fun _ hr => ⟨hφ, hr⟩) h

/-- An owned resource with `emp` beside it. -/
theorem own_sep_emp {R : MProp Blk Loc Cell Info} {m : μ} (h : own R m) : own (R ∗ emp) m := by
  rw [sep_emp]; exact h

end

/-! ## A memory built in steps -/

/-- The state made from `m` by the steps `fs` in turn, each a partial update; `none` once a step
fails. -/
def buildFrom {μ : Type} : μ → List (μ → Option μ) → Option μ
  | m, [] => some m
  | m, f :: fs => (f m).bind (buildFrom · fs)

/-- **A build keeps an invariant that each of its steps keeps.** -/
theorem buildFrom_keep {μ : Type} {I : μ → Prop} :
    ∀ {fs : List (μ → Option μ)}, (∀ f ∈ fs, ∀ m m', I m → f m = some m' → I m') →
      ∀ {m m' : μ}, I m → buildFrom m fs = some m' → I m'
  | [], _, _, _, hm, h => by cases h; exact hm
  | f :: fs, hf, m, m', hm, h => by
    simp only [buildFrom] at h
    cases hfm : f m with
    | none => rw [hfm] at h; cases h
    | some m₁ =>
      rw [hfm] at h
      exact buildFrom_keep (fun g hg => hf g (List.mem_cons_of_mem _ hg))
        (hf f List.mem_cons_self m m₁ hm hfm) h

/-! ## Guards by evaluation -/

/-- **A lookup and a property of what it finds**, decided by evaluating the lookup. -/
instance decExistsSomeAnd {α : Type} (o : Option α) (P : α → Prop) [DecidablePred P] :
    Decidable (∃ k, o = some k ∧ P k) :=
  match o with
  | some k =>
    if h : P k then isTrue ⟨k, rfl, h⟩
    else isFalse fun ⟨_, hk, hp⟩ => by cases hk; exact h hp
  | none => isFalse fun ⟨_, hk, _⟩ => by cases hk

/-- **A run's answer is the success `v`**, decided by evaluating it (no equality on errors). -/
instance decEqOk {ε α : Type} [DecidableEq α] (e : Except ε α) (v : α) : Decidable (e = .ok v) :=
  match e with
  | .ok v' => if h : v' = v then isTrue (h ▸ rfl) else isFalse fun h' => h (by cases h'; rfl)
  | .error _ => isFalse fun h => by cases h

/-- **A run succeeds**, decided by evaluating it. -/
instance decExistsOk {ε α : Type} (e : Except ε α) : Decidable (∃ v, e = .ok v) :=
  match e with
  | .ok v => isTrue ⟨v, rfl⟩
  | .error _ => isFalse fun ⟨_, h⟩ => by cases h

/-! ## Side facts -/

namespace Sides

open Lean Meta Elab Tactic

/-- Take the hypotheses' conjunctions apart (up to reducible unfolding) and substitute the
equations whose side is a variable. -/
def openHyps (g : MVarId) : MetaM MVarId := do
  let gs ← g.casesRec fun d => do
    if d.isImplementationDetail then return false
    return (← whnfR (← instantiateMVars d.type)).isAppOfArity ``And 2
  match gs with
  | [g] => substVars g
  | _ => throwError "side facts: splitting the hypotheses gave {gs.length} goals"

/-- Run `tac` on `g` alone; `true` when it closes `g`, the state restored otherwise. -/
def tryClose (tac : TSyntax `tactic) (g : MVarId) : TacticM Bool := do
  let saved ← saveState
  try
    setGoals [g]
    evalTactic tac
    unless (← getGoals).isEmpty do throwError "side facts: goals left"
    return true
  catch _ =>
    saved.restore
    return false

/-- **Split a goal into its side facts and close each by `leaf`**; the goals left. Binders are
introduced; the hypotheses' conjunctions taken apart and their equations whose side is a variable
substituted; the goal's conjunctions and existentials split (an existential's side facts first,
since they fix its witness; a witness of type `Unit` that none fixed is `()`); a pure fact beside
an owned resource (`own (fun r => φ ∧ R r)`) taken out, and the `emp` beside an owned resource
dropped. -/
partial def close (leaf : TSyntax `tactic) (g : MVarId) : TacticM (List MVarId) := do
  if ← g.isAssigned then return []
  let ty ← instantiateMVars (← g.getType)
  unless ← isProp ty do
    if ← isDefEq ty (mkConst ``Unit) then
      g.assign (mkConst ``Unit.unit); return []
    return [g]
  let (_, g) ← g.intros
  let g ← openHyps g
  let t ← whnfR (← instantiateMVars (← g.getType))
  if t.isAppOfArity ``And 2 then
    let gs ← g.apply (mkConst ``And.intro)
    return (← gs.mapM (close leaf)).flatten
  if t.isAppOfArity ``Exists 2 then
    let gs ← g.apply (← mkConstWithFreshMVarLevels ``Exists.intro)
    let ps ← gs.filterM fun g => do isProp (← g.getType)
    let ws ← gs.filterM fun g => do return !(← isProp (← g.getType))
    let left ← ps.mapM (close leaf)
    return left.flatten ++ (← ws.mapM (close leaf)).flatten
  if t.isAppOf ``own then
    for lem in [``own_pure_and, ``own_sep_emp] do
      let saved ← saveState
      try
        let gs ← withReducible <| g.apply (← mkConstWithFreshMVarLevels lem)
        return (← gs.mapM (close leaf)).flatten
      catch _ => saved.restore
  if ← tryClose leaf g then return []
  return [g]

/-- Close the main goal's side facts by `leaf`; the goals left replace it. -/
def closeMain (leaf : TSyntax `tactic) : TacticM Unit := do
  let g :: gs ← getGoals | throwError "side facts: no goal"
  let rest ← close leaf g
  setGoals (rest ++ gs)

end Sides

/-! ## `concrete_applies` -/

/-- One side fact of `concrete_applies`: a hypothesis, `rfl`, `True`, `decide +kernel`, or a
language's closer. A language adds its closers with `macro_rules`; the last one added is tried
first. -/
syntax "concrete_leaf" : tactic

macro_rules | `(tactic| concrete_leaf) => `(tactic| assumption)
macro_rules | `(tactic| concrete_leaf) => `(tactic| rfl)
macro_rules | `(tactic| concrete_leaf) => `(tactic| exact True.intro)
macro_rules | `(tactic| concrete_leaf) => `(tactic| decide +kernel)

/-- **`concrete_applies (using t, …)?`** proves `Applies h s`: the facts `t` are added to the
context, then every side fact of `h`'s precondition at `s` (the invariant, each pure fact before
the owned resource, the owned resource) is closed by `concrete_leaf`; a side fact no closer proves
is left as a goal. -/
syntax (name := concreteApplies) "concrete_applies" (" using " term,+)? : tactic

open Lean Elab Tactic in
elab_rules : tactic
  | `(tactic| concrete_applies $[using $ts,*]?) => do
    if let some ts := ts then
      for t in ts.getElems do
        evalTactic (← `(tactic| have := $t))
    evalTactic (← `(tactic| refine fun _ _ => ?_))
    Sides.closeMain (← `(tactic| concrete_leaf))

end FVM.Memory
