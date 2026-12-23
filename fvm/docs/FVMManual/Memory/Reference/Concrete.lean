import VersoManual
import FVM.Core

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

set_option pp.rawOnError true
-- The repository wraps Lean at 100 columns; Verso warns from 60 by default.
set_option verso.code.warnLineLength 100

#doc (Manual) "`FVM.Core.Memory.Concrete`" =>
%%%
tag := "memory-layer-fvmmemoryconcrete"
%%%

Tests at a concrete state ({ref "memory-layer-a-triple-that-applies"}[A triple that applies]). It
imports `FVM.Core.Memory.Prog`.

- A triple that applies: {name}`FVM.Memory.Applies`, {name}`FVM.Memory.Applies.toWp`; the tactics
  `concrete_applies` and `concrete_leaf`, and the splitter of side facts
  {name}`FVM.Memory.Sides.close`.
- A memory built in steps: {name}`FVM.Memory.buildFrom`, {name}`FVM.Memory.buildFrom_keep`.
- Decisions by evaluation: {name}`FVM.Memory.decExistsSomeAnd`, {name}`FVM.Memory.decEqOk`,
  {name}`FVM.Memory.decExistsOk`.
- Side facts: {name}`FVM.Memory.own_pure_and`, {name}`FVM.Memory.own_sep_emp`.

In more detail:

- `concrete_applies using t₁, …` adds the facts `tᵢ` to the context first.
- `concrete_leaf` tries the closers of its `macro_rules`, the last added first: those that a
  language adds, such as a proof that any memory owns `emp`, then `decide +kernel`, `True`, `rfl`
  and a hypothesis. A language's closer must close its fact or fail, since one that leaves goals
  stops the search.
- A concrete memory is built in steps, each a partial update such as the creation of a block
  ({name FVM.Memory.buildFrom}`buildFrom`), and a build keeps every invariant that its steps keep
  ({name FVM.Memory.buildFrom_keep}`buildFrom_keep`).
- {name FVM.Memory.Sides.close}`Sides.close` introduces binders, takes the hypotheses'
  conjunctions apart and substitutes their equations whose side is a variable, splits the goal's
  conjunctions and existentials (an existential's side facts first, since they fix its witness),
  takes a pure fact out of an owned resource, and drops an `emp` beside one.
- The three instances decide a lookup and a property of what it finds, a run's answer and a run's
  success by evaluating them; {name FVM.Memory.decEqOk}`decEqOk` needs no equality on the errors.

Tests: `FVM.Tests.Core.Memory.Concrete`, on the toy memory: a memory built by two creations of a
block, evaluated, and its invariant from the steps'; a build that fails; lookups and runs decided by
evaluation, with controls; a triple that applies at a concrete state, with the toy's closers, what
it gives, and the control that `concrete_applies` does not prove a precondition false at the state.

{docstring FVM.Memory.Applies}

{docstring FVM.Memory.buildFrom_keep}
