import VersoManual
import FVM.Core

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

set_option pp.rawOnError true
-- The repository wraps Lean at 100 columns; Verso warns from 60 by default.
set_option verso.code.warnLineLength 100

#doc (Manual) "`FVM.Core.Memory.SepTactic`" =>
%%%
tag := "memory-layer-fvmmemoryseptactic"
%%%

The separation tactics `sep_frame`, `sep_norm`, `sep_elim` and `sep_entail`
({ref "memory-layer-separation-tactics"}[Separation tactics]).

- The lemmas they use: {name}`FVM.Memory.SepTactic.of_eq`, {name}`FVM.Memory.SepTactic.cancel`,
  {name}`FVM.Memory.SepTactic.ent_of_eq`, {name}`FVM.Memory.SepTactic.pure_sep`,
  {name}`FVM.Memory.SepTactic.sep_pure`, {name}`FVM.Memory.SepTactic.exists_sep`,
  {name}`FVM.Memory.SepTactic.sep_exists`, {name}`FVM.Memory.SepTactic.or_sep`,
  {name}`FVM.Memory.SepTactic.sep_or`, {name}`FVM.Memory.SepTactic.const_of_sep_r`,
  {name}`FVM.Memory.SepTactic.const_of_sep_l`.

The four tactics:

- `sep_frame h` proves `Q r` from `h : P r`. It cancels each atom of `Q` against a definitionally
  equal atom of `P`, which may fix a metavariable, or by the lemmas given with `using`. An atom of
  `Q` that is a metavariable, an assertion that a triple leaves open, receives the atoms of `P` left
  over. The entailment between the leftovers is closed when they agree, and returned otherwise.
- `sep_norm` normalises: {name FVM.Memory.MProp.emp}`emp` dropped; a pure fact, an existential or
  a disjunction beside a resource taken out; nested conjunctions to the right.
- `sep_elim` takes the hypotheses apart, a disjunction into one goal per case, and substitutes
  equations with a variable side. Its procedure, {name}`FVM.Memory.SepTactic.elimCore`, can skip
  the hypotheses that a caller took apart before: `lvcgen` passes those its walk took apart, so
  that each hypothesis is taken apart once per walk.
- `sep_entail` proves an entailment between assertions. It normalises both sides and takes the
  hypothesis apart; then it splits the goal's conjunctions, opens its existentials as
  metavariables, tries each disjunct, cancels with `sep_frame`, and leaves pure goals to its pure
  solvers, in order: the given lemmas, `assumption`, `rfl`, `trivial`, `omega`, `simp_all`, then
  `grind`. With `sep_entail [d₁, …] using l₁, …`, it also unfolds the definitions `dᵢ`, rewrites
  with the theorems and local facts among them, and uses the lemmas `lⱼ`.
- `grind` runs within `sep_entail.grindHeartbeats` thousand heartbeats on each leaf (4000 by
  default), and a leaf it has not proved by then is left; at 0 it runs within the declaration's
  budget, and running out ends the entailment. A proof whose leaves need more writes
  `set_option sep_entail.grindHeartbeats 8000 in` before its declaration. A solver's failure, the
  recursion depth included, passes the leaf to the next solver; only the declaration's heartbeat
  limit ends the entailment ({name}`FVM.Memory.SepTactic.ownFailure`).
- The witnesses of the goal's existentials are fixed by the atoms cancelled, then by the
  disjunctions, then by the equations, before any other pure goal. A witness that an equation leaves
  open is not fixed by a fact it happens to fit: the goals left that mention it are returned as one
  existential.

The tactics see an atom as opaque: an assertion defined as a separating conjunction is unfolded
only when it is reducible or given to `sep_entail`.

Tests: `FVM.Tests.Core.Memory.SepTactic` runs each tactic on abstract assertions: `sep_frame`
rearranging, cancelling, giving an assertion left open the leftover atoms, using lemmas, and failing
with its message when no hypothesis is about the goal's resource; `sep_norm` hoisting pure facts and
existentials and distributing a disjunction; `sep_elim` splitting a disjunction into one goal per
case, and its procedure skipping a hypothesis taken apart before; and `sep_entail` proving the
entailments that a consequence rule leaves, and leaving an existential whose witness its equation
does not fix.

{docstring FVM.Memory.SepTactic.cancel}

{docstring FVM.Memory.SepTactic.pure_sep}

{docstring FVM.Memory.SepTactic.exists_sep}
