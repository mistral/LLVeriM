import VersoManual
import FVM.Core

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

set_option pp.rawOnError true
-- The repository wraps Lean at 100 columns; Verso warns from 60 by default.
set_option verso.code.warnLineLength 100

#doc (Manual) "`FVM.Core.Memory.Pres`" =>
%%%
tag := "memory-layer-fvmmemorypres"
%%%

Steps that leave the memory alone, and the lift of plain triples
({ref "memory-layer-steps-that-leave-the-memory-alone"}[Steps that leave the memory alone]). It
imports `FVM.Core.Memory.Prog` and `FVM.Core.Effects.Fixes`.

- `MemPres` and the walker: {name}`FVM.Memory.memPres_iff_fixes`,
  {name}`FVM.Memory.MemPres.of_fixes`, {name}`FVM.Memory.MemPres.fixes`; the closure rules
  {name}`FVM.Memory.MemPres.pure`, {name}`FVM.Memory.MemPres.throw`,
  {name}`FVM.Memory.MemPres.bind`, {name}`FVM.Memory.MemPres.map`,
  {name}`FVM.Memory.MemPres.tryCatch`, {name}`FVM.Memory.MemPres.ite`,
  {name}`FVM.Memory.MemPres.dite`, {name}`FVM.Memory.MemPres.get`,
  {name}`FVM.Memory.MemPres.set`, {name}`FVM.Memory.MemPres.get_set`,
  {name}`FVM.Memory.MemPres.modify`, {name}`FVM.Memory.MemPres.emit`,
  {name}`FVM.Memory.MemPres.choose`, {name}`FVM.Memory.MemPres.liftExcept`, and the list loops
  {name}`FVM.Memory.MemPres.forIn_list`, {name}`FVM.Memory.MemPres.mapM_list`,
  {name}`FVM.Memory.MemPres.foldlM_list`; the tactic `mem_pres`.
- The lift: {name}`FVM.Memory.LTriple.ofPresR`, {name}`FVM.Memory.LTriple.ofPresWP`,
  {name}`FVM.Memory.MemPres.triple_from`.
- A specification that names a smaller program: {name}`FVM.Memory.LTriple.ofWP`,
  {name}`FVM.Memory.LTriple.ofWP_bind`, {name}`FVM.Memory.wp_bind_le`.
- Facts on the state: {name}`FVM.Memory.triple_of_fixes`, {name}`FVM.Memory.LTriple.keepFact`,
  {name}`FVM.Memory.fixes_memOp`.

In more detail:

- `mem_pres` proves `MemPres L x` by the walker, as `Fixes L.get x`, and closes the side goals of
  the state updates, `∀ s, L.get (g s) = L.get s`, by `rfl` or `simp`; `mem_pres (disch := tac)`
  closes them with `tac` instead. What the walker cannot take apart is left as a goal: `iter`,
  `runBM`, recursion, and a `set` of a state read by `get`.
- {name FVM.Memory.MemPres.set}`MemPres.set` asks that every state share the written state's
  memory, which holds only of a constant memory. Writing back the state read, with another
  component changed, is {name FVM.Memory.MemPres.get_set}`MemPres.get_set`, through `FixesFrom`,
  which names the state read; or {name FVM.Memory.MemPres.modify}`MemPres.modify`.
- {name FVM.Memory.LTriple.ofPres}`LTriple.ofPres` (`FVM.Core.Memory.Prog`) is the lift's case of a
  plain triple that does not read the owned part.
- {name FVM.Memory.LTriple.ofPresWP}`LTriple.ofPresWP` lifts a specification of the step at every
  postcondition, `∀ Q E, Triple x (pre Q E) Q E`: the local triple whose precondition is the
  specification's own, taken at the local postcondition.
- {name FVM.Memory.MemPres.triple_from}`MemPres.triple_from` adds to a plain triple from a known
  start state `s₀` that the step ends with `s₀`'s memory: the fact that `lvcgen` keeps when it lifts
  a deterministic step that changes the state.
- {name FVM.Memory.LTriple.keepFact}`LTriple.keepFact` takes the fact through a plain triple of the
  step ({name}`FVM.Memory.triple_of_fixes`, then {name}`FVM.Memory.LTriple.andTriple`).

Tests: `FVM.Tests.Core.Memory.ProgTotal` proves `MemPres` of helpers that leave the memory alone, by
`mem_pres` and by the closure rules, and of a write-back of the state read, and the lift by hand
and through `lvcgen` ({ref "memory-layer-fvmmemoryprogtotal"}[reference]);
`FVM.Tests.Core.Memory.VCGen` proves that a read keeps the state by {name}`FVM.Memory.fixes_memOp`.

{docstring FVM.Memory.memPres_iff_fixes}

{docstring FVM.Memory.LTriple.ofPresR}

{docstring FVM.Memory.LTriple.ofWP}

{docstring FVM.Memory.LTriple.keepFact}
