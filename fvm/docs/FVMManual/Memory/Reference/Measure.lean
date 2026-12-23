import VersoManual
import FVM.Core

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

set_option pp.rawOnError true
-- The repository wraps Lean at 100 columns; Verso warns from 60 by default.
set_option verso.code.warnLineLength 100

#doc (Manual) "`FVM.Core.Memory.Measure`" =>
%%%
tag := "memory-layer-fvmmemorymeasure"
%%%

The attribute `@[lvcgen_measure]`, which states a measure on a graph's jumps once for `lvcgen`
({ref "memory-layer-the-symbolic-executor"}[The symbolic executor]). It imports only `Lean`.

- The names a walk unfolds for the measures in scope: {name}`FVM.Memory.VCGen.measureNames`,
  which {name FVM.Memory.VCGen.Config.make}`Config.make` adds to the definitions of every walk of
  `lvcgen`.
- What the attribute finds beside a measure: {name}`FVM.Memory.VCGen.readers`, the functions
  defined by pattern matching that it applies to its reads of the arguments, and
  {name}`FVM.Memory.VCGen.helpers`, the definitions of the same module that it applies to the
  arguments themselves.
- A read at a literal index of a literal array: {name}`FVM.Memory.VCGen.getD_toArray_cons_zero`,
  {name}`FVM.Memory.VCGen.getD_toArray_cons_succ`.

In more detail:

- A measure is a definition by pattern matching on the jump, such as `μ : Label × Args → Nat`; the
  attribute refuses a definition without equation lemmas. Every walk of `lvcgen` rewrites the
  measure by its equations, and the readers by theirs, so a decrease at a literal label and literal
  arguments is arithmetic that the walk's pure solvers prove.
- The measure, its readers and its helpers become irreducible, with the attribute's kind:
  `attribute [local lvcgen_measure] μ` makes them irreducible in the section only. The solvers then
  fail at once on a decrease that the walk leaves, rather than unfolding the measure's `match`
  against the jump at every attempt; a proof unfolds them by name, `simp [μ]`.
- With no measure in scope, a walk's definitions are unchanged.

Tests: `FVM.Tests.Core.Memory.Measure` tags the measure of a countdown over a literal array of
arguments: the measure and its reader become irreducible, the names a walk unfolds are listed, and
`lvcgen` proves the graph total with each decrease closed; with the measure untagged, the walk
leaves both decreases.

{docstring FVM.Memory.VCGen.measureNames}

{docstring FVM.Memory.VCGen.readers}
