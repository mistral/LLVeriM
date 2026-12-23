import VersoManual
import FVM.Core

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

set_option pp.rawOnError true
-- The repository wraps Lean at 100 columns; Verso warns from 60 by default.
set_option verso.code.warnLineLength 100

#doc (Manual) "`FVM.Core.Memory.LoopInv`" =>
%%%
tag := "memory-layer-fvmmemoryloopinv"
%%%

Cut maps from their parts ({ref "memory-layer-the-symbolic-executor"}[The symbolic executor]): it
imports `FVM.Core.Memory.Prog`, and gives {name}`FVM.Memory.cutOf` and
{name}`FVM.Memory.LTriple.of_cutOf_false`.

A cut map is mostly the same at every label: the facts on the state that every block keeps, and the
owned resource. What differs from label to label is its functional part: the variables, their
bounds and what they hold. The proof writes the functional part `F` at each label, with a hole `K`
where the label's facts end, and `cutOf F G R` fills the hole with the facts `G s` and the owned
resource `R`. A label that is no cut point has the functional part {name}`False`, and
{name FVM.Memory.LTriple.of_cutOf_false}`LTriple.of_cutOf_false` closes its block. The cut map is
given to `invariants [..]` with its arguments written out,
`fun x o s hi r => cutOf F G R x o s hi r`, and {name FVM.Memory.cutOf}`cutOf` among the
definitions that `lvcgen` unfolds.

Tests: `FVM.Tests.Core.Memory.LoopInv` proves the two-block control-flow graph of
`FVM.Tests.Core.Memory.Prog` total through `lvcgen` at a cut map built by `cutOf`, and closes a
label that is no cut point by {name FVM.Memory.LTriple.of_cutOf_false}`LTriple.of_cutOf_false`.

{docstring FVM.Memory.cutOf}
