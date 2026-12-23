import VersoManual
import FVM.Core

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

set_option pp.rawOnError true
-- The repository wraps Lean at 100 columns; Verso warns from 60 by default.
set_option verso.code.warnLineLength 100

#doc (Manual) "`FVM.Core.Memory.ProgBare`" =>
%%%
tag := "memory-layer-fvmmemoryprogbare"
%%%

Ownership, and the program logic on the bare state ({ref "memory-layer-ownership"}[Ownership],
{ref "memory-layer-the-program-logic-on-the-bare-state"}[The program logic on the bare state]).

- Ownership: {name}`FVM.Memory.own`, {name}`FVM.Memory.own_mono`, {name}`FVM.Memory.own_elim`,
  {name}`FVM.Memory.sep_elim_left`, {name}`FVM.Memory.sep_elim_right`,
  {name}`FVM.Memory.own_weaken`; {name}`FVM.Memory.wp_mono`, {name}`FVM.Memory.wp_tryCatch_of`.
- The bare state: {name}`FVM.Memory.memOpBare`, {name}`FVM.Memory.run_memOpBare`,
  {name}`FVM.Memory.wp_memOpBare`; {name}`FVM.Memory.LTripleBare`,
  {name}`FVM.Memory.LTripleBare.frame`,
  {name}`FVM.Memory.LTripleBare.bind`, {name}`FVM.Memory.LTripleBare.pure`,
  {name}`FVM.Memory.LTripleBare.conseq`, {name}`FVM.Memory.LTripleBare.memOp`,
  {name}`FVM.Memory.LTripleBare.toTriple`.
- Error kinds: {name}`FVM.Memory.kindEPost`, {name}`FVM.Memory.kindEPost_kinds`,
  {name}`FVM.Memory.no_ubBare`.

Tests: `FVM.Tests.Core.Memory.ProgBare` proves a store then a load, each beside the other's cell,
from the two requests' guarded locality, without unfolding the handler, and reads the loaded value
off it through {name FVM.Memory.LTripleBare.toTriple}`LTripleBare.toTriple` and
{name}`FVM.Memory.wp_mono`; proves an allocation under the exception postcondition by error kind,
and
{name FVM.Memory.no_ubBare}`no_ubBare` from it; shows that the program keeps the invariant as
unknown code at the identity lens ({name}`FVM.Memory.ViaRun.keeps`); and that ownership unfolds to
the composition with the view.

{docstring FVM.Memory.own}

{docstring FVM.Memory.LTripleBare}

{docstring FVM.Memory.LTripleBare.memOp}

{docstring FVM.Memory.kindEPost}

# The program logic on the bare state
%%%
tag := "memory-layer-the-program-logic-on-the-bare-state"
%%%

For a language whose whole state is the memory, a request is the program `memOpBare o`
({name}`FVM.Memory.memOpBare`): {name FVM.Memory.memOp}`memOp` at the identity lens, with no
injection. The _bare local triple_ `LTripleBare x Φ P Ψ Q Ep` ({name}`FVM.Memory.LTripleBare`) keeps
facts on the global part apart from the owned memory: beside every assertion `R`, from an invariant
state whose global part satisfies `Φ` and which owns `R ∗ P`, a return `v` ends in an invariant
state whose global part satisfies `Ψ v` and which owns `R ∗ Q v`. Errors and divergence go to the
exception postcondition `Ep`, which does not keep `R`. The local triple keeps `R` on an error too,
and gives the bare one at the identity lens ({name}`FVM.Memory.LTriple.toLTripleBare`).
