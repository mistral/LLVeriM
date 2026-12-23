import VersoManual
import FVM.Core
import Std.Tactic.Do

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

set_option pp.rawOnError true
-- The repository wraps Lean at 100 columns; Verso warns from 60 by default.
set_option verso.code.warnLineLength 100

#doc (Manual) "`FVM.Core.Machine.Morph`" =>
%%%
tag := "machine-layer-fvmmachinemorph"
%%%

An iteration morphism ({name}`FVM.IterMorph`,
{ref "base-layer-changing-the-monad-under-a-loop"}[Changing the monad under a loop]) maps a frame
semantics to one over the monad it maps to, and commutes with the machine and the big step
({ref "machine-layer-fixing-the-reader"}[Fixing the reader]).

- {name}`FVM.FrameSem.map` `φ F`, and {name}`FVM.IterMorph.map_map`: a morphism commutes with
  `<$>`.
- {name}`FVM.mstep_map`, {name}`FVM.runM_map`, {name}`FVM.callBig_map`:
  `φ (runM F s) = runM (F.map φ) s`, and the same for one step and for the big step.
- {name}`FVM.FrameSem.at` `F r`, with `@[simp]` projections {name}`FVM.FrameSem.at_init`,
  {name}`FVM.FrameSem.at_fstep` and {name}`FVM.FrameSem.at_resume`.
- {name}`FVM.mstep_run_reader`, {name}`FVM.runM_run_reader`, {name}`FVM.callBig_run_reader`:
  `(runM F s).run r = runM (F.at r) s`, and the same for one step and for the big step.

Tests: `FVM.Tests.Core.Machine.Morph` instantiates the three reader theorems, and checks the machine
and the big step by evaluation on a semantics that reads the reader on resume.

{docstring FVM.FrameSem.map}

{docstring FVM.mstep_map}

{docstring FVM.runM_map}

{docstring FVM.callBig_map}

{docstring FVM.FrameSem.at}

{docstring FVM.mstep_run_reader}

{docstring FVM.runM_run_reader}

{docstring FVM.callBig_run_reader}
