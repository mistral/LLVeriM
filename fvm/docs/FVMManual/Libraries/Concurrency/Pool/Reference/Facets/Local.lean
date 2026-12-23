import VersoManual
import FVM.Core
import FVM.Libraries.Concurrency.Pool

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

set_option pp.rawOnError true
-- The repository wraps Lean at 100 columns; Verso warns from 60 by default.
set_option verso.code.warnLineLength 100

#doc (Manual) "`FVM.Libraries.Concurrency.Pool.Facets.Local`" =>
%%%
tag := "pool-layer-fvmconcurrencypoolfacetslocal"
%%%

A move reads and changes only the facets it touches
({ref "pool-layer-systems-of-local-moves"}[Systems of local moves]).

- Agreement: {name}`FVM.Concurrency.Thr.BEqv`, {name}`FVM.Concurrency.Thr.flags`,
  {name}`FVM.Concurrency.Cfg.AgreesF`; {name}`FVM.Concurrency.Cfg.agrees_of_agreesF`,
  {name}`FVM.Concurrency.Cfg.Agrees.agreesF`.
- Moves: {name}`FVM.Concurrency.TouchesF`, {name}`FVM.Concurrency.move_frameF`,
  {name}`FVM.Concurrency.Cfg.answer_frameF`, {name}`FVM.Concurrency.Cfg.answer_localF`,
  {name}`FVM.Concurrency.Cfg.barMove_localF`, {name}`FVM.Concurrency.move_local_ofF`.

Two pool configurations agree on a thread's own entry when its entries are equal but for their
language states' memory and their two flags, and its barrier objects are equal; on its claim when
it exists in both or in neither, with the same flags. Agreeing on both facets is agreeing on the
thread ({name}`FVM.Concurrency.Cfg.agrees_of_agreesF`). A step reads its thread's own entry, a join
both facets of the joined thread, a detach of another thread that thread's claim only; a move of a
thread that claims no thread copies its own flags ({name}`FVM.Concurrency.move_frameF`).

{docstring FVM.Concurrency.Cfg.AgreesF}

{docstring FVM.Concurrency.move_local_ofF}
