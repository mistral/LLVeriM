import VersoManual
import FVM.Core
import FVM.Libraries.Concurrency.Pool

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

set_option pp.rawOnError true
-- The repository wraps Lean at 100 columns; Verso warns from 60 by default.
set_option verso.code.warnLineLength 100

#doc (Manual) "`FVM.Libraries.Concurrency.Pool.Facets.Keyed`" =>
%%%
tag := "pool-layer-fvmconcurrencypoolfacetskeyed"
%%%

The keyed closures with facets for threads
({ref "pool-layer-keyed-re-orderings"}[Keyed re-orderings],
{ref "pool-layer-re-labelled-oracles"}[Re-labelled oracles]).

- Touches: {name}`FVM.Concurrency.keyTouchF`, {name}`FVM.Concurrency.KAgreeF`;
  {name}`FVM.Concurrency.SameProj.keyTouchF_of_keyTouch`.
- Keyed programs: {name}`FVM.Concurrency.move_key_localF`, {name}`FVM.Concurrency.keySysF`,
  {name}`FVM.Concurrency.keyClosedF`, {name}`FVM.Concurrency.PostUB.Reports.of_keyBlocksF`.
- Choices drawn again: {name}`FVM.Concurrency.move_relabel_local_onF`,
  {name}`FVM.Concurrency.relSysOnF`, {name}`FVM.Concurrency.relClosedOnF`,
  {name}`FVM.Concurrency.PostUB.Reports.of_relabelOnF`.

A keyed re-ordering of threads keeps each facet's order
({name}`FVM.Concurrency.SameProj.keyTouchF_of_keyTouch`), so each closure here gives its thread
form. The faulting move is replayed from a configuration that agrees on every facet, hence on every
thread, as in the thread forms.

{docstring FVM.Concurrency.PostUB.Reports.of_relabelOnF}
