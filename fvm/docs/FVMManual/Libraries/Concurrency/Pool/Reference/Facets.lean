import VersoManual
import FVM.Core
import FVM.Libraries.Concurrency.Pool

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

set_option pp.rawOnError true
-- The repository wraps Lean at 100 columns; Verso warns from 60 by default.
set_option verso.code.warnLineLength 100

#doc (Manual) "`FVM.Libraries.Concurrency.Pool.Facets`" =>
%%%
tag := "pool-layer-fvmconcurrencypoolfacets"
%%%

Facets and the re-orderings that keep each facet's order
({ref "pool-layer-common-thread-re-orderings"}[Common-thread re-orderings],
{ref "pool-layer-systems-of-local-moves"}[Systems of local moves]).

- Facets: {name}`FVM.Concurrency.Facet`, {name}`FVM.Concurrency.PoolEv.claims`,
  {name}`FVM.Concurrency.PoolEv.detaches`, {name}`FVM.Concurrency.aboutF`.
- Re-orderings: {name}`FVM.Concurrency.SameFacets`, {name}`FVM.Concurrency.SameFacetBlocks`,
  {name}`FVM.Concurrency.blockAboutF`; {name}`FVM.Concurrency.SameCommon.sameFacets`,
  {name}`FVM.Concurrency.SameBlocks.sameFacetBlocks`,
  {name}`FVM.Concurrency.SameFacetBlocks.sameFacets`,
  {name}`FVM.Concurrency.SelfDetaches`, {name}`FVM.Concurrency.sameFacets_iff_sameCommon`,
  {name}`FVM.Concurrency.SameFacets.cons_split`, {name}`FVM.Concurrency.SameFacets.of_threads`,
  {name}`FVM.Concurrency.SameFacets.sameThreads`.
- Moves in any indices: {name}`FVM.Concurrency.TouchesBy`, {name}`FVM.Concurrency.MoveSysBy`,
  {name}`FVM.Concurrency.MoveSysBy.front`, {name}`FVM.Concurrency.MoveSysBy.reorder`,
  {name}`FVM.Concurrency.blockAboutBy`, {name}`FVM.Concurrency.MoveSysBy.toBlockSys`,
  {name}`FVM.Concurrency.MoveSysBy.reorderB`.
- Closures with the re-ordering of moves as a parameter: {name}`FVM.Concurrency.BlockClosedBy`,
  {name}`FVM.Concurrency.StopBlockClosedBy`; {name}`FVM.Concurrency.BlockClosedBy.mono`,
  {name}`FVM.Concurrency.BlockClosedBy.blockClosed`,
  {name}`FVM.Concurrency.StopBlockClosedBy.stopBlockClosed`,
  {name}`FVM.Concurrency.ReinterleaveClosed.sameCommon`,
  {name}`FVM.Concurrency.PostUB.Reports.of_blocksBy`,
  {name}`FVM.Concurrency.rules_coincide_blocksBy`.

A failed join of the joining thread itself is about its own entry only: it faults before reading
anything of the claim. Every event is about its thread's own entry
({name}`FVM.Concurrency.aboutF_own_tag`), and an event about a facet is about the facet's thread,
so a facet re-ordering keeps each thread's events. With threads for indices,
{name}`FVM.Concurrency.MoveSysBy` is {name}`FVM.Concurrency.MoveSys`, which stays as it was. A
closure under a coarser re-ordering gives the closure under a finer one, so the facet closures give
{name}`FVM.Concurrency.BlockClosed`, {name}`FVM.Concurrency.StopBlockClosed` and the common-thread
{name}`FVM.Concurrency.ReinterleaveClosed`.

Tests: `FVM.Tests.Concurrency.Pool.Facets` decides facet re-orderings on small run logs: a detach
swapped with its target's event keeps each facet's order and is no common-thread re-ordering; a
detach moved before its target's spawn, or swapped with a join of its target, breaks the order of
its target's claim.

{docstring FVM.Concurrency.Facet}

{docstring FVM.Concurrency.aboutF}

{docstring FVM.Concurrency.MoveSysBy}

{docstring FVM.Concurrency.BlockClosedBy}
