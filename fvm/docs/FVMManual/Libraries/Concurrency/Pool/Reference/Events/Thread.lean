import VersoManual
import FVM.Core
import FVM.Libraries.Concurrency.Pool

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

set_option pp.rawOnError true
-- The repository wraps Lean at 100 columns; Verso warns from 60 by default.
set_option verso.code.warnLineLength 100

#doc (Manual) "`FVM.Libraries.Concurrency.Pool.Events.Thread`" =>
%%%
tag := "pool-layer-fvmconcurrencyeventsthread"
%%%

Projections, re-interleavings, thread-local checks and prefix-reachability
({ref "pool-layer-threads-in-a-run-log"}[Threads in a run log]).

- Projections: {name}`FVM.Concurrency.projThr`, {name}`FVM.Concurrency.selThr`,
  {name}`FVM.Concurrency.filterMap_sel`; {name}`FVM.Concurrency.SameThreads`,
  {name}`FVM.Concurrency.lookup`, {name}`FVM.Concurrency.threadIndex`;
  {name}`FVM.Concurrency.lookup_of_sameThreads`, {name}`FVM.Concurrency.lookup_threadIndex`.
- Thread-local checks: {name}`FVM.Concurrency.ThreadCausal`,
  {name}`FVM.Concurrency.threadCausal_iff`, {name}`FVM.Concurrency.ThreadCausal.of_sameThreads`;
  {name}`FVM.Concurrency.DepsWf`, {name}`FVM.Concurrency.depsWf_iff`,
  {name}`FVM.Concurrency.DepsWf.of_sameThreads`; {name}`FVM.Concurrency.Phase`,
  {name}`FVM.Concurrency.AsyncOk`, {name}`FVM.Concurrency.AsyncWf`,
  {name}`FVM.Concurrency.AsyncWf.of_sameThreads`, {name}`FVM.Concurrency.pending`.
- Prefix-reachability: {name}`FVM.Concurrency.PrefixReachableBy`,
  {name}`FVM.Concurrency.PrefixReachable`; {name}`FVM.Concurrency.PrefixReachableBy.mono`,
  {name}`FVM.Concurrency.PrefixReachableBy.eq_iff`,
  {name}`FVM.Concurrency.PrefixReachable.of_prefixClosed`.

An event is named across re-interleavings by its thread and its index in that thread's projection
({name}`FVM.Concurrency.lookup`, {name}`FVM.Concurrency.lookup_of_sameThreads`). A thread-local
check is decided by the projections ({name}`FVM.Concurrency.threadCausal_iff`). Each resolve names
an earlier issue of its thread that no earlier event resolved; an issue may stay unresolved, since a
finite run log may stop before the operation completes ({name}`FVM.Concurrency.pending`). A model
that orders such an operation places its effect between its issue and its resolve, not at either
event. Prefix-reachability by the identity is closure under prefixes
({name}`FVM.Concurrency.PrefixReachableBy.eq_iff`); by re-interleavings it is
{name}`FVM.Concurrency.PrefixReachable`, which every predicate closed under prefixes has
({name}`FVM.Concurrency.PrefixReachable.of_prefixClosed`).

Tests: `FVM.Tests.Concurrency.Pool.Events.Thread` takes two interleavings of the same two
threads: they have the same projections, and thread-relative dependencies are well formed in both
and name the same events, while dependencies by index into the run log break under the
re-interleaving. Then issue and resolve events: a resolve of its own thread's issue is accepted, and
one that names another thread's issue, or resolves an issue twice, is rejected; and
prefix-reachability by the identity and by re-interleavings.

{docstring FVM.Concurrency.projThr}

{docstring FVM.Concurrency.SameThreads}

{docstring FVM.Concurrency.ThreadCausal}

{docstring FVM.Concurrency.threadCausal_iff}

{docstring FVM.Concurrency.DepsWf}

{docstring FVM.Concurrency.AsyncWf}

{docstring FVM.Concurrency.PrefixReachableBy}

{docstring FVM.Concurrency.PrefixReachable}
