import VersoManual
import FVM.Core
import FVM.Libraries.Concurrency.Pool

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

set_option pp.rawOnError true
-- The repository wraps Lean at 100 columns; Verso warns from 60 by default.
set_option verso.code.warnLineLength 100

#doc (Manual) "`FVM.Libraries.Concurrency.Pool.Events.Run`" =>
%%%
tag := "pool-layer-fvmconcurrencyeventsrun"
%%%

Events, runs and models of runs ({ref "pool-layer-events-and-runs"}[Events and runs],
{ref "pool-layer-models-of-runs"}[Models of runs]).

- Events: {name}`FVM.Concurrency.Event`, {name}`FVM.Concurrency.Event.mapReq`,
  {name}`FVM.Concurrency.stepEvent`.
- Runs: {name}`FVM.Concurrency.Run`, {name}`FVM.Concurrency.Run.pre`,
  {name}`FVM.Concurrency.Run.map`; {name}`FVM.Concurrency.snoc_induction`.
- Prefixes: {name}`FVM.Concurrency.PrefixClosed`, {name}`FVM.Concurrency.DepsEarlier`,
  {name}`FVM.Concurrency.depsEarlier_snoc`.
- Models: {name}`FVM.Concurrency.RunModel`, {name}`FVM.Concurrency.Causal`,
  {name}`FVM.Concurrency.PastDetermined`, {name}`FVM.Concurrency.IsSafety`;
  {name}`FVM.Concurrency.causal_snoc`, {name}`FVM.Concurrency.causal_inf_iff`,
  {name}`FVM.Concurrency.PastDetermined.inf_iff`,
  {name}`FVM.Concurrency.PastDetermined.prefixClosed`, {name}`FVM.Concurrency.not_pastDetermined`,
  {name}`FVM.Concurrency.pastDetermined_iff`.

The event type for logs of requests, {name}`FVM.Concurrency.Event`, holds a request, its result,
the earlier events of its thread that it depends on, and an annotation; the choices behind a
request ride in the request or the annotation. The pool's run logs hold pool events instead, and
nothing in FVM maps one to the other; a graph model reads the pool's run log itself
({ref "pool-layer-models-of-runs"}[Models of runs]).

Requests are not indexed by the type of their answer: an event has a request type and an answer
type, fixed for the instance. A memory model's requests are indexed (`Op : Type → Type`,
{ref "memory-layer-memory-models"}[Memory models]), and an instance erases the index into its own
code of requests and its own sum of answers. Keeping the index as a field would put events in
`Type 1`, and the events of a trace are in `Type`. A memory's handler is deterministic, a choice
that the memory model leaves open being an argument of the request
({ref "memory-layer-operations-and-the-handler"}[Operations and the handler]), so an event that
records a failing request still shows the choice behind the error.

A model whose accepted run logs are not closed under prefixes is not past-determined
({name}`FVM.Concurrency.not_pastDetermined`). The third condition of a safety property does not
follow from the other two: a model that accepts every finite run and no infinite one is closed under
prefixes, and is not past-determined.

Tests: `FVM.Tests.Concurrency.Pool.Events.Run` computes a prefix of a stream and the logged
event of a handler's step, its error included, also with its request renamed; decides a causal model
on two finite run logs, rejecting the one with an error; shows that a causal model is a safety
property, whose infinite runs its prefixes decide; that a model which is not closed under prefixes
is not past-determined; and dependencies that point back, accepted, and forward, rejected.

{docstring FVM.Concurrency.Event}

{docstring FVM.Concurrency.Run}

{docstring FVM.Concurrency.RunModel}

{docstring FVM.Concurrency.PastDetermined}

{docstring FVM.Concurrency.IsSafety}

{docstring FVM.Concurrency.pastDetermined_iff}
