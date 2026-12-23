import VersoManual
import FVM.Core

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

set_option pp.rawOnError true
-- The repository wraps Lean at 100 columns; Verso warns from 60 by default.
set_option verso.code.warnLineLength 100

#doc (Manual) "`FVM.Core.Memory.Bridge`" =>
%%%
tag := "memory-layer-fvmmemorybridge"
%%%

From the laws to locality ({ref "memory-layer-from-the-laws-to-locality"}[From the laws to
locality]).

- Definitions: {name}`FVM.Memory.LocalG`, {name}`FVM.Memory.SpecAt`,
  {name}`FVM.Memory.OwnedOutcome`, {name}`FVM.Memory.IOut`, {name}`FVM.Memory.Realises`,
  {name}`FVM.Memory.Induced`.
- Frame preservation: {name}`FVM.Memory.frame_after_join_w`, {name}`FVM.Memory.frame_after_join`,
  {name}`FVM.Memory.frame_preservation_w`, {name}`FVM.Memory.frame_preservation`; with coherence,
  {name}`FVM.Memory.frame_none_of_no_record`, {name}`FVM.Memory.frame_created_cell`.
- Guarded locality: {name}`FVM.Memory.LocalG.of_spec_w`, {name}`FVM.Memory.LocalG.of_spec`,
  {name}`FVM.Memory.LocalG.run_ok`.
- Read determinism: {name}`FVM.Memory.transport`, {name}`FVM.Memory.frame_property`,
  {name}`FVM.Memory.LocalG.of_rep`, {name}`FVM.Memory.frame_outcome_kept`.
- The induced action: {name}`FVM.Memory.ox_frame`, {name}`FVM.Memory.ox_frame_at`,
  {name}`FVM.Memory.induced_det`, {name}`FVM.Memory.ox_frame_covering`.

In more detail:

- {name FVM.Memory.LocalG.of_spec_w}`LocalG.of_spec_w` proves guarded locality asking the full
  permission only on the existing written items, and nothing of the read ones; like
  {name FVM.Memory.LocalG.of_spec}`LocalG.of_spec`, it needs only the frame laws.
- A specification whose `fails` admits no error says that the request succeeds
  ({name FVM.Memory.LocalG.run_ok}`LocalG.run_ok`).
- With coherence, the context of an invariant state owns nothing in a memory block that has no
  record, so nothing in a memory block that a request creates; nor, when the owned part covers the
  footprint, the record of a memory block in which a successful request creates a cell.

Tests: `FVM.Tests.Core.Memory.Bridge` shows, on the toy instance, that guarded locality needs the
written items in full but not the read ones, while transport needs the read ones; proves the
guarded locality of each request through {name FVM.Memory.LocalG.of_spec}`LocalG.of_spec`, the
store's proof being the template for an instance's request, and of a load also from a
representative state; and applies the theorems of this module at the toy's steps.

{docstring FVM.Memory.LocalG}

{docstring FVM.Memory.SpecAt}

{docstring FVM.Memory.frame_preservation_w}

{docstring FVM.Memory.LocalG.of_spec}

{docstring FVM.Memory.transport}

{docstring FVM.Memory.LocalG.of_rep}

{docstring FVM.Memory.frame_outcome_kept}

{docstring FVM.Memory.Induced}

{docstring FVM.Memory.ox_frame}

{docstring FVM.Memory.induced_det}

# The induced action
%%%
tag := "memory-layer-the-induced-action"
%%%

The _induced action_ `Induced μ o g r` ({name}`FVM.Memory.Induced`) describes a request from an
owned part `r` alone: the set of its responses over the invariant states with global part `g` whose
view contains `r`. At such a state, the response is {name FVM.Memory.IOut.miss}`miss` where `r`
does not cover the footprint, reads included; otherwise the error, or the answer with the new
global part and the new owned part. No rule of the program logic uses it: it shows that a frame
property follows from the frame laws for every request of every lawful model, where other logics
assume it of each command ({ref "credits-the-memory-layer"}[Credits]).

For `r` composed of `c` and `b`, every response of `r` is a {name FVM.Memory.IOut.miss}`miss` of
`b`, or the same response of `b` with `c` composed back ({name}`FVM.Memory.ox_frame`, from the frame
laws only). With read determinism, the induced action is deterministic
({name}`FVM.Memory.induced_det`).

# Footprints that name absent items
%%%
tag := "memory-layer-footprints-that-name-absent-items"
%%%

No law forbids a footprint to name an absent item, but no owned part of the view can hold one. At a
state where a footprint names an absent item, no owned part covers it, so no
{name FVM.Memory.SpecAt}`SpecAt` holds there, the induced action misses, and transport and its
corollaries do not apply. {name}`FVM.Memory.frame_preservation_w` and
{name}`FVM.Memory.LocalG.of_spec_w` ask the full permission on existing written items only, and are
not affected. Naming only existing items is a convention for models, which keeps coverage possible
at every state; the small memory's read and write name their cell even where it is absent, where
they are undefined behaviour and no specification is wanted.
