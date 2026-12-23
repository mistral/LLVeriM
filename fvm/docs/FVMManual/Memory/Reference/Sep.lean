import VersoManual
import FVM.Core

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

set_option pp.rawOnError true
-- The repository wraps Lean at 100 columns; Verso warns from 60 by default.
set_option verso.code.warnLineLength 100

#doc (Manual) "`FVM.Core.Memory.Sep`" =>
%%%
tag := "memory-layer-fvmmemorysep"
%%%

Resources, assertions and the view ({ref "memory-layer-separation-over-any-memory-model"}[Separation
over any memory model]).

- Permissions and entries: {name}`FVM.Memory.Perm`, {name}`FVM.Memory.Perm.full`,
  {name}`FVM.Memory.Perm.half`; {name}`FVM.Memory.EJoin`, {name}`FVM.Memory.Full`,
  {name}`FVM.Memory.EJoin.half_half`, {name}`FVM.Memory.EJoin.full_excl`.
- Fragments: {name}`FVM.Memory.Frag`, {name}`FVM.Memory.Frag.emp`, {name}`FVM.Memory.Frag.Join`,
  {name}`FVM.Memory.Frag.view`, {name}`FVM.Memory.Frag.after`; {name}`FVM.Memory.Frag.after_congr`,
  {name}`FVM.Memory.Frag.join_after_join`.
- Resources and assertions: {name}`FVM.Memory.Res`, {name}`FVM.Memory.Res.emp`,
  {name}`FVM.Memory.Res.Join`; {name}`FVM.Memory.MProp`, {name}`FVM.Memory.MProp.sep`,
  {name}`FVM.Memory.MProp.emp`, {name}`FVM.Memory.MProp.cellPt`, {name}`FVM.Memory.MProp.recPt`,
  {name}`FVM.Memory.MProp.ownPt`; {name}`FVM.Memory.MProp.sep_comm`,
  {name}`FVM.Memory.MProp.sep_assoc`, {name}`FVM.Memory.MProp.emp_sep`,
  {name}`FVM.Memory.MProp.sep_emp`, {name}`FVM.Memory.MProp.cellPt_eq_ownPt`,
  {name}`FVM.Memory.MProp.ownPt_union`, {name}`FVM.Memory.MProp.ownPt_halves`,
  {name}`FVM.Memory.MProp.recPt_halves`.
- The view: {name}`FVM.Memory.view`, {name}`FVM.Memory.InView`, {name}`FVM.Memory.ViewPart`;
  {name}`FVM.Memory.Res.cell_of_join`, {name}`FVM.Memory.Res.info_of_join`,
  {name}`FVM.Memory.ViewPart.split`, {name}`FVM.Memory.ViewPart.of_join`,
  {name}`FVM.Memory.sep_conv`.
- More separation facts: {name}`FVM.Memory.sep_mono`, {name}`FVM.Memory.MProp.sep_mono_l`,
  {name}`FVM.Memory.MProp.sep_swap`, {name}`FVM.Memory.MProp.sep_ac`,
  {name}`FVM.Memory.MProp.sep_exists_l`.
- Separating conjunctions over a list:
  {name}`FVM.Memory.MProp.sepAll`, {name}`FVM.Memory.MProp.upd`;
  {name}`FVM.Memory.MProp.sepAll_congr`, {name}`FVM.Memory.MProp.sepAll_pick`,
  {name}`FVM.Memory.MProp.sepAll_snoc`, {name}`FVM.Memory.MProp.sepAll_append`,
  {name}`FVM.Memory.MProp.sepAll_map`, {name}`FVM.Memory.MProp.sepAll_sep`,
  {name}`FVM.Memory.MProp.sepAll_mono`, {name}`FVM.Memory.sepAll_conv`.
- Coverage and the new owned part: {name}`FVM.Memory.Covers`, {name}`FVM.Memory.Covers.of_join`,
  {name}`FVM.Memory.Res.after`, {name}`FVM.Memory.Res.after_self`,
  {name}`FVM.Memory.Res.after_view`.

In more detail:

- A resource is built in three steps: an _entry_ `Option (Perm × V)` holds an item at a permission
  with a value, or nothing; a _fragment_ maps items to entries, and fragments compose item by item;
  a resource is a fragment of cells and one of records, which compose apart. A permission is never
  empty: to hold nothing is to hold no entry.
- The separating conjunction has {name FVM.Memory.MProp.emp}`emp` as its unit, and `ac_rfl`
  rearranges it, through its instances of {name}`Std.Associative` and {name}`Std.Commutative`.
- One cell is a singleton set of cells; owning two sets of cells with no cell in common is owning
  their union; two owners of the same cells, or of the same record, at half permission and with
  the same values, are one full owner.
- Both parts of a part of the view are parts of it, so entailments that hold of every part of the
  view combine across a separating conjunction.
- A step that changes nothing leaves an owned part as it is, and the view, after a step, is the
  view of the new state. The new owned part depends only on the effects of the step
  ({name}`FVM.Memory.Frag.after_congr`), which gives transport.

Tests: `FVM.Tests.Core.Memory.Sep` shows, on resources of the test instance's shape, that two
holders of one item agree on its value and that two halves compose to the full entry only;
rearranges a separating conjunction by its laws; checks the owning assertions over sets of cells, a
union and two half owners of the same cell; and checks the parts of the view of a state of the test
instance, which compose to that view only.

{docstring FVM.Memory.Perm}

{docstring FVM.Memory.EJoin}

{docstring FVM.Memory.MProp.sep}

{docstring FVM.Memory.MProp.ownPt}

{docstring FVM.Memory.view}

{docstring FVM.Memory.InView}

{docstring FVM.Memory.ViewPart}

{docstring FVM.Memory.Covers}

{docstring FVM.Memory.Frag.after}

{docstring FVM.Memory.Frag.join_after_join}

{docstring FVM.Memory.Frag.after_congr}
