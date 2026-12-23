import VersoManual
import FVM.Core
import FVM.Libraries.Concurrency.Pool

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

set_option pp.rawOnError true
-- The repository wraps Lean at 100 columns; Verso warns from 60 by default.
set_option verso.code.warnLineLength 100

#doc (Manual) "`FVM.Libraries.Concurrency.Pool.Tid`" =>
%%%
tag := "pool-layer-fvmconcurrencypooltid"
%%%

Thread ids and their codes ({ref "pool-layer-thread-ids"}[Thread ids]).

- Ids: {name}`FVM.Concurrency.Tid`, {name}`FVM.Concurrency.Tid.root`,
  {name}`FVM.Concurrency.Tid.child`; {name}`FVM.Concurrency.Tid.child_ne_root`,
  {name}`FVM.Concurrency.Tid.child_inj`, {name}`FVM.Concurrency.Tid.not_child_suffix_self`.
- Codes: {name}`FVM.Concurrency.Tid.tri`, {name}`FVM.Concurrency.Tid.pair`,
  {name}`FVM.Concurrency.Tid.unpair`, {name}`FVM.Concurrency.Tid.enc`,
  {name}`FVM.Concurrency.Tid.dec`; {name}`FVM.Concurrency.Tid.unpair_pair`,
  {name}`FVM.Concurrency.Tid.dec_enc`, {name}`FVM.Concurrency.Tid.enc_inj`,
  {name}`FVM.Concurrency.Tid.enc_eq_zero`.

An instance whose thread ids are numbers reads them through an injective code,
{name}`FVM.Concurrency.Tid.enc`, with `0` for the root, which {name}`FVM.Concurrency.Tid.dec`
decodes. The pairs of numbers are counted along the diagonals `a + b = s`, in order of `s`, then of
`b` ({name}`FVM.Concurrency.Tid.pair`), and the code of `t.child k` is one more than the number of
the pair of `k` and the code of `t`. So the root's `k`-th child has the code `k(k+1)/2 + 1`. A wide
tree has small codes, while a level of depth roughly squares the code, so a deep chain of spawns
soon outgrows an integer of fixed width.

Tests: `FVM.Tests.Concurrency.Pool.Tid` computes the ids of the main thread's children and of a
grandchild, and their codes; on the first 30 codes, they decode back and are distinct, and the main
thread's code is `0`, no other's.

{docstring FVM.Concurrency.Tid}

{docstring FVM.Concurrency.Tid.child}

{docstring FVM.Concurrency.Tid.enc}

{docstring FVM.Concurrency.Tid.dec_enc}
