import FVM.Tests.Concurrency.Pool.Events.Run
import FVM.Tests.Concurrency.Pool.Events.Thread
import FVM.Tests.Concurrency.Pool.Tid
import FVM.Tests.Concurrency.Pool.Toy
import FVM.Tests.Concurrency.Pool.Support
import FVM.Tests.Concurrency.Pool.Basic
import FVM.Tests.Concurrency.Pool.JoinPending
import FVM.Tests.Concurrency.Pool.Run
import FVM.Tests.Concurrency.Pool.Run.Ids
import FVM.Tests.Concurrency.Pool.Run.InPlace
import FVM.Tests.Concurrency.Pool.Run.InPlace.LetterFirst
import FVM.Tests.Concurrency.Pool.Single
import FVM.Tests.Concurrency.Pool.Machine
import FVM.Tests.Concurrency.Pool.Erase
import FVM.Tests.Concurrency.Pool.Project
import FVM.Tests.Concurrency.Pool.Fair
import FVM.Tests.Concurrency.Pool.Terminates
import FVM.Tests.Concurrency.Pool.FairMeasure
import FVM.Tests.Concurrency.Pool.PostUB
import FVM.Tests.Concurrency.Pool.LetterFirst
import FVM.Tests.Concurrency.Pool.Readings
import FVM.Tests.Concurrency.Pool.Automaton
import FVM.Tests.Concurrency.Pool.Automaton.Silenced
import FVM.Tests.Concurrency.Pool.Births
import FVM.Tests.Concurrency.Pool.Shape
import FVM.Tests.Concurrency.Pool.Shape.Barrier
import FVM.Tests.Concurrency.Pool.Shape.Rendezvous
import FVM.Tests.Concurrency.Pool.Reinterleave
import FVM.Tests.Concurrency.Pool.Commute
import FVM.Tests.Concurrency.Pool.Blind
import FVM.Tests.Concurrency.Pool.Replay
import FVM.Tests.Concurrency.Pool.Keyed
import FVM.Tests.Concurrency.Pool.Facets
import FVM.Tests.Concurrency.Pool.Facets.Blind
import FVM.Tests.Concurrency.Pool.Barrier.Basic
import FVM.Tests.Concurrency.Pool.Barrier.Rendezvous
import FVM.Tests.Concurrency.Pool.Barrier.Rendezvous.Moves
import FVM.Tests.Concurrency.Pool.Barrier.Commute
import FVM.Tests.Concurrency.Pool.Barrier.Moves
import FVM.Tests.Concurrency.Pool.Barrier.Cohort
import FVM.Tests.Concurrency.Pool.Swap
import FVM.Tests.Concurrency.Pool.Barrier.Indep
import FVM.Tests.Concurrency.Pool.Barrier.Blind
import FVM.Tests.Concurrency.Pool.Barrier.DropKind
import FVM.Tests.Concurrency.Pool.Barrier.LateDrop
import FVM.Tests.Concurrency.Pool.Barrier.DropCount
import FVM.Tests.Concurrency.Pool.Barrier.Uniform
import FVM.Tests.Concurrency.Pool.Barrier.TxCount
import FVM.Tests.Concurrency.Pool.Barrier.Test
import FVM.Tests.Concurrency.Pool.Barrier.Free
import FVM.Tests.Concurrency.Pool.Barrier.Faults

/-!
# Tests of `FVM.Libraries.Concurrency.Pool`

One module per module of the library, most of them on the toy language `Pool.Toy`, except five
modules split out of another one, whose tests are that one's: `Pool.Reach` is tested with
`Pool.Basic`, `Pool.Local` with `Pool.Blind`, `Pool.Barrier.Uniform.Phase` with
`Pool.Barrier.Uniform`, and `Pool.Facets.Local` and `Pool.Facets.Keyed` with
`Pool.Facets.Blind`. The drop kind's test, `Pool.Barrier.DropKind`, checks that the pool treats
both kinds of drop alike where no arrival names a count; `Pool.Barrier.LateDrop` checks the phase
a drop is logged at, and `Pool.Barrier.DropCount` that a synchronising drop orders the leaves of
the first phase it counts in, not those of a phase whose count an arrival names (what a check of races along a run concludes from both is tested with that
check, `FVM.Memory.Races.Hb`). `Pool.Support` holds the address probe that the tests of `Pool.Basic`
and `Pool.Replay` share. `Pool.Automaton.Silenced` checks the run lemma (`RunJ.accepts`,
`RunJ.ends_at`) on a start where a thread faults after an event and is silenced while another goes
on, and where a thread blocks on a join that the pool's join move resumes.
-/
