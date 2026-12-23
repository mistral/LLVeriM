import FVM.Core.Machine.Frame
import FVM.Core.Machine.SmallStep
import FVM.Core.Machine.Compress
import FVM.Core.Machine.Transfer
import FVM.Core.Machine.Morph
import FVM.Core.Machine.Invariant
import FVM.Core.Machine.InvariantLink
import FVM.Core.Machine.View
import FVM.Core.Machine.Stack
import FVM.Core.Machine.StackLogic
import FVM.Core.Machine.Bounded
import FVM.Core.Machine.TimeTravel
import FVM.Core.Machine.Contracts

/-!
# The explicit-stack machine layer (docs: machine layer)

A language gives its function activations as one frame semantics (`FrameSem`: `init`, `fstep`,
`resume`, call-free and loop-free); the big step `callBig` (the reference) and the explicit-stack
machine `runM` are derived from it, and are equal for every frame semantics. Each module below has
a section of its own name in the manual's machine layer chapter. Among their uses is the soundness
of a checker (`Invariant`). A budget is a parameter of the frame semantics (docs: machine layer,
"Three rules for a frame semantics", rule 1); the two versions of a computation are related in the
effects layer (`FVM.Core.Effects.BudgetRel`).

| module | content |
|---|---|
| `Frame` | `FrameSem`, `callBig`, `MState`, `mstep`, `runM`, `denM`; `runM_eq_denM`, `runM_call_nil`, `runM_call_cons`; fixpoint induction on `callBig` (`callBig_induct`, `callBig_induct_le`) |
| `SmallStep` | `stepN`; `stepN_le_run`, `runM_eq_stepN`, a finished prefix is the run |
| `Compress` | the compression equation: the frame loop is the block loop (`iter_bigStep_eq_block`, `callBig_block`); rule 3 as `Decreasing` |
| `Transfer` | `Std.WP` contracts on the big step hold on the machine, from any stack |
| `Contracts` | contracts of recursive calls on the big step: `callBig_rec_partial`, `callBig_rec_partial_ghost` (indexed by a ghost), `callBig_rec_total_wf` and `callBig_rec_total` (decrease, in a well-founded order or in `Nat`, as a verification condition at each call) |
| `Morph` | monad morphisms commute with a machine step, the machine and the big step; fixing a reader value (`mstep_run_reader`, `runM_run_reader`, `callBig_run_reader`) |
| `InvariantLink` | `FrameInvLink`: an invariant kept by `init`/`fstep`/`resume` under an exception postcondition is kept by `callBig` and the machine, with the callee's ghost related to the caller's (`link`), so a ghost can be the state at a call's start |
| `Invariant` | `FrameInv`: the special case whose callee's ghost is computed from the caller's; its theorems are `FrameInvLink`'s through `FrameInv.toLink`, except `FrameInv.contBig`, proved from `FrameInv.iter_local` |
| `View` | `ResultView`: whether a run of a base monad ended, and with what; fuel adequacy `view_iter_iff` on every base; `ResultView.Logic`, reading a `wp` through a view (`ResultView.Logic.wp_pure`); both for `Option` and through the `StateT` lift, which covers the log base `LogBase Ev` |
| `Stack` | the monad `SemB ε σ B` (outcomes, state) over a base: its run, `route`, `SemB.cstep`, `SemB.run_iter`; fixing a reader around it (`ReaderT.run_iterFuel`, `ReaderT.triple_run_iff`) |
| `StackLogic` | `SemB`'s `wp` read through the view: `SemB.wp_eq_run`, `SemB.triple_iff_holds`, `SemB.holds_wp_of_view_some`/`_none`; `vcgen`'s total-correctness specification of `stuck` on every base with a logic (`SemB.stuck_spec_total`) |
| `Bounded` | bounded checks on every base with a view: a result found within `k` steps is the loop's (`SemB.run_iter_of_iterFuel`, `bounded_bug_real`, `bounded_sound`), an unrolling that ends everywhere is the loop (`SemB.iter_eq_iterFuel_of_ret`); the unwinding assertion over `ResultView.Logic` (`SemB.iter_of_iterFuel_total`) |
| `TimeTravel` | a class of outcomes read as any behaviour or as an exception, on every base: `BehAny`, `behAny_iff_exc`; on `SemB`: `SemB.ReachesUB`, `SemB.behAny`, `SemB.behAny_iff_exc`, and through `ResultView.Logic` the `wp` reading `SemB.forall_noUB_iff_wp`, `SemB.spec`, `SemB.behAny_iff_wp` |

`View`, `Stack` and `StackLogic` let theorems about runs be stated on every base with a result
view, for any choice of how runs end and what they record (docs: bases, "What a base is"): the
bounded checks and time travel (`Bounded`, `TimeTravel`) only ask whether a run ended and with what.
A reader around `SemB` is removed at each reader value by `Morph` and `Stack`
(`ReaderT.triple_run_iff`).
-/
