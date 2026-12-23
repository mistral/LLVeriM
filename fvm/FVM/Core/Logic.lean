import FVM.Core.Logic.Admissible
import FVM.Core.Logic.Floyd
import FVM.Core.Logic.Jumps
import FVM.Core.Logic.Calls
import FVM.Core.Logic.Contracts
import FVM.Core.Logic.Measure

/-!
# The generic program logic (docs: program-logic layer)

`vcgen` runs on the monadic denotation through Std.WP's stock instances; this module tree adds what
Std.WP lacks for a deep embedding whose loops are least fixpoints:

* `Admissible` — `PartialWP`: partial-correctness triples are admissible, one instance per base
  and per transformer (`Option`, `ExceptT`, `StateT`, `ReaderT`), so fixpoint induction proves
  them for any monad built from `ReaderT`/`ExceptT`/`StateT` over `Option`, or over any other base
  with an instance, and for the block monad `BM`;
* `Floyd` — `iter_partial` (invariant, no measure), `iter_total_ghost_wf` (an invariant indexed by
  a ghost in a well-founded order, from which every total loop rule derives) and `iter_total_wf`
  (invariant and measure), with their cases at `Nat`, `iter_total_ghost` and `iter_total`, for the
  loop operator `iter`, and their `vcgen` specs with invariant holes;
* `Jumps` — jumps as exceptions: `BM Label Args m`, `jump`, `runBM`, the CFG rules `runBM_partial`,
  `runBM_total_wf` and `runBM_total` whose cut map is the jump postcondition, and their `vcgen`
  specs;
* `Calls` — contracts of recursive functions: `rec_partial` (contract as induction hypothesis),
  `rec_total_wf` and `rec_total` (decrease as a call-site VC);
* `Contracts` — transformer-style specifications read off an equation (`triple_of_eq`,
  `triple_of_eq_wp`, the self-specification `triple_wp`), contracts indexed by a ghost
  (`rec_partial_ghost`), and the graph rules from an entry jump (`runBM_partial_entry`,
  `runBM_total_entry`, `runBM_total_entry_wf`);
* `Measure` — well-founded relations for the measures of the `_wf` rules: the lexicographic order
  on `Nat × Nat` (`Measure.lexNat`).

**Credits.** `Std.WP` and `vcgen` are Lean core's, used as they are (docs: credits, "Lean"). Each
module credits the sources of its rules (docs: credits, "The program-logic layer").
-/
