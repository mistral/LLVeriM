import Equiv.Whole.AARelocWitnessF6More
import Equiv.Whole.RunHypTplF6AA
import Equiv.Whole.AASink

/-!
# `witness_ret` meets the AA run hypotheses

`witness_ret.ll` is a single block:

```
%p = malloc(8); %q = malloc(8); store i32 40, %p; store i32 2, %q;
%a = load %p; %b = load %q; %s = add %a, %b; free(%q); free(%p); ret i32 %s
```

One of its two `malloc(8)` blocks sits at an 8-mod-16 base on Vellvm's run, so it fails F6's
`AddrAdmissible` (`AARelocWitnessF6More.not_addrAdmissible_witness_ret`). This file is the
non-vacuity instance of the AA headline (`F6FullAA.equiv_F6F_aa_stmt`): on this relocating
program the old run hypothesis fails and the new one holds.

* (1) `RunHypF6XWitnessRetStmt`: `RunHypF6X (AddrAdmissibleAA witness_retP) witness_retP`. The route is
  `RunHypTplF6AA.runHypF6X_AA_of_tpl` (the template route of `RunHypTplF6`, with `HeadOkAA`).
* (2) `NoAddrObsWitnessRetStmt`: `∀ S, NoAddrObs witness_retP S`. The program never stores a
  pointer, has no `ptrtoint` or pointer `icmp`, and frees each block at its logged base, so no
  reached position reads an address, whatever the set `S` (stated for every `S`, so it
  does not depend on the final `RelocAid` name). The proof is the run-invariant table
  (`AAWitnessRetTplReach.noAddrObs_witness_ret`, through `AAWitnessRetNoObs`), not
  `AASink.noAddrObs_of_avoid` (argv's allocations).
* (3) `witness_ret_aa_of`: from (1) and (2), `¬ RunHypF6 witness_retP` and
  `F6FullAA.RunHypF6AA witness_retP`, the headline's premise (`NoRelocObs` from (2) at
  `S := RelocAid` by `F6FullAA.noRelocObs_of_noAddrObs`).

Statements first: (1) and (2) are `Prop`s here, and (3) takes them as hypotheses. Their closed
forms are `AAWitnessRetTplKB.runHypF6X_witness_ret` and `AAWitnessRetTplReach.noAddrObs_witness_ret`,
and (3) closed is `AAWitnessRetTplKB.witness_ret_aa`. No `sorry`, no `native_decide`. `Equiv.lean` imports this file.
-/

namespace Equiv.Whole.AAWitnessRetRunHyp

open Equiv Equiv.Whole Equiv.Whole.F6
open Equiv.Whole.AARelocWitnessF6More
open Equiv.Whole.F6FullAA (AddrAdmissibleAA RunHypF6AA noRelocObs_of_noAddrObs)
open Equiv.Whole.AASink (NoAddrObs)

set_option autoImplicit false

/-- **(1)** `witness_ret` meets F6's run hypotheses with clause 1 replaced by `AddrAdmissibleAA`. -/
def RunHypF6XWitnessRetStmt : Prop :=
  RunHypF6X (AddrAdmissibleAA witness_retP) witness_retP

/-- **(2)** No reached position of `witness_ret` reads the numeric address of any allocation, for
every choice of the allocation set `S`. -/
def NoAddrObsWitnessRetStmt : Prop :=
  ∀ S, NoAddrObs witness_retP S

/-- **(3)** On `witness_ret`, the old run hypothesis fails and the AA one (`F6FullAA.RunHypF6AA`,
the headline's premise) holds. -/
theorem witness_ret_aa_of (h1 : RunHypF6XWitnessRetStmt) (h2 : NoAddrObsWitnessRetStmt) :
    ¬ RunHypF6 witness_retP ∧ RunHypF6AA witness_retP :=
  ⟨fun h => not_addrAdmissible_witness_ret h.2.1, h1, noRelocObs_of_noAddrObs (h2 _)⟩

end Equiv.Whole.AAWitnessRetRunHyp
