import Equiv.Whole.F6FullAAMReaders
import Equiv.Whole.GlueF6AALeavesWitRet

/-!
# The readers at `NoRelocObsM` on `witness_ret.ll`

The rule-6 instances in `F6FullAAMReadersExamples` are on
`alloca8_mis16.ll`, where `relocR a8P (F0 a8P)` is empty, so `LoadFragHead R` / `PutsScanOk R`
hold there with nothing to check. This file gives the instance at a **non-empty** `R`:

```
%p = malloc(8); %q = malloc(8); store i32 40, %p; store i32 2, %q;
%a = load %p; %b = load %q; %s = add %a, %b; free(%q); free(%p); ret i32 %s
```

* `noRelocObsM_witness_ret`: `NoRelocObsM witness_retP`, from `RunHypF6AA witness_retP`
  (`AAWitnessRetTplKB.witness_ret_aa`) by `noRelocObsM_of`.
* `runHypF6AAM_witness_ret`: `RunHypF6AAM witness_retP` (`runHypF6AAM_of_AA`).
* `relocR_witness_ret_nonempty`: `R := relocR witness_retP (F0 witness_retP)` is non-empty
  (`GlueF6AALeavesWitRet.ra_witness_ret_nonempty`), and each of its ids is `MallocMade`
  (`relocR_mallocMade`): the `hR` premise of `loadFragHead_RM` / `putsScanOk_RM` is met at a
  non-empty set.
* `loadFragHead_RM_witness_ret`, `putsScanOk_RM_witness_ret`: the `_RM_F0` readers' conclusions
  on `witness_ret.ll` at that `R`, paired with its non-emptiness. Their only premises (`InF6`,
  `NoRelocObsM`) are discharged.

`witness_ret.ll` also satisfies `NoRelocObs`, so this instance does not separate the two routes
(that is `alloca8_mis16.ll`'s job); it exercises the `MallocMade` side of the `_RM` lemmas at a
relocated `malloc` block.

Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

open Equiv Equiv.Whole
open Equiv.Whole.RelocTestAA (relocR F0)
open Equiv.Whole.AARelocWitnessF6More (witness_retP inF6_witness_ret)

set_option autoImplicit false

namespace Equiv.Whole.F6FullAAMReadersWitRet
open Equiv.Whole.F6FullAAM

/-- **`NoRelocObsM` on `witness_ret.ll`**, from its `RunHypF6AA`. -/
theorem noRelocObsM_witness_ret : NoRelocObsM witness_retP :=
  noRelocObsM_of AAWitnessRetTplKB.witness_ret_aa.2.2

/-- **`RunHypF6AAM` on `witness_ret.ll`.** -/
theorem runHypF6AAM_witness_ret : RunHypF6AAM witness_retP :=
  runHypF6AAM_of_AA AAWitnessRetTplKB.witness_ret_aa.2

/-- **The glue's `R` on `witness_ret.ll` is non-empty, and made at a reached `malloc`.** -/
theorem relocR_witness_ret_nonempty :
    ∃ aid, relocR witness_retP (F0 witness_retP) aid ∧ MallocMade witness_retP (F0 witness_retP) aid :=
  let ⟨aid, h⟩ := GlueF6AALeavesWitRet.ra_witness_ret_nonempty
  ⟨aid, h, relocR_mallocMade h⟩

/-- **`LoadFragHead` at a non-empty `R` from `NoRelocObsM`** (`loadFragHead_RM_F0`). -/
theorem loadFragHead_RM_witness_ret :
    Equiv.Sim.InstrF6LoadArgv.LoadFragHead (relocR witness_retP (F0 witness_retP)) witness_retP
      (F0 witness_retP) ∧ ∃ aid, relocR witness_retP (F0 witness_retP) aid :=
  ⟨loadFragHead_RM_F0 inF6_witness_ret noRelocObsM_witness_ret,
    GlueF6AALeavesWitRet.ra_witness_ret_nonempty⟩

/-- **`PutsScanOk` at a non-empty `R` from `NoRelocObsM`** (`putsScanOk_RM_F0`). -/
theorem putsScanOk_RM_witness_ret :
    PutsStrF6.PutsScanOk (relocR witness_retP (F0 witness_retP)) witness_retP (F0 witness_retP) ∧
      ∃ aid, relocR witness_retP (F0 witness_retP) aid :=
  ⟨putsScanOk_RM_F0 inF6_witness_ret noRelocObsM_witness_ret,
    GlueF6AALeavesWitRet.ra_witness_ret_nonempty⟩

end Equiv.Whole.F6FullAAMReadersWitRet
