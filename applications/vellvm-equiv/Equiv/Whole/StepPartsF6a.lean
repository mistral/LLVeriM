import Equiv.Whole.StepPartsF6
import Equiv.Whole.GlueF6Argv
import Equiv.Whole.ArgvSealedMemF6

/-!
# `StepParts6` at every F6a program

`stepParts6_of_F6a` discharges the headline's named premise `hS : GlueF6.StepParts6 p ws m`. It is
`stepParts6_of_classes` with every named premise discharged, so its
only hypotheses are the headline's own: `InF6a p`, `CorrP p m`, `CorrWith ws (lower p) m`,
`RunHypF6 p`, and the entry fact `EntrySealedP p` (`ArgvSealedF6Entry`).

`GlueF6Argv.argvSealedOpd_of_F6` comes from `argvSealed_opdF6`.

| premise of `stepParts6_of_classes` | discharger |
|---|---|
| `hMPS : ∀ F, MemPtrsCode6 p F` | `memPtrsCode6_of_inF6` |
| `hSBR : ∀ F genv o, StoreNoBVR6 p ws m F genv o` | `storeNoBVR6_of_inF6` |
| `hAS : ∀ F, PtrOpStepF6.ArgvSealedOpd p F` | `GlueF6Argv.argvSealedOpd_of_F6` |
| `hAS' : ∀ F, InstrF6Mem.ArgvSealedOpd p F` | the same term: `PtrOpStepF6.ArgvSealedOpd` is `InstrF6Mem.ArgvSealedOpd` re-exported |
| `hASM : ∀ F, InstrF6LoadArgv.ArgvSealedMem p F` | `ArgvSealedMemF6.argvSealed_mem` |
| `hPA : ∀ F, PutsArgv6 p F` | `GlueF6Argv.putsArgv6_of_F6` |
| `hprov : ∀ F, ProvGe2Defs.ProvGe2 p F` | `ProvGe2F6.provGe2_reach6` |
| `hlive : LivePtr4AccessMemF6` | `livePtr4AccessMemF6` |
| `hSF : InstrF6Store.SerFragFacing` | `InstrF6StoreSerFrag.serFragFacing` |

`NoWildAccess p`, which the argv-sealing facts take, is `RunHypF6`'s clause 3 (`hrun.2.2.2.1`).

No statement is new. The conclusion is `GlueF6.StepParts6`, and each discharger's conclusion is the
premise text of `stepParts6_of_classes`. The theorem is `sorry`-free exactly when the class lemmas are:
whatever `sorryAx` it reports comes from those lemmas.
-/

namespace Equiv.Whole.StepPartsF6

open Equiv.Corr (CorrP CorrWith FnWit)
open LLVM2Lean.IR

/-- **`StepParts6` at every F6a program**: `stepParts6_of_classes` with every named premise
discharged (module docstring: table). -/
theorem stepParts6_of_F6a {p : Equiv.Fragment.Prog} {ws : List FnWit} {m : Module}
    (hpa : Equiv.Whole.F6.InF6a p) (hc : CorrP p m) (hC : CorrWith ws (Equiv.Corr.lower p) m)
    (hrun : Equiv.Whole.F6.RunHypF6 p) (hS0 : Equiv.Whole.ArgvSealedF6.EntrySealedP p) :
    Equiv.Whole.GlueF6.StepParts6 p ws m :=
  stepParts6_of_classes p ws m hpa hc hC hrun (memPtrsCode6_of_inF6 hpa.1)
    (storeNoBVR6_of_inF6 hC hpa.1)
    (fun _ => Equiv.Whole.GlueF6Argv.argvSealedOpd_of_F6 hC hpa.1 hS0 hrun.2.2.2.1)
    (fun _ => Equiv.Whole.GlueF6Argv.argvSealedOpd_of_F6 hC hpa.1 hS0 hrun.2.2.2.1)
    (fun _ => Equiv.Whole.ArgvSealedMemF6.argvSealed_mem hC hpa.1 hS0 hrun.2.2.2.1)
    (fun _ => Equiv.Whole.GlueF6Argv.putsArgv6_of_F6 hC hpa.1 hS0 hrun.2.2.2.1)
    (fun F => Equiv.Whole.ProvGe2F6.provGe2_reach6 p F)
    livePtr4AccessMemF6 Equiv.Sim.InstrF6StoreSerFrag.serFragFacing

end Equiv.Whole.StepPartsF6
