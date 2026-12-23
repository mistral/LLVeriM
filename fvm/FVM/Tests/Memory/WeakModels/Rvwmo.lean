import FVM.Tests.Memory.WeakModels.Rvwmo.Shapes0
import FVM.Tests.Memory.WeakModels.Rvwmo.Shapes1
import FVM.Tests.Memory.WeakModels.Rvwmo.Shapes2
import FVM.Tests.Memory.WeakModels.Rvwmo.PorfAcyclic
import FVM.Tests.Memory.WeakModels.Rvwmo.Construction
import FVM.Tests.Memory.WeakModels.Rvwmo.Rule2
import FVM.Tests.Memory.WeakModels.Rvwmo.ModeMap
import FVM.Tests.Memory.WeakModels.Rvwmo.MixedSize

/-!
# Tests of `FVM.Libraries.Memory.WeakModels.Rvwmo`

Over the modes, threads and litmus shapes of `FVM.Tests.Memory.WeakModels.RvwmoSupport`, in parts
that build side by side, each named by its group of tests:

* **Modes**: an instruction set's access and fence kinds, with the dependencies and the pairing
  each event's mode cites (`RvMd`, `annot`, `FVM.Tests.Memory.WeakModels.RvwmoSupport`).
* **Verdicts** (`Shapes0`–`2`) of the model on litmus shapes by the verified checker
  (`FVM.Tests.Concurrency.Model.Check`): eleven tests of `litmus-tests-riscv`, each agreeing with
  its recorded herd and Flat result, and three variants (`amo2`, `lrsc2`, `mpRelAcq`) with
  verdicts derived by hand; the rest of the suite is `FVM.Tests.Memory.WeakModels.RvwmoLitmus`.
* **Not porf-acyclic** (`PorfAcyclic`, `not_porfAcyclic`): the LB graph is consistent and has a
  `po ∪ rf` cycle, so a language bound to RVWMO is judged on the whole run.
* **No construction along `ppo ∪ rfe`** (`Construction`, `lbRfi_no_lin`): `LB+pos-rfi-addr+data`
  has a consistent graph that no order of its events extending `ppo ∪ rfe` builds with every read
  after its source.
* **Rule 2** (`Rule2`, `rule2_edge`, `rule2_kept`): a consistent graph with a pair rule 2 orders,
  and the main axiom with rule 2 added still acyclic on it.
* **Across a mode map** (`ModeMap`; `Rvwmo.comap_cat`, `Rvwmo.cons_mapMd`): `cls` maps each mode to
  its classification (`ClsMd`: annotations, fence orders, exclusivity, dependencies, pairing),
  keeping what RC11 reads (`cls_preserves`) and what an ordering model reads (`cls_preservesOrd`).
  RVWMO's verdicts carry over: every graph of the outcomes that need the dependencies (`LB+datas`),
  the fences (`SB+fence.rw.rws`) or the pairing (two split increments) is inconsistent once its
  modes are classified (`lbData_cls`, `sbF_cls`, `lrsc2_cls`), and `MP` stays allowed (`mp_cls`).
* **Mixed sizes** (`MixedSize`; `Rvwmo.catAcc`): accesses of several cells, each access a group of
  events; per location RVWMO admits torn reads that the model over whole accesses rejects, no
  tearing fails both ways (`ms2G_not_noTear`, `ms4G_noTear`, `ms7G_noTearJ`), and the theorems of
  single-copy atomicity applied (`Rvwmo.sees_of_catAcc`, `Rvwmo.untorn_of_catAcc`). The validation
  `FVM.Validations.Memory.WeakModels.MixedSize` compares these shapes' states with herd7.
-/
