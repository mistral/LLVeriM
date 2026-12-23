import FVM.Tests.Memory.WeakModels.RvwmoLitmus.MessagePassing
import FVM.Tests.Memory.WeakModels.RvwmoLitmus.Swaps
import FVM.Tests.Memory.WeakModels.RvwmoLitmus.ForwardAmo
import FVM.Tests.Memory.WeakModels.RvwmoLitmus.ForwardSc
import FVM.Tests.Memory.WeakModels.RvwmoLitmus.Unordered
import FVM.Tests.Memory.WeakModels.RvwmoLitmus.Rdw
import FVM.Tests.Memory.WeakModels.RvwmoLitmus.Zalasr

/-!
# RVWMO on the rest of the litmus suite

A selection of tests of `litmus-tests-riscv` (commit `08728ed`, BSD-2-Clause:
`fvm/LICENSES/litmus-tests-riscv-BSD-2-Clause.txt`; `fvm/THIRD-PARTY.md`) beyond those of
`FVM.Tests.Memory.WeakModels.Rvwmo`, each with its recorded herd and Flat verdict
(`model-results/herd.logs`, `flat.logs`), which a fresh `herd7 -model riscv.cat` run confirmed
(not recorded here).
Locations `x`, `y`, `z`, `w` are `0`–`3`. An allowed outcome with many reads-from and coherence
choices is shown by one consistent graph (`mpXX_allowed`, `swap22_allowed`). `AMO-FENCE` and
`LR-SC-NOT-FENCE` (twelve and fourteen events over four locations, both Never) are not here:
deciding them takes 7.5–11.9 GB.

Its parts, by group of tests, build side by side: `MessagePassing`, `Swaps`, `ForwardAmo`,
`ForwardSc`, `Unordered` (`R+fence.w.w+fence.tso`, `RSW`, `PPOCA`), `Rdw`, `Zalasr`
(`SB+porlaqs` and `MP+porlrl+poaqaq` as herd reads them, and with the specification's Zalasr
instructions, where `SB+porlaqs` is forbidden against herd's recorded verdict).
-/
