import FVM.Validations.Memory.WeakModels.LitmusSuite
import FVM.Validations.Memory.WeakModels.MixedSize

/-!
# Validation of `Memory.WeakModels`

The weak memory models against outside references, an experiment whose results are recorded:
* `LitmusSuite`, C11 litmus suites translated into Lean, with one `#guard` per test and model that
  pins the library's verdict, and the verdicts of two independent tools, Dat3M and herd7, on the
  same tests. `scripts/litmus/` holds the translator, the tools' runners and pins, the repository's
  own litmus tests and the recorded results; its `README.md` says how to rerun the tools and
  regenerate the suite.
* `MixedSize`, RVWMO over whole accesses against herd7's mixed-size model of Arm: state by state on
  seven shapes over the halves of a word, on four tests of herd7's mixed-size catalogue, and on
  RISC-V's mixed-size `RSW` variants. `scripts/mixed/` holds the litmus tests, herd7's runner with
  its pins, and its recorded output.

A build checks the recorded verdicts and runs neither tool. Everything is in the namespace
`FVM.Validations.Memory.WeakModels`, over the tests' support `FVM.Tests.Memory.WeakModels.Support`
and `FVM.Tests.Memory.WeakModels.Rvwmo.MixedSize`.
-/
