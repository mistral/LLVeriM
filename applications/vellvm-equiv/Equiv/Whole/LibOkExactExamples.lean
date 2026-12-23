import Equiv.Whole.LibOkExact
import Equiv.Differences.D0047

/-!
# `LibOk'` is strictly weaker than `LibOk`: the acceptance instance

On D-0047's reproducer (`Equiv.Differences.D0047.prog`: `%p = call ptr @malloc(i64 4)`,
`ret zext (icmp eq ptr %p, null)`), all checked in the kernel along the deterministic run
(`LibOkExact.libOk'_of_check`, `not_libOk'_of_check`):

* `orcEnv1` (every internal answer `0`, every environment answer `1`) is **`LibOk'` but not
  `LibOk`** (`libOk'_orcEnv1`, `not_libOk_orcEnv1`): the program calls no output built-in, so no
  environment answer is a D-0047 position, while `LibOk` asks every one to be `0`.
* Mutation (rule 6): `D0047.orcFail` (every internal answer `1`) is **not `LibOk'`**
  (`not_libOk'_orcFail`): `malloc`'s `allocSucceeds` answer is `1`, a reached `FailStep`, and
  there `malloc` returns null (`D0047.obsL_fail`).
-/

namespace Equiv.Whole.LibOkExactExamples

open LLVM2Lean LLVM2Lean.IR FVM Equiv.Whole Equiv.Whole.LibOkExact
open Equiv.Differences.D0047 (prog start_prog orcFail)

/-- Internal answers `0`, environment answers `1`. -/
def orcEnv1 : Orc := ⟨fun _ => 0, fun _ => 1⟩

set_option maxRecDepth 100000

theorem check_env1 : checkStart prog 0 (pure []) orcEnv1 64 = true := by decide +kernel

/-- **Acceptance: `orcEnv1` is `LibOk'`** on D-0047's reproducer. -/
theorem libOk'_orcEnv1 : LibOk' prog "D-0047.ll" orcEnv1 :=
  libOk'_of_checkStart start_prog 64 check_env1

/-- **… and it is not `LibOk`**: its environment answers are `1`. -/
theorem not_libOk_orcEnv1 : ¬ LibOk prog "D-0047.ll" orcEnv1 :=
  fun h => absurd (h.2 0) (by decide)

/-- **`LibOk'` is strictly weaker than `LibOk`** (with `libOk_libOk'`). -/
theorem libOk'_not_libOk : ∃ o, LibOk' prog "D-0047.ll" o ∧ ¬ LibOk prog "D-0047.ll" o :=
  ⟨orcEnv1, libOk'_orcEnv1, not_libOk_orcEnv1⟩

/-! ## Mutation: `malloc`'s answer `1` -/

theorem check_fail : failStart prog 0 (pure []) orcFail 64 = true := by decide +kernel

/-- **Mutation**: `orcFail` is not `LibOk'`: the run reaches `malloc`'s step, which reads the
internal answer `1` (`allocSucceeds` fails). -/
theorem not_libOk'_orcFail : ¬ LibOk' prog "D-0047.ll" orcFail :=
  not_libOk'_of_failStart start_prog 64 check_fail

end Equiv.Whole.LibOkExactExamples
