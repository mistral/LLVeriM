import Equiv.Differences.D0048
import Equiv.FragmentXGlobalsExamples
import Equiv.Examples.P3dF4

/-!
# D-0048's global variant: a `[2^47 x i8]` global

`differences/D-0048-global.ll`: `@a = global [140737488355328 x i8] zeroinitializer` and an `@main`
returning `0`. LLVM2Lean's `initModule` cannot place the global (`2^47` bytes, beyond
`PlaceOk.B`), and its run ends in `oom` before `@main` (`big_run0`, at `Orc.zero`). D-0048 is the
same difference for an `alloca`/`malloc` of `2^47` bytes.

Under the globals clause `lowBoundX < 2^62`, the program is in F4, so the gap is inside the
fragment `equiv_F4` claims. With the clause at `2^21` (`LiveBound.BV`):
* **Mutation**: the program is out of F4 (`not_inF4_big`) and passes every other clause
  (`inF4Core_big`), so the globals clause alone excludes it.
* **Instance**: a real globals program, `global_array.ll`, stays in F4 (`inF4_global_array`).
-/

namespace Equiv.Differences.D0048Global

open LLVM2Lean LLVM2Lean.IR FVM

/-- The witness, LLVM2Lean's front end. -/
def bigM : LLVM2Lean.IR.Module := ll_file% "differences/D-0048-global.ll"

/-- **LLVM2Lean's run is `oom`** at `Orc.zero`, with no output, before `@main`. -/
theorem big_run0 : Equiv.Differences.D0048.quietOom (Exec.run {} bigM (Exec.callSetup bigM 0 [])
    Orc.zero (fun _ _ _ => ()) 1000 ()) = true := by decide +kernel

/-- The witness, Vellvm's parse. -/
def bigP : Equiv.Fragment.Prog := vellvm_ast% "differences/D-0048-global.v.ast"

/-- **Mutation, the other clauses**: the witness passes every F4 clause but the globals clause
(`globalOk` checks the type `[2^47 x i8]`, not its size). -/
theorem inF4Core_big : Equiv.FragXGlobalsExamples.f4core? bigP = true := by decide +kernel

/-- **Mutation**: the witness is out of F4. -/
theorem not_inF4_big : ¬ Equiv.Fragment.InF4 bigP := by decide +kernel

/-- **Instance**: `global_array.ll` stays in F4. -/
theorem inF4_global_array : Equiv.Fragment.InF4 Equiv.Examples.P3dF4.F4_global_arrayP := by
  decide +kernel

end Equiv.Differences.D0048Global
