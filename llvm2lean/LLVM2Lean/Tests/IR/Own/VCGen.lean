import LLVM2Lean.IR.Own.VCGen
import LLVM2Lean.Frontend.LLDef

/-!
# Tests for `llvm_bm_flat`: a call instruction anywhere in its block

`llvm_bm_flat` (`IR/Own/VCGen.lean`) rewrites the run of a literal block into a program of `M`,
which `llvm_lvcgen` walks. A call instruction that is not its block's first sits in the
continuation of the instruction before it, under no `ExceptT.run`: its `stepI` is replaced by its
program wrapped in the block monad (`stepI_call_mk`) before the instruction before it is unfolded,
and unwrapped when the run reaches it (`ExceptT.run_mk`).

The test: a block shaped call, call, `add`, call, the second call after a call and the third
after a value instruction. It is flattened with no block monad left (`bm_flat_done`: no `stepI`
and no `ExceptT` in the goal).
-/

namespace LLVM2Lean.Tests.IR.Own.VCGen

open LLVM2Lean FVM LLVM2Lean.IR LLVM2Lean.IR.Own FVM.Memory LLVM2Lean.IR.MemInst

ll_def callsMod "
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"
define i32 @k(i32 noundef %x) {
  ret i32 %x
}
define i32 @f(i32 noundef %x) {
  %a = call i32 @k(i32 %x)
  %b = call i32 @k(i32 %a)
  %c = add i32 %a, %b
  %d = call i32 @k(i32 %c)
  ret i32 %d
}"

open Lean Meta Elab Tactic in
/-- The goal has no block monad left: no `stepI`, no `ExceptT` constant. -/
elab "bm_flat_done" : tactic => withMainContext do
  let ty ← instantiateMVars (← getMainTarget)
  for c in [``LLVM2Lean.IR.stepI, ``ExceptT.mk, ``ExceptT.run, ``ExceptT.bind, ``ExceptT.lift] do
    if (ty.find? (·.isConstOf c)).isSome then throwError "bm_flat_done: {c} is left in the goal"

section
variable {w : Who}

/-- **A block shaped call, call, `add`, call**, flattened: no block monad is left. The triple then
holds of any program (`h`). -/
example (ρ : Env) : ∀ P Q QE D, (∀ x, LTriple stL x P Q QE D) →
    LTriple stL ((fnBody {} callsMod (Module.call {} callsMod) 1 callsMod.f1) (0, ρ)).run
      P Q QE D := by
  intro P Q QE D h
  llvm_bm_flat
  bm_flat_done
  exact h _

end

end LLVM2Lean.Tests.IR.Own.VCGen
