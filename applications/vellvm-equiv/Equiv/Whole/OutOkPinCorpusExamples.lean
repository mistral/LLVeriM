import Equiv.Whole.OutOkPin
import Equiv.Whole.LibOkExactLockGlueExamples

/-!
# Rule 6 for `OutOkPin.EnvOkPin` on a corpus program

The inline `putchar(i32 65)` module of `OutOkPinExamples` is not a corpus file,
so the same pair is repeated here on `data/p3d-programs/F4/putchar.ll` (`main` calls `putchar` with
79, 75 and 10, then returns `3`). The cursor is `LibOkExactLockGlueExamples.curC`, the third
`putchar` call (block 0, `pc = 2`, two locals bound, state `s9`). It is reached in the kernel through
two library calls and their resumes, at `o2` (`curC_o2`) and at `oC` (`curC_oC`).

* **Guards jointly hold** (`envOkPin_guardsC`): every antecedent of `EnvOkPin` (the call shape,
  `TailOk`, the declaration's plain attributes, `kindsFree`, `mayRunThreads = false`, the argument's
  plain evaluation and `PlainVAt`, and `putchar`'s `i32` arm) holds at that cursor, at every oracle.
  So `EnvOkPin`'s conclusion `OutOkAt atC o s9` is really asked there.
* **Instance** (`envOkPin_cM`, `outOkAt_cM`): at `o2` (`LibOk'` on the corpus file), `EnvOkPin`
  holds, from `curOk_cM_at` by `envOkPin_of_libCallOkAt`.
* **Mutation** (`not_envOkPin_cM`): at `oC` (environment answers `2` below tick `4`, then `3`:
  `outAct = abort`), `EnvOkPin` is false at the same reached cursor: the guards hold and
  `OutOkAt`'s `noAbort` fails (`abort_oC`).
-/

namespace Equiv.Whole.OutOkPinCorpusExamples

open LLVM2Lean LLVM2Lean.IR FVM Equiv.Whole Equiv.Whole.LibOkExact Equiv.Whole.LibOkExactF4Stmt
open Equiv.Whole.LibOkExactF4StmtExamples (o2)
open Equiv.Whole.LibOkExactLockGlueExamples
open Equiv.Whole.OutOkPin (EnvOkPin envOkPin_of_libCallOkAt)
open Equiv.Whole.LibIOEnvAt (OutOkAt)

set_option maxRecDepth 100000

theorem cC_args1 : cC.args = [cC.args[0]!] := by decide +kernel

theorem putchar_bC : (cM.decls[0]!).builtin? = some .putchar := by decide +kernel

/-- `EnvOkPin`'s guards, applied at the reached third call: with `putchar`'s `i32` arm, its
conclusion is `OutOkAt atC o s9`, at every oracle `o`. -/
theorem envOkPin_guardsC (o : Orc) (h : EnvOkPin cM o fnC ρ9 isr9 s9) : OutOkAt atC o s9 := by
  rw [isr9_eq, cC_args1] at h
  exact h 0 (cM.decls[0]!) cC.fty (cC.args[0]!) .none cC.cc [] (.int 32 (.val 10)) rfl
    (fun h => by cases h) (fun h => by cases h) (by rfl) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
    (by decide +kernel) (by decide +kernel) (eval_aC o) (fun what pend => by rfl)
    (.inl ⟨putchar_bC, 10, rfl⟩)

/-- **Instance**: at `o2`, `EnvOkPin` holds at the reached third call (from `LibCallOkAt`). -/
theorem envOkPin_cM : EnvOkPin cM o2 fnC ρ9 isr9 s9 :=
  envOkPin_of_libCallOkAt curOk_cM_at

theorem outOkAt_cM : OutOkAt atC o2 s9 := envOkPin_guardsC o2 envOkPin_cM

/-- **Mutation**: at `oC` (`outAct 3 = abort` at the cursor's first environment answer),
`EnvOkPin` is false at the same reached cursor. -/
theorem not_envOkPin_cM : ¬ EnvOkPin cM oC fnC ρ9 isr9 s9 := fun h =>
  (envOkPin_guardsC oC h).noAbort abort_oC

/-- The mutation's cursor is reached too. -/
example : CurL cM 0 (pure []) oC clC 0 bC ρ9 isr9 s9 := curC_oC

end Equiv.Whole.OutOkPinCorpusExamples
