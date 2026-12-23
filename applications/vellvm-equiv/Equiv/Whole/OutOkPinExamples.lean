import Equiv.Whole.OutOkPin
import Equiv.Whole.LibOkExactF4StmtExamples

/-!
# Rule 6 for `OutOkPin.EnvOkPin`

At the reached pinned cursor of `LibOkExactF4StmtExamples` (`pM`: `main` runs
`call i32 @putchar(i32 65)`, then `ret i32 0`; `cur_o2`/`cur_oA`: block 0, empty scope, the whole
block, state `s1`):

* **Guards jointly hold** (`envOkPin_guards`): every antecedent of `EnvOkPin` (the call shape,
  `TailOk`, the declaration's plain attributes, `kindsFree`, `mayRunThreads = false`, the argument's
  plain evaluation and `PlainVAt`, and `putchar`'s `i32` arm) holds at that cursor, at every oracle.
  So `EnvOkPin` is not vacuously true there: its conclusion `OutOkAt` is really asked.
* **Instance** (`envOkPin_o2`, `outOkAt_o2`): at `o2` (`LibOk'`, not `LibOk`), `EnvOkPin` holds,
  from `libCallOkAt_o2` by `envOkPin_of_libCallOkAt`, and gives `OutOkAt at0 o2 s1`.
* **Mutation** (`not_envOkPin_oA`): at `oA` (environment answer `3`, `outAct = abort`) `EnvOkPin`
  is false at the same cursor: the guards hold and `OutOkAt`'s `noAbort` fails (`abort_oA`).
-/

namespace Equiv.Whole.OutOkPinExamples

open LLVM2Lean LLVM2Lean.IR FVM Equiv.Whole Equiv.Whole.LibOkExact Equiv.Whole.LibOkExactF4Stmt
open Equiv.Whole.LibOkExactF4StmtExamples
open Equiv.Whole.OutOkPin (EnvOkPin envOkPin_of_libCallOkAt)
open Equiv.Whole.LibIOEnvAt (OutOkAt)

set_option maxRecDepth 100000

theorem b0_insts' : b0.insts = [.call ⟨.external 0, c0.fty, c0.args, {}, {}, .none, {}, c0.cc⟩] := by
  rfl

theorem c0_args : c0.args = [c0.args[0]!] := by decide +kernel

/-- `EnvOkPin`'s guards, applied at the cursor: with `putchar`'s `i32` arm, its conclusion is
`OutOkAt at0 o s1`, at every oracle `o`. -/
theorem envOkPin_guards (o : Orc) (h : EnvOkPin pM o fn0 #[] b0.insts s1) : OutOkAt at0 o s1 := by
  rw [b0_insts', c0_args] at h
  exact h 0 (pM.decls[0]!) c0.fty (c0.args[0]!) .none c0.cc [] (.int 32 (.val 65)) rfl
    (fun h => by cases h) (fun h => by cases h) (by rfl) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
    (by decide +kernel) (by decide +kernel) (eval_a0 o) (fun what pend => by rfl)
    (.inl ⟨putchar_b, 65, rfl⟩)

/-- **Instance**: at `o2`, `EnvOkPin` holds at the reached cursor (from `LibCallOkAt`). -/
theorem envOkPin_o2 : EnvOkPin pM o2 fn0 #[] b0.insts s1 :=
  envOkPin_of_libCallOkAt libCallOkAt_o2

theorem outOkAt_o2 : OutOkAt at0 o2 s1 := envOkPin_guards o2 envOkPin_o2

/-- **Mutation**: at `oA` (`outAct 3 = abort`), `EnvOkPin` is false at the same reached cursor. -/
theorem not_envOkPin_oA : ¬ EnvOkPin pM oA fn0 #[] b0.insts s1 := fun h =>
  (envOkPin_guards oA h).noAbort abort_oA

/-- The mutation's cursor is reached too. -/
example : CurL pM 0 (pure []) oA cl0 0 b0 #[] b0.insts s1 := cur_oA

end Equiv.Whole.OutOkPinExamples
