import Equiv.Ops.MemAllocaStep
import Equiv.Ops.MemAllocaExamples

/-!
# `allocaStep_agree` on a real state

Non-vacuity of `allocaStep_agree` (`Equiv/Ops/MemAllocaStep.lean`), rule 6: LLVM2Lean's real
`alloca` step (`allocaStep`, `IR/Sem/Step.lean:898`) for `gep2.ll`'s `%1 = alloca i64`, run from
the state whose memory is `MemAllocaExamples.mPre` with the default configuration (no stack
budget) at `Orc.zero`. Every hypothesis is discharged: `MemRel`, `PadOf`, `Mem.Wf` and
`ProvBound` by `MemAllocaExamples`, the count by evaluation. The run takes the third case (a
pointer related to Vellvm's `Alloca i64 1`, `step_ptr`), and its memory is the one `MemExamples`
relates to Vellvm's state on entry to `main`'s body (`gep2Tab`).

Mutations:
* H12: the same step under the budget `some 0` ends in `stackOverflow` (the first case, which needs
  `cfg.budget.isSome`); under `some 8`, the alloca's cost, it does not.
* `hn`: Vellvm allocating 2 elements (`Alloca i64 2`) against LLVM2Lean's 1 gives states that no
  longer relate under `gep2Tab`.

The proofs are `decide +kernel`: the kernel evaluates them, and no compiled code is trusted.
-/

namespace Equiv.Ops.AllocaStepExamples

open Equiv.Bridge Equiv.Ops Equiv.Bridge.MemExamples Equiv.Ops.MemAllocaExamples
open Vellvm.Semantics.Implementations.IPtrInfinite (IPZ IPZTheory)
open Vellvm.Semantics.Implementations.Memory (handle_memoryM MemoryModelPrimitivesV)
open Vellvm.Semantics.Interfaces.Memory (memM initial_state)
open Vellvm.Semantics.LLVMEvents (MemPush Alloca Store)
open Vellvm.Semantics.DynamicValues (dvalue)
open LLVM2Lean LLVM2Lean.IR FVM

attribute [local instance] IPZ IPZTheory MemoryModelPrimitivesV

instance : Who := Who.main

/-- LLVM2Lean's state before `%1 = alloca i64`: `mPre`, every other field at its default. -/
def sA : St := { mem := mPre }

/-- The count operand, `i64 1`. -/
def one : Opd := .const (.int 64 1)

/-- The step: static (entry block, constant count), `startsDead = false`, `align 8`. -/
def step (cfg : SemCfg) : T Event (Except Outcome Val × St) :=
  (allocaStep cfg #[] true false (.int 64) 64 one 8 : M Val).run Orc.zero sA

theorem hcount : (one.eval #[] : M Val).run Orc.zero sA = .ret [] (.ok (.int 64 (.val 1)), sA) := by
  simp only [one, Opd.eval_const, Const.eval_int]; rfl

/-- What a step returned: a pointer and its memory, or `none`. -/
def ptrMem : T Event (Except Outcome Val × St) → Option Mem
  | .ret _ (.ok (.ptr (.val _)), s) => some s.mem
  | _ => none

/-- Whether a step ended in `stackOverflow`. -/
def isOverflow : T Event (Except Outcome Val × St) → Bool
  | .ret _ (.error .stackOverflow, _) => true
  | _ => false

/-- The default configuration's step returns a pointer, and its memory relates to Vellvm's state
on entry to `main`'s body under `gep2Tab`. -/
theorem step_mem : (ptrMem (step {})).map (memRel? gep2Tab gep2Size [] gep2Gs (final gep2V))
    = some true := by
  decide +kernel

/-- **`allocaStep_agree` applies** on `gep2.ll`'s state, and the run takes its third case: a
pointer related to Vellvm's `Alloca i64 1` result, with `MemRel`, `ProvBound` and `Mem.Wf` after. -/
theorem step_ptr : ∃ q μ' vs' v s',
    step {} = .ret [] (.ok (Val.ptr (.val q)), s') ∧
    runMemE (handle_memoryM (Alloca i64 (N.ofNat 1) none)) sPre = .raise_ret (vs', v) ∧
    μPre.Le μ' ∧ MemRel μ' vs' s'.mem ∧ ProvBound μ' vs' ∧ s'.mem.Wf ∧
    ValRel μ'.ι ptrT v (.ptr (.val q)) := by
  obtain ⟨out, s', hr, h⟩ := allocaStep_agree {} #[] true (.int 64) 64 one 8 1 Orc.zero sA hcount
    (by decide +kernel) μPre gep2Gs sPre pre_memRel.1 mPre_wf pre_prov pre_memRel.2 i64
    (tyRel?_sound (by decide +kernel)) (by decide) (by unfold StoreSizeAgree; decide +kernel)
    (N.ofNat 1) (by decide +kernel) none (by decide +kernel)
  have hp := step_mem
  unfold step at hp
  rw [hr] at hp
  rcases h with ⟨rfl, -⟩ | rfl | ⟨q, μ', vs', v, rfl, h1, h2, h3, h4, h5, h6⟩
  · simp [ptrMem] at hp
  · simp [ptrMem] at hp
  · exact ⟨q, μ', vs', v, s', hr, h1, h2, h3, h4, h5, h6⟩

/-- Mutation (H12): under the budget `some 0` the step ends in `stackOverflow`, `allocaStep_agree`'s
first case, which holds only because the budget is set. -/
example : isOverflow (step { budget := some 0 }) = true := by decide +kernel

/-- Under the budget `some 8`, the cost of the static `alloca i64`, there is no overflow. -/
example : isOverflow (step { budget := some 8 }) = false ∧
    (ptrMem (step { budget := some 8 })).isSome = true := by decide +kernel

/-- Mutation (`hn`): Vellvm allocates 2 elements while LLVM2Lean's count is 1; the resulting states
do not relate under `gep2Tab`. -/
def preV2 : memM dvalue := do
  let _ ← preV
  handle_memoryM (Alloca i64 (N.ofNat 2) none)

example : (ptrMem (step {})).map (memRel? gep2Tab gep2Size [] gep2Gs (final preV2)) = some false := by
  decide +kernel

end Equiv.Ops.AllocaStepExamples
