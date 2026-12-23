import Equiv.Whole.UBFreeOracleIndepAStepMem
import Equiv.Whole.FnF4PtrLocalExamples
import Equiv.Ops.MemIntrCopyExamples

/-!
# Rule 6 for the piece `StepSimAOn .mem` (`UBFreeOracleIndepAStepKind.stepKind m x.1 = .mem`)

The program is `data/fn-call/fn_call_ptr_local.ll` (`FnF4PtrLocalExamples.localM`), the rule-6
program of `UBFreeOracleIndepAAssemble` (`premises_local`). `@main` is function 2, and its one block
runs `%p = alloca i32` (pc 0), `store i32 5, ptr %p` (pc 1), `%r = call i32 @wr9(ptr %p)` (pc 2),
`%y = load i32, ptr %p` (pc 3) and `add` (pc 4), then `ret` (pc 5).

* Instances: a frame of `@main` at pc 1 (the `store`) and at pc 3 (the `load`) is of kind `.mem`
  (`kind_store`, `kind_load`).
* Mutations: the same frame at pc 0 (`alloca`), pc 2 (a call of the defined `@wr9`), pc 4 (`add`)
  and pc 5 (`ret`) is not (`kind_main`, which lists all six kinds), and neither is a call state
  (`not_mem_callState`).

The intrinsic arm (`IsMemIntr`) uses `data/p3d-programs/F4/memcpy.ll`
(`MemIntrCopyExamples.memcpyM`). Its `@main` (function 0, one block) runs two `alloca`s (pc 0, 1),
a `getelementptr` (pc 2), a `store` (pc 3), `call @llvm.memcpy` (pc 4), a `getelementptr` (pc 5),
a `load` (pc 6), a `zext` (pc 7) and `ret` (pc 8).

* Instance: the frame at pc 4 is of kind `.mem` (`kind_memcpy`), and its instruction satisfies
  `IsMemIntr` (`memIntr_memcpy`).
* Mutations: the same call with its callee replaced by another intrinsic (`llvm.lifetime.start`),
  a defined function or an external declaration is not `.mem` (`mut_lifetime`, `mut_defined`,
  `mut_external`); `memset` stays `.mem` (`mut_memset`). `kind_cpy_main` lists all nine kinds.
-/

namespace Equiv.Whole.UBFreeOracleIndepAStepMemExamples
open LLVM2Lean FVM LLVM2Lean.IR
open Equiv.Whole.UBFreeOracleIndepAStepKind
open Equiv.Whole.FnF4PtrLocalExamples (localM)
open Equiv.Whole.UBFreeOracleIndepAStepMem (IsMemIntr)
open Equiv.Ops.MemIntrCopyExamples (memcpyM)
set_option autoImplicit false

/-- A frame of `@main` (function 2, block 0) of `fn_call_ptr_local.ll` at `pc`. -/
def mainAt (pc : Nat) : MState CallTarget CallFrame Ret :=
  .exec (.fn { fn := 2, blk := 0, pc := pc, env := #[] }) []

theorem kind_store : stepKind localM (mainAt 1) = .mem := by decide +kernel

theorem kind_load : stepKind localM (mainAt 3) = .mem := by decide +kernel

/-- The kinds of `@main`'s six steps: only the `store` and the `load` are `.mem`. -/
theorem kind_main : (List.range 6).map (fun pc => stepKind localM (mainAt pc)) =
    [.alloc, .mem, .call, .mem, .ops, .call] := by
  decide +kernel

theorem not_mem_alloca : stepKind localM (mainAt 0) ≠ .mem := by decide +kernel
theorem not_mem_call : stepKind localM (mainAt 2) ≠ .mem := by decide +kernel
theorem not_mem_add : stepKind localM (mainAt 4) ≠ .mem := by decide +kernel
theorem not_mem_ret : stepKind localM (mainAt 5) ≠ .mem := by decide +kernel

theorem not_mem_callState (c : CallTarget) (st : List CallFrame) :
    stepKind localM (.call c st) ≠ .mem := by
  simp [stepKind]

/-- A frame of `@main` (function 0, block 0) of `memcpy.ll` at `pc`. -/
def cpyAt (pc : Nat) : MState CallTarget CallFrame Ret :=
  .exec (.fn { fn := 0, blk := 0, pc := pc, env := #[] }) []

/-- The instruction of `memcpy.ll`'s `@main` at `pc`, by `fnStep`'s lookups. -/
def cpyInst (pc : Nat) : Option Inst := do
  let fn ← memcpyM.funcs[0]?
  let b ← fn.blocks[0]?
  b.insts[pc]?

/-- The same call with callee `c` (other instructions unchanged). -/
def withCallee (c : Callee) : Inst → Inst
  | .call k => .call { k with callee := c }
  | i => i

theorem kind_memcpy : stepKind memcpyM (cpyAt 4) = .mem := by decide +kernel

theorem memIntr_memcpy : ∃ i, cpyInst 4 = some i ∧ IsMemIntr i := ⟨_, rfl, Or.inl rfl⟩

/-- The kinds of `memcpy.ll`'s `@main`: `.mem` at the `store`, the `memcpy` call and the `load`. -/
theorem kind_cpy_main : (List.range 9).map (fun pc => stepKind memcpyM (cpyAt pc)) =
    [.alloc, .alloc, .ops, .mem, .mem, .ops, .mem, .ops, .call] := by
  decide +kernel

theorem mut_lifetime :
    (cpyInst 4).map (instKind ∘ withCallee (.intrinsic .lifetimeStart)) = some .triv := by
  decide +kernel
theorem mut_defined : (cpyInst 4).map (instKind ∘ withCallee (.defined 0)) = some .call := by
  decide +kernel
theorem mut_external : (cpyInst 4).map (instKind ∘ withCallee (.external 0)) = some .call := by
  decide +kernel
theorem mut_memset : (cpyInst 4).map (instKind ∘ withCallee (.intrinsic .memset)) = some .mem := by
  decide +kernel

end Equiv.Whole.UBFreeOracleIndepAStepMemExamples
