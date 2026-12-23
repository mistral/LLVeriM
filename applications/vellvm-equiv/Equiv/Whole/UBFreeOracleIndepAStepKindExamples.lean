import Equiv.Whole.UBFreeOracleIndepAStepKind
import Equiv.Whole.FnF4PtrLocalExamples
import Equiv.Whole.FreeF4Examples

/-!
# `UBFreeOracleIndepAStepKind`: `stepKind` on corpus programs

These are kernel-decided instances that pin the classifier table of `UBFreeOracleIndepAStepKind` to
real machine states.

* `fn_call_ptr_local.ll` (`localM`), `@main` (function 2), block 0, one instruction at a time
  (`main_kinds`):
  - `alloca` is `.alloc`;
  - `store`/`load` are `.mem`;
  - `call @wr9` (a defined callee) is `.call`;
  - `add` is `.ops`;
  - the `ret` terminator is `.call` (`leave`).
* `@wr9` (function 0) has the shape store, load, ret, so `wr9_kinds` gives `.mem, .mem, .call`.
* `free_start.ll` (`fsM`):
  - an acting environment frame for `malloc`/`free` is `.alloc` (`env_malloc`, `env_free`);
  - the same frames in exit processing are `.call` (`env_exit`).
* The machine states not at a frame (`states`):
  - `.call` (`init`) is `.call`;
  - `.ret r (fr :: st)` (resume) is `.call`;
  - `.ret r []` (halt) is `.triv`;
  - a frame of a function the module lacks is `.triv`.

The `ret` terminator (with `.ops`'s `keeps_opdEval_vOwned` for its operand) belongs to
`UBFreeOracleIndepAStepCall`, and `unreachable` belongs to `UBFreeOracleIndepAStepOps`.

Standard axioms only; no `sorry`, no `native_decide`.
-/

namespace Equiv.Whole.UBFreeOracleIndepAStepKindExamples
open LLVM2Lean FVM LLVM2Lean.IR Equiv.Whole Equiv.Whole.UBFreeOracleIndepAStepKind
set_option autoImplicit false

/-- A function frame of function `f` at block 0, position `pc`, with no live stack. -/
def fnAt (f pc : Nat) : MState CallTarget CallFrame Ret :=
  .exec (CallFrame.fn { fn := f, blk := 0, pc := pc, env := default }) []

/-- `@main` of `fn_call_ptr_local.ll`: `alloca`, `store`, `call @wr9`, `load`, `add`, `ret`. -/
theorem main_kinds :
    (List.range 6).map (fun pc => stepKind FnF4PtrLocalExamples.localM (fnAt 2 pc)) =
      [.alloc, .mem, .call, .mem, .ops, .call] := by decide +kernel

/-- `@wr9`: `store`, `load`, `ret`. -/
theorem wr9_kinds :
    (List.range 3).map (fun pc => stepKind FnF4PtrLocalExamples.localM (fnAt 0 pc)) =
      [.mem, .mem, .call] := by decide +kernel

/-- `free_start.ll` declares `malloc` (declaration 0) and `free` (declaration 1). -/
theorem decl_names :
    (FreeF4Examples.fsM.decls.toList.map (·.name)).take 2 = ["malloc", "free"] := by decide +kernel

/-- An acting environment frame for `malloc` is `.alloc`. -/
theorem env_malloc :
    stepKind FreeF4Examples.fsM (.exec (CallFrame.env { decl := 0, args := [] }) []) = .alloc := by
  decide +kernel

/-- An acting environment frame for `free` is `.alloc`. -/
theorem env_free :
    stepKind FreeF4Examples.fsM (.exec (CallFrame.env { decl := 1, args := [] }) []) = .alloc := by
  decide +kernel

/-- In exit processing, the same frame is `.call`. -/
theorem env_exit (x : EnvExit) :
    stepKind FreeF4Examples.fsM
      (.exec (CallFrame.env { decl := 1, args := [], exit := some x }) []) = .call := rfl

/-- The states not at a frame, and a frame of a missing function. -/
theorem states (c : CallTarget) (r : Ret) (fr : CallFrame) (st : List CallFrame) :
    stepKind FnF4PtrLocalExamples.localM (.call c st) = .call ∧
    stepKind FnF4PtrLocalExamples.localM (.ret r (fr :: st)) = .call ∧
    stepKind FnF4PtrLocalExamples.localM (.ret r []) = .triv ∧
    stepKind FnF4PtrLocalExamples.localM (fnAt 7 0) = .triv := by
  refine ⟨rfl, rfl, rfl, ?_⟩; decide +kernel

end Equiv.Whole.UBFreeOracleIndepAStepKindExamples
