import Equiv.Whole.CallDefF6Wire
import Equiv.Whole.CallStepF6Examples

/-!
# Rule 6 for `CallDefF6`

Examples and mutations for the facts of `CallDefF6` and for `callDef6`'s hypotheses.

* **`def_not_decl6`**: `dangle_stack.ll` calls its definition `@f`, which it does not declare.
  The mutation `dangle_load_malloc_decl` shows that the premise `f ∈ defNamesD` is needed:
  `dangle_load.ll` (F6) declares `@malloc`.
* **`argShape6`**: an `i32` argument, a poison pointer and an aggregate each satisfy one
  disjunct. The mutation `ptrVec_not_shape` shows that the premise `tyD5 dt` is needed: the poison
  of `<2 x ptr>` is related by `ValRel` and has the required `PtrShape` (vacuous off `ptr`), but it
  satisfies no disjunct, and `tyD5` rejects its type.
* **`callDef6`**: all four of its hypotheses (`CorrWith`, `InF6`, `CalleeEntry6`,
  `CallDefF6Ret.CallDef6Resume`) hold together on `dangle_stack.ll`, whose call of `@f` takes the
  `CallDef6` branch (`CallStepF6Examples.dangle_stack_callee_def`). Parts (a) and (c) are proved
  (`calleeEntry6`, `callDef6Resume`), and `dangle_stack_callDef6` applies `callDef6_closed` there.
-/

namespace Equiv.Whole.CallDefF6Examples

open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Semantics.DynamicValues
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite LLVM2Lean.IR

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
open Equiv.Whole.CallDefF6 Equiv.Whole.F6Corpus Equiv.Whole.CallStepF6Examples

/-! ## `def_not_decl6` -/

/-- **Instance of `def_not_decl6`**: `dangle_stack.ll`'s callee `@f` is not declared. -/
theorem dangle_stack_f_not_decl :
    Equiv.FragX.nm "f" ∉ Equiv.Corr.declNamesD (Equiv.Corr.lower dangle_stackP) :=
  fun hl => def_not_decl6 inF6_dangle_stack dangle_stack_callee_def hl

/-- **Mutation of `def_not_decl6`**: without `f ∈ defNamesD` the conclusion fails. `dangle_load.ll`
(F6) declares `@malloc`, which it does not define. -/
theorem dangle_load_malloc_decl :
    Equiv.Fragment.InF6 dangle_loadP ∧
    Equiv.FragX.nm "malloc" ∈ Equiv.Corr.declNamesD (Equiv.Corr.lower dangle_loadP) ∧
    Equiv.FragX.nm "malloc" ∉ Equiv.Corr.defNamesD (Equiv.Corr.lower dangle_loadP) :=
  ⟨inF6_dangle_load, by decide +kernel, by decide +kernel⟩

/-! ## `argShape6` -/

/-- The conclusion of `argShape6`. -/
abbrev Shape (s : St) (w : Val) : Prop :=
  (((∃ n x, w = .int n x) ∨ ∃ q, w = .ptr (.val q) ∧ (s.mem.meta? q.blk).isSome = true) ∨
    w = .ptr .poison) ∨ Equiv.Sim.L.Val.ptrFreeTop w = true

/-- **Instance of `argShape6`, an integer**: `i32 7`. -/
example (s : St) : Shape s (.int 32 (.val (Equiv.Bridge.Int.toBV 32
    (Vellvm.Numeric.Integers.repr 32 (Z.ofInt 7))))) :=
  argShape6 (ι := Equiv.Bridge.PtrMap.empty) (dt := .DTYPE_Base (.DTYPE_I 32)) (by decide)
    (.int 32 _) nofun

/-- **Instance of `argShape6`, a poison pointer**: `ptr poison`. -/
example (s : St) : Shape s (.ptr .poison) :=
  argShape6 (ι := Equiv.Bridge.PtrMap.empty) (dt := .DTYPE_Base .DTYPE_Pointer)
    (dv := .DVALUE_Base .DVALUE_Poison) (by decide) (by decide) (fun _ => .inl rfl)

/-- **Instance of `argShape6`, an aggregate**: `{ i32, i1 } poison`, which has no pointer at the
top level. -/
example (s : St) : Shape s (.agg [.int 32 .poison, .int 1 .poison]) :=
  argShape6 (ι := Equiv.Bridge.PtrMap.empty)
    (dt := .DTYPE_Struct false [.DTYPE_Base (.DTYPE_I 32), .DTYPE_Base (.DTYPE_I 1)])
    (dv := .DVALUE_Base .DVALUE_Poison) (by decide) (by decide) nofun

/-- **Mutation of `argShape6`**: without `tyD5 dt` the conclusion fails. The poison of `<2 x ptr>`
(a vector of pointers, F6 excludes it) is related by `ValRel`, has `PtrShape` (the type is not
`ptr`), and satisfies no disjunct of the conclusion. -/
theorem ptrVec_not_shape (s : St) :
    Equiv.Corr.tyD5 (.DTYPE_Array true 2 (.DTYPE_Base .DTYPE_Pointer)) = false ∧
    Equiv.Bridge.ValRel Equiv.Bridge.PtrMap.empty (.DTYPE_Array true 2 (.DTYPE_Base .DTYPE_Pointer))
      (.DVALUE_Base .DVALUE_Poison) (.vec [.ptr .poison, .ptr .poison]) ∧
    Equiv.Sim.CallF3.PtrShape s (.DTYPE_Array true 2 (.DTYPE_Base .DTYPE_Pointer))
      (.vec [.ptr .poison, .ptr .poison]) ∧
    ¬ Shape s (.vec [.ptr .poison, .ptr .poison]) := by
  refine ⟨by decide, by decide, nofun, ?_⟩
  simp [Shape, Equiv.Sim.L.Val.ptrFreeTop]

/-! ## `callDef6`'s hypotheses -/

/-- **`callDef6`'s four hypotheses hold on `dangle_stack.ll`**: its lowering corresponds to its
LLVM2Lean module (`CorrWith`), it is in F6, and parts (a) (`CalleeEntry6`) and (c)
(`CallDef6Resume`) are proved. Its call of `@f` is a call of a definition (`dangle_stack_callee_def`),
so `callStep6` takes `callDef6`'s branch there. -/
theorem dangle_stack_callDef6_hyps :
    (∃ ws, Equiv.Corr.CorrWith ws (Equiv.Corr.lower dangle_stackP) dangle_stackM) ∧
    Equiv.Fragment.InF6 dangle_stackP ∧ Equiv.Whole.CalleeEntryF6.CalleeEntry6 ∧
    Equiv.Whole.CallDefF6Ret.CallDef6Resume ∧
    Equiv.FragX.nm "f" ∈ Equiv.Corr.defNamesD (Equiv.Corr.lower dangle_stackP) :=
  ⟨corrP_dangle_stack.1, inF6_dangle_stack, Equiv.Whole.CalleeEntryF6.calleeEntry6,
    Equiv.Whole.CallDefF6Ret.callDef6Resume, dangle_stack_callee_def⟩

/-- **`callDef6_closed` at `dangle_stack.ll`**: for every function table, global environment and oracle,
`CallDef6` holds for the program at the witnesses of its correspondence. -/
theorem dangle_stack_callDef6 :
    ∀ F genv o, ∃ ws, CallStepF6.CallDef6 dangle_stackP ws dangle_stackM F genv o := fun F genv o =>
  let ⟨ws, hC⟩ := corrP_dangle_stack.1
  ⟨ws, callDef6_closed dangle_stackP ws dangle_stackM F genv o hC inF6_dangle_stack⟩

end Equiv.Whole.CallDefF6Examples
