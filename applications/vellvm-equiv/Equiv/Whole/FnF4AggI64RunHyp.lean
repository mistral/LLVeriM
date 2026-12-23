import Equiv.Whole.FnF4AggI64Examples
import Equiv.Whole.FnF4AggI64RunHypProof

/-!
# Rule 6, tier (i): the headline at a memory-using callee

**Status: proved, with the 3 standard axioms.** `runHyp_h0_7` is
`FnF4AggI64RunHypProof.runHyp`, all of whose clauses are proved over the per-position invariant
`FnF4AggI64RunHypInv.H0Inv` (`reach_ipos`). The program is
`data/fn-call/fn_call_agg14.ll` (`FnF4AggI64Examples`). Its callee `@h0(i64 %a0) -> {i64}` uses
memory: two `alloca`s, `malloc(8)`, `llvm.memcpy` from the constant `@g1`, a store and a load
through a `getelementptr` into the `malloc`ed block, and `free`.

* `argsRelEntry_h0_7`: the arguments `(i64 7)` are related at every entry map.
* `runHyp_h0_7`: the run hypothesis `RunHypF4Call` holds for `@h0(i64 7)`: no reachable position
  of the callee does a bad access, a write to a constant global, an unbounded `malloc`, a bad
  `puts` byte, a bad intrinsic access or a bad `free`.
* `agree_h0_7`: the headline `equiv_F4_call_agg` at this instance: LLVM2Lean's call `@h0(i64 7)`
  agrees with Vellvm's `{i64 -15}` (`obs_h0_7`) at every `LibOk` oracle.
-/

namespace Equiv.Whole.FnF4AggI64RunHyp

open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Semantics.DynamicValues Vellvm.Numeric
open Equiv.Whole Equiv.Whole.FnF4
open Equiv.Whole.FnF4AggI64Examples
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

/-- The arguments `(i64 7)` are related at every entry map. -/
theorem argsRelEntry_h0_7 : ∃ fn, i64M.funcs[0]? = some fn ∧
    ArgsRelEntry i64P i64M argsV7 fn.ty.params argsL7 := by
  obtain ⟨fn, h, -, -, hr⟩ := scalarParamsCall_i64_h0
  exact ⟨fn, h, fun _ μ0 _ _ => hr μ0.ι⟩

/-- **The run hypothesis** for `@h0(i64 7)`.
LLVM2Lean 0.4.1 with FVM 0.6.0. -/
theorem runHyp_h0_7 : RunHypF4Call i64P s64 "h0" argsV7 :=
  Equiv.Whole.FnF4AggI64RunHypProof.runHyp

/-- **Instance**: LLVM2Lean's call `@h0(i64 7)` agrees with Vellvm's `{i64 -15}` at every `LibOk`
oracle (`equiv_F4_call_agg` with the premises above).
LLVM2Lean 0.4.1 with FVM 0.6.0. -/
theorem agree_h0_7 (o : FVM.Orc) (ho : LibOk i64M "" o) :
    ∃ μ0, EntryMap i64P i64M o μ0 ∧ Agree (CallRet μ0 s64) (.fin {} (.ret (vS (-15))))
      (ObsL (LLVM2Lean.IR.runAt {} i64M 0 argsL7 o)) := by
  obtain ⟨fn, hfn, hsc, hdt, -⟩ := scalarParamsCall_i64_h0
  obtain ⟨fn', hfn', hA⟩ := argsRelEntry_h0_7
  rw [hfn] at hfn'; cases hfn'
  obtain ⟨g, hg, oV, hV, hL⟩ := equiv_F4_call_agg i64P i64M inF4_i64 scalarParams_i64 corrP_i64
    "h0" 0 fn fnIdx_i64_h0 hfn hsc s64 hdt argsV7 argsL7 hA runHyp_h0_7
  rw [fnIdx_i64_h0] at hg; cases hg
  cases ObsV.unique hV obs_h0_7
  exact hL o ho

end Equiv.Whole.FnF4AggI64RunHyp
