import Equiv.Whole.WalkStepF6
import Equiv.Sim.MemIntrF6Copy
import Equiv.Sim.MemIntrF6Set

/-!
# F6's memory-intrinsic code step (`WalkStepF6.MemIntrStep6`)

`MemIntrStep6` is `WalkStep6` at a head that calls `llvm.memcpy.*`, `llvm.memmove.*` or
`llvm.memset.*` (`memIntrName6`). `memIntrStep6` (declared in `Whole/MemIntrLib6.lean`, in this
namespace: its proof uses `MemIntrBad6`, which imports this file) proves it under the class-lemma convention of
`TermStepF6.termStep6`/`PtrOpStepF6.ptrOpStep6`: `CorrP`, `CorrWith`, `InF6`
and `RunHypF6` outside the `Prop`, plus one named operand-read hypothesis.

## Route

The twin of `WalkLibF4.walk_step4_lib'` restricted to `memIntrName6` heads
(`walkStep6On_of_sim` covers only non-call heads, so the lib-call walk glue is here):

* `Mid6`'s `CodeRel` relates the head by `InstRel.call`; `CallStepF6.callOkD5_of_inF6` gives the
  memory-intrinsic call shape (`memIntrCallOk`).
* The per-instruction steps are `Sim.MemIntrF6Copy.memcpy_step6`/`memmove_step6` (no `hsrc`
  premise: `MemF6` has no `nofrag`, its lock is per byte) and `Sim.MemIntrF6Set.memset_step6`/
  `memset_poison_step6`. They keep `MemF6`, `LocalsLive4` and `GlobalsLive4`, at the same `μ`.
* The null-pointer and length-`0` cases are F4's (`MemIntrSim4Dispatch.memIntr_sim4_CX`'s split);
  an access through a pointer with no allocation id is `F6.BadWild`, excluded by `RunHypF6`'s
  `NoWildAccess`; one through a dead allocation is `F6.BadDangling`, excluded by `NoDanglingObs`.
* The accessed operands are live (`LivePtr4`) by the named hypothesis `LivePtr4AccessMemF6`,
  stated as `RelF6.livePtr4_access_memF6`. The
  consumer discharges it as `fun hL hM hD _ ho _ _ he hv hex =>
  RelF6.livePtr4_access_memF6 hL hM hD ho he hv hex`.
* The walk: `VSteps6` over the call (no `Rq6` request at these heads, so `OracleFrom6` moves by
  `F6Oracle.oracleFrom6_step`), `LogExt` (no allocation), `SegAt`, and `Mid6` at the next position
  with `InvF6` (`StackKept`/`FixedKept`/`CalleeKeep6`/`BlockSane4` from the unchanged block records,
  `Sim.MemIntrF6Copy.keep_copy`); the keep is `GlueF6Step.CodeKeep6`.

## Premises (each one's discharger)

| premise | statement | discharged by |
|---------|-----------|---------------|
| `hc`, `hC`, `hp`, `hrun` | `CorrP p m`, `CorrWith ws (lower p) m`, `InF6 p`, `RunHypF6 p` | `GlueF6.equiv_F6_of_parts` (`StepParts6`'s context) |
| `hlive` | `LivePtr4AccessMemF6` (one operand-read fact) | `RelF6.livePtr4_access_memF6` |

Rule 6: `WalkStepF6`'s `memcpyI` is a head of this class (`intr_memcpy`, `memIntr_memcpy`) and
`malloc` is not (`memIntr_not_malloc`); `Sim.MemIntrF6CopyExamples`/`MemIntrF6SetExamples` have the
per-instruction instances and mutations. `hlive` is `livePtr4_access_memF6`'s statement verbatim (its
binders and premises in the same order), so the discharge is `fun hL hM hD _ ho _ _ he hv hex =>
RelF6.livePtr4_access_memF6 hL hM hD ho he hv hex`.

This file holds the named hypothesis `LivePtr4AccessMemF6` only. `MemIntrF6.memIntrStep6` is in
`Whole/MemIntrLib6.lean`, as `WalkLibF6.memIntrStep6_of_lib` applied to
`MemIntrLib6.memIntr_libStep6`; its consumers import `Equiv.Whole.MemIntrLib6`.

Axioms: `LivePtr4AccessMemF6` is a definition; this file has no theorem.
-/

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
open Vellvm.Semantics.TopLevel Vellvm.Syntax.TypToDtyp
open Equiv.Sim.VInstr Equiv.Sim.Instr LLVM2Lean.IR FVM Equiv.Whole.Glue Equiv.Whole.GlueF1
open Equiv.Bridge (MemMap)
open Equiv.Corr (CorrP CorrWith FnWit VDef VBlock)
open Equiv.Whole.RunHypF3 (VPos SegAt FTab)
open Equiv.Whole.RelF6 (MemF6 InvF6 MidBlockF6 LiveF6)
open Equiv.Whole.F6 (Reach6 VSteps6 VStep6 Rq6 OracleFrom6 RunHypF6)
open Equiv.Sim.LocalsLive4 (LivePtr4)
open Equiv.Whole.WalkStepF6 (MemIntrStep6)

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

namespace Equiv.Whole.MemIntrF6

/-! ## The named hypothesis -/

/-- **Named hypothesis: an accessed pointer operand is live** (one operand-read fact). At a position
`x` with `LiveF6`, `MemF6` and no dangling access (`¬ F6.BadDangling`), a local `i` (other than
`argv`, `ex`) that an access operand of the head names (`F6.headAccessOps`: a memory intrinsic's
pointer operands) and that holds the pointer `q` gives `LivePtr4 μ mem q`. This is word for word the
statement of `RelF6.livePtr4_access_memF6`, which discharges it. -/
def LivePtr4AccessMemF6 : Prop :=
  ∀ {μ : MemMap} {ex : Option local_id} {x : VPos} {ρ : Env} {mem : Mem} {F : FTab},
    LiveF6 μ ex x ρ mem → MemF6 μ x.st.1 mem → ¬ F6.BadDangling F x →
    ∀ {o : dtyp × exp dtyp}, o ∈ F6.headAccessOps x →
    ∀ {i : local_id} {q : Equiv.Bridge.VPtr}, o.2 = EXP_Ident (ID_Local i) →
      Maps.lookup i (locals x.st) = some (DVALUE_Base (DVALUE_Pointer q)) → ex ≠ some i →
      LivePtr4 μ mem q

end Equiv.Whole.MemIntrF6
