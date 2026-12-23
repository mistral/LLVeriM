import Equiv.Sim.LdStW6Load
import Equiv.Sim.StoreW6Proof
import Equiv.Ops.PtrFragCanonRangeWildExamples

/-!
# The `load` and `store` step fields at full F6

The load/store fields of `GlueF6Full.StepParts6F` at `wild := true` belong to the
`stepParts6F_of_F6` premise inventory. Each is the class simulation at `CodeStep6 … true`
passed through `WalkOkF6.walkStep6On_of_simW`, the same pattern as
`PtrOpI2PSimF6.ptrOpStep6W` and, at `false`, as `InstrF6Mem.loadStep6`/`storeStep6`.

| Name | Kind | Content |
|---|---|---|
| `storeStep6W` | theorem | `WalkStepF6.StoreStep6 … true`, from `StoreW6Proof.storeSim6W` (`StoreW6Stmt`) |
| `loadStep6W` | theorem | `WalkStepF6.LoadStep6 … true`, from `LdStW6.loadSim6W` (`LoadW6Stmt`) |
| `storeStep6W_X` | theorem | `StoreStep6 … true (Rq := Rq) (Ad := Ad) (Bx := Bx)` under `RunHypF6X Adm p`, `RqStd Rq`, `[AdCarry Ad E New]` |
| `loadStep6W_X` | theorem | `LoadStep6 … true (Rq := Rq) (Ad := Ad) (Bx := Bx)`, the same plus `LoadFragHead E p F` (head-local) |

## Premises

Each theorem takes its simulation's premises (`StoreW6Stmt`: `CorrWith`, `CorrP`, `InF6`,
`RunHypF6`, `ArgvSealedOpd`; `LoadW6Stmt`: the same with `ArgvSealedMem` for `ArgvSealedOpd`) and
`walkStep6On_of_simW`'s two at `true`: `MemPtrsCode6 p F true` and `StoreNoBVR6 … true`. These two
are what `ptrOpStep6W` takes, and what `loadStep6`/`storeStep6` take at `false`. No new named
premise, and no statement of `LoadW6Stmt`/`StoreW6Stmt` changes. Neither `WalkStep6On`'s shape nor
`walkStep6On_of_simW` asks for anything the simulations do not give: the only side condition is
`libIntr? i = none`, which holds for every class other than `call` (`libIntr_none_of_cls`).

Producers of the two at `true`: `MemPtrsCodeF6W.memPtrsCode6_of_runHypF6W` and
`StoreNoBVF6W.storeNoBVR6_true_of_inF6`.

## Rule 6

The class predicates are not vacuous: `cls6 (INSTR_Load …) = .load` and `cls6 (INSTR_Store …) =
.store` (`LdStW6`'s examples, restated below). `wild := true` carries weight in `StoreStep6 … true`
through `Mid6 … true` (`MemF6 … true`). On a concrete memory after `store ptr (inttoptr 16), q`
(`PtrFragCanonRangeWildExamples.wildV`, Vellvm's 8 wildcard bytes against LLVM2Lean's `.bits` of
`.noprov 16`), the lock's three conjuncts hold at `wild := true` (`wild_lockW`), while
`PtrBytesOk` fails at `wild := false` (`not_ptrBytesOk_wild_false`). Both are restated below.
-/

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Syntax.RawIdMaps
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
set_option autoImplicit false

namespace Equiv.Sim.LdStStepW6

section
variable (p : Equiv.Fragment.Prog) (ws : List Equiv.Corr.FnWit) (m : LLVM2Lean.IR.Module)
  (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : FVM.Orc)

/-- **`StoreStep6 … true` at any `Rq`, `Ad` and `Bx`** (the form `GlueF6Full.StepParts6F`'s
`store` field takes at `Bx F`): `StoreW6Proof.storeSim6W_X` through
`WalkOkF6.walkStep6On_of_simW`, both at `RunHypF6X Adm p`, `RqStd Rq` and `[AdCarry Ad E New]`. -/
theorem storeStep6W_X (hC : Equiv.Corr.CorrWith ws (Equiv.Corr.lower p) m) (hc : Equiv.Corr.CorrP p m)
    (hp : Equiv.Fragment.InF6 p) {Adm : Prop} (hrun : Equiv.Whole.F6.RunHypF6X Adm p)
    (hAS : Equiv.Sim.InstrF6Mem.ArgvSealedOpd p F)
    {Rq : Equiv.Whole.RunHypF3.VPos → List Equiv.Whole.F6.Req6} (hRqN : Equiv.Whole.F6.RqStd Rq)
    {Ad : Equiv.Bridge.PtrMap → LLVM2Lean.IR.Mem → Prop} {E : N → Prop}
    {New : N → Z → LLVM2Lean.IR.BlockMeta → Prop} [Equiv.Whole.RelF6.AdCarry Ad E New]
    {Bx : Equiv.Whole.RunHypF3.VPos → Prop}
    (hMPS : Equiv.Whole.MemPtrsCodeF6.MemPtrsCode6 p F true)
    (hSBR : Equiv.Whole.MemPtrsCodeF6.StoreNoBVR6 p ws m F genv o true (Rq := Rq) (Ad := Ad)) :
    Equiv.Whole.WalkStepF6.StoreStep6 p ws m F genv o true (Rq := Rq) (Ad := Ad) (Bx := Bx) :=
  Equiv.Whole.WalkOkF6.walkStep6On_of_simW p ws m F genv o (Rq := Rq) (Ad := Ad) (Bx := Bx)
    hC hc hp hrun hMPS hSBR
    (fun _ h => Equiv.Whole.WalkOkF6.libIntr_none_of_cls h (by decide))
    (Equiv.Sim.StoreW6.storeSim6W_X p ws m F genv o hC hc hp hrun hAS hRqN (Rq := Rq) (Ad := Ad) (Bx := Bx))

/-- **`LoadStep6 … true` at any `Rq`, `Ad` and `Bx`** (the form `GlueF6Full.StepParts6F`'s
`load` field takes at `Bx F`): `LdStW6.loadSim6Wild_X` at
`wild := true` through `WalkOkF6.walkStep6On_of_simW`. The fragment premise is `LoadFragHead E`
(head-local; at the default, from `ArgvSealedMem` by `loadFragHead_of_argvSealedMem`). -/
theorem loadStep6W_X (hC : Equiv.Corr.CorrWith ws (Equiv.Corr.lower p) m) (hc : Equiv.Corr.CorrP p m)
    (hp : Equiv.Fragment.InF6 p) {Adm : Prop} (hrun : Equiv.Whole.F6.RunHypF6X Adm p)
    {Rq : Equiv.Whole.RunHypF3.VPos → List Equiv.Whole.F6.Req6} (hRqN : Equiv.Whole.F6.RqStd Rq)
    {Ad : Equiv.Bridge.PtrMap → LLVM2Lean.IR.Mem → Prop} {E : N → Prop}
    {New : N → Z → LLVM2Lean.IR.BlockMeta → Prop} [Equiv.Whole.RelF6.AdCarry Ad E New]
    (hFH : Equiv.Sim.InstrF6LoadArgv.LoadFragHead E p F)
    {Bx : Equiv.Whole.RunHypF3.VPos → Prop}
    (hMPS : Equiv.Whole.MemPtrsCodeF6.MemPtrsCode6 p F true)
    (hSBR : Equiv.Whole.MemPtrsCodeF6.StoreNoBVR6 p ws m F genv o true (Rq := Rq) (Ad := Ad)) :
    Equiv.Whole.WalkStepF6.LoadStep6 p ws m F genv o true (Rq := Rq) (Ad := Ad) (Bx := Bx) :=
  Equiv.Whole.WalkOkF6.walkStep6On_of_simW p ws m F genv o (Rq := Rq) (Ad := Ad) (Bx := Bx)
    hC hc hp hrun hMPS hSBR
    (fun _ h => Equiv.Whole.WalkOkF6.libIntr_none_of_cls h (by decide))
    (Equiv.Sim.LdStW6.loadSim6Wild_X p ws m F genv o true hC hc hp hrun hRqN hFH (Rq := Rq) (Ad := Ad) (Bx := Bx))

/-- **`StoreStep6 … true`** (the `store` field of `GlueF6Full.StepParts6F`): `storeSim6W` through
`WalkOkF6.walkStep6On_of_simW`. The premises are `StoreW6Stmt`'s and `walkStep6On_of_simW`'s
`MemPtrsCode6 … true`/`StoreNoBVR6 … true`, as in `InstrF6Mem.storeStep6` at `false` (less its
`SerFragFacing`, which `StoreW6Stmt` does not take). -/
theorem storeStep6W (hC : Equiv.Corr.CorrWith ws (Equiv.Corr.lower p) m) (hc : Equiv.Corr.CorrP p m)
    (hp : Equiv.Fragment.InF6 p) (hrun : Equiv.Whole.F6.RunHypF6 p)
    (hAS : Equiv.Sim.InstrF6Mem.ArgvSealedOpd p F)
    (hMPS : Equiv.Whole.MemPtrsCodeF6.MemPtrsCode6 p F true)
    (hSBR : Equiv.Whole.MemPtrsCodeF6.StoreNoBVR6 p ws m F genv o true) :
    Equiv.Whole.WalkStepF6.StoreStep6 p ws m F genv o true :=
  Equiv.Whole.WalkOkF6.walkStep6On_of_simW p ws m F genv o hC hc hp hrun hMPS hSBR
    (fun _ h => Equiv.Whole.WalkOkF6.libIntr_none_of_cls h (by decide))
    (Equiv.Sim.StoreW6.storeSim6W p ws m F genv o hC hc hp hrun hAS)

/-- **`LoadStep6 … true`** (the `load` field of `GlueF6Full.StepParts6F`): `loadSim6W` through
`WalkOkF6.walkStep6On_of_simW`. The premises are `LoadW6Stmt`'s and `walkStep6On_of_simW`'s
`MemPtrsCode6 … true`/`StoreNoBVR6 … true`, as in `InstrF6Mem.loadStep6` at `false`. -/
theorem loadStep6W (hC : Equiv.Corr.CorrWith ws (Equiv.Corr.lower p) m) (hc : Equiv.Corr.CorrP p m)
    (hp : Equiv.Fragment.InF6 p) (hrun : Equiv.Whole.F6.RunHypF6 p)
    (hASM : Equiv.Sim.InstrF6LoadArgv.ArgvSealedMem p F)
    (hMPS : Equiv.Whole.MemPtrsCodeF6.MemPtrsCode6 p F true)
    (hSBR : Equiv.Whole.MemPtrsCodeF6.StoreNoBVR6 p ws m F genv o true) :
    Equiv.Whole.WalkStepF6.LoadStep6 p ws m F genv o true :=
  Equiv.Whole.WalkOkF6.walkStep6On_of_simW p ws m F genv o hC hc hp hrun hMPS hSBR
    (fun _ h => Equiv.Whole.WalkOkF6.libIntr_none_of_cls h (by decide))
    (Equiv.Sim.LdStW6.loadSim6W p ws m F genv o hC hc hp hrun hASM)

end

/-! ## Rule 6 -/

namespace Examples

open Equiv.Bridge Equiv.Ops Equiv.Bridge.MemExamples Equiv.Ops.LoadExamples
open Equiv.Ops.PtrFragCanonRangeExamples Equiv.Ops.PtrFragCanonRangeWildExamples

/-- Instance: a `load` head is in `LoadStep6`'s class. -/
example (t : dtyp) (e : texp dtyp) (anns : List (annotation dtyp)) :
    Equiv.Whole.WalkStepF6.cls6 (INSTR_Load t e anns) = .load := rfl

/-- Instance: a `store` head is in `StoreStep6`'s class. -/
example (v e : texp dtyp) (anns : List (annotation dtyp)) :
    Equiv.Whole.WalkStepF6.cls6 (INSTR_Store v e anns) = .store := rfl

/-- Mutation: a `store` head is not in `LoadStep6`'s class. -/
example (v e : texp dtyp) (anns : List (annotation dtyp)) :
    Equiv.Whole.WalkStepF6.cls6 (INSTR_Store v e anns) ≠ .load := nofun

/-- `wild := true` carries weight. Instance: after a store of an `inttoptr` result, the lock's
three conjuncts hold at `wild := true` on a concrete pair of memories. -/
example :
    PtrBytesOk μP (final wildV) true ∧ FragsIn ptrLNoprov ∧
      PtrBytesFrag μP (final wildV) ptrLNoprov true :=
  wild_lockW

/-- Mutation: at `wild := false` the same Vellvm memory fails `PtrBytesOk`. -/
example : ¬ PtrBytesOk μP (final wildV) := not_ptrBytesOk_wild_false

end Examples

end Equiv.Sim.LdStStepW6
