import Equiv.Whole.OpStepF6

/-!
# The `op` and `alloca` classes at `wild := true`

`OpSimF6.opSim6'`/`allocaSim6'` (and `WalkOkF6.opSim6`/
`allocaSim6`, `OpStepF6`) give `CodeStep6 … P` at the default `wild := false`. `CodeStep6` is
not monotone in `wild`: at `true` its premise `InvF6 … true` admits a wildcard leaf `(a, none)` and
`noprov` locals (`RelF6.LeafProv6 true`, `RelF6.NoprovOk6 true = True`), and its conclusion asks
`LocalsLive6 … true` (`WalkOkF6.LivePtr6 … true`). So the full-F6 class lemmas are separate
statements, given here, and `WalkOkF6.walkStep6On_of_simW` turns each into its class hypothesis
`OpStep6 … true` / `AllocaStep6 … true`.

## Statements

| name | kind | content |
|------|------|---------|
| `GepSimW6` | named premise (`Prop`) | `CodeStep6 … true` at a `getelementptr` head (`OpSimF6.OpHead6 IsGep6`) |
| `opSim6W` | theorem | `CodeStep6 … true` at `cls6 = op`, from `GepSimW6` |
| `allocaSim6W` | theorem | `CodeStep6 … true` at `cls6 = alloca` |
| `opStep6W` | theorem | `OpStep6 … true`, by `walkStep6On_of_simW` from `opSim6W` |
| `allocaStep6W` | theorem | `AllocaStep6 … true`, by `walkStep6On_of_simW` from `allocaSim6W` |
| `allocaStep6W_rq` | theorem | `AllocaStep6 … true` at any `Rq`/`Ad`/`Bx`, from `AllocaSimGlueF6.alloca_sim6'_at` |

The premises of `opSim6W`/`allocaSim6W` are exactly `opSim6'`/`allocaSim6'`'s (`CorrWith`, `CorrP`,
`InF6`, `RunHypF6`), plus `GepSimW6` for `opSim6W`. The step lemmas add `walkStep6On_of_simW`'s
`MemPtrsCode6 p F true` and `StoreNoBVR6 … true`; `MemPtrsCode6 … true` is discharged separately.

**Why gep is a named premise.** A `getelementptr` on a wildcard or stamped `noprov` base is a fourth
`GepF6.AddrCase6` case. It is taken as `GepSimW6` and is not restated here. Every other `op` head
(integer and pointer-free operations, `select`, `extractvalue`, `insertvalue`, floating point) and
`alloca` are proved here.

**Proofs.** `opSim6W` is `OpSimF6.opSim6_of_gep` (`opSim6'`'s dispatch, generalised over `wild`
and over its gep arm) at `true`, with the gep arm `GepSimW6`. The other helpers (`OpSimF6.op_sim6_ptrFree`, `select_sim6`, `extract_sim6`,
`insert_sim6`, `fop_sim6` and `AllocaSimGlueF6.alloca_sim6'`) are generalised in place over
`{wild : Bool}`, so their `false` instances are unchanged at their call sites. At
`true` the changes are in the locals invariant only: a wildcard operand leaf is `LivePtr6 … true`
(`NullOrWild6`), and `NoprovOk6 true` is `True`.

The operand lemma at `true` is `AddrOpdF6W.addr_opd6W`, used
by `OpAggF6.opd_leaf6` and `OpSimF6.opd_sim6`.

Status: proved, no `sorry`. The only open input is the named premise `GepSimW6`.
-/

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
open LLVM2Lean.IR FVM
open Equiv.Corr (CorrWith FnWit)
open Equiv.Whole.WalkStepF6 (OpStep6 AllocaStep6 cls6)
open Equiv.Whole.WalkOkF6 (CodeStep6 walkStep6On_of_simW libIntr_none_of_cls)

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

namespace Equiv.Whole.OpStepWildF6

section Classes
variable (p : Equiv.Fragment.Prog) (ws : List FnWit) (m : Module)
  (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc)

/-- **Named premise: `getelementptr` at `wild := true`**: the
per-instruction simulation of a gep head (`OpSimF6.OpHead6 OpSimF6.IsGep6`, `OpSimF6.gep_sim6`'s
class) at the full-F6 invariant, where the base may be a wildcard `(a, none)` facing a stamped
`noprov` (`GepF6.AddrCase6`'s fourth case). Open. -/
def GepSimW6 : Prop :=
  CodeStep6 p ws m F genv o (Equiv.Whole.OpSimF6.OpHead6 Equiv.Whole.OpSimF6.IsGep6) true

/-- **The per-instruction simulation of an operation at `wild := true`** (`cls6 = op`):
`OpSimF6.opSim6'` at the full-F6 locals invariant, with the gep arm as `GepSimW6`. -/
theorem opSim6W (hC : CorrWith ws (Equiv.Corr.lower p) m) (hP : Equiv.Corr.CorrP p m)
    (hF6 : Equiv.Fragment.InF6 p) (hrun : Equiv.Whole.F6.RunHypF6 p)
    (hGep : GepSimW6 p ws m F genv o) :
    CodeStep6 p ws m F genv o (fun i => cls6 i.1.2 = .op) true :=
  Equiv.Whole.OpSimF6.opSim6_of_gep p ws m F genv o hC hP hF6 hrun hGep

/-- **The per-instruction simulation of an `alloca` at `wild := true`** (`cls6 = alloca`):
`AllocaSimGlueF6.alloca_sim6'` at the full-F6 locals invariant. -/
theorem allocaSim6W (hC : CorrWith ws (Equiv.Corr.lower p) m) (hP : Equiv.Corr.CorrP p m)
    (hF6 : Equiv.Fragment.InF6 p) (hrun : Equiv.Whole.F6.RunHypF6 p) :
    CodeStep6 p ws m F genv o (fun i => cls6 i.1.2 = .alloca) true :=
  Equiv.Whole.AllocaSimGlueF6.alloca_sim6' p ws m F genv o hC hP hF6 hrun

/-- **`OpStep6 … true`** (`WalkStepF6`'s named hypothesis at full F6) from `opSim6W`, through
`walkStep6On_of_simW`. -/
theorem opStep6W (hC : CorrWith ws (Equiv.Corr.lower p) m) (hP : Equiv.Corr.CorrP p m)
    (hF6 : Equiv.Fragment.InF6 p) (hrun : Equiv.Whole.F6.RunHypF6 p)
    (hMPS : Equiv.Whole.MemPtrsCodeF6.MemPtrsCode6 p F true)
    (hSBR : Equiv.Whole.MemPtrsCodeF6.StoreNoBVR6 p ws m F genv o true)
    (hGep : GepSimW6 p ws m F genv o) :
    OpStep6 p ws m F genv o true :=
  walkStep6On_of_simW p ws m F genv o hC hP hF6 hrun hMPS hSBR
    (fun _ h => libIntr_none_of_cls h (by decide)) (opSim6W p ws m F genv o hC hP hF6 hrun hGep)

/-- **`OpStep6 … true` at any `Rq`, `Ad` and `Bx`**:
`OpSimF6.opSim6_of_gep_rq` through `walkStep6On_of_simW`, with `hrun : RunHypF6X Adm` and the gep arm
`hGep` at the same `Rq`/`Ad`/`Bx` (`GepSimWildF6.gepSimW6_of_F6_rq` gives it). `opStep6W` is it at
`Rq6`, `AddrAgreeNoArgv` and `Bad6`, through `GepSimW6`. -/
theorem opStep6W_rq (hC : CorrWith ws (Equiv.Corr.lower p) m) (hP : Equiv.Corr.CorrP p m)
    (hF6 : Equiv.Fragment.InF6 p) {Adm : Prop} (hrun : Equiv.Whole.F6.RunHypF6X Adm p)
    {Rq : Equiv.Whole.RunHypF3.VPos → List Equiv.Whole.F6.Req6} (hRqN : Equiv.Whole.F6.RqStd Rq)
    {Ad : Equiv.Bridge.PtrMap → Mem → Prop} {Bx : Equiv.Whole.RunHypF3.VPos → Prop}
    (hMPS : Equiv.Whole.MemPtrsCodeF6.MemPtrsCode6 p F true)
    (hSBR : Equiv.Whole.MemPtrsCodeF6.StoreNoBVR6 p ws m F genv o true (Rq := Rq) (Ad := Ad))
    (hGep : CodeStep6 p ws m F genv o (Equiv.Whole.OpSimF6.OpHead6 Equiv.Whole.OpSimF6.IsGep6) true Rq Ad Bx) :
    OpStep6 p ws m F genv o true Rq Ad Bx :=
  walkStep6On_of_simW p ws m F genv o hC hP hF6 hrun hMPS hSBR
    (fun _ h => libIntr_none_of_cls h (by decide))
    (Equiv.Whole.OpSimF6.opSim6_of_gep_rq p ws m F genv o hC hP hF6 hrun hRqN hGep)

/-- **`AllocaStep6 … true`** (`WalkStepF6`'s named hypothesis at full F6) from `allocaSim6W`,
through `walkStep6On_of_simW`. -/
theorem allocaStep6W (hC : CorrWith ws (Equiv.Corr.lower p) m) (hP : Equiv.Corr.CorrP p m)
    (hF6 : Equiv.Fragment.InF6 p) (hrun : Equiv.Whole.F6.RunHypF6 p)
    (hMPS : Equiv.Whole.MemPtrsCodeF6.MemPtrsCode6 p F true)
    (hSBR : Equiv.Whole.MemPtrsCodeF6.StoreNoBVR6 p ws m F genv o true) :
    AllocaStep6 p ws m F genv o true :=
  walkStep6On_of_simW p ws m F genv o hC hP hF6 hrun hMPS hSBR
    (fun _ h => libIntr_none_of_cls h (by decide)) (allocaSim6W p ws m F genv o hC hP hF6 hrun)

/-- **`AllocaStep6 … true` at any `Rq`, `Ad` and `Bx`**:
`AllocaSimGlueF6.alloca_sim6'_at` through `walkStep6On_of_simW`, with `hrun : RunHypF6X Adm`. Its three
premises are `alloca_sim6'_at`'s: `Bx` excludes `BadPlace`'s `alloca` arm (`hBx`), `place` takes a
`PlaceOk` address on a `MemF6 … Ad` memory (`hplace`), and a new stack block at Vellvm's `PlaceOk`
address meets the carry's `New` at a reached `alloca` head (`hNew`). `allocaStep6W` is it at the
defaults; `AllocaF6AA.allocaStep6W_AA` at `AdAA R relocK`. -/
theorem allocaStep6W_rq (hC : CorrWith ws (Equiv.Corr.lower p) m) (hP : Equiv.Corr.CorrP p m)
    (hF6 : Equiv.Fragment.InF6 p) {Adm : Prop} (hrun : Equiv.Whole.F6.RunHypF6X Adm p)
    {Rq : Equiv.Whole.RunHypF3.VPos → List Equiv.Whole.F6.Req6} (hRqN : Equiv.Whole.F6.RqStd Rq)
    {Ad : Equiv.Bridge.PtrMap → Mem → Prop} {E : N → Prop} {New : N → Z → BlockMeta → Prop}
    [Equiv.Whole.RelF6.AdCarry Ad E New] {Bx : Equiv.Whole.RunHypF3.VPos → Prop}
    (hMPS : Equiv.Whole.MemPtrsCodeF6.MemPtrsCode6 p F true)
    (hSBR : Equiv.Whole.MemPtrsCodeF6.StoreNoBVR6 p ws m F genv o true (Rq := Rq) (Ad := Ad))
    (hBx : ∀ x, Equiv.Whole.AllocaSimGlueF6.BadPlaceAlloca F x → Bx x)
    (hplace : ∀ {μ : Equiv.Bridge.MemMap} {σ : Equiv.Bridge.VState} {mem : Mem} {size align : Nat}
      {c : Int}, Equiv.Whole.RelF6.MemF6 μ σ mem true Ad → Equiv.Whole.F6.PlaceOk σ size align c →
      mem.place .alive size align c.toNat = some c.toNat)
    (hNew : ∀ (x : Equiv.Whole.RunHypF3.VPos) (id : Vellvm.Syntax.LLVMAst.raw_id) (dt : dtyp)
      (anns : List (annotation dtyp)) (md : List (metadata dtyp)) (c : code dtyp),
      Equiv.Whole.F6.Reach6 p F x →
      x.top.code = ((IId id, INSTR_Alloca dt anns), md) :: c →
      ∀ (size align : Nat) (cA : Int) (base : Z) (k' : BlockMeta),
      Equiv.Whole.F6.PlaceOk x.st.1 size align cA → base.toInt = cA →
      k'.addr = BitVec.ofInt 64 cA → k'.size = size → k'.kind = .stack →
      New (Vellvm.Semantics.Interfaces.Provenance.next_provenance x.st.1.state_provenance) base k') :
    AllocaStep6 p ws m F genv o true (Rq := Rq) (Ad := Ad) (Bx := Bx) :=
  walkStep6On_of_simW p ws m F genv o hC hP hF6 hrun hMPS hSBR
    (fun _ h => libIntr_none_of_cls h (by decide))
    (Equiv.Whole.AllocaSimGlueF6.alloca_sim6'_at p ws m F genv o hC hP hF6 hrun hRqN hBx hplace hNew)

end Classes

end Equiv.Whole.OpStepWildF6
