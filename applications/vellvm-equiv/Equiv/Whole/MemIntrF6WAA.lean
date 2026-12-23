import Equiv.Whole.MemIntrF6W
import Equiv.Whole.F6OracleAA
import Equiv.Whole.RelF6AdCarry

/-!
# The memory-intrinsic class on the relocation route

`MemIntrF6.memIntrStep6W_rq` at the relocation route's oracle and address agreement:
`Rq := F6OracleAA.Rq6AA` (standard by `F6OracleAA.rqStd_rq6AA`), `Ad := RelF6.AdAA R K`
(the `AdCarry` instance `RelF6.adCarry_AA R K`) and any excuse `Bx`. This is the `memIntr`
field of `GlueF6Full.StepParts6F` at `Rq6AA`/`AdAA R K` (`memIntrStep6W_AA_field`), the
shape the AA lock consumes.

Free of `sorry`; no new Prop.
-/

namespace Equiv.Whole.MemIntrF6

open Vellvm.Semantics.DynamicValues Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Syntax.RawIdMaps
open Equiv.Corr (CorrP CorrWith FnWit)
open LLVM2Lean.IR (Module)

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

section
variable (p : Equiv.Fragment.Prog) (ws : List FnWit) (m : Module)
  (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : FVM.Orc)

/-- **`memIntrStep6W` on the relocation route**: `memIntrStep6W_rq` at `Rq6AA`, `AdAA R K` and any
`Bx`, from `RunHypF6X Adm p`. -/
theorem memIntrStep6W_AA {wild : Bool} (hc : CorrP p m) (hC : CorrWith ws (Equiv.Corr.lower p) m)
    (hp : Equiv.Fragment.InF6 p) {Adm : Prop} (hrun : Equiv.Whole.F6.RunHypF6X Adm p)
    (R : N → Prop) (K : Int) (Bx : Equiv.Whole.RunHypF3.VPos → Prop)
    (hMPS : Equiv.Whole.MemPtrsCodeF6.MemPtrsCode6 p F wild) :
    Equiv.Whole.WalkStepF6.MemIntrStep6 p ws m F genv o wild (Rq := Equiv.Whole.F6OracleAA.Rq6AA)
      (Ad := Equiv.Whole.RelF6.AdAA R K) (Bx := Bx) :=
  haveI := Equiv.Whole.RelF6.adCarry_AA R K
  memIntrStep6W_rq p ws m F genv o hc hC hp hrun
    (Equiv.Whole.F6OracleAA.rqStd_rq6AA : Equiv.Whole.F6.RqStd Equiv.Whole.F6OracleAA.Rq6AA) hMPS

/-- **The `StepParts6F.memIntr` field at the relocation route**: for every `F`, `genv` and oracle,
at `wild := true` and the excuse `Bx F`. -/
theorem memIntrStep6W_AA_field (hc : CorrP p m) (hC : CorrWith ws (Equiv.Corr.lower p) m)
    (hp : Equiv.Fragment.InF6 p) {Adm : Prop} (hrun : Equiv.Whole.F6.RunHypF6X Adm p)
    (R : N → Prop) (K : Int)
    (Bx : Equiv.Whole.RunHypF3.FTab → Equiv.Whole.RunHypF3.VPos → Prop)
    (hMPS : ∀ F, Equiv.Whole.MemPtrsCodeF6.MemPtrsCode6 p F true) :
    ∀ F genv o, (∀ n, FVM.Orc.int o n ≠ 1) →
      Equiv.Whole.WalkStepF6.MemIntrStep6 p ws m F genv o true
        (Rq := Equiv.Whole.F6OracleAA.Rq6AA) (Ad := Equiv.Whole.RelF6.AdAA R K) (Bx := Bx F) :=
  fun F genv o _ => memIntrStep6W_AA p ws m F genv o hc hC hp hrun R K (Bx F) (hMPS F)

end

end Equiv.Whole.MemIntrF6
