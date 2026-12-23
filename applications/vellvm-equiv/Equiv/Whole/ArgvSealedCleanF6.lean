import Equiv.Whole.ArgvSealedRunF6
import Equiv.Whole.ArgvSealedOpDeepA

/-!
# The `ArgvSealed` corollaries without the discharged premises

`ArgvSealedRunF6.argvSealed_reach6` and `argvSealed_opd` take `hOD : OpDeepAids p` and
`hPG : ProvGe2 p F`. Both are discharged:

* `hOD := ArgvSealedF6.opDeepAids hp` (`ArgvSealedOpDeepA`), from `InF6 p` alone;
* `hPG := ProvGe2F6.provGe2_reach6 p F` (`ProvMonoRunF6`), with no premise.

`argvSealed_reach6F6` and `argvSealed_opdF6` are the originals at those discharges. Their premises
are `hc hp hS0 hW hx` (plus `argvSealed_opd`'s position data `hcode ho he`), and their conclusions are
the originals'. The originals are unchanged.
-/

namespace Equiv.Whole.ArgvSealedF6

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
open Vellvm.Semantics.TopLevel Vellvm.Syntax.TypToDtyp
open Equiv.Corr (CorrP lower)
open Equiv.Whole.RunHypF3 (FTab VPos VFrm EvalTo ptrOf)
open Equiv.Whole.F6
open Equiv.Whole.RelF6 (ArgvAid)
open Equiv.Whole.ProvGe2Defs (ProvGe2)

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

/-- **`ArgvSealed` along `p`'s run**, `argvSealed_reach6` with `OpDeepAids` and `ProvGe2`
discharged (`opDeepAids`, `provGe2_reach6`). -/
theorem argvSealed_reach6F6 {p : Equiv.Fragment.Prog} {ws : List Equiv.Corr.FnWit}
    {m : LLVM2Lean.IR.Module} {F : FTab}
    {x : VPos} (hc : Equiv.Corr.CorrWith ws (lower p) m) (hp : Equiv.Fragment.InF6 p) (hS0 : EntrySealedP p)
    (hW : NoWildAccess p) (hx : Reach6 p F x) :
    ArgvSealed (lower p) x :=
  argvSealed_reach6 hc hp hS0 hW (opDeepAids hp) (Equiv.Whole.ProvGe2F6.provGe2_reach6 p F) hx

/-- **Operands carry no `ArgvAid`**, `argvSealed_opd` with `OpDeepAids` and `ProvGe2` discharged
(`opDeepAids`, `provGe2_reach6`). -/
theorem argvSealed_opdF6 {p : Equiv.Fragment.Prog} {ws : List Equiv.Corr.FnWit}
    {m : LLVM2Lean.IR.Module} {F : FTab} {x : VPos}
    {i : Equiv.Whole.RunHypF3.VInstrT} {c : code dtyp} {o : dtyp × exp dtyp} {v : dvalue}
    (hc : Equiv.Corr.CorrWith ws (lower p) m) (hp : Equiv.Fragment.InF6 p) (hS0 : EntrySealedP p)
    (hW : NoWildAccess p) (hx : Reach6 p F x)
    (hcode : x.top.code = i :: c) (ho : o ∈ Equiv.Corr.instrOpdsD i.1.2)
    (he : EvalTo F (some o.1) o.2 x.st v) : ∀ k ∈ Equiv.Whole.RelF3.dvAids v, ¬ ArgvAid k :=
  argvSealed_opd hc hp hS0 hW (opDeepAids hp) (Equiv.Whole.ProvGe2F6.provGe2_reach6 p F) hx hcode ho he

end Equiv.Whole.ArgvSealedF6
