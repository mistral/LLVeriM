import Equiv.Whole.StepPartsF6
import Equiv.Sim.AddrOpdF6W
import Equiv.Whole.RelF6AdCarry

/-!
# `StoreNoBVR6 … true` at every F6 program

`MemPtrsCodeF6.StoreNoBVR6 p ws m F genv o wild`
says that at every position `R_F6 … wild` relates, a `store` head writes a value with no
`DVALUE_B` leaf. `StepPartsF6.storeNoBVR6_of_inF6` proved it at `wild := false` through
`InstrF6StoreNoBV.storeNoBVAt_of_rel`, whose operand lemma `InstrF6Mem.opd_val6` needs the locals
invariant `LocalsLive6 … ` (its `NoNoprov` conjunct refutes the `noprov` cases of a constant
pointer operand). At `wild := true` a local may hold a wildcard `(a, none)` or a `(a, some [])`
pointer related to an LLVM2Lean `noprov` pointer, and `NoNoprov` is gone.

`noBV` only needs the stored value to be `ValRel`-related to some LLVM2Lean value
(`InstrF6Store.noBV_of_valRel`), and `ValRel` holds at every `wild`:

Where the proofs live: `opd_valW` and `storeNoBVAt_of_relW`
are stated in `Equiv/Sim/InstrF6StoreNoBV.lean` and `storeNoBVR6W_of_inF6` in
`Equiv/Whole/StepPartsF6.lean`, all in this namespace, so that `InstrF6StoreNoBV.storeNoBVAt_of_rel`
and `StepPartsF6.storeNoBVR6_of_inF6` are their `false` instances. This file keeps the `true` and
`false` corollaries.

* `opd_valW`: a stored operand evaluates (`atomVal5`) to a `ValRel`-related value with no liveness
  premise. A local: the environment relation (`EnvRel`, which `WildPairsF6.EnvRel6.toEnvRel` gives
  at any `wild`). A constant pointer: `AddrOpdF6W.opd_ptr_val6W` (no `NoNoprov`, no `AidOpd`). A
  constant of a pointer-free type: `OpdF5.opd_sim5_pf`.
* `storeNoBVAt_of_relW {wild}`: `storeNoBVAt_of_rel`'s proof at any `wild` with `opd_valW` in place
  of `opd_val6`. No run hypothesis is used.
* `storeNoBVR6W_of_inF6`: `StoreNoBVR6 p ws m F genv o wild` from `CorrWith` and `InF6`, any `wild`.
  `storeNoBVR6W_of_inF6'` is its `false` instance, the same statement as
  `StepPartsF6.storeNoBVR6_of_inF6`.
* `storeNoBVR6W_adAA`: the same at the
  relocation route's `Ad := AdAA R relocK`, any `Rq` and `wild`. `storeNoBVR6W_of_inF6` and
  `storeNoBVAt_of_relW` are at every `Ad` (neither reads `MemF6`'s address conjunct), so this is an
  instantiation, the `hSBR` premise of `StepParts6F`'s store/load fields at AA.
* Rule 6 is in `StoreNoBVF6WExamples` and (the `AdAA` instance) `Sim.LdStClassesAAExamples`.

Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Equiv.Bridge (MemMap TyRel ValRel)
open Equiv.Whole.RunHypF3 (FTab VPos EvalTo)
open Equiv.Sim.InstrF6Mem (memTyD6)
open Equiv.Sim.OpdF5 (atomVal5)

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

namespace Equiv.Whole.StoreNoBVF6W

/-- The full-F6 instance (`wild := true`), the premise G1 names. -/
theorem storeNoBVR6_true_of_inF6 {p : Equiv.Fragment.Prog} {ws : List Equiv.Corr.FnWit}
    {m : LLVM2Lean.IR.Module} (hC : Equiv.Corr.CorrWith ws (Equiv.Corr.lower p) m)
    (hp : Equiv.Fragment.InF6 p) (F genv o) :
    Equiv.Whole.MemPtrsCodeF6.StoreNoBVR6 p ws m F genv o true :=
  storeNoBVR6W_of_inF6 hC hp F genv o true

/-- The `false` instance: `StepPartsF6.storeNoBVR6_of_inF6`'s statement, as a corollary. -/
theorem storeNoBVR6_of_inF6' {p : Equiv.Fragment.Prog} {ws : List Equiv.Corr.FnWit}
    {m : LLVM2Lean.IR.Module} (hC : Equiv.Corr.CorrWith ws (Equiv.Corr.lower p) m)
    (hp : Equiv.Fragment.InF6 p) (F genv o) :
    Equiv.Whole.MemPtrsCodeF6.StoreNoBVR6 p ws m F genv o :=
  storeNoBVR6W_of_inF6 hC hp F genv o false

/-- **`StoreNoBVR6` at the relocation route's `Ad`** (`AdAA R relocK`), any `Rq` and `wild`:
`storeNoBVR6W_of_inF6` at `Ad := AdAA R relocK`. -/
theorem storeNoBVR6W_adAA {Rq : Equiv.Whole.RunHypF3.VPos → List Equiv.Whole.F6.Req6}
    {p : Equiv.Fragment.Prog} {ws : List Equiv.Corr.FnWit}
    {m : LLVM2Lean.IR.Module} (hC : Equiv.Corr.CorrWith ws (Equiv.Corr.lower p) m)
    (hp : Equiv.Fragment.InF6 p) (R : N → Prop) (F genv o) (wild : Bool) :
    Equiv.Whole.MemPtrsCodeF6.StoreNoBVR6 p ws m F genv o wild (Rq := Rq)
      (Ad := Equiv.Whole.RelF6.AdAA R (Equiv.Whole.RelF6.Reloc.relocK : Int)) :=
  storeNoBVR6W_of_inF6 (Ad := Equiv.Whole.RelF6.AdAA R (Equiv.Whole.RelF6.Reloc.relocK : Int)) hC hp F genv o wild

end Equiv.Whole.StoreNoBVF6W
