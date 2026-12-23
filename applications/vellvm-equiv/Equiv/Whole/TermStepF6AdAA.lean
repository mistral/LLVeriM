import Equiv.Whole.F6NonMallocAA
import Equiv.Whole.RelF6EntryAdExamples

/-!
# The terminator step at `{Rq}{Ad}{Bx}`

`CallStepWildF6.termStep6W` takes neither `{Rq}` nor `{Ad}{Bx}`. `TermStepF6.termStep6Rq` is
generic in `{Ad E New} [AdCarry Ad E New]` and `{Bx}`, and the wrapper `CallStepWildF6.termStep6W_rq`
is `{Rq} (RqStd Rq) {Ad} [AdCarry] {Bx}` (it takes no `RunHypF6`, so there is no `RunHypF6X` step):
* the terminator's proof never takes `StepF6`'s excused alternative, so `Bx` is free;
* its one address read is `MemF6.pop`'s `AdCarry.popFrame`;
* the jump keeps `AtTermF6`'s `MemF6 … Ad` unchanged.

The returned value's producer `RetProd6` takes `(Ad)` too (it reads `AtTermF6 … Ad`), and both of its
producers (`TermStepF6Ret.retProd6Rq` and `TermStepF6RetW.retProd6WRq`) hold at every `Ad`. They
never read the `addr` field.

| Name | Statement |
|------|-----------|
| `retProd6W_AdAA` | `RetProd6 … true (Rq := Rq6AA) (Ad := AdAA R K)` |
| `retProd6_AdAA` | the same at `wild := false` |
| `termStep6W_AdAA` | `TermStep6 … true (Rq := Rq6AA) (Ad := AdAA R K) (Bx := Bx)`, every `Bx` |
| `termStep6_AdAA` | the same at `wild := false` |
| `callStep6W_AdAA` | `CallStep6 … true (Rq := Rq6AA) (Ad := AdAA R K)`, from `PutsArgv6` and `PutsScanOk R` |
| `callStep6W_Rq6AA` | `CallStep6 … true (Rq := Rq6AA)` at the default `Ad` |

Each is one application at `adCarry_AA R K` (local instance) and `F6OracleAA.rqStd_rq6AA`. At
`Ad := AddrAgreeNoArgv`, `Bx := Bad6` the wrapper gives `F6NonMallocAA.termStep6W_AA`
(`example` below).

Rule 6: the `Ad` delta is load-bearing at the pop. `RelF6EntryAdExamples.aa_push_pop_reloc` is the
instance (`AdAA` carried through a frame push and pop, with the relocated block still read at `24 + K`).
`RelF6EntryAdExamples.default_pop_fails` is the mutation: the default `AddrAgreeNoArgv` fails there, so
a terminator step fixed at the default `Ad` could not be used on the AA run.
-/

open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Denotation Vellvm.Syntax.RawIdMaps Vellvm.Semantics.DynamicValues

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

namespace Equiv.Whole.TermStepF6AdAA

open Equiv.Whole.F6OracleAA (Rq6AA)
open Equiv.Whole.RelF6 (AdAA adCarry_AA)

attribute [local instance] adCarry_AA

section
variable (p : Equiv.Fragment.Prog) (ws : List Equiv.Corr.FnWit) (m : LLVM2Lean.IR.Module)
  (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : FVM.Orc)
  (R : N → Prop) (K : Int)

/-- `RetProd6 … true` at `Rq6AA` and `AdAA R K` (`TermStepF6RetW.retProd6WRq`, every `Rq` and `Ad`). -/
theorem retProd6W_AdAA (hC : Equiv.Corr.CorrWith ws (Equiv.Corr.lower p) m)
    (hp : Equiv.Fragment.InF6 p) :
    Equiv.Whole.TermStepF6.RetProd6 p ws m F genv o true (Rq := Rq6AA) (Ad := AdAA R K) :=
  Equiv.Whole.TermStepF6RetW.retProd6WRq p ws m F genv o hC hp

/-- `RetProd6 … false` at `Rq6AA` and `AdAA R K` (`TermStepF6Ret.retProd6Rq`). -/
theorem retProd6_AdAA (hC : Equiv.Corr.CorrWith ws (Equiv.Corr.lower p) m)
    (hp : Equiv.Fragment.InF6 p) :
    Equiv.Whole.TermStepF6.RetProd6 p ws m F genv o false (Rq := Rq6AA) (Ad := AdAA R K) :=
  Equiv.Whole.TermStepF6Ret.retProd6Rq p ws m F genv o hC hp

/-- **The terminator wrapper at `wild := true`, `Rq6AA`, `AdAA R K` and any `Bx`**
(`CallStepWildF6.termStep6W_rq` ∘ `retProd6W_AdAA`). -/
theorem termStep6W_AdAA (hC : Equiv.Corr.CorrWith ws (Equiv.Corr.lower p) m)
    (hp : Equiv.Fragment.InF6 p) {Bx : Equiv.Whole.RunHypF3.VPos → Prop} :
    Equiv.Whole.RelF6Lock.TermStep6 p ws m F genv o true (Rq := Rq6AA) (Ad := AdAA R K) (Bx := Bx) :=
  Equiv.Whole.CallStepWildF6.termStep6W_rq p ws m F genv o hC hp
    (Equiv.Whole.F6OracleAA.rqStd_rq6AA : Equiv.Whole.F6.RqStd Rq6AA)
    (retProd6W_AdAA p ws m F genv o R K hC hp)

/-- The terminator step at `wild := false`, `Rq6AA`, `AdAA R K` and any `Bx` (`termStep6Rq`). -/
theorem termStep6_AdAA (hC : Equiv.Corr.CorrWith ws (Equiv.Corr.lower p) m)
    (hp : Equiv.Fragment.InF6 p) {Bx : Equiv.Whole.RunHypF3.VPos → Prop} :
    Equiv.Whole.RelF6Lock.TermStep6 p ws m F genv o false (Rq := Rq6AA) (Ad := AdAA R K) (Bx := Bx) :=
  Equiv.Whole.TermStepF6.termStep6Rq p ws m F genv o
    (Equiv.Whole.F6OracleAA.rqStd_rq6AA : Equiv.Whole.F6.RqStd Rq6AA) hC hp
    (retProd6_AdAA p ws m F genv o R K hC hp)

/-- **The call step at `wild := true`, `Rq6AA` and `AdAA R K`** (`CallStepWildF6.callStep6W_rq` at
`adCarry_AA R K` and `F6OracleAA.rqStd_rq6AA`), at `Bx := Bad6` (the library arms take their own `Bx`).
`puts` reads its string's addresses off the exemption `ArgvAid ∨ R`, covered in two parts
(`CallStepWildF6.callStep6W_scan`): the default `PutsArgv6` (no global's byte points into `argv`)
and `PutsScanOk R` (no byte `puts` reads, i.e. the first pointer byte after a non-zero prefix, points
into a relocated allocation; NoRelocObs' puts arm, `AARelocSink.notReloc_putsByte_mbAids`). The
whole-global form `PutsExcept6 (ArgvAid ∨ R)` is not derivable from NoRelocObs. At `R` this
**replaces** that premise; it does not weaken it. `PutsExcept6` guards the bytes of a global's own block at every
offset, and `PutsScanOk R` guards the scanned byte at every `k`, past the object included. In general,
neither implies the other. -/
theorem callStep6W_AdAA (hC : Equiv.Corr.CorrWith ws (Equiv.Corr.lower p) m)
    (hp : Equiv.Fragment.InF6 p)
    (hargv : Equiv.Whole.PutsStrF6.PutsArgv6 p F) (hscan : Equiv.Whole.PutsStrF6.PutsScanOk R p F) :
    Equiv.Whole.RelF6Lock.CallStep6 p ws m F genv o true (Rq := Rq6AA) (Ad := AdAA R K) :=
  Equiv.Whole.CallStepWildF6.callStep6W_scan p ws m F genv o hC hp hargv hscan (fun _ h => h)
    (Equiv.Whole.F6OracleAA.rqStd_rq6AA : Equiv.Whole.F6.RqStd Rq6AA) (fun _ _ _ _ _ _ hn => hn)

/-- The call step at `Rq6AA` and the default `Ad`/`Bx` (`callStep6W_rq` at `adCarry_default`), under
the default `argv` premise. -/
theorem callStep6W_Rq6AA (hC : Equiv.Corr.CorrWith ws (Equiv.Corr.lower p) m)
    (hp : Equiv.Fragment.InF6 p) (hargv : Equiv.Whole.PutsStrF6.PutsArgv6 p F) :
    Equiv.Whole.RelF6Lock.CallStep6 p ws m F genv o true (Rq := Rq6AA) :=
  Equiv.Whole.CallStepWildF6.callStep6W_rq p ws m F genv o hC hp hargv
    (Equiv.Whole.F6OracleAA.rqStd_rq6AA : Equiv.Whole.F6.RqStd Rq6AA) (fun _ _ _ _ _ _ hn => hn)

/-- At the default `Ad`/`Bx`, the wrapper gives the `termStep6W_AA` statement. -/
example (hC : Equiv.Corr.CorrWith ws (Equiv.Corr.lower p) m) (hp : Equiv.Fragment.InF6 p) :
    Equiv.Whole.RelF6Lock.TermStep6 p ws m F genv o true (Rq := Rq6AA) :=
  Equiv.Whole.CallStepWildF6.termStep6W_rq p ws m F genv o hC hp
    (Equiv.Whole.F6OracleAA.rqStd_rq6AA : Equiv.Whole.F6.RqStd Rq6AA)
    (Equiv.Whole.F6NonMallocAA.retProd6W_AA p ws m F genv o hC hp)

end

end Equiv.Whole.TermStepF6AdAA
