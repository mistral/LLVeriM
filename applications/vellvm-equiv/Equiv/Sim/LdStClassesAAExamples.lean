import Equiv.Sim.LdStStepW6
import Equiv.Whole.RelF6AdCarryExamples
import Equiv.Sim.InstrF6StoreNoBVExamples
import Equiv.Whole.StoreNoBVF6W

/-!
# Rule 6 for the ldst class layer at `{Rq}{Ad}{Bx}`

* Instance (AA): `storeStep6W_X` and `loadStep6W_X` apply at the relocation route's
  `AdAA R K` (`RelF6AdCarry.adCarry_AA`), with `Bx` arbitrary: the class instance is found and the
  conclusions are the `StepParts6F` fields' shape at `Ad := AdAA R K`. The load's fragment premise
  is then `LoadFragHead (ArgvAid ∨ R)`, which `LoadFragHead.or` assembles from its `argv` half
  (`loadFragHead_of_argvSealedMem`, the default discharge) and an `R` half (NoRelocObs's load arm at
  a non-`ptr` load head, `AARelocSink.notReloc_loadByte`).
* Defaults: `LoadFragHead ArgvAid` follows from `ArgvSealedMem`, and the `_X` forms at the default
  `Ad`/`Bx` prove `storeSim6W_rq`'s and `loadSim6Wild_rq`'s (unchanged) statements.
* Mutation: the clause at the AA exemption is not the default's. A byte of the relocated allocation
  `3` (`BYTE_Pointer heapP 0`) carries no `argv` aid (the default clause holds), but its pointer is
  in `ArgvAid ∨ R` (the AA clause fails): read by a non-`ptr` load, it is exactly what NoRelocObs
  forbids. `LoadFragHead` constrains only such reads (non-`ptr` load heads, the window's bytes), so
  storing a relocated pointer, or reading it back with a `ptr` load, is not excluded.
* `hSBR` at `{Ad}`: `StoreNoBVF6W.storeNoBVR6W_adAA` discharges both fields' `StoreNoBVR6 … (Ad :=
  AdAA R relocK)` premise (instance below, the store field with no `hSBR` left). Mutation: at the
  relocated state `heapAt (24 + K)` (block `1` at `24 + relocK`, allocation `3`), `AdAA R relocK`
  holds (`adAA_relocated`) and the default `AddrAgreeNoArgv` fails (`default_relocated_fails`), so
  no `R_F6` at the default `Ad` relates that state and the default-`Ad` `StoreNoBVR6` says nothing
  there: the `{Ad}` form is needed.
-/

namespace Equiv.Sim.LdStClassesAAExamples

open Vellvm.Semantics.DynamicValues
open Equiv.Whole.RelF6 (ArgvAid AdAA NewAA adCarry_AA)
open Equiv.Whole.RelF6.AddrExceptExamples (R K)
open Equiv.Sim.InstrF6StoreNoBVExamples (heapP)
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite

set_option autoImplicit false

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

attribute [local instance] adCarry_AA

section
variable (p : Equiv.Fragment.Prog) (ws : List Equiv.Corr.FnWit) (m : LLVM2Lean.IR.Module)
  (F : Vellvm.Utils.IntMaps.IntMap Vellvm.Semantics.Denotation.function_denotation)
  (genv : Vellvm.Syntax.RawIdMaps.rmap dvalue) (o : FVM.Orc)

/-- **Instance (AA)**: the store field at `Ad := AdAA R K`, any `Bx`. -/
example (hC : Equiv.Corr.CorrWith ws (Equiv.Corr.lower p) m) (hc : Equiv.Corr.CorrP p m)
    (hp : Equiv.Fragment.InF6 p) {Adm : Prop} (hrun : Equiv.Whole.F6.RunHypF6X Adm p)
    (hAS : Equiv.Sim.InstrF6Mem.ArgvSealedOpd p F)
    {Rq : Equiv.Whole.RunHypF3.VPos → List Equiv.Whole.F6.Req6} (hRqN : Equiv.Whole.F6.RqStd Rq)
    (Bx : Equiv.Whole.RunHypF3.VPos → Prop)
    (hMPS : Equiv.Whole.MemPtrsCodeF6.MemPtrsCode6 p F true)
    (hSBR : Equiv.Whole.MemPtrsCodeF6.StoreNoBVR6 p ws m F genv o true (Rq := Rq) (Ad := AdAA R K)) :
    Equiv.Whole.WalkStepF6.StoreStep6 p ws m F genv o true (Rq := Rq) (Ad := AdAA R K) (Bx := Bx) :=
  Equiv.Sim.LdStStepW6.storeStep6W_X p ws m F genv o hC hc hp hrun hAS hRqN hMPS hSBR

/-- **Instance (AA)**: the load field at `Ad := AdAA R K`, any `Bx`; its fragment premise is at
`ArgvAid ∨ R`, assembled by `LoadFragHead.or` from the default `argv` half (`ArgvSealedMem`) and the
`R` half. -/
example (hC : Equiv.Corr.CorrWith ws (Equiv.Corr.lower p) m) (hc : Equiv.Corr.CorrP p m)
    (hp : Equiv.Fragment.InF6 p) {Adm : Prop} (hrun : Equiv.Whole.F6.RunHypF6X Adm p)
    {Rq : Equiv.Whole.RunHypF3.VPos → List Equiv.Whole.F6.Req6} (hRqN : Equiv.Whole.F6.RqStd Rq)
    (hASM : Equiv.Sim.InstrF6LoadArgv.ArgvSealedMem p F)
    (hFR : Equiv.Sim.InstrF6LoadArgv.LoadFragHead R p F)
    (Bx : Equiv.Whole.RunHypF3.VPos → Prop)
    (hMPS : Equiv.Whole.MemPtrsCodeF6.MemPtrsCode6 p F true)
    (hSBR : Equiv.Whole.MemPtrsCodeF6.StoreNoBVR6 p ws m F genv o true (Rq := Rq) (Ad := AdAA R K)) :
    Equiv.Whole.WalkStepF6.LoadStep6 p ws m F genv o true (Rq := Rq) (Ad := AdAA R K) (Bx := Bx) :=
  Equiv.Sim.LdStStepW6.loadStep6W_X p ws m F genv o hC hc hp hrun hRqN
    (Equiv.Sim.InstrF6LoadArgv.LoadFragHead.or
      (Equiv.Sim.InstrF6LoadArgv.loadFragHead_of_argvSealedMem hASM) hFR) hMPS hSBR

/-- **Default**: `ArgvSealedMem` gives `LoadFragHead ArgvAid`. -/
example (hASM : Equiv.Sim.InstrF6LoadArgv.ArgvSealedMem p F) :
    Equiv.Sim.InstrF6LoadArgv.LoadFragHead ArgvAid p F :=
  Equiv.Sim.InstrF6LoadArgv.loadFragHead_of_argvSealedMem hASM

/-- **Default**: `loadSim6Wild_X` at the default `Ad`/`Bx` (instance `adCarry_default`, `E := ArgvAid`)
proves `loadSim6Wild_rq`'s statement from its premises (`RunHypF6`, `ArgvSealedMem`). -/
example (wild : Bool) (hC : Equiv.Corr.CorrWith ws (Equiv.Corr.lower p) m) (hc : Equiv.Corr.CorrP p m)
    (hp : Equiv.Fragment.InF6 p) (hrun : Equiv.Whole.F6.RunHypF6 p)
    (hASM : Equiv.Sim.InstrF6LoadArgv.ArgvSealedMem p F)
    {Rq : Equiv.Whole.RunHypF3.VPos → List Equiv.Whole.F6.Req6} (hRqN : Equiv.Whole.F6.RqStd Rq) :
    Equiv.Whole.WalkOkF6.CodeStep6 p ws m F genv o
      (fun i => Equiv.Whole.WalkStepF6.cls6 i.1.2 = .load) wild Rq :=
  Equiv.Sim.LdStW6.loadSim6Wild_X p ws m F genv o wild hC hc hp hrun hRqN
    (Equiv.Sim.InstrF6LoadArgv.loadFragHead_of_argvSealedMem hASM)

/-- **Default**: the same for the store arm (`storeSim6W_rq`'s statement). -/
example (hC : Equiv.Corr.CorrWith ws (Equiv.Corr.lower p) m) (hc : Equiv.Corr.CorrP p m)
    (hp : Equiv.Fragment.InF6 p) (hrun : Equiv.Whole.F6.RunHypF6 p)
    (hAS : Equiv.Sim.InstrF6Mem.ArgvSealedOpd p F)
    {Rq : Equiv.Whole.RunHypF3.VPos → List Equiv.Whole.F6.Req6} (hRqN : Equiv.Whole.F6.RqStd Rq) :
    Equiv.Whole.WalkOkF6.CodeStep6 p ws m F genv o
      (fun i => Equiv.Whole.WalkStepF6.cls6 i.1.2 = .store) true Rq :=
  Equiv.Sim.StoreW6.storeSim6W_X p ws m F genv o hC hc hp hrun hAS hRqN

/-- **Instance (AA, `hSBR` discharged)**: the store field at `Ad := AdAA R relocK` with `StoreNoBVR6`
from `storeNoBVR6W_adAA`. -/
example (hC : Equiv.Corr.CorrWith ws (Equiv.Corr.lower p) m) (hc : Equiv.Corr.CorrP p m)
    (hp : Equiv.Fragment.InF6 p) {Adm : Prop} (hrun : Equiv.Whole.F6.RunHypF6X Adm p)
    (hAS : Equiv.Sim.InstrF6Mem.ArgvSealedOpd p F)
    {Rq : Equiv.Whole.RunHypF3.VPos → List Equiv.Whole.F6.Req6} (hRqN : Equiv.Whole.F6.RqStd Rq)
    (Bx : Equiv.Whole.RunHypF3.VPos → Prop)
    (hMPS : Equiv.Whole.MemPtrsCodeF6.MemPtrsCode6 p F true) :
    Equiv.Whole.WalkStepF6.StoreStep6 p ws m F genv o true (Rq := Rq)
      (Ad := AdAA R (Equiv.Whole.RelF6.Reloc.relocK : Int)) (Bx := Bx) :=
  Equiv.Sim.LdStStepW6.storeStep6W_X p ws m F genv o hC hc hp hrun hAS hRqN hMPS
    (Equiv.Whole.StoreNoBVF6W.storeNoBVR6W_adAA hC hp R F genv o true)

end

/-- **Instance**: the relocated state satisfies `AdAA R relocK` (`AdCarryExamples.aa_ok`). -/
theorem adAA_relocated :
    AdAA R (Equiv.Whole.RelF6.Reloc.relocK : Int) Equiv.Whole.RelF6.AddrExceptExamples.μR.ι
      (Equiv.Whole.RelF6.AddrExceptExamples.heapAt (24 + K)) :=
  Equiv.Whole.RelF6.AdCarryExamples.K_eq_relocK ▸ Equiv.Whole.RelF6.AdCarryExamples.aa_ok

/-- **Mutation**: the default `Ad` fails at the same state (`AdCarryExamples.default_ad_fails`). -/
theorem default_relocated_fails :
    ¬ Equiv.Whole.RelF6.AddrAgreeNoArgv Equiv.Whole.RelF6.AddrExceptExamples.μR.ι
      (Equiv.Whole.RelF6.AddrExceptExamples.heapAt (24 + K)) :=
  Equiv.Whole.RelF6.AdCarryExamples.default_ad_fails

/-- A byte of the relocated allocation `3`. -/
abbrev relocByte : dvalue_bv 8 := BYTE_Pointer heapP 0

/-- **Instance**: the byte carries only allocation `3`. -/
theorem relocByte_aids : Equiv.Whole.GlueF4.mbAids relocByte = [N.ofNat 3] := rfl

/-- **Instance**: `ArgvSealedMem`'s pointwise clause holds at the byte (`3` is not `argv`'s). -/
theorem relocByte_notArgv : ∀ k' ∈ Equiv.Whole.GlueF4.mbAids relocByte, ¬ ArgvAid k' := by
  intro k' hk; rw [relocByte_aids] at hk
  simp only [List.mem_singleton] at hk; subst hk
  simp only [ArgvAid]; decide

/-- **Mutation**: the clause at `ArgvAid ∨ R` fails at the same byte. -/
theorem relocByte_not_outAA :
    ¬ ∀ k' ∈ Equiv.Whole.GlueF4.mbAids relocByte, ¬ (ArgvAid k' ∨ R k') := fun h =>
  h (N.ofNat 3) (by rw [relocByte_aids]; exact List.mem_singleton_self _) (.inr rfl)

end Equiv.Sim.LdStClassesAAExamples
