import Equiv.Whole.PtrOpI2PSimF6
import Equiv.Whole.GepSimWildF6
import Equiv.Whole.RelF6AdCarry

/-!
# The op/ptrOp/gep class layer at `{Rq}{Ad}{Bx}`

The `op` and `ptrOp` producers have generic versions (`_rq`) that take
`{Adm} (hrun : RunHypF6X Adm p)`, a standard request map `{Rq} (hRqN : RqStd Rq)`, the address
agreement `Ad` and the excuse predicate `Bx`. The ptrOp versions also take an `AdCarry Ad E New`
instance and the operand premise at its exemption `E` (`ExemptSealedOpd E`). The originals keep
their statements and names and are these at the defaults (`Rq6`, `AddrAgreeNoArgv`/`ArgvAid`,
`Bad6`).

* Defaults (`rfl`): `PtrOpSimNIW6`/`I2PSim6` with no arguments are the ones at the defaults, and
  `ExemptSealedOpd ArgvAid` is `ArgvSealedOpd`.
* The originals as instances: `ptrOpStep6W'` and `opStep6W` follow from the `_rq` versions at the
  defaults.
* Generic use (rule 6): the `_rq` versions at an arbitrary `Rq`, `Bx` and `Ad` with an `AdCarry`
  instance (here the relocation route's `adCarry_AA R K`) give the step at that `Rq`/`Ad`/`Bx`.

Axioms: `propext`, `Classical.choice`, `Quot.sound`; no `sorry`.
-/

namespace Equiv.Whole.ClassesOpExamples

open Equiv.Whole
open LLVM2Lean.IR (Module Mem)

set_option autoImplicit false

/-- The two named ptrOp premises at the default are the ones at `Rq6`, `AddrAgreeNoArgv`, `Bad6`. -/
example (p ws m F genv o) :
    PtrOpI2PF6.PtrOpSimNIW6 p ws m F genv o =
      PtrOpI2PF6.PtrOpSimNIW6 p ws m F genv o F6.Rq6 RelF6.AddrAgreeNoArgv
        (GlueF6Step.Bad6 (Equiv.Corr.lower p) F) := rfl
example (p ws m F genv o) :
    PtrOpI2PF6.I2PSim6 p ws m F genv o =
      PtrOpI2PF6.I2PSim6 p ws m F genv o F6.Rq6 RelF6.AddrAgreeNoArgv
        (GlueF6Step.Bad6 (Equiv.Corr.lower p) F) := rfl

/-- `ExemptSealedOpd` at the default instance's exemption is `ArgvSealedOpd`. -/
example (p F) : PtrOpStepF6.ExemptSealedOpd RelF6.ArgvAid p F = PtrOpStepF6.ArgvSealedOpd p F := rfl

/-- **The original ptrOp producer is the default instance** of `ptrOpStep6W'_rq`
(`adCarry_default` is found from `AddrAgreeNoArgv`). -/
example (p ws m F genv o) (hC : Equiv.Corr.CorrWith ws (Equiv.Corr.lower p) m)
    (hc : Equiv.Corr.CorrP p m) (hp : Equiv.Fragment.InF6 p) (hrun : F6.RunHypF6 p)
    (hAS : PtrOpStepF6.ArgvSealedOpd p F)
    (hMPS : MemPtrsCodeF6.MemPtrsCode6 p F true)
    (hSBR : MemPtrsCodeF6.StoreNoBVR6 p ws m F genv o true) :
    WalkStepF6.PtrOpStep6 p ws m F genv o true :=
  PtrOpI2PSimF6.ptrOpStep6W'_rq p ws m F genv o hC hc hp hrun F6.rqStd_rq6 hAS hMPS hSBR

/-- **The original op producer is the default instance** of `opStep6W_rq`, with the gep arm
from `gepSimW6_of_F6_rq`. -/
example (p ws m F genv o) (hC : Equiv.Corr.CorrWith ws (Equiv.Corr.lower p) m)
    (hc : Equiv.Corr.CorrP p m) (hp : Equiv.Fragment.InF6 p) (hrun : F6.RunHypF6 p)
    (hMPS : MemPtrsCodeF6.MemPtrsCode6 p F true)
    (hSBR : MemPtrsCodeF6.StoreNoBVR6 p ws m F genv o true) :
    WalkStepF6.OpStep6 p ws m F genv o true :=
  OpStepWildF6.opStep6W_rq p ws m F genv o hC hc hp hrun F6.rqStd_rq6 hMPS hSBR
    (GepSimWildF6.gepSimW6_of_F6_rq p ws m F genv o hC hc hp hrun F6.rqStd_rq6)

section Generic

attribute [local instance] RelF6.adCarry_AA

/-- **The op step at any `Rq`, `Ad` and `Bx`**, from `RunHypF6X Adm` at any `Adm`: no `AdCarry`
is needed (the op arms never read `MemF6.addr`). -/
example (p ws m F genv o) (hC : Equiv.Corr.CorrWith ws (Equiv.Corr.lower p) m)
    (hc : Equiv.Corr.CorrP p m) (hp : Equiv.Fragment.InF6 p) {Adm : Prop}
    (hrun : F6.RunHypF6X Adm p)
    (Rq : RunHypF3.VPos → List F6.Req6) (hRqN : F6.RqStd Rq)
    (Ad : Equiv.Bridge.PtrMap → Mem → Prop) (Bx : RunHypF3.VPos → Prop)
    (hMPS : MemPtrsCodeF6.MemPtrsCode6 p F true)
    (hSBR : MemPtrsCodeF6.StoreNoBVR6 p ws m F genv o true (Rq := Rq) (Ad := Ad)) :
    WalkStepF6.OpStep6 p ws m F genv o true Rq Ad Bx :=
  OpStepWildF6.opStep6W_rq p ws m F genv o hC hc hp hrun hRqN hMPS hSBR
    (GepSimWildF6.gepSimW6_of_F6_rq p ws m F genv o hC hc hp hrun hRqN)

/-- **The ptrOp step on the relocation route** `AdAA R K` (exemption `ArgvAid ∨ R`), at any `Rq`
and `Bx`: the operand premise is `ExemptSealedOpd (ArgvAid ∨ R)`, the relocated ids' stand-in for
`NotRelocVal` (L4). -/
example (p ws m F genv o) (hC : Equiv.Corr.CorrWith ws (Equiv.Corr.lower p) m)
    (hc : Equiv.Corr.CorrP p m) (hp : Equiv.Fragment.InF6 p) {Adm : Prop}
    (hrun : F6.RunHypF6X Adm p)
    (Rq : RunHypF3.VPos → List F6.Req6) (hRqN : F6.RqStd Rq)
    (R : N → Prop) (K : Int) (Bx : RunHypF3.VPos → Prop)
    (hAS : PtrOpStepF6.ExemptSealedOpd (fun a => RelF6.ArgvAid a ∨ R a) p F)
    (hMPS : MemPtrsCodeF6.MemPtrsCode6 p F true)
    (hSBR : MemPtrsCodeF6.StoreNoBVR6 p ws m F genv o true (Rq := Rq) (Ad := RelF6.AdAA R K)) :
    WalkStepF6.PtrOpStep6 p ws m F genv o true Rq (RelF6.AdAA R K) Bx :=
  PtrOpI2PSimF6.ptrOpStep6W'_rq p ws m F genv o hC hc hp hrun hRqN hAS hMPS hSBR

/-- The two ptrOp named premises are produced at `AdAA R K` and any `Rq`/`Bx`, and the dispatcher
combines them. -/
example (p ws m F genv o) (hC : Equiv.Corr.CorrWith ws (Equiv.Corr.lower p) m)
    (hc : Equiv.Corr.CorrP p m) (hp : Equiv.Fragment.InF6 p) {Adm : Prop}
    (hrun : F6.RunHypF6X Adm p) (hr : PtrOpStepF6.PtrToIntRange6 p)
    (Rq : RunHypF3.VPos → List F6.Req6) (hRqN : F6.RqStd Rq)
    (R : N → Prop) (K : Int) (Bx : RunHypF3.VPos → Prop)
    (hAS : PtrOpStepF6.ExemptSealedOpd (fun a => RelF6.ArgvAid a ∨ R a) p F) :
    PtrOpI2PF6.PtrOpSimNIW6 p ws m F genv o Rq (RelF6.AdAA R K) Bx ∧
      PtrOpI2PF6.I2PSim6 p ws m F genv o Rq (RelF6.AdAA R K) Bx :=
  ⟨PtrOpI2PProofF6.ptrOpSimNIW6_rq p ws m F genv o hC hc hp hrun hr hRqN hAS,
   PtrOpI2PSimF6.i2pSim6_rq p ws m F genv o hC hc hp hrun hr hRqN⟩

end Generic

end Equiv.Whole.ClassesOpExamples
