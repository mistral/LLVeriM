import Equiv.Whole.StartLinkOrc
import Equiv.Whole.UBFreeOracleIndep

/-!
# The `.mem` arm's premise structure and `FramesU`, outside `StartLinkRel`

`Hyp`, the oracles `oU`/`oL` and the internal premise `FramesU` of `stepSim_stmt .mem`
(StartLinkStepMem). They mention neither `StRen` nor `Rel`, so they are stated outside
`StartLinkRel`, and `FramesU`'s discharge does not depend on it.
-/

open LLVM2Lean LLVM2Lean.IR FVM
open Equiv.Whole.StartLink (withStart startOf)

namespace Equiv.Whole.StartLinkStepMem
set_option autoImplicit false

/-- `stepSim_stmt`'s binders after `p m lm file f args o`, as one structure. -/
structure Hyp (p : Equiv.Fragment.Prog) (m lm : Module) (file : String) (f : FnId)
    (args : M (List Val)) (o : Orc) : Prop where
  inF4 : Equiv.Fragment.InF4 p
  sp : Equiv.Corr.scalarParamsD p = true
  corr : Equiv.Corr.CorrP p m
  run : GlueF4.RunHypF4 p
  fileOk : StartLink.StartFileOk file
  gep : UBFreeOracleIndep.NoWrapGep p
  refusal : Start.refusal? m = none
  link : Start.link m = .ok lm
  start : startL m file = some (f, args)
  lib : LibOk m file o

/-- The oracles of `stepSim_stmt`. Address-free form: the unlinked
oracle is `o` itself (no `orcPrime`); the parameters are kept so that the statements read as
before. -/
abbrev oU (_m _lm : Module) (_file : String) (o : Orc) : Orc := o
abbrev oL (m lm : Module) (file : String) (o : Orc) : Orc := withStart (startOf m lm file) o

/-- **`FramesU`**: a reachable unlinked configuration running a function frame has a memory frame
(`Mem.alloca`'s `[]` arm, Mem.lean:1560, is `illFormed` on the unlinked side only, since the linked
frames end with the start frame's, `MemRen.frames`). Discharged at the assembly from the frame count
of the run (`InvOwn4`'s `frames.length = fnCount (fr :: st)`, UBFreeOracleIndepARoute.lean:147, or
its `StOwned`-free part). Internal, as `RoomU`. -/
def FramesU (m lm : Module) (file : String) (f : FnId) (args : M (List Val)) (o : Orc) : Prop :=
  ∀ (xU : MCfg) (fr : FnFrame) (st : List CallFrame),
    ReachL m f args (oU m lm file o) xU → xU.1 = .exec (.fn fr) st → xU.2.mem.frames ≠ []

end Equiv.Whole.StartLinkStepMem
