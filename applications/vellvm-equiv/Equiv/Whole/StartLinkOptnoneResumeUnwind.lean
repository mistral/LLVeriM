import Equiv.Whole.StartLinkOptnoneArms

/-! # startlink (c4): `fnResume`'s unwind path commutes with `withOpt b`

The leaves of `fnResume`'s `.unwind` branch for `FnResumeArm`, as `OptC b` (`CommU (withOpt b)`,
every oracle, every state): `unwindArgs`, `padFor` (`Eh.landing?`), `unwindCopies`, `vaExit`,
`exitParams` (`poisonRecorded`, `poisonParam`, `finalizeInit`, `checkFinalize`, `checkEffect`);
`popFrame` is the kit's (`optC_popFrame`). None needs a premise: no step of the path resolves a
pointer (`PPtr.resolveR`), the only reader of `allOptnone`. Its `get`s read `acts`, `mem`,
`envHeld`, `accessFree` and `Addrs.globals` (`Eh.thrownType`), so each continuation's side
condition `k (withOpt b s) = k s` holds by `rfl` (`owalk`). The assembly is
`StartLinkOptnoneResume`.
-/

open LLVM2Lean LLVM2Lean.IR FVM

namespace Equiv.Whole.StartLinkOptnone
set_option autoImplicit false

open Equiv.Whole.StateMapComm

variable {b : Bool}

theorem optC_checkEffect [Who] (p : PPtr) (n : Nat) (write defer : Bool) :
    OptC b (checkEffect p n write defer : M (List Nat)) := by
  unfold checkEffect; owalk
attribute [semwalk] optC_checkEffect

theorem optC_checkFinalize [Who] (pr : ParamShadow) (x : Option Val) :
    OptC b (checkFinalize pr x : M Unit) := by
  unfold checkFinalize; owalk
attribute [semwalk] optC_checkFinalize

theorem optC_finalizeInit [Who] (i : Nat) (x : Option Val) :
    OptC b (finalizeInit i x : M Unit) := by
  unfold finalizeInit; owalk
attribute [semwalk] optC_finalizeInit

theorem optC_poisonRecorded [Who] (i : Nat) (a : ParamAttrs) (unwind : Bool) (x : Option Val) :
    OptC b (poisonRecorded i a unwind x : M Unit) := by
  unfold poisonRecorded poisonArg; owalk
attribute [semwalk] optC_poisonRecorded

theorem optC_vaExit [Who] (fn : Func) : OptC b (vaExit fn : M Unit) := by
  unfold vaExit; owalk
attribute [semwalk] optC_vaExit

theorem optC_block? [Who] (fn : Func) (l : Label) : OptC b (fn.block? l : M Block) := by
  unfold Func.block?; owalk
attribute [semwalk] optC_block?

theorem optC_firstCatch [Who] (m : Module) (t : GlobalId) :
    ∀ cs : List CatchClause, OptC b (Eh.firstCatch m t cs : M (Option CatchClause))
  | [] => by unfold Eh.firstCatch; owalk
  | .all :: _ => by unfold Eh.firstCatch; owalk
  | .typeinfo g :: cs => by
    have ih := optC_firstCatch m t cs
    unfold Eh.firstCatch Eh.catches; owalk
attribute [semwalk] optC_firstCatch

/-- `Val.asPtr`, under its own name: `StartLinkOptnoneResume` (the assembly) has `optC_asPtr`. -/
theorem optC_asPtrU (v : Val) : OptC b (v.asPtr : M PPtr) := by
  unfold Val.asPtr; split <;> owalk
attribute [semwalk] optC_asPtrU

theorem optC_getField [Who] (p : Ptr) (o : Nat) (t : Ty) : OptC b (Eh.getField p o t : M Val) := by
  unfold Eh.getField; owalk
attribute [semwalk] optC_getField

/-- The thrown type reads the module's globals (`Addrs.globals`), not `allOptnone`. -/
theorem optC_thrownType [Who] (what : String) (p : Ptr) :
    OptC b (Eh.thrownType what p : M GlobalId) := by
  unfold Eh.thrownType Eh.getPtrField getAddrs
  simp only [bind_assoc, pure_bind]
  owalk
attribute [semwalk] optC_thrownType

theorem optC_landing? [Who] (m : Module) (lp : LandingPad) (e : Val) :
    OptC b (Eh.landing? m lp e : M (Option Val)) := by
  unfold Eh.landing? Eh.excBlock Eh.setField Eh.adjustedFor
  owalk
attribute [semwalk] optC_landing?

theorem optC_padFor [Who] (m : Module) (fn : Func) (k : RetK) (e : Val) :
    OptC b (padFor m fn k e : M (Option (Jump × Val))) := by
  unfold padFor; owalk

theorem optC_exitParams [Who] (fin unwind : Bool) (arg : Nat → Option Val) :
    ∀ (ps : List ParamAttrs) (i : Nat), OptC b (exitParams fin unwind arg ps i : M Unit)
  | [], _ => by unfold exitParams; owalk
  | a :: as, i => by
    have ih := optC_exitParams fin unwind arg as (i + 1)
    unfold exitParams poisonParam; owalk

theorem optC_unwindArgs [Who] : ∀ (as : List Arg) (xs : List Val),
    OptC b (unwindArgs as xs : M Unit)
  | [], _ => by unfold unwindArgs; owalk
  | _ :: _, [] => by unfold unwindArgs; owalk
  | ⟨_, _, a⟩ :: as, x :: xs => by
    have ih := optC_unwindArgs as xs
    unfold unwindArgs poisonDead poisonArg; owalk

theorem optC_unwindCopies [Who] : ∀ (as : List Arg) (xs : List Val),
    OptC b (unwindCopies as xs : M Unit)
  | [], _ => by unfold unwindCopies; owalk
  | _ :: _, [] => by unfold unwindCopies; owalk
  | ⟨_, _, a⟩ :: as, x :: xs => by
    have ih := optC_unwindCopies as xs
    unfold unwindCopies argAtExit freeCopy poisonArg; owalk

attribute [semwalk] optC_padFor optC_exitParams optC_unwindArgs optC_unwindCopies

end Equiv.Whole.StartLinkOptnone
