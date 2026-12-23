import LLVM2Lean.IR.Sjlj
import LLVM2Lean.Frontend.LLDef

/-!
# Running a module with non-local jumps (test support)

`runJ`, the whole-program run of `IR.run` with `semJL` in place of `IR.sem`: the module
initialised, then the machine of the jump semantics from a call of the entry function above the
start frame, at fixed oracles from an empty memory. `resJ` says how a run ended.
-/

namespace LLVM2Lean.Tests.IR.Sjlj

open LLVM2Lean FVM LLVM2Lean.IR LLVM2Lean.IR.Sjlj

/-- A whole-program run of the function named `fname` under `semJL`, at oracle `o`. -/
def runJ (m : Module) (fname : String := "main") (args : List Val := []) (o : Orc := Orc.zero) :
    Option (T Event (Except Outcome (Ret ⊕ LongJmp) × St)) :=
  haveI : Who := Who.main
  (m.funcs.findIdx? (·.name == fname)).map fun f =>
    (do
      initModule m
      runM (semJL {} m) (.call { code := .fn f, args } (rootStack.map (·, ({} : JmpSt Watch)))) :
      MG Mem (Ret ⊕ LongJmp)).run o { mem := Mem.empty }

/-- How a run ended: the `i32` result in decimal, `poison` for a poison `i32`, or `ub`,
`unsupported`, `jump` (a jump that left the entry function), `other`. -/
def resJ (m : Module) (fname : String := "main") : String :=
  match runJ m fname with
  | some (.ret _ (r, _)) => match r with
    | .ok (.inl (.ret (.int 32 (.val x)))) => toString x.toInt
    | .ok (.inl (.ret (.int 32 .poison))) => "poison"
    | .ok (.inl _) => "other"
    | .ok (.inr _) => "jump"
    | .error (.ub _) => "ub"
    | .error (.unsupported _) => "unsupported"
    | .error _ => "other"
  | some (.div _) => "diverges"
  | none => "no function"

/-- The message of a run that ended with UB or `unsupported`. -/
def whyJ (m : Module) (fname : String := "main") : String :=
  match runJ m fname with
  | some (.ret _ (.error (.ub why), _)) => why
  | some (.ret _ (.error (.unsupported why), _)) => why
  | _ => ""

end LLVM2Lean.Tests.IR.Sjlj
