import LLVM2Lean.IR.Progress.Rule2
import LLVM2Lean.Frontend.Elab

/-!
# Tests for `LLVM2Lean.IR.Progress.Rule2`

Rule 2 (`sem_total`) on concrete programs: the fuelled driver ends a silent infinite loop by
running out of fuel, never by a diverging step (`loop_ne_stuck`), and a returning `main` is
`done`; the adequacy corollaries instantiate at any module.
-/

namespace LLVM2Lean.Tests.IR.Progress.Rule2

open LLVM2Lean FVM LLVM2Lean.IR LLVM2Lean.Frontend
variable {w : Who}

/-- `corpus/stage0/fidelity/infloop.ll`. -/
def infloop : String := "
define i32 @main() {
entry:
  br label %h
h:
  br label %h
}"

def ret7 : String := "
define i32 @main() {
  ret i32 7
}"

/-- How the fuelled driver ends a run of `main`. -/
def haltKind (src : String) (fuel : Nat) : String :=
  match elaborateText src with
  | .error e => s!"error: {e}"
  | .ok m =>
    match m.funcs.findIdx? (·.name == "main") with
    | none => "no main"
    | some f =>
      match (Exec.run {} m (Exec.callSetup m f []) Orc.zero (fun (_ : Unit) _ _ => ()) fuel ()).1 with
      | .done .. => "done"
      | .outOfFuel .. => "outOfFuel"
      | .stuck .. => "stuck"

#guard haltKind infloop 1000 == "outOfFuel"
#guard haltKind ret7 1000 == "done"

/-- The driver is never stuck on any LLVM program, at any fuel. -/
example (m : Module) (o : Orc) (n : Nat) (x : MCfg) (evs : Array Event) :
    Exec.loop (machineT {} m o) id (fun (_ : Unit) _ _ => ()) n #[] () x ≠ (.stuck evs, ()) :=
  loop_ne_stuck {} m o _ n #[] () x evs ()

/-- Every call of every module is classified (halts, frame-blind `mustprogress` violation, or
infinite trace). -/
example {w : Who} (m : Module) (o : Orc) (c : CallTarget) (s₀ : St) :=
  llvm_callBig_classify (w := w) {} m o c s₀

/-- The reference semantics of a call is the run of the machine's step sequence. -/
example (m : Module) (o : Orc) (c : CallTarget) (s₀ : St) :
    (Module.call {} m c).run o s₀ = (SemM.machineStep (sem {} m) o).run (.call c [], s₀) :=
  llvm_callBig_run_eq {} m o c s₀

end LLVM2Lean.Tests.IR.Progress.Rule2
