import LLVM2Lean.Frontend.Elab
import LLVM2Lean.IR.Syntax.Wf
import LLVM2Lean.IR.Sem.Exec

/-!
# Tests of the executable driver (`LLVM2Lean/IR/Sem/Exec.lean`)

The driver's adequacy theorems on an instance: a printing program that registers an exit handler,
run by `Exec.run` and by the reference run `runAt`. The driver finishes (`#guard`), its events are
`runAt`'s trace and its result is `runAt`'s once passed through `Exec.finish`, as `runAt_of_done`
says; the `example`s instantiate the theorems on that program.
-/

namespace LLVM2Lean.Tests.IR.Sem.Exec

open LLVM2Lean FVM LLVM2Lean.IR LLVM2Lean.Frontend

/-- `puts("hi")`, a handler that prints `bye` at exit, and `main` returning 3. -/
def src : String := "
@hi = private constant [3 x i8] c\"hi\\00\"
@bye = private constant [4 x i8] c\"bye\\00\"
@__dso_handle = external hidden global i8
declare i32 @puts(ptr)
declare i32 @__cxa_atexit(ptr, ptr, ptr)
define void @h(ptr %s) {
  %r = call i32 @puts(ptr %s)
  ret void
}
define i32 @main() {
  %1 = call i32 @__cxa_atexit(ptr @h, ptr @bye, ptr @__dso_handle)
  %2 = call i32 @puts(ptr @hi)
  ret i32 3
}"

def mod : Module := (elaborateText src).toOption.getD default

/-- `main`'s function id. -/
def mainId : FnId := (mod.funcs.findIdx? (·.name == "main")).getD 0

/-- The driver's run, with a tap that counts the machine steps. -/
def drive : Exec.Halt Event MCfg MEnd × Nat :=
  Exec.run {} mod (Exec.callSetup mod mainId []) Orc.zero (fun n _ _ => n + 1) 10000 0

/-- How a run ended, as text. -/
def endOf : Except Outcome Ret → String
  | .ok (.ret (.int 32 (.val x))) => s!"ret {x.toNat}"
  | .ok _ => "ret other"
  | .error e => s!"outcome {repr e}"

-- The driver finishes, printing `hi` then the handler's `bye`.
#guard match drive.1 with
  | .done evs y => endOf (Exec.finish y).1 == "ret 3" &&
      String.ofList ((Exec.stdout evs).toList.map fun b => Char.ofNat b.toNat) == "hi\nbye\n"
  | _ => false
-- Its events are the reference run's trace, and its result the reference run's (`runAt_of_done`).
#guard match drive.1, runAt {} mod mainId [] Orc.zero with
  | .done evs y, .ret t r => evs.toList == t && endOf (Exec.finish y).1 == endOf r.1
  | _, _ => false
-- The exit handler ran as part of the run: steps after `main` returned.
#guard drive.2 > 10

/-- **`runAt_of_done` on this program**: the run the `#guard`s compute is the reference run. -/
example (out : Array Event) (y : MEnd) (n : Nat)
    (h : Exec.run {} mod (Exec.callSetup mod mainId []) Orc.zero (fun n _ _ => n + 1) 10000 0 =
      (.done out y, n)) :
    runAt {} mod mainId [] Orc.zero = .ret out.toList (Exec.finish y) :=
  Exec.runAt_of_done {} mod mainId [] Orc.zero _ 10000 0 n out y h

/-- **`run_done` on this program**, at any oracle: a finished driver run is the reference run of
its setup. -/
example (o : Orc) (out : Array Event) (y : MEnd) (n : Nat)
    (h : Exec.run {} mod (Exec.callSetup mod mainId []) o (fun n _ _ => n + 1) 10000 0 =
      (.done out y, n)) :
    (runSetup {} mod (Exec.callSetup mod mainId [])).run o St.init = .ret out.toList y :=
  Exec.run_done {} mod _ o _ 10000 0 n out y h

end LLVM2Lean.Tests.IR.Sem.Exec
