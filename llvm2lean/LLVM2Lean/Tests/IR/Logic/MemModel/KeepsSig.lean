import LLVM2Lean.IR.Spec.KeepsSig
import LLVM2Lean.IR.Sem.Exec
import LLVM2Lean.Frontend.Elab

/-!
# Every call keeps the thread's signal state

`Module.call_keepsSig` (`IR/Spec/KeepsSig.lean`) takes no hypothesis on the module, so it covers a
module that calls the OS entries too, which `Module.call_keepsOs` leaves out
(`Tests/IR/Logic/MemModel/OS.lean`); and runs of programs that call the C library, `write` and the
raw entry (`Intrinsic.syscall`), which end with the signal state they started with.
-/

namespace LLVM2Lean.Tests.IR.Logic.MemModel.KeepsSig

open Std.WP LLVM2Lean FVM LLVM2Lean.IR

section Call

variable [Who] {cfg : SemCfg} {m : Module} {c : CallTarget}

/-- Every call keeps the signal state, in every module: no hypothesis on its calls. -/
example : Fixes StG.sig (Module.call cfg m c) :=
  Module.call_keepsSig cfg m c

/-- The partial-correctness triple behind it, at any signal state. -/
example (v : OS.ThreadSignals SigCtx) :
    Triple (Module.call cfg m c) (fun _ s _ => s.sig = v) (fun _ _ s _ => s.sig = v) (sigE v) :=
  Module.call_sig cfg m c v

/-- The step of every frame keeps it, the environment's included. -/
example (f : CallFrame) : Fixes StG.sig ((sem (H := Mem) cfg m).fstep f) :=
  keepsSig_fstep cfg m f

/-- The intrinsic step keeps it, the raw entry included. -/
example (i : Intrinsic) (args : List Val) (fty : FnTy) :
    Fixes StG.sig (Intrinsic.exec (H := Mem) i args fty cfg) :=
  keepsSig_intrinsicExec i args fty cfg

end Call

/-! ## Runs that keep the signal state -/

/-- A handler's context. -/
def ctx : SigCtx :=
  { kind := .async, signal := 10, info := { signo := 10, uid := 0 }, saved := 6,
    hiddenActive := [0], blocks := [3], errnoAtEntry := some (.int 32 (.val 4)) }

/-- A signal state with every part set. -/
def full : OS.ThreadSignals SigCtx :=
  { mask := 5, contexts := [ctx], forced := true, saved := some 7,
    alternateStack := some (1, 2, 3) }

/-- The signal state a run of `main` returns with, at the zero oracle, from a state holding
`full`; none if the run raises an outcome or does not end. -/
def sigAfter (src : String) : Option (OS.ThreadSignals SigCtx) := do
  let m ← (Frontend.elaborateText src).toOption
  let f ← m.funcs.findIdx? (·.name == "main")
  let setup : M CallTarget := do
    modify (·.setSig full)
    Exec.callSetup m f []
  match (Exec.run {} m setup Orc.zero (fun () _ _ => ()) 100000 ()).1 with
  | .done _ (.ok (.ret _), s) => some s.sig
  | _ => none

/-- `puts`, `malloc` and `free`: no system call. -/
def libcSrc : String := "
@s = constant [3 x i8] c\"hi\\00\"
declare i32 @puts(ptr)
declare ptr @malloc(i64)
declare void @free(ptr)
define i32 @main() {
  %a = call i32 @puts(ptr @s)
  %p = call ptr @malloc(i64 8)
  call void @free(ptr %p)
  ret i32 0
}
"

/-- A call of `write` (a POSIX entry: `Module.noOsCalls` is false). -/
def writeSrc : String := "
@s = constant [3 x i8] c\"hi\\00\"
declare i64 @write(i32, ptr, i64)
define i32 @main() {
  %a = call i64 @write(i32 1, ptr @s, i64 2)
  ret i32 0
}
"

#guard sigAfter libcSrc == some full
#guard sigAfter writeSrc == some full

/-- `m` with every `call` of its functions made a call of the raw entry (`Intrinsic.syscall`). -/
def toRaw (m : Module) : Module :=
  { m with funcs := m.funcs.map fun fn => { fn with blocks := fn.blocks.map fun b =>
      { b with insts := b.insts.map fun
        | .call c => .call { c with callee := .intrinsic (.syscall 0 true) }
        | i => i } } }

/-- The signal state after running `main` of `src` with every call made a raw system call. -/
def sigAfterRaw (src : String) : Option (OS.ThreadSignals SigCtx) := do
  let m ← (Frontend.elaborateText src).toOption
  let m := toRaw m
  let f ← m.funcs.findIdx? (·.name == "main")
  let setup : M CallTarget := do
    modify (·.setSig full)
    Exec.callSetup m f []
  match (Exec.run {} m setup Orc.zero (fun () _ _ => ()) 100000 ()).1 with
  | .done _ (.ok (.ret _), s) => some s.sig
  | _ => none

/-- A call of one function, which `toRaw` makes a raw system call: number 39 (`getpid`). -/
def rawSrc : String := "
declare i64 @f(i64)
define i32 @main() {
  %a = call i64 @f(i64 39)
  ret i32 0
}
"

#guard sigAfterRaw rawSrc == some full

end LLVM2Lean.Tests.IR.Logic.MemModel.KeepsSig
