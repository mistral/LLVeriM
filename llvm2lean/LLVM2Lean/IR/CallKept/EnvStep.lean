import LLVM2Lean.IR.CallKept.EnvAct
import LLVM2Lean.IR.CallKept.Libc
import LLVM2Lean.IR.CallKept.Resume

/-!
# The `envStep` obligation

One step of an environment frame (`envStep`, `IR/Sem/Env.lean`) is exit processing (`exitStep`:
call back the latest exit handler, or end the run), a built-in library function (`Libc.prelude`,
`Libc.exec` under `withLimits`, `builtinResult`; `exit` begins exit processing, `beginExit`), a C++
runtime function (`Eh.exec`), or the environment's action (`EnvFrame.step`). Each keeps `CallKept`
from the state it starts in and returns an environment frame's result (`EnvRes`), so from the frame
assertion `CallKept g` it reaches `StepA` (`stepA_of_envRes`): an exit handler is a callback, a
suspension whose link is `CallKept g` of the current global part.

The built-ins' steps are the library's lemmas (`libc_prelude_keeps`, `libc_exec_keeps`,
`withLimits_keeps`, `IR/CallKept/Libc.lean`).
-/

namespace LLVM2Lean.IR.CallKept

open LLVM2Lean FVM LLVM2Lean.IR MemInst
variable {w : Who}

/-! ## The C++ runtime -/

theorem keeps_release {p : Ptr} : Keeps (Eh.release p) := by
  unfold Eh.release checkFree
  simp only [HeapReg.freeNote_mem]
  repeat' (first
    | keeps_struct
    | ((with_reducible refine Keeps.memWrite ?_) <;> (intro mm mm' h; exact callKept_free h))
    | with_reducible exact keeps_fnNofreeAfter
    | ck_keeps_leaf)

theorem keeps_allocate {n : Nat} : Keeps (Eh.allocate n) := by
  unfold Eh.allocate
  repeat' (first
    | keeps_struct
    | with_reducible exact Keeps.emit _
    | with_reducible exact Keeps.chooseInt
    | with_reducible exact keeps_setField
    | ((with_reducible refine Keeps.liftMem ?_) <;> (intro mm a mm' h; exact callKept_malloc h))
    | ck_keeps_leaf)

theorem keeps_ehFree {obj : Val} : Keeps (Eh.free obj) := by
  unfold Eh.free
  repeat' (first
    | keeps_struct
    | with_reducible exact keeps_excBlock
    | with_reducible exact keeps_getPtrField
    | with_reducible exact keeps_release
    | ck_keeps_leaf)

theorem keeps_throw_ {obj tinfo dtor : Val} : Keeps (Eh.throw_ obj tinfo dtor) := by
  unfold Eh.throw_
  repeat' (first
    | keeps_struct
    | with_reducible exact keeps_excBlock
    | with_reducible exact keeps_getPtrField
    | with_reducible exact keeps_asPtr
    | with_reducible exact Keeps.getAddrs
    | with_reducible exact keeps_setField
    | ck_keeps_leaf)

theorem keeps_getExceptionPtr {exn : Val} : Keeps (Eh.getExceptionPtr exn) := by
  unfold Eh.getExceptionPtr
  repeat' (first
    | keeps_struct
    | with_reducible exact keeps_excBlock
    | with_reducible exact keeps_thrownType
    | with_reducible exact keeps_getField
    | ck_keeps_leaf)

theorem keeps_beginCatch {exn : Val} : Keeps (Eh.beginCatch exn) := by
  unfold Eh.beginCatch Eh.caught Eh.setCaught
  repeat' (first
    | keeps_struct
    | with_reducible exact keeps_excBlock
    | with_reducible exact keeps_thrownType
    | with_reducible exact keeps_getField
    | ck_keeps_leaf)

theorem keeps_endCatch : Keeps Eh.endCatch := by
  unfold Eh.endCatch Eh.caught Eh.setCaught
  repeat' (first
    | keeps_struct
    | with_reducible exact keeps_getPtrField
    | with_reducible exact keeps_release
    | ck_keeps_leaf)

theorem keeps_atexit {dtor obj : Val} : Keeps (Eh.atexit dtor obj) := by
  unfold Eh.atexit; ck_keeps

/-- **The C++ runtime functions keep `CallKept`**: they allocate and free exception objects (heap
blocks of family `exc`), write their headers, and update the caught stack and the exit handlers,
outside the memory. -/
theorem keeps_ehExec {f : Eh.Fn} {args : List Val} : Keeps (Eh.exec f args) := by
  unfold Eh.exec
  repeat' (first
    | keeps_struct
    | with_reducible exact keeps_asInt
    | with_reducible exact keeps_allocate
    | with_reducible exact keeps_ehFree
    | with_reducible exact keeps_throw_
    | with_reducible exact keeps_beginCatch
    | with_reducible exact keeps_endCatch
    | with_reducible exact keeps_getExceptionPtr
    | with_reducible exact keeps_atexit
    | ck_keeps_leaf)

/-! ## Built-ins: arguments, limits, results -/

theorem keeps_builtinResult {e : EnvFrame} {dc : Decl} {args : List Val} {v : Val} :
    Keeps (builtinResult e dc args v) := by
  unfold builtinResult
  repeat' (first
    | keeps_struct
    | with_reducible exact keeps_exitParams _ _
    | ck_keeps_leaf)

/-! ## Exit processing -/

/-- **One step of exit processing**: call back the latest exit handler (a suspension of the frame
on a call: its link is `CallKept g` of the current global part), or end the run. -/
theorem keepsR_exitStep {m : Module} {e : EnvFrame} {how : EnvExit} :
    KeepsR EnvRes (exitStep m e how) := by
  unfold exitStep
  repeat' (first
    | keepsR_struct
    | with_reducible exact keeps_asPtr
    | with_reducible exact Keeps.getAddrs
    | with_reducible exact keeps_codeTy _
    | with_reducible exact keeps_func? _ _
    | keepsR_leaf)

/-! ## The assembly -/

/-- **One step of an environment frame keeps `CallKept`** and returns an environment frame's
result (`EnvRes`): exit processing, a built-in (`libc_prelude_keeps`, `libc_exec_keeps` under
`withLimits_keeps`, `keeps_builtinResult`), a C++ runtime function (`keeps_ehExec`), or the
environment's action (`keepsR_envFrameStep`). -/
theorem keepsR_envStep (cfg : SemCfg) (m : Module) (e : EnvFrame) :
    KeepsR EnvRes (envStep cfg m e) := by
  unfold envStep
  repeat' (first
    | with_reducible exact keepsR_exitStep.bind_pure
    | with_reducible exact keepsR_exitStep
    | with_reducible exact keepsR_beginExit.bind_pure
    | with_reducible exact keepsR_beginExit
    | with_reducible exact keepsR_envFrameStep _ _ _ _
    | keepsR_struct
    | with_reducible exact keeps_decl? _ _
    | with_reducible exact libc_prelude_keeps _ _ _
    | with_reducible exact withLimits_keeps (libc_exec_keeps _ _ _ _ _ _)
    | with_reducible exact withLimits_keeps keeps_ehExec
    | with_reducible exact keeps_builtinResult
    | with_reducible exact keeps_checkArgs
    | with_reducible exact keeps_exitParams _ _
    | with_reducible exact keeps_checkFree
    | keepsR_leaf)

/-- **The `envStep` obligation** (`KeepSteps.envStep`): from an environment frame's assertion
`CallKept g`, one step of the frame ends in `StepA`: the frame again or its end, with `CallKept
g`, or its suspension on a callback or an exit handler, linked by `CallKept g` to the current
global part (the callee's snapshot). -/
theorem envStep_kept (cfg : SemCfg) (m : Module) (g : Glob) (e : EnvFrame) :
    KT (FrameA g (.env e)) (envStep cfg m e) (StepA m g) :=
  (keepsR_envStep cfg m e).kt fun _ _ _ h0 hr hk =>
    stepA_of_envRes hr (CallKept.trans h0 hk)

end LLVM2Lean.IR.CallKept
