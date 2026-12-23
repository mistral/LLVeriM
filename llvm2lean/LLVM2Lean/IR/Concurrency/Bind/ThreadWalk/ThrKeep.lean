import LLVM2Lean.IR.Concurrency.Bind.ThreadWalk.WinFollows

/-!
# The root's exit processing keeps no exit handler (`ctl_exit_hh`)

`thrWfS_keep` (`CtlRest.lean`) leaves a thread well formed (`ThrWfS`) or, once the entry function
returned into the start frame (`rootStack`), in exit processing (`ThrExit`: the start frame with its
exit pending, a well-formed stack below), which `CtlWf` does not admit. With no exit handler
(no step of the fragment registers one, `ctl_atexit_keep`), exit processing calls nothing: its move
stays in exit processing (`ctl_exitMain`) or returns the entry function's value below
(`ctl_exitRet`), a well-formed control again; it creates no thread and keeps no handler.
-/

open LLVM2Lean FVM LLVM2Lean.IR FVM.Concurrency FVM.Memory.Binding FVM.Memory.WeakModels

namespace LLVM2Lean.IR.ThreadWalk

/-- **An exit-processing step keeps no exit handler.** -/
theorem exitFrame_hh {pk : Pick} {m : Module} {i : Tid} {e : EnvFrame} {st : List CallFrame}
    {how : EnvExit} (he : e.exit = some how) :
    HT (fun s : StG (GMem pk) => s.atexit.handlers = [])
      (haveI : Who := Who.ofTid i; tstepT (H := GMem pk) {} m i (.mach (.exec (.env e) st)))
      (fun _ s => s.atexit.handlers = []) := by
  letI : Who := Who.ofTid i
  have hn : threadCallAt? m (.exec (.env e) st) = none := by simp [threadCallAt?, he]
  refine tstepT_mach_hh hn ?_
  rw [mstep_exec, map_eq_pure_bind]
  refine HT.bind ?_ fun _ => HT.pure' fun _ h => h
  show HT _ (envStep (H := GMem pk) {} m e) _
  unfold envStep
  simp only [he]
  exact exitStep_hh m e how

/-- **An exit-processing step keeps no exit handler** (`StepCtl` form; with `thrExit_keep`,
`CtlRest.lean`, for the control). -/
theorem ctl_exit_hh {pick : Pick} {m : Module} {i : Tid} {e : EnvFrame} {st : List CallFrame}
    {st₀ : StG (GMem pick)} {how : EnvExit} (hsp : m.spawns = true) (he : e.exit = some how)
    (hat : st₀.atexit.handlers = []) :
    StepCtl pick m i (.mach (.exec (.env e) st)) st₀ fun _ s₁ => s₁.atexit.handlers = [] :=
  stepCtl_hh hsp (exitFrame_hh he) hat

end LLVM2Lean.IR.ThreadWalk
