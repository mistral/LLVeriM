import LLVM2Lean.IR.CallKept.EnvStep
import LLVM2Lean.Tests.IR.CallKept.EnvAct

/-!
# Tests for `LLVM2Lean.IR.CallKept.EnvStep`

* **On runs.** `CallKept` (`keptB`) holds across calls of the C++ runtime's functions
  (`__cxa_allocate_exception`, `__cxa_free_exception`, `__cxa_atexit`), and one step of exit
  processing with a registered handler (`exitStep`) suspends the environment frame on a call of
  the handler, keeping `CallKept`.
* **The obligation.** `envStep_kept` completes `KeepSteps` with the other proved obligations,
  given `fnStep`'s.
-/

namespace LLVM2Lean.Tests.IR.CallKept.EnvStep

open LLVM2Lean FVM LLVM2Lean.IR LLVM2Lean.IR.MemInst LLVM2Lean.IR.CallKept
  LLVM2Lean.Frontend LLVM2Lean.Tests.IR.CallKept LLVM2Lean.Tests.IR.CallKept.EnvAct
/-- The tests run as the main thread of a sequential run. -/
local instance : Who := Who.main

/-! ## On runs -/

/-- An exception object allocated and freed, and an exit handler registered. -/
def ehSrc : String := "
declare ptr @__cxa_allocate_exception(i64)
declare void @__cxa_free_exception(ptr)
declare i32 @__cxa_atexit(ptr, ptr, ptr)
define void @h(ptr %p) {
  ret void
}
define i32 @main() {
  %e = call ptr @__cxa_allocate_exception(i64 4)
  call void @__cxa_free_exception(ptr %e)
  %r = call i32 @__cxa_atexit(ptr @h, ptr null, ptr null)
  ret i32 %r
}"

#guard retI32 (callCheckedAt Orc.zero ehSrc "main") == some (0, true)

/-- Register `@h` as an exit handler, then take one step of exit processing (`exitStep`): the
step's result is a call of `@h` from the suspended environment frame, and `keptB` holds from
before the step to after it. -/
def exitStepChecked (src : String) : Option (Bool × Bool) :=
  match elaborateText src with
  | .error _ => none
  | .ok m =>
    match m.funcs.findIdx? (·.name == "h") with
    | none => none
    | some f =>
      let x : M (Bool × Bool) := do
        initModule m
        let some q := (← getAddrs).funcs[f]? | return (false, false)
        modify fun s => s.setAtexit
          { s.atexit with handlers := [(.ptr (.val q), .ptr (.val Ptr.null))], exiting := true }
        let s₀ ← get
        let r ← exitStep m { decl := 0, args := [], exit := some (.status 0) } (.status 0)
        let s ← get
        let shape := match r with
          | .inr (.inr (c, .env _)) => c.code == .fn f
          | _ => false
        return (shape, keptB (globOf s₀.mem) (globOf s.mem))
      match (x.run Orc.zero { mem := Mem.empty } : T Event (Except Outcome (Bool × Bool) × St)) with
      | .ret _ (.ok r, _) => some r
      | _ => none

#guard exitStepChecked ehSrc == some (true, true)

/-! ## The obligation -/

example (cfg : SemCfg) (m : Module) : ∀ g e, KT (FrameA g (.env e)) (envStep cfg m e) (StepA m g) :=
  envStep_kept cfg m

/-- With `fnStep`'s obligation, the proved obligations complete `KeepSteps`, so every call keeps
`CallKept` (`Module.call_kept_of`). -/
example (cfg : SemCfg) (m : Module)
    (hF : ∀ g fr, KT (FrameA g (.fn fr)) (fnStep cfg m fr) (StepA m g)) : KeepSteps cfg m :=
  ⟨init_kept cfg m, hF, envStep_kept cfg m,
    fun g fr g' r h => fnResume_kept m g g' fr r h, fun g e g' r h => envResume_kept g g' e r h⟩

end LLVM2Lean.Tests.IR.CallKept.EnvStep
