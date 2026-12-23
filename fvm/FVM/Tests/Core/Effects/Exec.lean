import FVM.Core.Effects.Exec

/-!
# Tests of `FVM.Core.Effects.Exec`

The executable run of a frame semantics over `SemM String Unit Nat`, whose call of `n` emits `n`,
calls `n - 1` unless `n = 0`, and returns `n` plus the callee's result: the run of `3` finishes
with the events of the four activations and the sum, a run out of fuel stops, and an outcome of
the setup ends the run before the machine. `runCall_done` with `runM_call_nil`: a finished run is
the run of the big-step call.
-/

namespace FVM.Tests.Core.Effects.Exec

open FVM

abbrev TM := SemM String Unit Nat

/-- A call of `n` emits `n`, calls `n - 1` unless `n = 0`, and returns `n` plus the result. -/
def F : FrameSem TM Nat Nat Nat where
  init c := do SemM.emit c; pure c
  fstep fr := pure (if fr = 0 then .inr (.inl 0) else .inr (.inr (fr - 1, fr)))
  resume susp r := pure (.inr (r + susp))

/-- An observer that counts the machine steps, with no summary of the configuration. -/
def steps (n : Nat) (_ : Unit) (_ : List Nat) : Nat := n + 1

-- the run of `3`: the four activations' events, and 3 + 2 + 1 + 0
#guard match Exec.runCall F [] (pure 3) Orc.zero () (fun _ => ()) steps 100 0 with
  | (.done evs (.ok r, ()), _) => evs == #[3, 2, 1, 0] && r == 6
  | _ => false
-- out of fuel after two machine steps
#guard match Exec.runCall F [] (pure 3) Orc.zero () (fun _ => ()) steps 2 0 with
  | (.outOfFuel _ _, n) => n == 2
  | _ => false
-- an outcome of the setup ends the run, with no machine step
#guard match Exec.runCall F [] (throw "no entry") Orc.zero () (fun _ => ()) steps 100 0 with
  | (.done evs (.error e, ()), n) => evs.isEmpty && e == "no entry" && n == 0
  | _ => false

/-- `runCall_done`: a finished executable run of `3` is the run of the big-step call of `3`. -/
example {fuel n : Nat} {out : Array Nat} {y : Except String Nat × Unit}
    (h : Exec.runCall F [] (pure 3) Orc.zero () (fun _ => ()) steps fuel 0 = (.done out y, n)) :
    SemM.run (callBig F 3) Orc.zero () = .ret out.toList y := by
  have := Exec.runCall_done F [] (pure 3) Orc.zero () (fun _ => ()) steps fuel 0 n out y h
  simp only [pure_bind, runM_call_nil] at this
  exact this

end FVM.Tests.Core.Effects.Exec
