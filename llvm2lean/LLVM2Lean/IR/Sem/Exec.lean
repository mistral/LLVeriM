import LLVM2Lean.IR.Sem.Run
import FVM.Core.Effects.Exec

/-!
# The executable driver: the LLVM machine in the Core's fuelled loop

(docs: semantics, "The explicit-stack machine"; fidelity, "Executable runs and their speed")

`runAt` is the whole-program run, a least fixpoint (`iter`). It computes when it terminates, but its
unfolding is not tail-recursive, and neither is `iterFuel`: neither survives the 10⁷ steps of a
differential-testing run on the native stack. FVM's driver (`FVM.Core.Trace.Exec`,
`FVM.Core.Effects.Exec`) runs a machine one configuration step at a time in a loop that is a
tail call; this module instantiates it at the LLVM machine.

* `Exec.loop`, `Exec.Halt`, `Exec.loop_done` and `Exec.loop_outOfFuel` are the Core's, exported
  under these names.
* `Exec.run cfg m setup o tap fuel` is the Core's `Exec.runCall` at `sem cfg m`: the setup
  computation (module initialisation, argument construction) from the initial state, then the
  machine from `.call c rootStack` (above the start frame, which runs the exit handlers), at fixed
  oracles `o`. Program output needs no observer: it is the trace's `out fd` events
  (`Exec.output`, `Exec.stdout` for descriptor 1), and the input it read the trace's `inp fd`
  events (`Exec.input`), so the adequacy theorems below cover both.

**Adequacy.** A finished run is the semantics' run of its setup at the same oracles (`runSetup`):
`run_done` (the Core's `runCall_done`), lifted to `runAt` (`runAt_of_done`). So whatever the
executable prints for a run that ended within its fuel is what the semantics says, at those
oracles.
-/

namespace LLVM2Lean.IR

open LLVM2Lean FVM

namespace Exec

export FVM.Exec (Halt loop loop_done loop_outOfFuel)

end Exec

/-! ## The LLVM machine at fixed oracles -/

/-- A machine configuration with the semantic state. -/
abbrev MCfg := MState CallTarget CallFrame Ret × St

/-- How a machine run ends: a result or an outcome, with the final state. -/
abbrev MEnd := Except Outcome Ret × St

/-- The initial state: an empty memory. -/
def St.init : St := { mem := Mem.empty }

/-- One machine step at fixed oracles: the configuration step `SemM.cstep` of `mstep (sem cfg m)`. -/
def machineT (cfg : SemCfg) (m : Module) (o : Orc) : MCfg → T Event (MCfg ⊕ MEnd) :=
  haveI : Who := Who.main
  SemM.cstep (mstep (sem cfg m)) o

/-- The reference run of a setup computation followed by the machine from the call it returns,
above the start frame (`rootStack`, which runs the exit handlers when the call returns). -/
def runSetup (cfg : SemCfg) (m : Module) (setup : M CallTarget) : M Ret :=
  haveI : Who := Who.main
  setup >>= fun c => runM (sem cfg m) (.call c rootStack)

namespace Exec

variable {O : Type}

/-- **The executable run**: `setup` from the initial state, then at most `fuel` machine steps
(the Core's `Exec.runCall` at the LLVM machine). -/
def run (cfg : SemCfg) (m : Module) (setup : M CallTarget) (o : Orc)
    (tap : O → MCfg → List Event → O) (fuel : Nat) (o₀ : O) : Halt Event MCfg MEnd × O :=
  haveI : Who := Who.main
  FVM.Exec.runCall (sem cfg m) rootStack setup o St.init id tap fuel o₀

/-- **A finished executable run is the reference run** at the same oracles (`runCall_done`). -/
theorem run_done (cfg : SemCfg) (m : Module) (setup : M CallTarget) (o : Orc)
    (tap : O → MCfg → List Event → O) (fuel : Nat) (o₀ o' : O) (out : Array Event) (y : MEnd)
    (h : run cfg m setup o tap fuel o₀ = (.done out y, o')) :
    (runSetup cfg m setup).run o St.init = .ret out.toList y :=
  by unfold run at h; unfold runSetup
     exact FVM.Exec.runCall_done _ rootStack setup o St.init id tap fuel o₀ o' out y h

/-- The setup of `runAt`: initialise the module, then call `f` with `args`. -/
def callSetup (m : Module) (f : FnId) (args : List Val) : M CallTarget :=
  haveI : Who := Who.main
  do
    initModule m
    return { code := .fn f, args }

/-- What the entry point makes of the machine's result (`IR.run`): an exception unwinding out of
it is `trap`. -/
def finish : MEnd → MEnd
  | (.ok (.unwind _), s) => (.error .trap, s)
  | y => y

/-- `IR.run` is the machine after `callSetup`, its result passed through `finish`. -/
theorem run_eq_finish (cfg : SemCfg) (m : Module) (f : FnId) (args : List Val) (o : Orc)
    (s : St) : (IR.run cfg m f args).run o s =
      finish <$> (runSetup cfg m (callSetup m f args)).run o s := by
  simp only [IR.run, runSetup, callSetup, bind_assoc, pure_bind]
  rw [SemM.run_bind, SemM.run_bind, map_eq_pure_bind, bind_assoc]
  congr 1; funext p; obtain ⟨r, s'⟩ := p
  cases r with
  | error e => rfl
  | ok u =>
    show SemM.run (_ >>= _) o s' = _ >>= _
    rw [SemM.run_bind]
    congr 1; funext q; obtain ⟨r', s''⟩ := q
    cases r' with
    | error e => rfl
    | ok r => cases r <;> rfl

/-- **The driver agrees with `runAt`**: a run of `f` that finishes within its fuel has exactly the
trace of the reference run `runAt`, and its result is `runAt`'s once passed through `finish`. -/
theorem runAt_of_done (cfg : SemCfg) (m : Module) (f : FnId) (args : List Val) (o : Orc)
    (tap : O → MCfg → List Event → O) (fuel : Nat) (o₀ o' : O) (out : Array Event) (y : MEnd)
    (h : run cfg m (callSetup m f args) o tap fuel o₀ = (.done out y, o')) :
    runAt cfg m f args o = .ret out.toList (finish y) := by
  have := run_eq_finish cfg m f args o St.init
  rw [run_done cfg m _ o tap fuel o₀ o' out y h] at this
  rw [runAt]
  exact this.trans (by simp [Functor.map, T.bind])

/-- The output of a run to file descriptor `fd`: the bytes of its trace's `out fd` events, in
order (docs: library functions, "Output as trace events"). It is a function of the trace, so
`runAt_of_done` covers it. -/
def output (fd : Nat) (evs : Array Event) : ByteArray :=
  evs.foldl (init := .empty) fun acc e => match e with
    | .out d bs => if d = fd then bs.foldl ByteArray.push acc else acc
    | _ => acc

/-- Standard output of a run: its output to file descriptor 1 (`output`). -/
def stdout (evs : Array Event) : ByteArray := output 1 evs

/-- The input a run read from file descriptor `fd`: the bytes of its trace's `inp fd` events, in
order, which the environment supplied (docs: library functions, "Output as trace events"). -/
def input (fd : Nat) (evs : Array Event) : ByteArray :=
  evs.foldl (init := .empty) fun acc e => match e with
    | .inp d bs => if d = fd then bs.foldl ByteArray.push acc else acc
    | _ => acc

/-- The file descriptors a run's trace writes to (`out` events) and reads from (`inp` events), each
list in the order of its first event. -/
def descriptors (evs : Array Event) : List Nat × List Nat :=
  let add (l : List Nat) (d : Nat) := if l.contains d then l else l ++ [d]
  evs.foldl (init := ([], [])) fun (os, is) e => match e with
    | .out d _ => (add os d, is)
    | .inp d _ => (os, add is d)
    | _ => (os, is)

end Exec

end LLVM2Lean.IR
