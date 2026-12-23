import FVM.Libraries.OS.Linux.Calls.Basic
import FVM.Libraries.OS.Ops

/-!
# A toy instance that runs calls of the kernel's table

The calls' tests run their sections on a toy instance: its language state is the OS state itself
(`Lens.self`), its extension a byte memory addressed by `Nat`, an oracle that answers from a list,
and a log of every touch, question and event. `runCall` runs a call's sections one after another,
as an instance runs them in successive steps, until the call returns, ends or reaches a case the
library does not model.
-/

namespace FVM.Tests.OS.Linux

open FVM FVM.OS FVM.OS.Linux FVM.Memory

/-- The toy's extension: the caller's memory, the oracle's answers still to give, and the log of
touches, questions and events. -/
structure Toy where
  /-- the caller's memory, byte `a` at index `a` -/
  memory : List UInt8 := List.replicate 64 0
  /-- the oracle's answers, in order; `Answer.none` once spent -/
  answers : List Answer := []
  /-- the touches issued, in order -/
  log : List (Word × Touch) := []
  /-- the questions asked, in order -/
  asked : List Ask := []
  /-- the events for the outside world, in order -/
  events : List StreamEvent := []
  deriving DecidableEq, Repr

/-- The toy's monad. -/
abbrev ToyMonad := SemM String (State Toy) StreamEvent

/-- Change the toy's extension. -/
def onToy (f : Toy → Toy) : ToyMonad Unit :=
  modifyThe (State Toy) fun s => { s with extension := f s.extension }

/-- Log one touch. -/
def logTouch (t : Word × Touch) : ToyMonad Unit := onToy fun x => { x with log := x.log ++ [t] }

/-- The oracle: no answer to `Ask.none`; to any other question, the next answer of the list,
the question logged. -/
def toyAsk : Ask → ToyMonad Answer
  | .none => pure .none
  | q => do
    let s ← getThe (State Toy)
    let x := s.extension
    modifyThe (State Toy) fun s =>
      { s with extension := { x with answers := x.answers.drop 1, asked := x.asked ++ [q] } }
    return x.answers.headD .none

/-- The caller's bytes at address `p`, `n` of them. -/
def toyCopyIn (p n : Nat) : ToyMonad (List UInt8) := do
  return ((← getThe (State Toy)).extension.memory.drop p).take n

/-- Bytes written to the caller's memory at address `p`. -/
def toyCopyOut (p : Nat) (b : List UInt8) : ToyMonad Unit :=
  onToy fun x => { x with memory := x.memory.take p ++ b ++ x.memory.drop (p + b.length) }

/-- The toy's instance: the default touches' values, each touch logged. -/
def toyOps : OSOps String (State Toy) StreamEvent (State Toy) Nat Toy :=
  let base : OSOps String (State Toy) StreamEvent (State Toy) Nat Toy :=
    OSOps.ofLens (Lens.self _) id toyCopyIn toyCopyOut toyAsk
      (fun e => onToy fun x => { x with events := x.events ++ [e] })
  { base with
    lock := fun w => logTouch (w, .lock)
    unlock := fun w => logTouch (w, .lock)
    peek := fun w o => do logTouch (w, .peek o); base.peek w o
    put := fun w o _ => logTouch (w, .put o)
    update := fun w o f g => do logTouch (w, .update o f); base.update w o f g }

/-- **One section run** on the toy from state `s`: its result (`none` when it cannot run yet) and
the state after, if the run ended without an error. -/
def runSection {R : Type} (sp : Spec Toy Unit Nat R) (s : State Toy) :
    Option (Option R × State Toy) :=
  match ((toyOps.run sp ()).run Orc.zero s).toOption with
  | some (_, .ok r, s') => some (r, s')
  | _ => none

/-- **A call run** from phase `c`, its sections given by `pick`, at most `fuel` of them: what the
call does once it no longer goes on, and the state after. -/
def runCall {C : Type} (pick : C → Spec Toy Unit Nat (Next C)) : Nat → C → State Toy →
    Option (Next C × State Toy)
  | 0, _, _ => none
  | fuel + 1, c, s =>
    match runSection (pick c) s with
    | some (some (.step c'), s') => runCall pick fuel c' s'
    | some (some n, s') => some (n, s')
    | _ => none

/-- The descriptors `0` to `2` on outside streams `0` to `2`; descriptor `0` reads, `1` and `2`
write. -/
def standardDescriptors : List (Nat × Description) :=
  [(0, { target := .stream 0, mode := .read }), (1, { target := .stream 1, mode := .write }),
    (2, { target := .stream 2, mode := .write })]

/-- User `1000` of group `100`. -/
def user : Credentials :=
  { uid := 1000, euid := 1000, suid := 1000, fsuid := 1000, gid := 100, egid := 100, sgid := 100,
    fsgid := 100, groups := [] }

/-- A start with descriptors `descriptors`: process `42` of parent `1`, working directory `5`,
mask `0o22`. -/
def startWith (descriptors : List (Nat × Description)) : Start :=
  { descriptors, pid := 42, ppid := 1, workingDirectory := 5, umask := 0o22, credentials := user }

/-- The toy's state after a start with `descriptors`, thread `[]` starting, the oracle to answer
`answers`. -/
def startedWith (descriptors : List (Nat × Description)) (answers : List Answer := []) :
    State Toy :=
  (State.init { answers }).start [] (startWith descriptors)

/-- The toy's state after the standard start. -/
def t0 (answers : List Answer := []) : State Toy := startedWith standardDescriptors answers

/-- The state `s` with its table shared by `n` threads. -/
def shared (s : State Toy) (n : Int := 2) : State Toy := s.setCounter .tableSharers n

end FVM.Tests.OS.Linux
