import FVM.Libraries.OS

/-!
# The OS library's core on a toy instance

Checks of the core of the library `OS`: the words' numbers decode and keep distinct words apart;
the state's maps (versions, counters, the values lock-free readers read); the start installed;
the answers that fit a question; and kernel critical sections run by `OSOps.run` over a toy
instance whose state is the OS state itself and whose oracle answers from a list.
-/

namespace FVM.Tests.OS

open FVM FVM.OS FVM.Concurrency FVM.Memory FVM.Memory.WeakModels

/-! ## Words -/

/-- A few words of every kind. -/
def words : List Word :=
  [.tableLock, .slot 0, .slot 3, .tableSharers, .referenceCount 0, .referenceCount 7, .offsetLock 2,
    .flagsLock 2, .pipe 1, .fileSystemLock, .workingDirectory, .umask, .signalLock, .futexLock 4096,
    .futexWaiters 4096, .futexQueued [], .futexQueued [2, 0], .futexQueued [0, 1]]

#guard words.all fun w => Word.ofIndex w.index == some w
#guard (words.map Word.index).eraseDups.length == words.length
#guard (words.filter Word.drawn).length == 5
#guard Touch.fits .lock .tableLock && !Touch.fits .lock (.referenceCount 0)
#guard Touch.fits (.update .relaxed true) (.referenceCount 0) &&
    !Touch.fits (.update .relaxed false) (.slot 0)
#guard Touch.fits (.peek .acquire) .tableSharers && Touch.fits (.peek .relaxed) (.slot 1)
#guard !Touch.fits (.put .release) .umask

/-! ## The state and the start -/

/-- The descriptors `0` to `2` on outside streams `0` to `2`. -/
def standardDescriptors : List (Nat × Description) :=
  [(0, { target := .stream 0, mode := .read }), (1, { target := .stream 1, mode := .write }),
    (2, { target := .stream 2, mode := .write })]

/-- User `1000` of group `100`. -/
def user : Credentials :=
  { uid := 1000, euid := 1000, suid := 1000, fsuid := 1000, gid := 100, egid := 100, sgid := 100,
    fsgid := 100, groups := [] }

/-- A start: the three descriptors, process `42` of parent `1`. -/
def st0 : Start :=
  { descriptors := standardDescriptors, pid := 42, ppid := 1, workingDirectory := 5, umask := 18,
    credentials := user }

/-- The state after the start, the thread `[]` starting. -/
def s0 : State Unit := (State.init ()).start [] st0

#guard s0.started && s0.pid == 42 && s0.ppid == 1 && s0.fileSystem.workingDirectory == 5
#guard s0.kernelTids == [([], 42)] && s0.credentials == [([], user)]
#guard s0.slotAt 1 == .open 1 false && s0.slotAt 3 == .free
#guard s0.wordValue (.slot 0) == 1 && s0.wordValue (.slot 2) == 3 && s0.wordValue (.slot 9) == 0
#guard s0.wordValue (.referenceCount 2) == 1 && s0.wordValue .tableSharers == 1 &&
    s0.wordValue .umask == 18
#guard s0.wordValue .workingDirectory == 5 && s0.wordValue .tableLock == 0
#guard s0.next == 3 && (s0.descriptionAt 2).map (·.target) == some (.stream 2)
#guard ((s0.bump .tableLock).bump .tableLock).version .tableLock == 2 &&
    (s0.bump .tableLock).version (.slot 0) == 0
#guard ((s0.setCounter .umask 7).setCounter .umask 9).counterAt .umask == 9
#guard (s0.bump .tableLock).bump .signalLock == (s0.bump .tableLock).bump .signalLock
#guard s0 != State.init ()

/-- A futex queue with two waiters at `4096` and one woken thread. -/
def queues0 : FutexQueues := { waiting := [(4096, [[1, 0], [2, 0]])], woken := [[3, 0]] }

#guard queues0.state.waiters 4096 == [[1, 0], [2, 0]] && queues0.state.waiters 8 == []
#guard FutexQueues.ofState queues0.state [8, 4096, 4096] == queues0
#guard queues0.queued [2, 0] && !queues0.queued [3, 0]
#guard ({ s0 with futex := queues0 }).wordValue (.futexQueued [1, 0]) == 1

/-! ## Answers -/

#guard Answer.fits (.input 0 4) (.bytes [1, 2, 3]) && !Answer.fits (.input 0 2) (.bytes [1, 2, 3])
#guard Answer.fits (.output 1 4) (.number 4) && !Answer.fits (.output 1 4) (.number 5)
#guard Answer.fits (.output 1 4) (.fail ⟨5⟩) && !Answer.fits (.clock 0 9) (.fail ⟨22⟩)
#guard Answer.fits (.clock 1 9) (.time 9) && !Answer.fits (.clock 1 9) (.time 8)
#guard Answer.fits .start (.start st0) && !Answer.fits .start .none
#guard !Answer.fits .ppid (.bytes [])

/-! ## Sections run on a toy instance

The toy's OS state is the whole language state (`Lens.self`); its extension logs every touch, the
events and the bytes copied out, so that a run shows the touches the runner issued. -/

/-- The toy's extension: the touches issued, the events, the caller's memory. -/
structure Toy where
  log : List (Word × Touch) := []
  events : List StreamEvent := []
  memory : List UInt8 := []
  deriving DecidableEq, Repr

/-- The toy's monad. -/
abbrev ToyMonad := SemM String (State Toy) StreamEvent

/-- Change the toy's extension. -/
def onToy (f : Toy → Toy) : ToyMonad Unit :=
  modifyThe (State Toy) fun s => { s with extension := f s.extension }

/-- Log one touch. -/
def logTouch (t : Word × Touch) : ToyMonad Unit := onToy fun x => { x with log := x.log ++ [t] }

/-- The environment of the toy: an outside stream takes every byte. -/
def toyAsk : Ask → ToyMonad Answer
  | .output _ n => pure (.number n)
  | _ => pure .none

/-- The toy's instance: the defaults' values, every touch logged. -/
def toyOps : OSOps String (State Toy) StreamEvent (State Toy) Unit Toy :=
  let base : OSOps String (State Toy) StreamEvent (State Toy) Unit Toy :=
    OSOps.ofLens (Lens.self _) id (fun _ n => pure ((List.range n).map Nat.toUInt8))
      (fun _ b => onToy fun x => { x with memory := b }) toyAsk
      (fun e => onToy fun x => { x with events := x.events ++ [e] })
  { base with
    lock := fun w => logTouch (w, .lock)
    unlock := fun w => logTouch (w, .lock)
    peek := fun w o => do logTouch (w, .peek o); base.peek w o
    put := fun w o _ => logTouch (w, .put o)
    update := fun w o f g => do logTouch (w, .update o f); base.update w o f g }

/-- The description a slot's value names, if any. -/
def descriptionOf (v : Int) : Option Nat := if v ≤ 0 then none else some (v.toNat - 1)

/-- A toy section, a write of `n` bytes to descriptor `k`: under the table's lock, it reads the
slot, takes a fully ordered reference on the description it finds, and writes the caller's bytes
to the outside stream; an empty slot fails with error `9`. -/
def writeSection : Spec Toy (Nat × Nat) Unit Result where
  locks _ _ := [.tableLock]
  peeks a _ := [(.slot a.1, .relaxed)]
  copyIn a _ vs := (vs.head? >>= descriptionOf).map fun _ => ((), a.2)
  update _ _ vs := (vs.head? >>= descriptionOf).map fun d =>
    { word := .referenceCount d, ordering := .relaxed, fenced := true, function := .add 1 }
  ask a s vs := match (vs.head? >>= descriptionOf) >>= s.descriptionAt with
    | some { target := .stream e, .. } => .output e a.2
    | _ => .none
  step a ans seen s := match ans with
    | .number n =>
      (s, { result := .value n, events := [.output a.1 (seen.bytes.take n)],
            puts := [{ word := .workingDirectory, ordering := .release, value := 0 }] })
    | _ => (s, { result := .error ⟨9⟩ })

/-- The toy's state after the start. -/
def t0 : State Toy := (State.init {}).start [] st0

/-- A run of a section from a state: its result and the state after, if it ended. -/
def runOn (sp : Spec Toy (Nat × Nat) Unit Result) (a : Nat × Nat) (s : State Toy) :
    Option (Option Result × State Toy) :=
  match ((toyOps.run sp a).run Orc.zero s).toOption with
  | some (_, .ok r, s') => some (r, s')
  | _ => none

-- A write of three bytes to descriptor 1: the touches of `Spec.trace` in order, the bytes as an
-- event, a reference taken, the versions of the table's lock and of the stored word grown by one.
#guard match runOn writeSection (1, 3) t0 with
  | some (some r, s) =>
    r == .value 3 &&
    s.extension.log == writeSection.trace (1, 3) t0 [2]
      (writeSection.step (1, 3) (.number 3)
        { peeks := [2], update := some 1, bytes := [0, 1, 2] } t0).2 &&
    s.extension.log == [(.tableLock, .lock), (.slot 1, .peek .relaxed),
      (.referenceCount 1, .update .relaxed true), (.workingDirectory, .put .release),
      (.tableLock, .lock)] &&
    s.extension.events == [.output 1 [0, 1, 2]] && s.counterAt (.referenceCount 1) == 2 &&
    s.version .tableLock == 1 && s.version .workingDirectory == 1
  | _ => false

-- An empty slot: no update, no bytes, error 9; the lock still taken and released.
#guard match runOn writeSection (5, 3) t0 with
  | some (some r, s) => r == .error ⟨9⟩ &&
      s.extension.log == [(.tableLock, .lock), (.slot 5, .peek .relaxed), (.tableLock, .lock)] &&
      s.extension.events == [] && s.version .tableLock == 1
  | _ => false

-- A section that cannot run: no touch, the state unchanged.
#guard match runOn { writeSection with ready := fun _ _ => false } (1, 3) t0 with
  | some (none, s) => s == t0
  | _ => false

/-- The toy section's touches fit their words' classes. -/
theorem writeSection_touchesOk : writeSection.TouchesOk := by
  refine ⟨fun a s w hw => ?_, fun a s vs u hu => ?_, fun a ans seen s p hp => ?_⟩
  · simp [writeSection] at hw; subst hw; rfl
  · simp only [writeSection, Option.map_eq_some_iff] at hu
    obtain ⟨d, -, rfl⟩ := hu
    rfl
  · simp only [writeSection] at hp
    split at hp <;> simp_all [Touch.fits, Word.drawn]

/-- `Spec.trace_fits` applies to the toy section. -/
example (a : Nat × Nat) (ans : Answer) (seen : Seen) (s s₁ : State Toy) (vs : List Int) :
    ∀ t ∈ writeSection.trace a s vs (writeSection.step a ans seen s₁).2,
      Touch.fits t.2 t.1 = true :=
  Spec.trace_fits writeSection_touchesOk a ans seen s s₁ vs

#guard ((writeSection.trace (1, 3) t0 [2] { result := Result.value 0 }).filter
    (·.2.isUpdate)).length == 1
#guard Result.raw (.error ⟨9⟩) == -9 && Result.raw (.value 3) == 3
#guard UpdateFunction.apply (.compareExchange 1 0) 1 == some 0 &&
    UpdateFunction.apply (.compareExchange 1 0) 2 == none

end FVM.Tests.OS
