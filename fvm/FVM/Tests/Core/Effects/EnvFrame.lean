import FVM.Core.Effects.EnvFrame

/-!
# Tests for `FVM.Core.Effects.EnvFrame`

The decoder on two allowed sets: every action, and a call that must return without calling back
(only `ret` and `unwind`), whose fallback is `ret`. The callback target among two and among three
targets: each picked by the answer of its index, the answers past the last wrapping around.

Then an instance of the environment frame: **host calls over a toy linear memory**, in the manner of
WebAssembly imports. A host call may rewrite the whole memory (one answer per cell: `0` keeps it,
`n + 1` writes `n`), and its import declares what it may do: return, call the module's exports
back, exit (`proc_exit`), never return. A module whose `main` calls an import, and whose function
`f` writes to cell `f - 1`, is run by the big step and by the machine, each run by both. The host's
model takes `ret`, `callback`, `spin`, `abort` and `exit`, and its fallbacks; it never allows
`unwind` and always has a fallback, so two variants take the other two actions: one whose imports
may unwind, and one whose never-returning imports have no fallback (`none`). With two exports, the
target answer picks the function called back, the second export's included.
-/

namespace FVM.Tests.Core.Effects.EnvFrame

open FVM

/-- Every action but `none`. -/
def all : EnvAct → Bool
  | .none => false
  | _ => true

/-- A call that returns or unwinds, and nothing else. -/
def retOrUnwind : EnvAct → Bool
  | .ret | .unwind => true
  | _ => false

#guard (List.range 7).map (EnvAct.decode all .ret) ==
  [.ret, .unwind, .exit, .abort, .spin, .callback, .ret]
#guard (List.range 7).map (EnvAct.decode retOrUnwind .ret) ==
  [.ret, .unwind, .ret, .ret, .ret, .ret, .ret]

example (k : Nat) : EnvAct.decode retOrUnwind .ret k ≠ .callback :=
  EnvAct.decode_ne rfl (by decide)

example (k : Nat) : retOrUnwind (EnvAct.decode retOrUnwind .ret k) = true :=
  EnvAct.decode_allowed (fun _ => rfl) (by
    rcases EnvAct.decode_cases retOrUnwind .ret k with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
    · exact EnvAct.ofAnswer_ne_none k
    · decide)

example : ∃ k, EnvAct.decode retOrUnwind .ret k = .unwind := EnvAct.decode_onto rfl (by decide)

/-! ## The callback target -/

-- Each target is picked by the answer of its index; past the last, the answers wrap around.
#guard (List.range 5).map (EnvModel.target [7, 8]) == [7, 8, 7, 8, 7]
#guard (List.range 7).map (EnvModel.target [7, 8, 9]) == [7, 8, 9, 7, 8, 9, 7]

example : EnvModel.target [7, 8, 9] 1 = 8 := EnvModel.target_of_lt (by decide)
example : ∃ k < [7, 8, 9].length, EnvModel.target [7, 8, 9] k = 9 :=
  EnvModel.target_onto (by decide)

/-! ## A second instance: host calls over a toy memory -/

namespace Host

/-- The state: a linear memory the host may rewrite, and the oracle counters. -/
structure St where
  mem : List Nat
  ticks : Ticks := {}

instance : HasTicks St where
  ticks s := s.ticks
  setTicks s t := { s with ticks := t }
  ticks_setTicks _ _ := rfl
  setTicks_ticks _ := rfl
  setTicks_setTicks _ _ _ := rfl

/-- How a run ends early. -/
inductive Out where
  | trap
  | exit (c : Nat)
  | unsupported
  | ub
  deriving DecidableEq, Repr

/-- The monad: a host call's return emits its import's id. -/
abbrev HM := SemM Out St Nat

/-- An import and its guarantees. -/
structure Import where
  id : Nat
  arity : Nat
  /-- The host may call the module's exports. -/
  callsBack : Bool := true
  /-- The host may end the program. -/
  mayExit : Bool := false
  /-- The import never returns. -/
  noReturn : Bool := false

/-- A host call in progress. -/
structure HostFr where
  imp : Import
  args : List Nat
  started : Bool := false

/-- A frame: a function of the module (its index, program point and accumulator), or a host
call. -/
inductive Fr where
  | fn (f pc acc : Nat)
  | host (h : HostFr)

/-- What a call enters. -/
inductive Code where
  | fn (f : Nat)
  | imp (i : Import)

abbrev Call := Code × List Nat

/-- The host rewrites the memory: one answer per cell, `0` keeps it, `n + 1` writes `n`. -/
def havoc : HM Unit := do
  let mem ← (← get).mem.mapM fun v => do
    let a ← chooseEnv
    pure (if a = 0 then v else a - 1)
  modify fun s => { s with mem }

/-- The host-call model of a module that exports the functions `exports`. -/
def model (exports : List Nat) : EnvModel Out St Nat HostFr Fr Call Nat Nat where
  frame := .host
  effect := some fun _ _ => havoc
  unsupported _ := .unsupported
  started h := h.started
  checks h := if h.args.length = h.imp.arity then pure { h with started := true } else throw .trap
  targets _ := pure exports
  allowed h canCall
    | .ret => !h.imp.noReturn
    | .unwind => false
    | .exit => h.imp.mayExit
    | .abort | .spin => true
    | .callback => h.imp.callsBack && canCall
    | .none => false
  fallback h := if h.imp.noReturn then .abort else .ret
  ret h := do
    SemM.emit h.imp.id
    return (← chooseEnv) % 2 ^ 32
  unwind _ := throw .unsupported
  exit _ c := throw (.exit c)
  abort := .trap
  call _ f := do return (.fn f, [(← chooseEnv) % 2 ^ 32])
  noAction _ := .ub
  exiting _ := false
  exitResume _ r := pure (.inr r)
  receive _ _ := pure ()

/-- The same host, but on a state that does not give it the whole memory. -/
def partialModel (exports : List Nat) : EnvModel Out St Nat HostFr Fr Call Nat Nat :=
  { model exports with effect := none }

/-- The same host, whose imports may also unwind. The toy has no exceptions, so an unwind is
`unsupported` (the model's `unwind`). -/
def unwindModel (exports : List Nat) : EnvModel Out St Nat HostFr Fr Call Nat Nat :=
  { model exports with allowed := fun h c a => a == .unwind || (model exports).allowed h c a }

/-- The same host, whose never-returning imports have no fallback: a disallowed answer there is
`none`, which the toy judges UB (the model's `noAction`). -/
def noFallbackModel (exports : List Nat) : EnvModel Out St Nat HostFr Fr Call Nat Nat :=
  { model exports with fallback := fun h => if h.imp.noReturn then .none else .ret }

/-- The module: `main` (function 0) calls `imp` with its argument and returns the result plus the
first cell; every other function `f` writes its argument to cell `f - 1` and returns it plus
one. -/
def sem (M : EnvModel Out St Nat HostFr Fr Call Nat Nat) (imp : Import) :
    FrameSem HM Call Fr Nat where
  init
    | (.fn f, args) => pure (.fn f 0 (args.headD 0))
    | (.imp i, args) => pure (.host { imp := i, args })
  fstep
    | .fn 0 0 acc => pure (.inr (.inr ((.imp imp, [acc]), .fn 0 1 acc)))
    | .fn 0 _ acc => do return .inr (.inl (acc + (← get).mem.headD 0))
    | .fn f _ acc => do
      modify fun s => { s with mem := s.mem.set (f - 1) acc }
      return .inr (.inl (acc + 1))
    | .host h => M.step h
  resume
    | .fn f pc _, r => pure (.inl (.fn f (pc + 1) r))
    | .host h, r => M.resume h r

/-- A run of `main 5` on memory `[10, 20]`, environment answers `env`: the events, the result or
the outcome, and the final memory; by the big step and by the machine. -/
def obs (x : HM Nat) (env : List Nat) : Option (List Nat × (Out ⊕ Nat) × List Nat) :=
  (x.run (Orc.ofList [] env) { mem := [10, 20] }).toOption.map fun (l, r, s) =>
    (l, (match r with | .ok v => .inr v | .error e => .inl e), s.mem)

def big (M : EnvModel Out St Nat HostFr Fr Call Nat Nat) (imp : Import) (env : List Nat) :=
  obs (callBig (sem M imp) (.fn 0, [5])) env
def mach (M : EnvModel Out St Nat HostFr Fr Call Nat Nat) (imp : Import) (env : List Nat) :=
  obs (runM (sem M imp) (.call (.fn 0, [5]) [])) env

def imp0 : Import := { id := 7, arity := 1 }

-- The zero oracle: the host writes nothing and returns `0`.
#guard big (model [1]) imp0 [] == some ([7], .inr 10, [10, 20])
#guard mach (model [1]) imp0 [] == some ([7], .inr 10, [10, 20])
-- Havoc (the second cell becomes 3), then `ret` with 42.
#guard big (model [1]) imp0 [0, 4, 0, 42] == some ([7], .inr 52, [10, 3])
#guard mach (model [1]) imp0 [0, 4, 0, 42] == some ([7], .inr 52, [10, 3])
-- `callback` (answer 5) into function 1 with 9, which writes 9 to the first cell; the host acts
-- again (havoc keeps both cells) and returns 1.
#guard big (model [1]) imp0 [0, 0, 5, 0, 9, 0, 0, 0, 1] == some ([7], .inr 10, [9, 20])
#guard mach (model [1]) imp0 [0, 0, 5, 0, 9, 0, 0, 0, 1] == some ([7], .inr 10, [9, 20])
-- Two exports: the target answer (the fourth) picks the function called back. Answer 1 calls the
-- second export, function 2, which writes 9 to the second cell, and `main` returns 1 plus 10;
-- answer 2 wraps around to the first export, answer 3 to the second.
#guard big (model [1, 2]) imp0 [0, 0, 5, 1, 9, 0, 0, 0, 1] == some ([7], .inr 11, [10, 9])
#guard mach (model [1, 2]) imp0 [0, 0, 5, 1, 9, 0, 0, 0, 1] == some ([7], .inr 11, [10, 9])
#guard big (model [1, 2]) imp0 [0, 0, 5, 2, 9, 0, 0, 0, 1] == some ([7], .inr 10, [9, 20])
#guard mach (model [1, 2]) imp0 [0, 0, 5, 2, 9, 0, 0, 0, 1] == some ([7], .inr 10, [9, 20])
#guard big (model [1, 2]) imp0 [0, 0, 5, 3, 9, 0, 0, 0, 1] == some ([7], .inr 11, [10, 9])
#guard mach (model [1, 2]) imp0 [0, 0, 5, 3, 9, 0, 0, 0, 1] == some ([7], .inr 11, [10, 9])
-- `spin` (answer 4): the frame steps again, then returns 3.
#guard big (model [1]) imp0 [0, 0, 4, 0, 0, 0, 3] == some ([7], .inr 13, [10, 20])
#guard mach (model [1]) imp0 [0, 0, 4, 0, 0, 0, 3] == some ([7], .inr 13, [10, 20])
-- `abort` (answer 3).
#guard big (model [1]) imp0 [0, 0, 3] == some ([], .inl .trap, [10, 20])
#guard mach (model [1]) imp0 [0, 0, 3] == some ([], .inl .trap, [10, 20])
-- `exit` (answer 2) is not allowed: the fallback `ret`, with 6.
#guard big (model [1]) imp0 [0, 0, 2, 6] == some ([7], .inr 16, [10, 20])
#guard mach (model [1]) imp0 [0, 0, 2, 6] == some ([7], .inr 16, [10, 20])
-- An import that may exit: status 42.
#guard big (model [1]) { imp0 with mayExit := true } [0, 0, 2, 42] ==
  some ([], .inl (.exit 42), [10, 20])
#guard mach (model [1]) { imp0 with mayExit := true } [0, 0, 2, 42] ==
  some ([], .inl (.exit 42), [10, 20])
-- `unwind` (answer 1) is never allowed: `ret`.
#guard big (model [1]) imp0 [0, 0, 1, 6] == some ([7], .inr 16, [10, 20])
#guard mach (model [1]) imp0 [0, 0, 1, 6] == some ([7], .inr 16, [10, 20])
-- No callback without an export, nor from an import that does not call back.
#guard big (model []) imp0 [0, 0, 5, 6] == some ([7], .inr 16, [10, 20])
#guard mach (model []) imp0 [0, 0, 5, 6] == some ([7], .inr 16, [10, 20])
#guard big (model [1]) { imp0 with callsBack := false } [0, 0, 5, 6] ==
  some ([7], .inr 16, [10, 20])
#guard mach (model [1]) { imp0 with callsBack := false } [0, 0, 5, 6] ==
  some ([7], .inr 16, [10, 20])
-- A `noReturn` import: `ret` falls back to `abort`.
#guard big (model [1]) { imp0 with noReturn := true } [0, 0, 0] == some ([], .inl .trap, [10, 20])
#guard mach (model [1]) { imp0 with noReturn := true } [0, 0, 0] == some ([], .inl .trap, [10, 20])
-- The boundary check: the wrong number of arguments.
#guard big (model [1]) { imp0 with arity := 2 } [] == some ([], .inl .trap, [10, 20])
#guard mach (model [1]) { imp0 with arity := 2 } [] == some ([], .inl .trap, [10, 20])
-- Without the whole memory, the step is `unsupported`.
#guard big (partialModel [1]) imp0 [] == some ([], .inl .unsupported, [10, 20])
#guard mach (partialModel [1]) imp0 [] == some ([], .inl .unsupported, [10, 20])
-- ... after the first step's boundary check, whose verdict comes first: the wrong number of
-- arguments.
#guard big (partialModel [1]) { imp0 with arity := 2 } [] == some ([], .inl .trap, [10, 20])
#guard mach (partialModel [1]) { imp0 with arity := 2 } [] == some ([], .inl .trap, [10, 20])
-- `unwind` (answer 1) allowed, after havoc (the second cell becomes 3): the model's `unwind`.
#guard big (unwindModel [1]) imp0 [0, 4, 1] == some ([], .inl .unsupported, [10, 3])
#guard mach (unwindModel [1]) imp0 [0, 4, 1] == some ([], .inl .unsupported, [10, 3])
-- A `noReturn` import without a fallback: `ret` (answer 0) decodes to `none`, judged UB.
#guard big (noFallbackModel [1]) { imp0 with noReturn := true } [0, 4, 0] ==
  some ([], .inl .ub, [10, 3])
#guard mach (noFallbackModel [1]) { imp0 with noReturn := true } [0, 4, 0] ==
  some ([], .inl .ub, [10, 3])
-- Its allowed answers keep their actions: `spin`, then `abort`.
#guard big (noFallbackModel [1]) { imp0 with noReturn := true } [0, 0, 4, 0, 0, 3] ==
  some ([], .inl .trap, [10, 20])
#guard mach (noFallbackModel [1]) { imp0 with noReturn := true } [0, 0, 4, 0, 0, 3] ==
  some ([], .inl .trap, [10, 20])

/-! ### The theorems at the instance -/

theorem model_fallbackOk (ex : List Nat) : (model ex).FallbackOk := by
  intro h c _
  cases hn : h.imp.noReturn <;> simp [model, hn]

theorem model_callNeedsTarget (ex : List Nat) : (model ex).CallNeedsTarget := by
  intro h; simp [model]

example (h : HostFr) (hs : h.started = true) : (partialModel [1]).step h = throw .unsupported :=
  EnvModel.step_unsupported_started _ rfl hs

/-- No export, no callback. -/
example (h : HostFr) (k : Nat) : (model []).decode h [] k ≠ .callback := fun hc =>
  EnvModel.decode_callback _ (model_fallbackOk []) (model_callNeedsTarget []) hc rfl

/-- An import that may not exit never exits. -/
example (h : HostFr) (hx : h.imp.mayExit = false) (ts : List Nat) (k : Nat) :
    (model ts).decode h ts k ≠ .exit :=
  EnvModel.decode_ne _ (by simp [model, hx]) (by cases hn : h.imp.noReturn <;> simp [model, hn])

/-- Every import that calls back reaches its export. -/
example (h : HostFr) (hc : h.imp.callsBack = true) :
    ∃ k, (model [1]).decode h [1] k = .callback :=
  EnvModel.decode_onto _ (by simp [model, hc]) (by decide)

/-- The step at the instance: the preparation, then one answer for the action. -/
example (h : HostFr) : (model [1]).step h = ((model [1]).prepare (fun _ _ => havoc) h >>= fun p =>
    chooseEnv >>= fun k => (model [1]).act p.1 p.2 ((model [1]).decode p.1 p.2 k)) :=
  EnvModel.step_eq _ rfl h

end Host

end FVM.Tests.Core.Effects.EnvFrame
