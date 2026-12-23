import FVM.Core.Machine.SmallStep
import FVM.Tests.Core.Machine.Toy

/-!
# Tests for `FVM.Core.Machine.SmallStep`

The toy machine driven one step at a time: the configurations of a recursive call, by `stepN`,
checked against an expected list (every instruction and jump is one step; a call or a return
takes two, the frame's step and then `init` or `resume`), the events of each step over an
`Option`-based monad with an event log, and the theorems relating finite prefixes to the run.
-/

open Lean.Order

namespace FVM.Tests.Core.Machine.SmallStep

open FVM FVM.Tests.Core.Machine.Toy

/-- Where a configuration is: its program point (function, block, pc) and stack depth; or a
call/return state. -/
def pos : MState Call Frame Nat → String
  | .call c st => s!"call f{c.1} {c.2} (depth {st.length + 1})"
  | .exec fr st => s!"f{fr.fn} b{fr.blk} pc{fr.pc} (depth {st.length + 1})"
  | .ret r st => s!"return {r} (depth {st.length})"

/-- The configurations of the first `n` steps over `Option` (`stepN` at every prefix length). -/
def trace (n : Nat) (s : MState Call Frame Nat) : List String :=
  (List.range (n + 1)).filterMap fun k =>
    match (stepN (sem prog) k s : Option _) with
    | some (.inl s') => some (pos s')
    | some (.inr r) => some s!"final {r}"
    | none => none

-- `fact 1`: one recursive call and its return, each a single step.
#guard trace 14 (.call (0, [1]) []) ==
  [ "call f0 [1] (depth 1)",
    "f0 b0 pc0 (depth 1)",          -- init: push
    "f0 b2 pc0 (depth 1)",          -- brz: a jump in the CFG
    "f0 b2 pc1 (depth 1)",          -- r1 := r0 - 1
    "call f0 [0] (depth 2)",        -- call: suspend at pc + 1
    "f0 b0 pc0 (depth 2)",
    "f0 b1 pc0 (depth 2)",
    "f0 b1 pc1 (depth 2)",          -- r1 := 1
    "return 1 (depth 1)",           -- ret: pop
    "f0 b2 pc2 (depth 1)",          -- resume at pc + 1
    "f0 b2 pc3 (depth 1)",          -- tick
    "f0 b2 pc4 (depth 1)",          -- r3 := r0 * r2
    "return 1 (depth 0)",
    "final 1",
    "final 1" ]

/-- The events of each step over the event-log monad `LM`: only `tick` steps are observable. -/
def stepEvents (n : Nat) (s : MState Call Frame Nat) : List (List Nat) :=
  (List.range n).filterMap fun k =>
    match ((stepN (sem prog) k s : LM _).run 0).run.run [] with
    | some (.ok (.inl s'), _) => (((mstep (sem prog) s' : LM _).run 0).run.run []).map (·.2)
    | _ => none

-- Only the `tick` step (the 10th) emits.
#guard stepEvents 13 (.call (0, [1]) []) == [[], [], [], [], [], [], [], [], [], [1], [], [], []]

-- A finished prefix: `fact 3` over `SM` finishes within 60 steps, with the run's counter.
#guard obsSM ((stepN (sem prog) 60 (.call (0, [3]) []) : SM _) >>= fun
    | .inr r => pure r | .inl _ => throw "unfinished") == some (.inr (6, 4))

-- A diverging run never finishes a prefix.
#guard (List.range 30).all fun k =>
  match (stepN (sem prog) k (.call (4, []) []) : Option _) with
  | some (.inl _) => true
  | _ => false

/-! ## The theorems, instantiated -/

example (n : Nat) (s : MState Call Frame Nat) :
    (stepN (sem prog) n s >>= kont (fun _ => ⊥) : Option Nat) ⊑ runM (sem prog) s :=
  stepN_le_run _ n s

example (n : Nat) (s : MState Call Frame Nat) :
    (runM (sem prog) s : LM Nat) = (stepN (sem prog) n s >>= kont (runM (sem prog))) :=
  runM_eq_stepN _ n s

/-- A prefix with "unfinished" as the computable bottom is the iteration layer's `iterFuel`. -/
example (n : Nat) (s : MState Call Frame Nat) :
    (stepN (sem prog) n s >>= kont (fun _ => stuck) : LM Nat) = iterFuel (mstep (sem prog)) n s :=
  iterN_stuck_eq_iterFuel _ n s

/-- `fact 0` finishes in 5 steps, so the big-step call is computed by `stepN`, as an equation
proved by evaluation of the (fixpoint-free) prefix. -/
theorem fact0_big : (callBig (sem prog) (0, [0]) : Option Nat) = some 1 :=
  callBig_of_stepN_inr _ 5 _ (some 1) rfl

theorem fact0_big_SM : (callBig (sem prog) (0, [0]) : SM Nat) = pure 1 :=
  callBig_of_stepN_inr _ 5 _ _ rfl

/-- The same over the event-log monad `LM`: the run of `fact 0` is the five-step prefix. -/
theorem fact0_big_LM : (callBig (sem prog) (0, [0]) : LM Nat) = pure 1 :=
  callBig_of_stepN_inr _ 5 _ _ rfl

/-- A prefix of `spin` with no effect: the run from the call is the run from the loop's block. -/
theorem spin_prefix :
    (runM (sem prog) (.call (4, []) []) : Option Nat) =
      runM (sem prog) (.exec ⟨4, 0, 0, initRegs [], 0⟩ []) :=
  runM_of_stepN_inl _ 1 _ _ rfl

end FVM.Tests.Core.Machine.SmallStep
