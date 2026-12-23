import LLVM2Lean.IR.Spec.Run
import LLVM2Lean.Tests.IR.Own.Body.Loop
import LLVM2Lean.IR.Sem.Harness

/-!
# Tests of whole-program runs (`LLVM2Lean/IR/Spec/Run.lean`)

The executable checks show why the run needs the "no exit handler" fact: the start frame calls
every registered handler after the entry function returns (a pointer to `sum`, registered by hand,
is called and is UB), and returns the result only when there is none. The theorems prove a whole
program on an instance: the loop `sum` of `LLVM2Lean/Tests/IR/Own/Programs/Loop.lean` (no globals, no
declarations), run with argument `n` from a well-formed memory, returns `0 + 1 + … + (n - 1)`, from
its total-correctness call contract over owned memory (`LLVM2Lean/Tests/IR/Own/Body/Loop.lean`).
-/

open Std.WP LLVM2Lean FVM LLVM2Lean.IR LLVM2Lean.Tests.IR.Logic

namespace LLVM2Lean.Tests.IR.Logic.Run

open Loop LLVM2Lean.IR.Harness
/-- The tests run as the main thread of a sequential run. -/
local instance : Who := Who.main

/-! ## Executable checks -/

/-- The state `initModule sumMod` builds at the zero oracle from the start state. -/
def initSt : Option St :=
  match runAt (initModule sumMod) Orc.zero { mem := Mem.empty } with
  | some (_, .ok _, s) => some s
  | _ => none

/-- That state, with one exit handler registered by hand: `sum` (not a `void (ptr)` function, a
call LangRef leaves to the target: `unsupported`) called on its own address. No run of `sumMod`
reaches it: the module has no declaration. -/
def withHandler : Option St :=
  initSt.bind fun s => s.addrs.funcs[0]?.map fun q =>
    s.setAtexit { s.atexit with handlers := [(.ptr (.val q), .ptr (.val q))] }

/-- The start frame after the entry function returned `7`, from a state. -/
def afterMain (s : St) : Option (Except Outcome Ret) :=
  res (runM (sem {} sumMod) (.ret (.ret (.int 32 (.val 7#32))) rootStack)) Orc.zero s

-- No handler: the start frame returns the entry function's result (`runM_rootStack_ret`).
#guard (initSt.bind afterMain).map (fun
  | .ok (.ret v) => v == .int 32 (.val 7#32)
  | _ => false) == some true
-- A handler: the start frame calls it, here at another type (`unsupported`, `Callback.exitStep`).
#guard (withHandler.bind afterMain).map (fun
  | .error (.unsupported _) => true
  | _ => false) == some true

-- A code block always finds an address (`Mem.allocFunc_ok`): an inadmissible answer (`0`, an
-- address past the end) falls back to a candidate.
#guard [0, 1, 2 ^ 64, 2 ^ 70].all fun c => match Mem.empty.allocFunc c with
  | .ok _ => true
  | .error _ => false

-- The reference run of `sum 5`: `0 + 1 + 2 + 3 + 4` (`sum_run`).
#guard (match IR.runAt {} sumMod 0 [.int 32 (.val 5#32)] with
  | .ret _ (.ok (.ret v), _) => v == .int 32 (.val 10#32)
  | _ => false)

/-! ## A whole program on an instance -/

example : sumMod.decls.size = 0 := rfl

/-- A call of `sum` registers no exit handler (`Module.call_noHandlers`). -/
example (args : List Val) :
    Triple (Module.call {} sumMod ⟨.fn 0, args, [], {}⟩) (fun _ s _ => s.atexit.handlers = [])
      (fun _ _ s _ => s.atexit.handlers = []) anyE :=
  Module.call_noHandlers {} rfl _

/-- `sum`'s module initialises without failing and activates nothing
(`TST.initModule_of_globals`). -/
theorem sum_init :
    TST (fun s => s.active = [] ∧ s.atexit.handlers = []) (initModule sumMod)
      (fun _ s => s.active = [] ∧ s.atexit.handlers = []) :=
  LLVM2Lean.Tests.IR.Own.Body.Loop.sum_init

/-- **The whole program `sum n`**: the run (initialisation, the call above the start frame, the
exit processing) returns `0 + 1 + … + (n - 1)`, at every oracle, from any state with nothing
active, no exit handler and a well-formed memory; total correctness, no UB (`run_of_call`, from the
contract over owned memory). -/
theorem sum_run (n : BitVec 32) :
    ⦃fun _ s _ => (s.active = [] ∧ s.atexit.handlers = []) ∧ s.mem.Wf⦄
      IR.run {} sumMod 0 [.int 32 (.val n)]
    ⦃fun r _ _ _ => r = .ret (.int 32 (.val (BitVec.ofNat 32 (sumTo n.toNat)))); ET⦄ :=
  LLVM2Lean.Tests.IR.Own.Body.Loop.sum_run n

end LLVM2Lean.Tests.IR.Logic.Run
