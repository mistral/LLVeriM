import LLVM2Lean.Tests.IR.Concurrency.Registry.Hb
import LLVM2Lean.IR.Concurrency.LogHeap

/-!
# The logging heap over the registry (`logThreadsInitR`, `IR/Concurrency/LogHeap.lean`)

The thread program over the registry (`tprogR`) at the logging heap (`WithReg Tid LogMem`): one run
both logs the accesses, whose data races the logging heap's judgement finds (`scRaces`), and judges
the activations' limits across threads by the registry's clocks (`Reg.hb`). On the programs of
`Registry/Hb.lean` it gives the registry's verdicts, and the races the logging heap alone finds.
-/

namespace LLVM2Lean.Tests.IR.Concurrency.Registry.LogRun

open LLVM2Lean FVM LLVM2Lean.IR LLVM2Lean.Frontend FVM.Concurrency FVM.Memory.Binding FVM.Memory.WeakModels FVM.Memory.Races
open LLVM2Lean.Tests.IR.Concurrency.Thread LLVM2Lean.Tests.IR.Concurrency.Registry.Hb

/-! The compiler specialises the thread step at `WithReg Tid LogMem` once, and charges it to the
first definition that runs there, against that definition's heartbeats. The definitions below
take it a part each (they only stage the compilation), so that each definition here stays well
within the limit. -/

/-- The machine step at `WithReg Tid LogMem`, as the main thread (compilation staged). -/
def rlogMachMain (cfg : SemCfg) (m : Module) (s : MState CallTarget CallFrame Ret) :
    MG (WithReg Tid LogMem) (MState CallTarget CallFrame Ret ⊕ Ret) :=
  haveI : Who := Who.main; mstep (sem cfg m) s

/-- The sequential step at `WithReg Tid LogMem` (compilation staged). -/
def rlogSeqStep (cfg : SemCfg) (m : Module) (c : TCtlG (WithReg Tid LogMem)) :
    MG (WithReg Tid LogMem) (TCtlG (WithReg Tid LogMem) ⊕ Ret) :=
  haveI : Who := Who.main; sstep cfg m c

/-- Thread `t`'s machine step at `WithReg Tid LogMem` (compilation staged). -/
def rlogMachThread (cfg : SemCfg) (m : Module) (t : Tid)
    (s : MState CallTarget CallFrame Ret) :
    MG (WithReg Tid LogMem) (MState CallTarget CallFrame Ret ⊕ Ret) :=
  haveI : Who := Who.ofTid t; machStep cfg m t s

/-- Run `main` of `src` over the logging heap with the registry, under `cfg` and `sched`: its end
(UB's message in place of `ub in i`) and the number of racing pairs of its log. -/
def runLogR (cfg : SemCfg) (src : String) (sched : Nat → Nat) : String × Nat :=
  match (do
    let m ← elaborateText src
    m.wf
    let some f := m.funcs.findIdx? (·.name == "main") | throw "no main"
    pure (m, f) : Except String (Module × FnId)) with
  | .error e => (s!"error: {e}", 0)
  | .ok (m, f) =>
    match Concurrency.run (tprogR (H := LogMem) cfg m) (porc sched)
        (logThreadsInitR (entrySetup m f [])) with
    | .ret l (.error (_, .err (.ub why)), _) => (why, (scRaces l).length)
    | .ret l (r, k) => (describe l r k, (scRaces l).length)
    | .div _ => ("diverges", 0)

/-- The ends over the sampled schedules (`Registry/Hb.lean`), without repetition. -/
def endsLogR (cfg : SemCfg) (src : String) : List String :=
  (scheds.map fun s => (runLogR cfg src s).1).eraseDups

-- The registry's verdicts, over the logging heap: the write before the entry, ordered by
-- `monotonic` accesses only, breaks `noalias`; released and acquired, it does not.
#guard endsLogR exact (beforeEntry "monotonic" "monotonic") ==
  ["noalias: a byte modified and accessed both through the parameter and not"]
#guard endsLogR exact (beforeEntry "release" "acquire") == ["exit 7"]
-- The same runs' logs: the write and the call's read of `@g` race through `monotonic` accesses
-- (`SemCfg.relaxed`, which does not check `noalias`, so the run ends), not once released and
-- acquired.
#guard scheds.all fun s => (runLogR SemCfg.relaxed (beforeEntry "monotonic" "monotonic") s).2 == 1
#guard scheds.all fun s => (runLogR SemCfg.relaxed (beforeEntry "release" "acquire") s).2 == 0
-- `nofreeobj` and a parameter `nofree` judged by happens-before over the logging heap as over the
-- whole memory.
#guard endsLogR {} (freeAfterExit "monotonic" "monotonic") ==
  ["nofreeobj: an object freed while another thread's call holds it"]
#guard endsLogR {} (freeInside "monotonic" "monotonic") == ["exit 0"]

end LLVM2Lean.Tests.IR.Concurrency.Registry.LogRun
