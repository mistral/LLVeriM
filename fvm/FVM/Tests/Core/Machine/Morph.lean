import FVM.Core.Machine.Morph
import FVM.Tests.Core.Machine.Toy

/-!
# Tests for `FVM.Core.Machine.Morph`

The toy semantics over `ReaderT Nat (ExceptT String (LogBase Nat))`: fixing the reader
value commutes with one machine step, the machine and the big step (`mstep_run_reader`,
`runM_run_reader`, `callBig_run_reader`, from `mstep_map`/`runM_map`/`callBig_map` at
`ReaderT.run_iterMorph`), checked by evaluation on a semantics that reads the reader, and
instantiated. The morphism that erases the events of the trace base is tested in
`FVM.Tests.Core.Trace.Erase`.
-/

open Lean.Order

namespace FVM.Tests.Core.Machine.Morph

open FVM FVM.Tests.Core.Machine.Toy

/-! ## Fixing the reader value -/

example (r : Nat) (s : MState Call Frame Nat) :
    ReaderT.run (runM (sem prog : FrameSem LM _ _ _) s) r = runM ((sem prog).at r) s :=
  runM_run_reader _ r s

example (r : Nat) (c : Call) :
    ReaderT.run (callBig (sem prog : FrameSem LM _ _ _) c) r = callBig ((sem prog).at r) c :=
  callBig_run_reader _ r c

/-- The toy semantics with every callee's result raised by the reader value on resume: the reader
matters. -/
def semR : FrameSem LM Call Frame Nat :=
  { sem prog with resume := fun fr v => do let r ← read; pure (.inl (fr.resume (v + r))) }

/-- A run of a reader-free monad from the empty log: the events and the result, or `none` for an
abort or divergence. -/
def obsE (x : ExceptT String (LogBase Nat) Nat) : Option (List Nat × Option Nat) :=
  (x.run.run []).map fun (r, l) => (l, r.toOption)

example (r : Nat) (c : Call) : ReaderT.run (runM semR (.call c [])) r = runM (semR.at r) (.call c []) :=
  runM_run_reader _ r _

/-- One machine step at a fixed reader value is the specialisation's step: on a `ret`
configuration with a suspended frame, the step resumes it, reading the reader. -/
example (r v : Nat) (fr : Frame) (st : List Frame) :
    ReaderT.run (mstep semR (.ret v (fr :: st))) r = mstep (semR.at r) (.ret v (fr :: st)) :=
  mstep_run_reader _ r _

example (r : Nat) (s : MState Call Frame Nat) :
    ReaderT.run (mstep (sem prog : FrameSem LM _ _ _) s) r = mstep ((sem prog).at r) s :=
  mstep_run_reader _ r s

-- The specialised semantics runs in `ExceptT String (LogBase Nat)`, with the same
-- events: `fact 2` at reader 1 ticks `fact 0 + 1 = 2`, then `1 * 2 + 1 = 3`, and returns `2 * 3`.
#guard obsE (runM (semR.at 1) (.call (0, [2]) [])) == some ([2, 3], some 6)
#guard obsE (ReaderT.run (runM semR (.call (0, [2]) [])) 1) == some ([2, 3], some 6)
#guard obsE (callBig (semR.at 1) (0, [2])) == some ([2, 3], some 6)
#guard obsE (runM (semR.at 0) (.call (0, [2]) [])) == some ([1, 1], some 2)
#guard obsE (runM ((sem prog : FrameSem LM _ _ _).at 1) (.call (0, [2]) [])) == some ([1, 1], some 2)

end FVM.Tests.Core.Machine.Morph
