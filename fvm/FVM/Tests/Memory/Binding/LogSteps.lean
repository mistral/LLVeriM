import FVM.Tests.Memory.Binding.LogicRace
import FVM.Libraries.Memory.Binding.LogSteps

/-!
# Tests of `FVM.Libraries.Memory.Binding.LogSteps`: the mutex logging its accesses step by step

The mutex of `FVM.Tests.Memory.Binding.LogicRace` (`Mutex.prog'`) logs its accesses
through its hook, read off the toy memory before and after each step (`extM`). Here the same steps
log them step by step instead (`Prog.withLog`), with the same function of the memories:
* the logged runs make the hooked runs' accesses, in order, under several schedules (`#guard`);
* the specification carries over (`PSpec.withLog`), with the start's invariant
  (`PInv.withLog_init`), and so do the guard discipline (`PSpec.Guarded.withLog_ext`) and one
  class of modes per cell for the atomic accesses (`PSpec.AtomIn.withLog_ext`), so the logged
  program keeps the hypotheses of the race theorems that read its steps;
* a wait read over the memory with a log determines the wait it comes from (`wait_inj`).
-/

open FVM.Memory.Binding FVM.Memory.WeakModels

namespace FVM.Tests.Memory.Binding.LogSteps

open FVM FVM.Memory FVM.Concurrency FVM.Tests.Core.Memory.Toy
  MemModel
open FVM.Tests.Concurrency.PoolLogic.Mutex (K Role lk k₀ g₀ own_free)
open FVM.Tests.Memory.Binding.LogicRace.Mutex (Mode MAcc prog' spec' Sh gd extM guarded atomIn
  accsOf)
open FVM.Tests.Concurrency.Pool.Toy (mem₀)
open FVM.Tests.Concurrency.PoolLogic.Logic (mem₀_wf)

/-- The mutex's accesses for each step: its hook's, of the memories before and after it. -/
def accM (_ : Tid) (_ : K) (m : TM) (_ : Except TErr (Next TM TM K Nat)) (m' : TM) :
    List MAcc :=
  extM m m'

/-- The mutex logging its accesses step by step. -/
abbrev progW : Prog (TM × List MAcc) (WithLog TM MAcc) TErr Nat K Nat MAcc := prog'.withLog accM

/-- Its specification: the mutex's, the log not read. -/
abbrev specW : PSpec progW Role := spec'.withLog accM

/-- The start, with empty logs. -/
def k₀W : Cfg (TM × List MAcc) (WithLog TM MAcc) Nat K Nat := Cfg.init ⟨mem₀, []⟩ (mem₀, []) .m0

theorem start_invW (po : POrc) : PInv specW po g₀ k₀W :=
  PInv.withLog_init spec' accM po (s₀ := mem₀) (c₀ := K.m0) .main mem₀_wf
    (own_mono (fun r hr => ⟨r, Res.emp, (Res.Join.emp_left_iff.2 rfl).comm, .inl hr, rfl⟩)
      own_free)

/-- **The guard discipline carries over** to the logging program. -/
theorem guardedW : specW.Guarded Sh gd := guarded.withLog_ext fun _ _ _ _ _ => rfl

/-- **One class of modes per cell for the atomic accesses carries over.** -/
theorem atomInW : specW.AtomIn fun y m => y = lk ∧ m ≠ .plain :=
  atomIn.withLog_ext fun _ _ _ _ _ => rfl

/-- The accesses of the logged run that stops within `n` pool steps under schedule `sch`. -/
def accsW (n : Nat) (sch : Nat → Nat) : Option (List MAcc) :=
  match runN progW ⟨fun _ => Orc.zero, sch⟩ n (0, k₀W) with
  | .ret l _ => some (l.filterMap fun e => match e.2 with
    | .mem w => some w
    | _ => none)
  | _ => none

-- the logged runs make the hooked runs' accesses
#guard accsW 40 (fun _ => 0) = accsOf 40 (fun _ => 0)
#guard accsW 40 (fun _ => 1) = accsOf 40 (fun _ => 1)
#guard (List.range 8).all fun s =>
  accsW 60 (fun n => (n * 3 + s) % 4) == accsOf 60 (fun n => (n * 3 + s) % 4)
#guard (accsW 40 (fun _ => 0)).map List.length = some 6

/-- A wait over the memory with a log determines the wait it comes from. -/
theorem wait_inj {w w' : Wait TM K Nat} (h : w.withLog (A := MAcc) = w'.withLog) : w = w' :=
  Wait.withLog_inj h

end FVM.Tests.Memory.Binding.LogSteps
