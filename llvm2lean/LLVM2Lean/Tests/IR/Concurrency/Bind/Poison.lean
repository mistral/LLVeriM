import LLVM2Lean.Tests.IR.Concurrency.LogHeap
import LLVM2Lean.IR.Concurrency.Bind.Poison
import LLVM2Lean.IR.Concurrency.Bind.RuleRun

/-!
# Tests of the LLVM bindings under LangRef's race rule (`IR/Concurrency/Bind/{Poison,RuleRun}`)

* **Lawful on whole runs**: the SC and RC11 bindings under the rule (`llvmSCPoison_lawfulW`,
  `llvmRC11Poison_lawfulW`); a racing read of a log consistent as a whole reads poison
  (`llvmPoison_racy`), and a main-thread log is judged as the model judges it
  (`llvmPoison_wcons_iff`, `raceFree_root`, `apartFree_root`).
* **Mixed-size atomics race under the rule** (`mixG`): byte 0 of an `i16` `seq_cst` load and byte
  2 of an `i32` `seq_cst` store, the same cell, in two threads: not a data race of atomicity
  (`mixed_not_race`), but their modes are apart, so the load is a racing read (`mixed_racy`) and
  reads poison under the rule.
* **The difftest's threaded programs under the rule** (`ruleRun`: the pool over the poisoning
  heap, the racing loads poisoned until they are the run's racing reads):
  - `race_counter`: both increments' loads race with the other thread's store, and `main`'s load
    of the counter after the join may see both stores, which race: three loads read poison
    (four before the fixpoint: the last load is never reached), the counter `printf` prints is
    poison, and `printf`'s `noundef` argument makes the run UB, at `-O0` and `-O2`, under every
    schedule tried;
  - `mutex_counter` and `create_join`: no racing read, so the runs are the logging heap's, with
    their output and exit status.
-/

namespace LLVM2Lean.Tests.IR.Concurrency.Bind.Poison

open LLVM2Lean FVM LLVM2Lean.IR LLVM2Lean.Frontend FVM.Concurrency FVM.Memory.Binding FVM.Memory.WeakModels FVM.Memory.Races
open LLVM2Lean.Tests.IR.Concurrency.LogHeap

/-! ## The bindings -/

/-- **The SC binding under the rule is lawful on whole runs**, races measured with RC11's
happens-before over the C++20 release sequence. -/
example : (llvmSCPoison (O := Empty) RC11.rs20 (fun _ : Event => none)).LawfulW :=
  llvmSCPoison_lawfulW _ _

/-- **So is the RC11 binding**, with the C++11 and the C++20 release sequence. -/
example : (llvmRC11Poison (O := Empty) RC11.rs11 (fun _ : Event => none)).LawfulW ∧
    (llvmRC11Poison (O := Empty) RC11.rs20 (fun _ : Event => none)).LawfulW :=
  ⟨llvmRC11Poison_lawfulW RC11.rs11_loops _, llvmRC11Poison_lawfulW RC11.rs20_loops _⟩

/-- **A racing read of a log the SC binding under the rule accepts reads poison.** -/
example {L : BLog Event} (h : (llvmSCPoison (O := Empty) RC11.rs20 (fun _ => none)).WCons L)
    {r : Eid} (hr : ((llvmSCPoison (O := Empty) RC11.rs20 (fun _ => none)).graph L).RacyRead
      ((RC11.hb RC11.rs20).den ((llvmSCPoison (O := Empty) RC11.rs20 (fun _ => none)).graph L))
      r) :
    ∃ l, ((llvmSCPoison (O := Empty) RC11.rs20 (fun _ => none)).graph L).lab r = some l ∧
      l.rval? = some Byte.poison :=
  (llvmPoison_racy h hr).2

/-- **A main-thread log is judged under the rule as SC judges it.** -/
example (as : List BAcc) :
    (llvmSCPoison (O := Empty) RC11.rs20 (fun _ => none)).WCons (tagAccs .root as : BLog Event) ↔
      (llvmSC (O := Empty) (fun _ => none)).WCons (tagAccs .root as : BLog Event) :=
  llvmPoison_wcons_iff (Cat.readsEvents_init _ _ _) (raceFree_root as) (apartFree_root as)

/-! ## Mixed-size atomics race under the rule

Byte 2 of an `i32` store and byte 0 of an `i16` load are the same cell; both are `seq_cst`, so
neither is a data race of atomicity (`Graph.Race`), but their accesses have different extents, so
their byte modes are apart (`ByteMode.apart_eq`) and the two race apart (`Graph.ApartRace`): the
load is a racing read (`Graph.RacyRead`), which the bindings under the rule make read poison
(`llvmPoison_racy`), as LangRef makes it `undef` (`c46feed:4138-4146`, `:4155-4162`). -/

/-- byte 2 of an `i32` `seq_cst` access at `(3, 8..11)`, in group 1 -/
def mI32 : ByteMode :=
  { md := .atom .seqCst .system, grp := 1, acc := { blk := 3, off := 8, size := 4 }, idx := 2 }
/-- byte 0 of an `i16` `seq_cst` access at `(3, 10..11)`, in group 2: the same cell `(3, 10)` -/
def mI16 : ByteMode :=
  { md := .atom .seqCst .system, grp := 2, acc := { blk := 3, off := 10, size := 2 }, idx := 0 }

-- The same cell, both atomic, apart: a mixed-size pair of atomics.
#guard ({ blk := 3, off := 8, size := 4 } : AccLoc).byte 2 ==
  ({ blk := 3, off := 10, size := 2 } : AccLoc).byte 0
#guard ModeClass.atomic mI32 && ModeClass.atomic mI16 && ModeClass.apart mI16 mI32 &&
  mI16.mixed mI32
-- Two bytes of accesses of the same extent are not apart.
#guard !ModeClass.apart mI32 { mI32 with grp := 5, idx := 3 }

/-- Thread `0` loads the `i16`'s byte (poison, no source), thread `1` stores the `i32`'s. -/
def mixG : Graph ByteMode ByteLoc Byte Empty where
  thr := [[.rd mI16 (3, 10) .poison], [.wr mI32 (3, 10) (.bits 1 0)]]
  rf _ := none
  co _ _ := False

/-- **Not a data race of atomicity**: both accesses are atomic. -/
theorem mixed_not_race (hb : Rel) : ¬ mixG.Race hb ⟨0, 0⟩ ⟨1, 0⟩ :=
  fun h => h.2.2.2.1 ⟨⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩⟩

/-- The store is the graph's only write. -/
theorem mixG_isW {w : Eid} (h : mixG.isW w) : w = ⟨1, 0⟩ := by
  obtain ⟨l, hl, hw⟩ := h
  obtain ⟨t, i⟩ := w
  match t, i, hl with
  | 0, 0, hl => cases hl; cases hw
  | 1, 0, _ => rfl
  | 0, i + 1, hl => cases hl
  | 1, i + 1, hl => cases hl
  | t + 2, _, hl => cases hl

/-- **The load races apart with the store**, under any happens-before that orders neither, so it
is a racing read under the rule. -/
theorem mixed_racy {hb : Rel} (h1 : ¬ hb ⟨0, 0⟩ ⟨1, 0⟩) (h2 : ¬ hb ⟨1, 0⟩ ⟨0, 0⟩) :
    mixG.RacyRead hb ⟨0, 0⟩ := by
  have hl : mixG.sameLoc ⟨0, 0⟩ ⟨1, 0⟩ := ⟨(3, 10), rfl, rfl⟩
  refine ⟨⟨_, rfl, rfl⟩, ⟨0, 0⟩, ⟨1, 0⟩, .inl rfl,
    .inr ⟨⟨_, rfl, rfl⟩, hl, h1, fun w' hw' _ _ => ?_⟩, .inr ⟨by decide, hl, .inr ⟨_, rfl, rfl⟩,
      ⟨_, _, rfl, rfl, by decide⟩, h1, h2⟩⟩
  rw [mixG_isW hw']
  exact h2

/-- **Under a binding under the rule, such a read of a log consistent as a whole reads poison**:
with `mixed_racy`, the racing read `llvmPoison_racy` speaks of. -/
example {L : BLog Event} (h : (llvmSCPoison (O := Empty) RC11.rs20 (fun _ => none)).WCons L)
    {r : Eid} (hr : ((llvmSCPoison (O := Empty) RC11.rs20 (fun _ => none)).graph L).RacyRead
      ((RC11.hb RC11.rs20).den ((llvmSCPoison (O := Empty) RC11.rs20 (fun _ => none)).graph L))
      r) :
    ((llvmSCPoison (O := Empty) RC11.rs20 (fun _ => none)).graph L).rf r = none :=
  (llvmPoison_racy h hr).1

/-! ## Programs under the rule -/

/-- Run `main` of `src` under the rule with schedule seed `N`. -/
def rr (src : String) (N : Nat) : RuleOut :=
  match (do
    let m ← elaborateText src
    m.wf
    let some f := m.funcs.findIdx? (·.name == "main") | throw "no main"
    pure (m, f) : Except String (Module × FnId)) with
  | .error e => { verdict := "error", detail := e }
  | .ok (m, f) => ruleRun m f N

/-- A run ended in UB at `printf`'s first argument, three loads poisoned, at a fixpoint. -/
def racyUB (o : RuleOut) : Bool :=
  o.verdict == "ub" && o.detail == "argument 1 violates noundef" && o.poison.length == 3 &&
    o.fixed

-- `race_counter`: the counter is poison, `printf` makes the run UB.
#guard racyUB (rr raceO0 0)
#guard racyUB (rr raceO0 1)
#guard racyUB (rr raceO2 1)
-- With no read poisoned the runs are the logging heap's: four racing loads (`main`'s last load
-- included), so the next run poisons them, and stops before the last.
#guard (rr raceO0 0).rounds == 3

-- `mutex_counter` and `create_join`: no racing read, the logging heap's runs.
#guard let o := rr mutexO0 1
  o.verdict == "ret" && o.value == 0 && o.poison.isEmpty && o.fixed && o.rounds == 1 &&
    o.stdout == "120 120\n"
#guard let o := rr createJoinO0 0
  o.verdict == "ret" && o.value == 42 && o.poison.isEmpty && o.stdout == "g = 42\n"
#guard (runLog createJoinO0).1 == "exit 42"

end LLVM2Lean.Tests.IR.Concurrency.Bind.Poison
