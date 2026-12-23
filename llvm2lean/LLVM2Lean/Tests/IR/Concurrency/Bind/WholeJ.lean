import LLVM2Lean.Tests.IR.Concurrency.Bind.Whole
import FVM.Libraries.Memory.Binding.RaceVal
import FVM.Libraries.Memory.Binding.Check
import FVM.Libraries.Memory.WeakModels.Extension.Coh
import LLVM2Lean.IR.Concurrency.Bind.WholeJ
import LLVM2Lean.IR.Concurrency.Bind.LogShape
import LLVM2Lean.IR.Concurrency.Bind.Convex
import LLVM2Lean.Tests.IR.Concurrency.Bind.CohDefault
import LLVM2Lean.Tests.IR.Concurrency.Bind.UpdNoneCheck
import FVM.Libraries.Memory.Binding.DRF.Program
import FVM.Libraries.Memory.Binding.DRF.Check
import FVM.Libraries.Memory.Binding.DRF.GraphJ
import FVM.Core.Choice.Partial
import FVM.Libraries.Memory.WeakModels.Extension.Update

/-!
# Tests of the group bridge for the relaxed bindings and of RC11 under the race rule
(`IR/Concurrency/Bind/WholeJ.lean`)

* **SC with update atomicity among joint sources**: `msAB` (`LLVM2Lean/Tests/IR/Concurrency/Bind/Whole.lean`,
  an atomic `i16` write and two exchanges) is consistent under it (`SC.cons_J`) and acyclic up to its
  accesses from `UpdRaceFree` (`grpAcyclic_scJ_AB`, `grpAcyclic_scJ_updRaceFree`); on
  `mutex_counter`'s module, the bridge over whole steps and, under LangRef's race rule, its runs'
  graphs acyclic up to their accesses with no hypothesis (`llvmSCPoisonJ_grpAcyclic`).
* **A torn exchange under RC11 with update atomicity among joint sources** (`tornX`): thread `[]`
  loads `y` (`Ry`), then stores `0x0101` to the `i16` `x2` (`A`); thread `[0]` exchanges `x2`
  (`C`), its byte 0 reading the initial value and its byte 1 `A`'s; thread `[1]` loads `x2` (`R`),
  its byte 0 reading `C`'s, its byte 1 the initial value, then stores `y` (`Wy`), which `Ry` reads.
  Everything is `monotonic`. The guessing memory reaches the log, the relaxed RC11 accepts it as a
  whole (`C`'s byte 0, with no source, is read in two parts), RC11 rejects it (atomicity at that
  byte), every access is atomic and of one extent per location, so the graph has no race of either
  kind, its writing accesses are runs, and it is **not acyclic up to them**: `C`'s byte 0 leads to
  `R`, `R` to `Wy`, `Wy` to `Ry`, `Ry` to `A`, `A`'s byte 1 to `C`'s byte 1 (`tornX_not_grpAcyclic`).
  So race freedom (`UpdRaceFree`, `JointFirstRaceFree`) does not give `GrpAcyclic` under the
  relaxed RC11, and the graph lacks `JointFirstJoint` (`tornX_not_jointFirstJoint`, also as a
  consequence of `grpAcyclic_rc11J`).
* **RC11 with update atomicity among joint sources, with `JointFirstJoint`**: `msAB` (every byte of
  each exchange reads an atomic access of its extent) is consistent under it and acyclic up to its
  accesses (`grpAcyclic_rcJ_AB`); on `mutex_counter`, the bridge over whole steps
  (`llvm_reports_stop_whole_iff_logShape` with `llvmRC11J_grpAcyclic`).
* **RC11 with the first byte's coherence predecessor**: `msAB` under RC11 is race-free, so
  `JointFirstPredRaceFree` holds and the graph is acyclic up to its accesses
  (`grpAcyclic_rc11_pred`); on `mutex_counter` under LangRef's race rule over RC11, the runs' graphs
  acyclic up to their accesses given `JointFirstPredRaceFree` (`llvmRC11Poison_grpAcyclic`).
* **DRF-SC at the default needs `LlvmUpdNoneOk`, not convexity** (`splitB`, a graph of byte
  labels, not a module's run): thread `0` stores `y` (`seq_cst`, access `0`, byte index `0`),
  stores a private `w` plainly (access `1`), then exchanges `z` (`seq_cst`, access `0`, byte index
  `2`), reading no write and coherence-after thread `1`'s `seq_cst` store to `z`; thread `1` then
  loads the initial value of `y` (`seq_cst`). It has no race and access `0` is not convex
  (`splitB_not_convex`); the default's model accepts it (`splitB_coh`) and SC rejects it
  (`splitB_not_sc`), so DRF-SC without the condition fails on it (`splitB_needs_updNone`). The
  condition rejects it (`splitB_not_updNone`): read from its predecessor, the `seq_cst` store, the
  exchange synchronises with it, so the default rejects it (`splitB_not_default`).
* **`grpAcyclic_llvmDefault` needs `JointFirstSame`** (`tornX_needs_jointFirstSame`): the default
  accepts `tornX`, whose graph is well formed, its writing accesses runs, `po ∪ rf` acyclic
  (`tornX_porf`, from the relaxed RC11's acceptance), and not acyclic up to its accesses.
* **The lost update** (`lostU`): threads `[]` and `[0]` each exchange the `i16` `x2` (`seq_cst`,
  `A` and `B`), both reading no write, `A`'s write coherence-before `B`'s. It has no race of either
  kind and the guessing memory reaches it. The default's model accepts it (each exchange reads no
  write, so it is read in two parts; `lostU_coh`), and so does SC through updates read in two parts
  at the per-access reading (`lostU_scJ`); plain SC rejects it (`lostU_not_sc`), so DRF-SC without
  `LlvmUpdNoneOk` fails on it (`lostU_needs_updNone`). The condition rejects it
  (`lostU_not_updNone`): read from `A`, `B` synchronises with it, so `A` happens before `B`, which
  then cannot read no write (`atomicrmw` is atomic, `c46feed:12805-12807`). So the default rejects
  the lost update (`lostU_not_default`).
-/

namespace LLVM2Lean.Tests.IR.Concurrency.Bind.WholeJ

open LLVM2Lean FVM LLVM2Lean.IR FVM.Concurrency FVM.Memory.Binding FVM.Memory.WeakModels FVM.Memory.Races
open LLVM2Lean.Tests.IR.Concurrency.Bind
open FVM.Concurrency.Check (mkG wfB wfB_iff evAt anyBelow anyBelow_iff bget isRB
  isRB_iff isWB_iff sameLocB sameLocB_iff)
open FVM.Memory.Binding.DRF (raceFreeA_of_check raceB atomicB atomicB_iff apartB apartB_iff)
open FVM.Memory.Binding (coList)
open FVM.Memory.Binding.RaceVal (hbRows hbOk hb_spec evs_spec mayseeB mayseeB_iff
  raceB_iff)
open FVM.Concurrency.Check (not_cons_of_check)
open FVM.Memory.Binding.DRF (accConvex_of_check)

/-! ## SC with update atomicity among joint sources -/

/-- **`msAB`'s graph is acyclic up to its accesses under SC with update atomicity among joint
sources** (`grpAcyclic_scJ_updRaceFree`): SC accepts it, so the relaxed SC does (`SC.cons_J`), and
its edges into later bytes are from atomic accesses of the extent (`Whole.updRaceFree_AB`). -/
theorem grpAcyclic_scJ_AB :
    (Whole.bSC.graph (logOf Whole.msAB)).GrpAcyclic (SameAcc (Whole.bSC.graph (logOf Whole.msAB))) :=
  grpAcyclic_scJ_updRaceFree (SC.cons_J Whole.wcons_AB.2.1.1) Whole.wcons_AB.1 Whole.winv_AB
    (fun _ _ => Iff.rfl) (rs := RC11.rs20) rs20_ok.back (Whole.updRaceFree_AB _)

/-- **And given `SrcFirstSC`** (`grpAcyclic_scJ`). -/
example :
    (Whole.bSC.graph (logOf Whole.msAB)).GrpAcyclic (SameAcc (Whole.bSC.graph (logOf Whole.msAB))) :=
  grpAcyclic_scJ (SC.cons_J Whole.wcons_AB.2.1.1) Whole.wcons_AB.1 Whole.winv_AB
    (fun _ _ => Iff.rfl) Whole.srcSC_AB

/-- **The two judgements on `mutex_counter` under SC with update atomicity among joint sources**,
from its initialisation and entry call, the steps' shape proved
(`llvm_reports_stop_whole_iff_logShape`), given the closure under facet re-orderings of whole moves and no
read-modify-write racing with what it reads at a later byte (`llvmSCJ_grpAcyclic_updRaceFree`). -/
example (pick : Pick) {po : POrc} (hok : Whole.mutexMod.logOk = true)
    (hcl : StopBlockClosedBy (ε := Outcome) SameFacetBlocks
      (StopMoves (tprogG (H := GMem pick) {} Whole.mutexMod) po
        (gThreadsInit pick (entrySetup Whole.mutexMod 0 [])))
      (tprogG (H := GMem pick) {} Whole.mutexMod) po
        (gThreadsInit pick (entrySetup Whole.mutexMod 0 [])))
    (hfree : LlvmStopGraphs llvmSCModelJ RaceRule.none (fun _ : Event => (none : Option Empty)) pick {}
      Whole.mutexMod po (entrySetup Whole.mutexMod 0 [])
      fun G => UpdRaceFree G ((RC11.hb RC11.rs20).den G)) :
    PostUB.Reports (ε := Outcome) .stop (llvmSCJ (O := Empty) (fun _ => none)).wholeModel
        (tprogG (H := GMem pick) {} Whole.mutexMod) po
        (gThreadsInit pick (entrySetup Whole.mutexMod 0 [])) ↔
      PostUB.Reports (ε := Outcome) .arb (llvmSCJ (O := Empty) (fun _ => none)).runModel
        (tprogG (H := GMem pick) {} Whole.mutexMod) po
        (gThreadsInit pick (entrySetup Whole.mutexMod 0 [])) :=
  llvm_reports_stop_whole_iff_logShape (Module.logOk_iff.mp hok)
    ((entrySetup_appends Whole.mutexMod 0 []).mono (by decide)) llvmSCJ_truncExact
    (Cat.readsEvents_init _ _ _) hcl
    (llvmSCJ_grpAcyclic_updRaceFree pick {} Whole.mutexMod rs20_ok.back hfree)

/-- **Under LangRef's race rule over SC with update atomicity among joint sources, every run of
`mutex_counter` that ends at its first fault has a graph acyclic up to its writing accesses**, with
no hypothesis on its graphs (`llvmSCPoisonJ_grpAcyclic`). -/
example (pick : Pick) {po : POrc} {setup : MG (GMem pick) CallTarget} :
    LlvmGrpAcyclic ((llvmSCModelJ (O := Empty)).raceVal RC11.rs20 poisonRead) (llvmRaceRule RC11.rs20)
      (fun _ : Event => (none : Option Empty)) pick {} Whole.mutexMod po setup :=
  llvmSCPoisonJ_grpAcyclic pick {} Whole.mutexMod rs20_ok.back

/-! ## A torn exchange under RC11 with update atomicity among joint sources -/

/-- `monotonic` at the system scope. -/
abbrev rlxM : AccMode := .atom .monotonic .system

/-- A one-byte location, block `4`. -/
def y1 : AccLoc := { blk := 4, off := 0, size := 1 }

/-- `Ry`: a `monotonic` load of `y`, in group `0`. -/
def ryQ : BReq (List Byte) := .read rlxM 0 y1

/-- It reads `Wy`'s `1` (key `7`). -/
def cRy : ryQ.Ch := [(Key.b8 1, some 7)]

/-- `A`: a `monotonic` store of `0x0101` to `x2`, in group `1`. -/
def aQ : BReq Unit := .write rlxM 1 Key.x2 [Key.b8 1, Key.b8 1]

/-- `C`: a `monotonic` exchange of `x2` for `0x0202`, in group `2`. -/
def cQ : BReq (List Byte) := .upd rlxM rlxM 2 Key.x2 fun _ => some [Key.b8 2, Key.b8 2]

/-- `C`'s choice: byte 0 reads the initial value (poison, no source), byte 1 reads `A`'s `1`
(key `1`); it takes key `2`. -/
def cC : cQ.Ch := ([(.poison, none), (Key.b8 1, some 1)], [2])

/-- `R`: a `monotonic` load of `x2`, in group `3`. -/
def rQ : BReq (List Byte) := .read rlxM 3 Key.x2

/-- `R`'s choice: byte 0 reads `C`'s `2` (key `2`), byte 1 the initial value. -/
def cR : rQ.Ch := [(Key.b8 2, some 2), (.poison, none)]

/-- `Wy`: a `monotonic` store of `1` to `y`, in group `4`. -/
def wyQ : BReq Unit := .write rlxM 4 y1 [Key.b8 1]

/-- The log: thread `[]` (`Ry`, `A`), thread `[0]` (`C`), thread `[1]` (`R`, `Wy`). Events:
`Ry` `⟨0, 0⟩`, `A` `⟨0, 1⟩`, `⟨0, 2⟩`; `C` `⟨1, 0⟩`, `⟨1, 1⟩`; `R` `⟨2, 0⟩`, `⟨2, 1⟩`; `Wy`
`⟨2, 2⟩`. -/
def tornX : BLog Event :=
  [] ++ tagAccs [] (ryQ.accs cRy) ++ tagAccs [] (aQ.accs [1]) ++ tagAccs [0] (cQ.accs cC) ++
    tagAccs [1] (rQ.accs cR) ++ tagAccs [1] (wyQ.accs [7])

/-- **The guessing memory reaches it.** -/
theorem tornX_greaches : Key.bRCJ.GReaches tornX () :=
  greaches_req (sm := llvmRC11ModelJ RC11.rs11) (race := RaceRule.none) (obs := fun _ : Event => none) [1]
    wyQ [7] (greaches_req [1] rQ cR (greaches_req [0] cQ cC (greaches_req [] aQ [1]
      (greaches_req [] ryQ cRy .nil))))

/-- **RC11 with update atomicity among joint sources accepts it as a whole**: `C`'s byte 0 has no
source, so it is read in two parts. -/
theorem tornX_wcons : Key.bRCJ.WCons tornX := Key.cg_of_cgC (by decide +kernel)

/-- **RC11 rejects it**: `C`'s byte 0, one atomic step, from-reads `A`'s, which is
coherence-before it. -/
theorem tornX_rc11 : ¬ Key.bRC.WCons tornX :=
  Key.not_cg_of_check (not_cons_of_check (by decide +kernel) (by decide +kernel)
    (by decide +kernel))

/-- Its graph is `Key.graphL`'s. -/
theorem graphX : Key.bRCJ.graph tornX = Key.graphL tornX := Key.graph_eq' _ _ _

/-- **It has no race of either kind**: at each location every access is atomic and of one
extent. -/
theorem tornX_raceFreeA : (Key.bRCJ.graph tornX).RaceFreeA RC11.rs11 := by
  rw [graphX]
  exact raceFreeA_of_check (by decide +kernel) (by decide +kernel)

/-- **Its writing accesses are runs** (`winv_of_greaches`). -/
theorem tornX_winv : WInv (Key.bRCJ.graph tornX)
    (keyAt Key.bRCJ.plab (PoolEv.key Key.bRCJ.wkey) (Key.bRCJ.mlog tornX)) :=
  winv_of_greaches tornX_greaches

/-- **It is not acyclic up to its writing accesses**: `C`'s byte 0 is read by `R`, which is
program-ordered before `Wy`, read by `Ry`, program-ordered before `A`, whose byte 1 `C`'s byte 1
reads. -/
theorem tornX_not_grpAcyclic :
    ¬ (Key.bRCJ.graph tornX).GrpAcyclic (SameAcc (Key.bRCJ.graph tornX)) := by
  rw [graphX]
  intro h
  have e1 : (Key.graphL tornX).rf ⟨2, 0⟩ = some ⟨1, 0⟩ := by decide +kernel
  have e2 : (Key.graphL tornX).rf ⟨0, 0⟩ = some ⟨2, 2⟩ := by decide +kernel
  have e3 : (Key.graphL tornX).rf ⟨1, 1⟩ = some ⟨0, 2⟩ := by decide +kernel
  have m1 : (Key.graphL tornX).mem ⟨2, 2⟩ := (Graph.mem_events _).mp (by decide +kernel)
  have m2 : (Key.graphL tornX).mem ⟨0, 2⟩ := (Graph.mem_events _).mp (by decide +kernel)
  have s1 : SameAcc (Key.graphL tornX) ⟨1, 1⟩ ⟨1, 0⟩ := by unfold SameAcc; decide +kernel
  have ns : ¬ SameAcc (Key.graphL tornX) ⟨1, 0⟩ ⟨2, 0⟩ := by unfold SameAcc; decide +kernel
  have t1 : (Key.graphL tornX).grpStep (SameAcc (Key.graphL tornX)) ⟨2, 0⟩ ⟨2, 2⟩ :=
    .inl (.inl (Graph.poStep_iff_union.mpr (.inl ⟨rfl, by decide, m1⟩)))
  have t2 : (Key.graphL tornX).grpStep (SameAcc (Key.graphL tornX)) ⟨2, 2⟩ ⟨0, 0⟩ := .inl (.inr e2)
  have t3 : (Key.graphL tornX).grpStep (SameAcc (Key.graphL tornX)) ⟨0, 0⟩ ⟨0, 2⟩ :=
    .inl (.inl (Graph.poStep_iff_union.mpr (.inl ⟨rfl, by decide, m2⟩)))
  have t4 : (Key.graphL tornX).grpStep (SameAcc (Key.graphL tornX)) ⟨0, 2⟩ ⟨1, 1⟩ := .inl (.inr e3)
  have t5 : (Key.graphL tornX).grpStep (SameAcc (Key.graphL tornX)) ⟨1, 1⟩ ⟨1, 0⟩ := .inr s1
  rcases h ⟨1, 0⟩ ⟨2, 0⟩ (.single (.inl (.inr e1)))
    (((((Relation.TransGen.single t1).tail t2).tail t3).tail t4).tail t5) with h | h
  · exact absurd h (by decide)
  · exact ns h

/-- **The conditions `llvmSC` and `llvmRC11` take hold of it** (`UpdRaceFree`,
`JointFirstRaceFree`, from race freedom), and so does every other hypothesis of `grpAcyclic_rc11J`
but `JointFirstJoint`: the model, well-formedness, runs with one key per atomic request, coherence
read off keys. -/
theorem tornX_hyps :
    (RC11.catJ ByteMode.group ByteMode.idx RC11.rs11).cons .anyValue (Key.bRCJ.graph tornX) ∧
      (Key.bRCJ.graph tornX).Wf ∧
      UpdRaceFree (Key.bRCJ.graph tornX) ((RC11.hb RC11.rs11).den (Key.bRCJ.graph tornX)) ∧
      JointFirstRaceFree (Key.bRCJ.graph tornX) ((RC11.hb RC11.rs11).den (Key.bRCJ.graph tornX)) :=
  ⟨tornX_wcons.2.1.1, tornX_wcons.1,
    UpdRaceFree.of_raceFree tornX_raceFreeA.raceFree tornX_raceFreeA.apartFree,
    JointFirstRaceFree.of_raceFree tornX_raceFreeA.raceFree tornX_raceFreeA.apartFree⟩

/-- **So it lacks `JointFirstJoint`**, by `grpAcyclic_rc11J` ... -/
theorem tornX_not_jointFirstJoint : ¬ JointFirstJoint (Key.bRCJ.graph tornX) := fun hjj =>
  tornX_not_grpAcyclic (grpAcyclic_rc11J tornX_hyps.1 tornX_hyps.2.1 tornX_winv
    (fun _ _ => Iff.rfl) rs11_ok.back tornX_hyps.2.2.1 hjj)

/-- ... **as read off the graph**: `C`'s byte 1 reads `A`'s byte 1, an atomic access of its
extent, and `C`'s byte 0 reads nothing. -/
example : ¬ JointFirstJoint (Key.graphL tornX) := fun h => by
  obtain ⟨w, hw, -⟩ := h ⟨0, 2⟩ ⟨1, 1⟩ (by decide +kernel)
    (Whole.jointAtomic_of_jointB (by decide +kernel))
  have h0 : firstByte (Key.graphL tornX) ⟨1, 1⟩ = ⟨1, 0⟩ := by decide +kernel
  have h1 : (Key.graphL tornX).rf ⟨1, 0⟩ = none := by decide +kernel
  rw [h0, h1] at hw
  cases hw

/-! ## LLVM's default on the torn exchange -/

/-- **The torn exchange has no race of either kind under the default's release sequence**: every
access is atomic and of one extent per location. -/
theorem tornX_raceFree20 : (Key.graphL tornX).RaceFreeA RC11.rs20 :=
  raceFreeA_of_check (by decide +kernel) (by decide +kernel)

/-- **LLVM's default accepts the torn exchange**, as LangRef does (everything is `monotonic`, and
no write happens before `C`'s byte 0): race-free, so the rule is the model
(`llvmPoison_wcons_iff`); coherence-only reads `C`'s byte 0, which reads no write, in two parts,
and no tearing in coherence asks nothing of a byte that reads no write; read from `A`'s byte 0,
its coherence predecessor, `C` synchronises with nothing, so `LlvmUpdNoneOk` holds. -/
theorem tornX_default : CohDefault.bD.WCons tornX :=
  CohDefault.default_of_raceFree tornX_raceFree20 (by decide +kernel) (by decide +kernel)
    (UpdNoneCheck.updNoneOk_of_updNoneL (by decide +kernel))

/-- **The group bridge's per-access condition fails on a graph the default accepts**: `C`'s byte 1
reads `A`'s byte 1, an atomic access of its extent, and `C`'s byte 0 reads no write, so not `A`'s
byte 0. So `JointFirstSame` is no consequence of the default's consistency; it stays a condition on
a module's runs. -/
theorem tornX_not_jointFirstSame : ¬ JointFirstSame (Key.graphL tornX) := fun h => by
  have hw := h ⟨0, 2⟩ ⟨1, 1⟩ (by decide +kernel) (Whole.jointAtomic_of_jointB (by decide +kernel))
  have h0 : firstByte (Key.graphL tornX) ⟨1, 1⟩ = ⟨1, 0⟩ := by decide +kernel
  have h1 : (Key.graphL tornX).rf ⟨1, 0⟩ = none := by decide +kernel
  rw [h0, h1] at hw
  cases hw

/-! ## RC11 with update atomicity among joint sources, with `JointFirstJoint` -/

/-- `msAB`'s graph under the LLVM bindings with no observation. -/
abbrev gAB : Graph ByteMode ByteLoc Byte Empty := Whole.bSC.graph (logOf Whole.msAB)

/-- **RC11 with update atomicity among joint sources accepts `msAB`'s graph.** -/
theorem rcJ_AB : (RC11.catJ ByteMode.group ByteMode.idx RC11.rs11).cons .anyValue gAB := by
  have h : Key.bRCJ.WCons (logOf Whole.msAB) := Key.cg_of_cgC (by decide +kernel)
  have hG : Key.bRCJ.graph (logOf Whole.msAB) = gAB :=
    (Key.graph_eq' _ _ _).trans (Key.graph_eq' _ _ _).symm
  rw [← hG]
  exact h.2.1.1

/-- **Each exchange's byte 0 reads an atomic access of its extent** (`W`'s, `A`'s): `msAB`'s graph
has `JointFirstJoint`. -/
theorem jointFirstJoint_AB : JointFirstJoint gAB := by
  have hW : gAB.Wf := Whole.wcons_AB.1
  unfold gAB at hW ⊢
  rw [Key.graph_eq] at hW ⊢
  intro a c hrf _
  have key : ∀ y ∈ (Key.graphL (logOf Whole.msAB)).events,
      ∀ x ∈ (Key.graphL (logOf Whole.msAB)).events,
      (Key.graphL (logOf Whole.msAB)).rf y = some x →
      ∃ w ∈ (Key.graphL (logOf Whole.msAB)).events,
        (Key.graphL (logOf Whole.msAB)).rf (firstByte (Key.graphL (logOf Whole.msAB)) y) =
          some w ∧
        Whole.jointB (Key.graphL (logOf Whole.msAB)) w
          (firstByte (Key.graphL (logOf Whole.msAB)) y) = true := by
    decide +kernel
  have hm := Graph.mem_of_rf hW hrf
  obtain ⟨w, -, h1, h2⟩ := key c ((Graph.mem_events c).mpr hm.1) a ((Graph.mem_events a).mpr hm.2)
    hrf
  exact ⟨w, h1, Whole.jointAtomic_of_jointB h2⟩

/-- **Under RC11 with update atomicity among joint sources, `msAB`'s graph is acyclic up to its
accesses** (`grpAcyclic_rc11J`). -/
theorem grpAcyclic_rcJ_AB : gAB.GrpAcyclic (SameAcc gAB) :=
  grpAcyclic_rc11J rcJ_AB Whole.wcons_AB.1 Whole.winv_AB (fun _ _ => Iff.rfl) rs11_ok.back
    (Whole.updRaceFree_AB _) jointFirstJoint_AB

/-- **The two judgements on `mutex_counter` under RC11 with update atomicity among joint sources**
(C++20 release sequence), from its initialisation and entry call, the steps' shape proved
(`llvm_reports_stop_whole_iff_logShape`), given the closure under facet re-orderings of whole moves,
`UpdRaceFree` and `JointFirstJoint` (`llvmRC11J_grpAcyclic`). -/
example (pick : Pick) {po : POrc} (hok : Whole.mutexMod.logOk = true)
    (hcl : StopBlockClosedBy (ε := Outcome) SameFacetBlocks
      (StopMoves (tprogG (H := GMem pick) {} Whole.mutexMod) po
        (gThreadsInit pick (entrySetup Whole.mutexMod 0 [])))
      (tprogG (H := GMem pick) {} Whole.mutexMod) po
        (gThreadsInit pick (entrySetup Whole.mutexMod 0 [])))
    (hfree : LlvmStopGraphs (llvmRC11ModelJ RC11.rs20) RaceRule.none
      (fun _ : Event => (none : Option Empty)) pick {} Whole.mutexMod po
      (entrySetup Whole.mutexMod 0 [])
      fun G => UpdRaceFree G ((RC11.hb RC11.rs20).den G) ∧ JointFirstJoint G) :
    PostUB.Reports (ε := Outcome) .stop (llvmRC11J (O := Empty) RC11.rs20 (fun _ => none)).wholeModel
        (tprogG (H := GMem pick) {} Whole.mutexMod) po
        (gThreadsInit pick (entrySetup Whole.mutexMod 0 [])) ↔
      PostUB.Reports (ε := Outcome) .arb (llvmRC11J (O := Empty) RC11.rs20 (fun _ => none)).runModel
        (tprogG (H := GMem pick) {} Whole.mutexMod) po
        (gThreadsInit pick (entrySetup Whole.mutexMod 0 [])) :=
  llvm_reports_stop_whole_iff_logShape (Module.logOk_iff.mp hok)
    ((entrySetup_appends Whole.mutexMod 0 []).mono (by decide)) (llvmRC11J_truncExact _)
    (Cat.readsEvents_init _ _ _) hcl
    (llvmRC11J_grpAcyclic pick {} Whole.mutexMod RC11.rs20 rs20_ok.back hfree)

/-! ## RC11 with the first byte's coherence predecessor -/

/-- **RC11 accepts `msAB`'s graph**, and it has no race of either kind. -/
theorem rc_AB : (RC11.cat RC11.rs11).cons .anyValue gAB ∧ gAB.RaceFreeA RC11.rs11 := by
  have h : Key.bRC.WCons (logOf Whole.msAB) := Key.cg_of_cgC (by decide +kernel)
  have hG : Key.bRC.graph (logOf Whole.msAB) = gAB :=
    (Key.graph_eq' _ _ _).trans (Key.graph_eq' _ _ _).symm
  refine ⟨by rw [← hG]; exact h.2.1.1, ?_⟩
  unfold gAB
  rw [Key.graph_eq]
  exact raceFreeA_of_check (by decide +kernel) (by decide +kernel)

/-- **Under RC11, `msAB`'s graph is acyclic up to its accesses with `JointFirstPredRaceFree`**,
which race freedom gives (`grpAcyclic_rc11_pred`). -/
example : gAB.GrpAcyclic (SameAcc gAB) :=
  grpAcyclic_rc11_pred rc_AB.1 Whole.wcons_AB.1 Whole.winv_AB (fun _ _ => Iff.rfl) rs11_ok.back
    (Whole.updRaceFree_AB _)
    (JointFirstPredRaceFree.of_raceFree rc_AB.2.raceFree rc_AB.2.apartFree)

/-- **Under LangRef's race rule over RC11, every run of `mutex_counter` that ends at its first fault
has a graph acyclic up to its writing accesses** given `JointFirstPredRaceFree` on its graphs
(`llvmRC11Poison_grpAcyclic`; the C++20 release sequence reads no value and no coherence). -/
example (pick : Pick) {po : POrc} {setup : MG (GMem pick) CallTarget}
    (hjp : LlvmStopGraphs ((llvmRC11Model (O := Empty) RC11.rs20).raceVal RC11.rs20 poisonRead)
      (llvmRaceRule RC11.rs20) (fun _ : Event => (none : Option Empty)) pick {} Whole.mutexMod po setup
      fun G => JointFirstPredRaceFree G ((RC11.hb RC11.rs20).den G)) :
    LlvmGrpAcyclic ((llvmRC11Model (O := Empty) RC11.rs20).raceVal RC11.rs20 poisonRead) (llvmRaceRule RC11.rs20)
      (fun _ : Event => (none : Option Empty)) pick {} Whole.mutexMod po setup :=
  llvmRC11Poison_grpAcyclic pick {} Whole.mutexMod rs20_ok.back RE.rfOnly_rs20 hjp

/-! ## RC11 under LangRef's race rule: a racing first byte

`tornP`: as `tornX`, but thread `[0]` first stores `5` to byte 0 of `x2` with a plain `i8` store
(`W0`), its exchange `C` is `release` and `R`'s load `acquire`. Under LangRef's race rule over RC11
(`llvmRC11Poison`), `C`'s byte 0 is a racing read: it may see `A`'s byte 0 and `W0`, which race
(the plain `W0` and the atomic `A`, unordered by happens-before), so it reads poison with no source
(`racy_c0`), and the model judges the graph `tornP'` where it reads `W0` (`revalP`), which RC11
accepts: atomicity puts `W0` coherence-right before `C`'s byte 0, after `A`'s. No other read races
(`notRacy_c1`, `notRacy_r0`: `R` sees `A`'s byte 0 and `C`'s, not `W0`, which happens before `C`,
which happens before `R`). The run is reached and consistent as a whole under the rule
(`tornP_wcons`), and its graph is **not acyclic up to its accesses** (`tornP_not_grpAcyclic`), the
cycle of `tornX`. The conditions `llvmSC` and `llvmRC11` take hold of it (`tornP_rc11Conds`:
`JointFirstRaceFree` is vacuous, `C`'s byte 0 having no source); `JointFirstPredRaceFree` does not
(`W0`, coherence-right before `C`'s byte 0 and after `A`'s, races with `A`'s), which
`grpAcyclic_llvmRC11Poison` shows (`tornP_not_jointFirstPred`). -/

/-- The RC11 binding (C++11 release sequence) under LangRef's race rule. -/
abbrev bRCP := llvmRC11Poison (O := Empty) RC11.rs11 (fun _ : Event => none)

/-- `release` at the system scope. -/
abbrev relM : AccMode := .atom .release .system

/-- `acquire` at the system scope. -/
abbrev acqM : AccMode := .atom .acquire .system

/-- `W0`: a plain `i8` store of `5` to byte 0 of `x2`, in group `2`. -/
def w0Q : BReq Unit := .write .na 2 { blk := 3, off := 0, size := 1 } [Key.b8 5]

/-- `C`: a `release` exchange of `x2` for `0x0202`, in group `3`. -/
def cPQ : BReq (List Byte) := .upd relM relM 3 Key.x2 fun _ => some [Key.b8 2, Key.b8 2]

/-- `C`'s choice under the rule: byte 0 poison with no source, byte 1 `A`'s `1` (key `1`); key
`9`. -/
def cP : cPQ.Ch := ([(.poison, none), (Key.b8 1, some 1)], [9])

/-- `C`'s choice in the graph the rule hands the model: byte 0 reads `W0`'s `5` (key `5`). -/
def cP' : cPQ.Ch := ([(Key.b8 5, some 5), (Key.b8 1, some 1)], [9])

/-- `R`: an `acquire` load of `x2`, in group `4`. -/
def rPQ : BReq (List Byte) := .read acqM 4 Key.x2

/-- `R`'s choice: byte 0 reads `C`'s `2` (key `9`), byte 1 the initial value. -/
def cRP : rPQ.Ch := [(Key.b8 2, some 9), (.poison, none)]

/-- `Wy`: a `monotonic` store of `1` to `y`, in group `5`. -/
def wyPQ : BReq Unit := .write rlxM 5 y1 [Key.b8 1]

/-- The log with `C`'s choice `c`: thread `[]` (`Ry`, `A`), thread `[0]` (`W0`, `C`), thread
`[1]` (`R`, `Wy`). Events: `Ry` `⟨0, 0⟩`, `A` `⟨0, 1⟩`, `⟨0, 2⟩`; `W0` `⟨1, 0⟩`; `C` `⟨1, 1⟩`,
`⟨1, 2⟩`; `R` `⟨2, 0⟩`, `⟨2, 1⟩`; `Wy` `⟨2, 2⟩`. -/
def tornPOf (c : cPQ.Ch) : BLog Event :=
  [] ++ tagAccs [] (ryQ.accs cRy) ++ tagAccs [] (aQ.accs [1]) ++ tagAccs [0] (w0Q.accs [5]) ++
    tagAccs [0] (cPQ.accs c) ++ tagAccs [1] (rPQ.accs cRP) ++ tagAccs [1] (wyPQ.accs [7])

/-- The run under the rule. -/
def tornP : BLog Event := tornPOf cP

/-- The run the rule hands the model. -/
def tornP' : BLog Event := tornPOf cP'

/-- Their graphs. -/
abbrev gP : Graph ByteMode ByteLoc Byte Empty := Key.graphL tornP

/-- The graph the rule hands the model. -/
abbrev gP' : Graph ByteMode ByteLoc Byte Empty := Key.graphL tornP'

/-- Happens-before in `gP`. -/
abbrev hbP : Rel := (RC11.hb RC11.rs11).den gP

/-- The coherence pairs of a log's graph. -/
abbrev coLOf (L : BLog Event) : List (Eid × Eid) :=
  coList Key.bSC.plab (PoolEv.key Key.bSC.wkey) (Key.bSC.mlog L) (numThr (Key.bSC.mlog L))

section Lists
variable {thr : List (List (BLab Empty))} {rfL coL : List (Eid × Eid)}

/-- Happens-before between two events of a graph from lists, read off the rows. -/
theorem hb_of_check (hw : wfB thr rfL coL = true) (hok : hbOk thr rfL coL RC11.rs11 = true)
    {a b : Eid}
    (h : anyBelow (mkG thr rfL coL).events.length (fun i =>
      decide (evAt (mkG thr rfL coL).events i = a) &&
        anyBelow (mkG thr rfL coL).events.length fun j =>
          decide (evAt (mkG thr rfL coL).events j = b) &&
            bget (hbRows thr rfL coL RC11.rs11) i j) = true) :
    (RC11.hb RC11.rs11).den (mkG thr rfL coL) a b := by
  rw [anyBelow_iff] at h
  obtain ⟨i, hi, h⟩ := h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨rfl, h⟩ := h
  rw [anyBelow_iff] at h
  obtain ⟨j, hj, h⟩ := h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨rfl, h⟩ := h
  exact (hb_spec hw hok i j hi hj).mp h

/-- A racing read of a graph from lists: it may see two writes that race, read off the rows. -/
theorem racyRead_of_rows (hw : wfB thr rfL coL = true) (hok : hbOk thr rfL coL RC11.rs11 = true)
    {r a b : Eid} (hr : (mkG thr rfL coL).isR r)
    (h : anyBelow (mkG thr rfL coL).events.length (fun i =>
      decide (evAt (mkG thr rfL coL).events i = r) &&
        anyBelow (mkG thr rfL coL).events.length fun j =>
          decide (evAt (mkG thr rfL coL).events j = a) &&
            anyBelow (mkG thr rfL coL).events.length fun k =>
              decide (evAt (mkG thr rfL coL).events k = b) &&
                mayseeB (mkG thr rfL coL) (mkG thr rfL coL).events (hbRows thr rfL coL RC11.rs11)
                  i j &&
                mayseeB (mkG thr rfL coL) (mkG thr rfL coL).events (hbRows thr rfL coL RC11.rs11)
                  i k &&
                raceB (mkG thr rfL coL) (mkG thr rfL coL).events (hbRows thr rfL coL RC11.rs11)
                  j k) = true) :
    (mkG thr rfL coL).RacyRead ((RC11.hb RC11.rs11).den (mkG thr rfL coL)) r := by
  have hs := hb_spec (rs := RC11.rs11) hw hok
  rw [anyBelow_iff] at h
  obtain ⟨i, hi, h⟩ := h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨rfl, h⟩ := h
  rw [anyBelow_iff] at h
  obtain ⟨j, hj, h⟩ := h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨rfl, h⟩ := h
  rw [anyBelow_iff] at h
  obtain ⟨k, hk, h⟩ := h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨rfl, m1⟩, m2⟩, hr2⟩ := h
  exact ⟨hr, _, _, .inr ((mayseeB_iff hs evs_spec hi hj).mp m1),
    .inr ((mayseeB_iff hs evs_spec hi hk).mp m2), .inl ((raceB_iff hs hj hk).mp hr2)⟩

end Lists

/-- **A read is not a racing read** when it does not see `w`, and every two accesses at its location
but `w` are atomic and not apart. -/
theorem not_racyRead_of {G : Graph ByteMode ByteLoc Byte Empty} {hb : Rel} {r w : Eid}
    (hrm : r ∈ G.events) (hloc : G.sameLoc r r) (hwr : w ≠ r) (hnw : ¬ G.MaySee hb r w)
    (hno : ∀ x ∈ G.events, ∀ y ∈ G.events, sameLocB G r x = true → sameLocB G r y = true →
      x ≠ w → y ≠ w → atomicB G x = true ∧ atomicB G y = true ∧ apartB G x y = false) :
    ¬ G.RacyRead hb r := by
  rintro ⟨-, x, y, hx, hy, hxy⟩
  have side : ∀ z, (z = r ∨ G.MaySee hb r z) → z ∈ G.events ∧ G.sameLoc r z ∧ z ≠ w := by
    rintro z (rfl | hz)
    · exact ⟨hrm, hloc, hwr.symm⟩
    · exact ⟨(Graph.mem_events _).mpr (Graph.mem_of_has hz.1), hz.2.1, fun e => hnw (e ▸ hz)⟩
  obtain ⟨hxm, hxl, hxw⟩ := side x hx
  obtain ⟨hym, hyl, hyw⟩ := side y hy
  obtain ⟨hax, hay, hap⟩ :=
    hno x hxm y hym (sameLocB_iff.mpr hxl) (sameLocB_iff.mpr hyl) hxw hyw
  rcases hxy with h | h
  · exact h.2.2.2.1 ⟨atomicB_iff.mp hax, atomicB_iff.mp hay⟩
  · have := apartB_iff.mpr h.2.2.2.1
    rw [hap] at this
    cases this

/-- A read with no source in a well-formed graph's events has none. -/
theorem rf_none_of {G : Graph ByteMode ByteLoc Byte Empty} (hW : G.Wf) {e : Eid}
    (hm : e ∉ G.events) : G.rf e = none := by
  cases h : G.rf e with
  | none => rfl
  | some w => exact absurd ((Graph.mem_events e).mpr (Graph.mem_of_rf hW h).1) hm

/-- A non-event has no label. -/
theorem lab_none_of {G : Graph ByteMode ByteLoc Byte Empty} {e : Eid} (hm : e ∉ G.events) :
    G.lab e = none := by
  cases h : G.lab e with
  | none => rfl
  | some l => exact absurd ((Graph.mem_events e).mpr (Graph.mem_of_lab h)) hm

/-- **The guessing memory reaches the run.** -/
theorem tornP_greaches : bRCP.GReaches tornP () :=
  greaches_req (sm := (llvmRC11Model (O := Empty) RC11.rs11).raceVal RC11.rs11 poisonRead)
    (race := (llvmRaceRule RC11.rs11)) (obs := fun _ : Event => none) [1] wyPQ [7]
    (greaches_req [1] rPQ cRP (greaches_req [0] cPQ cP (greaches_req [0] w0Q [5]
      (greaches_req [] aQ [1] (greaches_req [] ryQ cRy .nil)))))

/-- Its graph is `gP`. -/
theorem graphP : bRCP.graph tornP = gP := Key.graph_eq' _ _ _

/-- `gP` is well formed. -/
theorem wfP : gP.Wf := wfB_iff.mp (by decide +kernel)

/-- **The graph the rule hands the model is well formed and RC11 accepts it** (atomicity: `W0` is
coherence-right before `C`'s byte 0). -/
theorem consP' : gP'.Wf ∧ (llvmRC11Model (O := Empty) RC11.rs11).cons gP' := by
  have h := Key.cg_of_cgC (c := RC11.cat RC11.rs11) (race := RaceRule.none) (L := tornP') (by decide +kernel)
  rw [Binding.CG, Key.graph_eq'] at h
  exact h

/-- **`C`'s byte 0 is a racing read**: it may see `A`'s byte 0 and `W0`, which race. -/
theorem racy_c0 : gP.RacyRead hbP ⟨1, 1⟩ :=
  racyRead_of_rows (a := ⟨0, 1⟩) (b := ⟨1, 0⟩) (by decide +kernel) (by decide +kernel)
    (isRB_iff.mp (by decide +kernel)) (by decide +kernel)

/-- **`C`'s byte 1 is not**: at byte 1 every access is atomic and of the extent. -/
theorem notRacy_c1 : ¬ gP.RacyRead hbP ⟨1, 2⟩ :=
  not_racyRead_of (w := ⟨9, 9⟩) (by decide +kernel) (sameLocB_iff.mp (by decide +kernel))
    (by decide) (fun h => absurd ((Graph.mem_events _).mpr (Graph.mem_of_has h.1))
      (by decide +kernel)) (by decide +kernel)

/-- **Nor is `Ry`.** -/
theorem notRacy_ry : ¬ gP.RacyRead hbP ⟨0, 0⟩ :=
  not_racyRead_of (w := ⟨9, 9⟩) (by decide +kernel) (sameLocB_iff.mp (by decide +kernel))
    (by decide) (fun h => absurd ((Graph.mem_events _).mpr (Graph.mem_of_has h.1))
      (by decide +kernel)) (by decide +kernel)

/-- **Nor is `R`'s byte 0**: it does not see `W0`, which happens before `C`, which happens before
`R` (release, acquire), and the other accesses at byte 0 are atomic and of the extent. -/
theorem notRacy_r0 : ¬ gP.RacyRead hbP ⟨2, 0⟩ := by
  have hwc : hbP ⟨1, 0⟩ ⟨1, 1⟩ := hb_of_check (by decide +kernel) (by decide +kernel)
    (by decide +kernel)
  have hcr : hbP ⟨1, 1⟩ ⟨2, 0⟩ := hb_of_check (by decide +kernel) (by decide +kernel)
    (by decide +kernel)
  exact not_racyRead_of (w := ⟨1, 0⟩) (by decide +kernel) (sameLocB_iff.mp (by decide +kernel))
    (by decide) (fun h => h.2.2.2 ⟨1, 1⟩ (isWB_iff.mp (by decide +kernel))
      (sameLocB_iff.mp (by decide +kernel)) hwc hcr) (by decide +kernel)

/-- **Every racing read of `gP` names no source and reads poison**: the reads with a source are
`C`'s byte 1, `R`'s byte 0 and `Ry`, none racing; the others read the initial value, poison. -/
theorem racyOk_P : ∀ r, gP.RacyRead hbP r →
    gP.rf r = none ∧ ∃ l, gP.lab r = some l ∧ poisonRead l := by
  intro r hr
  have hm : r ∈ gP.events := (Graph.mem_events r).mpr (Graph.mem_of_has hr.1)
  have hsrc : ∀ e ∈ gP.events, gP.rf e ≠ none → e = ⟨1, 2⟩ ∨ e = ⟨2, 0⟩ ∨ e = ⟨0, 0⟩ := by
    decide +kernel
  have hpois : ∀ e ∈ gP.events, gP.rf e = none → isRB gP e = true →
      (gP.lab e).any (fun l => decide (l.rval? = some Byte.poison)) = true := by
    decide +kernel
  by_cases h : gP.rf r = none
  · refine ⟨h, ?_⟩
    have := hpois r hm h (isRB_iff.mpr hr.1)
    simp only [Option.any_eq_true, decide_eq_true_eq] at this
    obtain ⟨l, hl, hp⟩ := this
    exact ⟨l, hl, hp⟩
  · exfalso
    rcases hsrc r hm h with rfl | rfl | rfl
    · exact notRacy_c1 hr
    · exact notRacy_r0 hr
    · exact notRacy_ry hr

/-- **`gP'` is `gP` with `C`'s byte 0 given `W0` as source and `5` as value**: same coherence,
the same sources and labels elsewhere. -/
theorem revalP : gP.RevalAt (gP.RacyRead hbP) gP' := by
  have hev : gP'.events = gP.events := by decide +kernel
  refine ⟨?_, fun e he => ?_, fun e => ?_⟩
  · funext a b
    show ((a, b) ∈ coLOf tornP') = ((a, b) ∈ coLOf tornP)
    rw [show coLOf tornP' = coLOf tornP by decide +kernel]
  · have hne : e ≠ ⟨1, 1⟩ := fun h => he (h ▸ racy_c0)
    by_cases hm : e ∈ gP.events
    · have key : ∀ x ∈ gP.events, x ≠ ⟨1, 1⟩ → gP'.rf x = gP.rf x := by decide +kernel
      exact key e hm hne
    · have hm' : e ∉ gP'.events := by rw [hev]; exact hm
      rw [rf_none_of wfP hm, rf_none_of consP'.1 hm']
  · by_cases he : e = ⟨1, 1⟩
    · subst he
      exact .inr ⟨racy_c0, Key.b8 5, by decide +kernel⟩
    · left
      by_cases hm : e ∈ gP.events
      · have key : ∀ x ∈ gP.events, x ≠ ⟨1, 1⟩ → gP'.lab x = gP.lab x := by decide +kernel
        exact key e hm he
      · have hm' : e ∉ gP'.events := by rw [hev]; exact hm
        rw [lab_none_of hm, lab_none_of hm']

/-- **The run is consistent as a whole under the rule.** -/
theorem tornP_wcons : bRCP.WCons tornP := by
  refine ⟨?_, trivial, ?_⟩
  · rw [graphP]; exact wfP
  · rw [graphP]
    exact (Graph.raceRuleOk_iff_raceValOk (RaceRule.raceVal_c11 RC11.rs11 _)).mpr
      ⟨racyOk_P, gP', consP'.1, revalP, consP'.2⟩

/-- **Its writing accesses are runs.** -/
theorem tornP_winv : WInv (bRCP.graph tornP)
    (keyAt bRCP.plab (PoolEv.key bRCP.wkey) (bRCP.mlog tornP)) :=
  winv_of_greaches tornP_greaches

/-- **Its graph is not acyclic up to its writing accesses**: `tornX`'s cycle, through `C`'s racing
byte 0 (which `R` reads) and its byte 1 (which reads `A`'s). -/
theorem tornP_not_grpAcyclic :
    ¬ (bRCP.graph tornP).GrpAcyclic (SameAcc (bRCP.graph tornP)) := by
  rw [graphP]
  intro h
  have e1 : gP.rf ⟨2, 0⟩ = some ⟨1, 1⟩ := by decide +kernel
  have e2 : gP.rf ⟨0, 0⟩ = some ⟨2, 2⟩ := by decide +kernel
  have e3 : gP.rf ⟨1, 2⟩ = some ⟨0, 2⟩ := by decide +kernel
  have m1 : gP.mem ⟨2, 2⟩ := (Graph.mem_events _).mp (by decide +kernel)
  have m2 : gP.mem ⟨0, 2⟩ := (Graph.mem_events _).mp (by decide +kernel)
  have s1 : SameAcc gP ⟨1, 2⟩ ⟨1, 1⟩ := by unfold SameAcc; decide +kernel
  have ns : ¬ SameAcc gP ⟨1, 1⟩ ⟨2, 0⟩ := by unfold SameAcc; decide +kernel
  have t1 : gP.grpStep (SameAcc gP) ⟨2, 0⟩ ⟨2, 2⟩ :=
    .inl (.inl (Graph.poStep_iff_union.mpr (.inl ⟨rfl, by decide, m1⟩)))
  have t2 : gP.grpStep (SameAcc gP) ⟨2, 2⟩ ⟨0, 0⟩ := .inl (.inr e2)
  have t3 : gP.grpStep (SameAcc gP) ⟨0, 0⟩ ⟨0, 2⟩ :=
    .inl (.inl (Graph.poStep_iff_union.mpr (.inl ⟨rfl, by decide, m2⟩)))
  have t4 : gP.grpStep (SameAcc gP) ⟨0, 2⟩ ⟨1, 2⟩ := .inl (.inr e3)
  have t5 : gP.grpStep (SameAcc gP) ⟨1, 2⟩ ⟨1, 1⟩ := .inr s1
  rcases h ⟨1, 1⟩ ⟨2, 0⟩ (.single (.inl (.inr e1)))
    (((((Relation.TransGen.single t1).tail t2).tail t3).tail t4).tail t5) with h | h
  · exact absurd h (by decide)
  · exact ns h

/-- **The conditions `llvmSC` and `llvmRC11` take hold of it** (`UpdRaceFree`,
`JointFirstRaceFree`): no update races with what it reads at a later byte (the rule,
`updRaceFree_of_racy`), and `JointFirstRaceFree` is vacuous, `C`'s byte 0 having no source. So
under the rule they do not make RC11's graphs acyclic up to their accesses. -/
theorem tornP_rc11Conds :
    UpdRaceFree (bRCP.graph tornP) ((RC11.hb RC11.rs11).den (bRCP.graph tornP)) ∧
      JointFirstRaceFree (bRCP.graph tornP) ((RC11.hb RC11.rs11).den (bRCP.graph tornP)) := by
  rw [graphP]
  have hsame := Graph.SameButRval.of_revalAt revalP
  have hrf' : ∀ {a c}, gP.rf c = some a → gP'.rf c = some a := fun {a c} h => by
    have hn : ¬ gP.RacyRead hbP c := fun hr => by rw [(racyOk_P c hr).1] at h; cases h
    rw [revalP.2.1 c hn]; exact h
  have hord : Acyclic gP'.porfStep := Graph.acyclic_porf_iff.mp
    ((RC11.porfAcyclic .anyValue RC11.rs11).porf gP' consP'.1 consP'.2.1.1)
  have hac : Acyclic gP.porfStep := fun x hx => hord x (transGen_mono (fun a c h =>
    h.elim (fun h => .inl ((hsame.poStep_iff a c).mpr h)) fun h => .inr (hrf' h)) hx)
  refine ⟨updRaceFree_of_racy wfP hac rs11_ok.back fun r hr => (racyOk_P r hr).1, ?_⟩
  have key : ∀ c ∈ gP.events, ∀ a ∈ gP.events, gP.rf c = some a →
      (wmodeOf gP c).isSome = true → gP.rf (firstByte gP c) = none := by
    decide +kernel
  intro a c w hrf hj hw _
  obtain ⟨ma, mc, -, hmc, -⟩ := hj
  have hm := Graph.mem_of_rf wfP hrf
  rw [key c ((Graph.mem_events c).mpr hm.1) a ((Graph.mem_events a).mpr hm.2) hrf
    (by simp [hmc])] at hw
  cases hw

/-- **So the condition is needed**: `gP` has every other hypothesis of `grpAcyclic_llvmRC11Poison`
(well-formedness, runs with one key per atomic request, the rule, a release sequence that reads no
value and no coherence) and is not acyclic up to its accesses. -/
theorem tornP_not_jointFirstPred :
    ¬ JointFirstPredRaceFree (bRCP.graph tornP) ((RC11.hb RC11.rs11).den (bRCP.graph tornP)) :=
  fun hjp => tornP_not_grpAcyclic (grpAcyclic_llvmRC11Poison tornP_wcons.1 tornP_winv
    (fun _ _ => Iff.rfl) rs11_ok.back RE.rfOnly_rs11
    ((Graph.raceRuleOk_iff_raceValOk (RaceRule.raceVal_c11 RC11.rs11 _)).mp tornP_wcons.2.2) hjp)

/-! ## DRF-SC at the default needs `LlvmUpdNoneOk`, not convexity -/

/-- The location every byte mode of `splitB` names: block `1`, bytes `0` to `2`. -/
abbrev splitLoc : AccLoc BlockId := { blk := 1, off := 0, size := 3 }

/-- A `seq_cst` byte mode of access `g` at byte index `i`. -/
abbrev splitSc (g i : Nat) : ByteMode :=
  { md := .atom .seqCst .system, grp := g, acc := splitLoc, idx := i }

/-- Thread `0`: `y := 1` (access `0`, index `0`), `w := 1` plain (access `1`), an exchange of `z`
reading no write (access `0`, index `2`); thread `1`: `z := 1`, a load of `y`'s initial value.
`y`, `z`, `w` are bytes `0`, `1`, `2` of block `1`; the exchange is coherence-after thread `1`'s
store. -/
abbrev splitB : Graph ByteMode ByteLoc Byte Empty := FVM.Concurrency.Check.mkG
  [[.wr (splitSc 0 0) (1, 0) (Byte.ofBits 1),
    .wr { md := .na, grp := 1, acc := splitLoc, idx := 0 } (1, 2) (Byte.ofBits 1),
    .upd (splitSc 0 2) (1, 1) Byte.poison (Byte.ofBits 2)],
   [.wr (splitSc 2 0) (1, 1) (Byte.ofBits 1), .rd (splitSc 3 0) (1, 0) Byte.poison]]
  [] [(⟨1, 0⟩, ⟨0, 2⟩)]

theorem splitB_wf : splitB.Wf := wfB_iff.mp (by decide +kernel)

theorem splitB_sync : splitB.ScSync :=
  FVM.Memory.Binding.DRF.scSync_of_check (by decide +kernel)

theorem splitB_free : splitB.RaceFree RC11.rs20 :=
  FVM.Memory.Binding.DRF.raceFree_of_check (by decide +kernel) (by decide +kernel)

/-- **The default's model accepts it**: its partial SC order reaches the exchange only by program
order from the store of `y`, of its access, which does not enter the exchange's read part; the
exchange reads no write, so it is read in two parts. -/
theorem splitB_coh : (llvmDefaultModel (O := Empty)).pre splitB := by
  refine ⟨⟨FVM.Concurrency.Check.cons_of_check (by decide +kernel) (by decide +kernel),
    ?_⟩, ?_⟩
  · rintro ⟨t, i⟩ x v - hloc hv
    rcases t with _ | _ | t <;> rcases i with _ | _ | _ | i <;>
      simp [Graph.loc?, Graph.lab, FVM.Concurrency.Check.mkG, Lab.loc?, Lab.rval?]
        at hloc hv <;>
      subst hloc hv <;> simp [ByteInitAt.initAt, llvmInit, recBase]
  · intro _ _ _ _ _ _ _ _ hs
    simp [FVM.Concurrency.Check.mkG, FVM.Concurrency.Graph.rfOf] at hs

/-- **SC rejects it**: with every update atomic, the exchange, which reads no write, is first in
coherence, and thread `1`'s store is coherence-before it. -/
theorem splitB_not_sc :
    ¬ (llvmModel (O := Empty) { base := .sc, upd := .all, tear := .ntc }).pre splitB :=
  fun h => not_cons_of_check (c := SC.cat) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) h.1.1

/-- **Access `0` is not convex**: the plain store is between two of its bytes. -/
theorem splitB_not_convex : ¬ splitB.AccConvex ByteMode.group ByteMode.idx := fun h => by
  have := h ⟨0, 0⟩ ⟨0, 1⟩ ⟨0, 2⟩ _ _ _ rfl rfl rfl
    (.single (Graph.poStep_iff_union.mpr (.inl ⟨rfl, by decide, by decide⟩)))
    (.single (Graph.poStep_iff_union.mpr (.inl ⟨rfl, by decide, by decide⟩))) (by decide)
  revert this; decide

/-- **So DRF-SC at the default needs `LlvmUpdNoneOk`**: without it the statement fails on
`splitB`. -/
theorem splitB_needs_updNone : ¬ ∀ G : Graph ByteMode ByteLoc Byte Empty, G.Wf → G.ScSync →
    G.RaceFree RC11.rs20 → G.ApartFree ((RC11.hb RC11.rs20).den G) →
      (llvmDefaultModel (O := Empty)).pre G →
        (llvmModel (O := Empty) { base := .sc, upd := .all, tear := .ntc }).pre G := fun h =>
  splitB_not_sc (h splitB splitB_wf splitB_sync splitB_free
    (splitB_free.apartFree splitB_sync.nap) splitB_coh)

/-- **`LlvmUpdNoneOk` rejects it**: the exchange reads no write, does not race, and its
coherence-immediate predecessor is thread `1`'s `seq_cst` store; read from it, the `seq_cst`
exchange synchronises with it, so the store happens before the exchange. -/
theorem splitB_not_updNone : ¬ LlvmUpdNoneOk (O := Empty) splitB :=
  UpdNoneCheck.not_updNoneOk_of_check (by decide +kernel) (by decide +kernel)

/-- **So the default rejects `splitB`**: its model accepts the graph, the condition beside the rule
does not (a graph with no racing read is judged by the model and the condition alone). -/
theorem splitB_not_default :
    ¬ ((llvmDefaultModel (O := Empty)).pre splitB ∧ LlvmUpdNoneOk (O := Empty) splitB) :=
  fun h => splitB_not_updNone h.2

/-! ## `grpAcyclic_llvmDefault` needs `JointFirstSame` -/

/-- **`po ∪ rf` is acyclic on the torn exchange's graph**: the relaxed RC11 accepts it
(`tornX_wcons`), and it is porf-acyclic (`RC11.porfAcyclicJ`). -/
theorem tornX_porf : Acyclic (Key.graphL tornX).porf := by
  have h := (RC11.porfAcyclicJ ByteMode.group ByteMode.idx .anyValue RC11.rs11).porf _
    tornX_hyps.2.1 tornX_hyps.1
  rwa [graphX] at h

/-- **So `grpAcyclic_llvmDefault` needs `JointFirstSame`**: the default accepts the torn exchange
(`tornX_default`), whose graph has every other hypothesis of `grpAcyclic_llvmDefault` (well
formed, its writing accesses runs, the rule's consistency, `po ∪ rf` acyclic) and is not acyclic up
to its accesses (`tornX_not_grpAcyclic`); the theorem then refutes `JointFirstSame`, as read off
the graph (`tornX_not_jointFirstSame`). -/
theorem tornX_needs_jointFirstSame :
    CohDefault.bD.WCons tornX ∧ Acyclic (Key.graphL tornX).porf ∧
      ¬ (Key.graphL tornX).GrpAcyclic (SameAcc (Key.graphL tornX)) ∧
      ¬ JointFirstSame (Key.graphL tornX) := by
  have hng : ¬ (Key.graphL tornX).GrpAcyclic (SameAcc (Key.graphL tornX)) := by
    have := tornX_not_grpAcyclic
    rwa [graphX] at this
  have hinv := tornX_winv
  rw [graphX] at hinv
  have e : CohDefault.bD.graph tornX = Key.graphL tornX := Key.graph_eq' _ _ _
  obtain ⟨hwf, -, hrv, -⟩ := tornX_default
  rw [e] at hwf hrv
  exact ⟨tornX_default, tornX_porf, hng, fun hjs =>
    hng (grpAcyclic_llvmDefault hwf hinv
      ((Graph.raceRuleOk_iff_raceValOk (RaceRule.raceVal_c11 RC11.rs20 _)).mp hrv) tornX_porf hjs)⟩

/-! ## The lost update

`lostU`: thread `[]` exchanges the `i16` `x2` for `0x0101` (`A`, key `1`), thread `[0]` for
`0x0202` (`B`, key `2`), both `seq_cst`, each reading no write at both bytes; `A`'s write is
coherence-before `B`'s. `B` reads no write although its write is coherence-after `A`'s, so `A`'s
write is lost. `atomicrmw` is atomic in LangRef (`c46feed:12805-12807`), which forbids that
outcome. It has no race of either kind (`lostU_raceFree`) and the guessing memory reaches it
(`lostU_greaches`). The default's model accepts it (`lostU_coh`): an update that reads no write is
read in two parts, so both reads may come before both writes. So does SC through updates read in
two parts at the per-access reading (`lostU_scJ`); plain SC rejects it (`lostU_not_sc`: `B`
from-reads `A`'s write, which is coherence-before it), so DRF-SC without `LlvmUpdNoneOk` fails on
it (`lostU_needs_updNone`). The condition rejects it (`lostU_not_updNone`), and so the default does
(`lostU_not_default`). -/

/-- `A`'s choice: both bytes read the initial value (poison, no source); it takes key `1`. -/
def cLA : (Key.xQ 1 1).Ch := ([(.poison, none), (.poison, none)], [1])

/-- `B`'s choice: both bytes read the initial value; it takes key `2`. -/
def cLB : (Key.xQ 2 2).Ch := ([(.poison, none), (.poison, none)], [2])

/-- The log: thread `[]` (`A`), thread `[0]` (`B`). Events: `A` `⟨0, 0⟩`, `⟨0, 1⟩`; `B` `⟨1, 0⟩`,
`⟨1, 1⟩`. -/
def lostU : BLog Event :=
  [] ++ tagAccs [] ((Key.xQ 1 1).accs cLA) ++ tagAccs [0] ((Key.xQ 2 2).accs cLB)

/-- **The guessing memory reaches it** under the default. -/
theorem lostU_greaches : CohDefault.bD.GReaches lostU () :=
  greaches_req (sm := llvmDefaultRule (O := Empty))
    (race := (llvmRaceRule RC11.rs20)) (obs := fun _ : Event => none) [0] (Key.xQ 2 2) cLB
    (greaches_req [] (Key.xQ 1 1) cLA .nil)

/-- **It has no race of either kind**: both exchanges are `seq_cst` and of one extent. -/
theorem lostU_raceFree : (Key.graphL lostU).RaceFreeA RC11.rs20 :=
  raceFreeA_of_check (by decide +kernel) (by decide +kernel)

/-- **The default's model accepts it**: coherence-only reads both exchanges, which read no write,
in two parts, and no tearing in coherence asks nothing of bytes that read no write. -/
theorem lostU_coh :
    (llvmBinding (llvmDefaultModel (O := Empty)) (llvmRaceRule RC11.rs20) (fun _ : Event => none)).WCons lostU :=
  CohDefault.wcons_coh_of (by decide +kernel) (by decide +kernel)

/-- **`LlvmUpdNoneOk` rejects the lost update**: `B` reads no write and does not race, and its
coherence-immediate predecessor is `A`'s write; read from it, the `seq_cst` exchange `B`
synchronises with `A`, which then happens before it. -/
theorem lostU_not_updNone : ¬ LlvmUpdNoneOk (O := Empty) (Key.graphL lostU) :=
  UpdNoneCheck.not_updNoneOk_of_updNoneBadL (by decide +kernel)

/-- **LLVM's default rejects the lost update** (`lostU_not_updNone`). -/
theorem lostU_not_default : ¬ CohDefault.bD.WCons lostU := fun h =>
  lostU_not_updNone (CohDefault.rule_of_default h).2

/-- **SC through updates read in two parts at the per-access reading accepts its graph**: each
exchange's read part is before both writes, its write part after its read. -/
theorem lostU_scJ :
    (llvmModel (O := Empty) { base := .sc, upd := .joint llvmAccJ, tear := .ntj }).pre
      (Key.graphL lostU) :=
  ⟨⟨FVM.Concurrency.Check.cons_of_check (by decide +kernel) (by decide +kernel),
    Key.initVal_of_initPB (by decide +kernel)⟩, NoTear.noTearJ_of_noTearB (by decide +kernel)⟩

/-- **SC rejects it**: `B`, one atomic step at each byte, from-reads `A`'s write, which is
coherence-before it. -/
theorem lostU_not_sc : ¬ Key.bSC.WCons lostU := fun hc => by
  rw [Binding.WCons, Binding.CG, Key.graph_eq] at hc
  exact not_cons_of_check (c := SC.cat) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) hc.2.1.1

/-- **So DRF-SC to SC at the default needs `LlvmUpdNoneOk`**: without it the statement is false on
the lost update's graph, which is well formed, has SC synchronisation and no race of either kind,
and which the default's model accepts. -/
theorem lostU_needs_updNone : ¬ ∀ G : Graph ByteMode ByteLoc Byte Empty, G.Wf → G.ScSync →
    G.RaceFree RC11.rs20 → G.ApartFree ((RC11.hb RC11.rs20).den G) →
      (llvmDefaultModel (O := Empty)).pre G →
        (llvmModel (O := Empty) { base := .sc, upd := .all, tear := .ntc }).pre G := fun h => by
  have hpre := lostU_coh.2.1
  rw [Key.graph_eq'] at hpre
  exact not_cons_of_check (c := SC.cat) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (h _ (wfB_iff.mp (by decide +kernel))
      (FVM.Memory.Binding.DRF.scSync_of_check (by decide +kernel)) lostU_raceFree.raceFree
      lostU_raceFree.apartFree hpre).1.1

end LLVM2Lean.Tests.IR.Concurrency.Bind.WholeJ
