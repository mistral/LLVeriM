import LLVM2Lean.IR.Concurrency.Bind.Whole
import FVM.Libraries.Memory.Binding.DRF.GraphJ
import FVM.Libraries.Memory.Binding.DRF.GraphAny
import FVM.Core.Choice.Partial
import FVM.Libraries.Memory.WeakModels.Extension.Update
import FVM.Libraries.Concurrency.Pool.Replay

/-!
# The group bridge for the relaxed bindings; RC11 under LangRef's race rule

(docs: memory model and atomic orderings, "From whole runs to in-order runs")

`IR/Concurrency/Bind/Whole.lean` makes the graphs of a module's runs acyclic up to their writing
accesses (`LlvmGrpAcyclic`) by a rank, each writing access's first byte: a reads-from edge into a
later byte of an access, from outside it, must lead along an acyclic order containing `po ∪ rf`
from its source's first byte to the access's. Happens-before keeps the rank whatever the model
(`rankLe_rf_of_hb`, `hb_of_noRace`); what is the model's is the edge from an atomic access of the
reader's extent (`JointAtomic`). This module gives that step for the bindings with update atomicity
among joint sources (`llvmSCJ`, `llvmRC11J`, `IR/Concurrency/Bind/Req.lean`), and for RC11 under
LangRef's race rule (`llvmRC11Poison`).

* **SC with update atomicity among joint sources** (`SC.catJ`): its order (`RE.ordJ`) contains
  reads-from and coherence, so a reads-from edge into a writing event is coherence there as under
  SC (`co_of_rf_scJ`: the other way is a cycle of the two), and one key per atomic request orders
  the first bytes (`co_first_of_joint`, which reads keys, not atomicity). Nothing changes: a graph
  is acyclic up to its accesses when its updates do not race with what they read at their later
  bytes (`grpAcyclic_scJ_updRaceFree`, race freedom `grpAcyclic_scJ_raceFree`), given `SrcFirstSC`
  (`grpAcyclic_scJ`), and under LangRef's race rule with no hypothesis (`grpAcyclic_scJ_raceVal`,
  `grpAcyclic_llvmSCPoisonJ`). For a module: `llvmSCJ_grpAcyclic_updRaceFree`, which the bridge
  over whole steps takes (`llvm_reports_stop_whole_iff_logShape`,
  `IR/Concurrency/Bind/LogShape.lean`); under the race rule `llvmSCPoisonJ_grpAcyclic`, the graph
  half only: the rule's model is all whole-run, so it is not truncation-exact, and the bridge does
  not apply as it stands.
* **RC11 with update atomicity among joint sources** (`RC11.catJ`): the order is `po ∪ rf`, and the
  step from a joint source to the reader's first byte used that byte's atomicity
  (`rc11_joint_first`). The byte keeps it only when it reads a joint source too: a first byte that
  reads the initial value, a plain write or a write of another extent is read in two parts, and may
  read a write coherence-before the source's first byte. **Race freedom does not give the step**:
  an `i16` exchange whose first byte reads the initial value and whose second byte reads an `i16`
  store, its first byte read by an `i16` load whose thread leads by relaxed message passing to the
  store's, is a cycle of steps in a graph the relaxed RC11 accepts, the guessing memory reaches,
  and where every access is atomic and of one extent per location, so no two race
  (`LLVM2Lean/Tests/IR/Concurrency/Bind/WholeJ.lean`, `tornX`). What changes is the hypothesis:
  **`JointFirstJoint`**, the first byte of an update whose later byte reads an atomic access of its
  extent reads one too. With it the step needs no race condition (`rc11J_joint_first`): that first
  byte keeps atomicity, so it reads the source's first byte, or a write of the extent after it,
  whose byte at the reader's index would sit between the source and the reader there. A graph is
  acyclic up to its accesses from `UpdRaceFree` and `JointFirstJoint` (`grpAcyclic_rc11J`; for a
  module `llvmRC11J_grpAcyclic`, for the bridge over whole steps). A graph has it when each
  update reads atomic accesses of its extent at all its bytes or at none.
* **LLVM's default** (`llvmDefault`, `Bind/Req.lean`): the rule over coherence-only with `rs20`,
  every update atomic towards the write it reads, no tearing in coherence, and updates that read no
  write seeing their predecessors (`LlvmUpdNoneOk`). Coherence-only admits `po ∪ rf` cycles, so a
  graph is acyclic up to its accesses when it is acyclic, a hypothesis, and has the per-access
  condition `JointFirstSame` (`grpAcyclic_llvmDefault`; for a module `llvmDefault_grpAcyclic`),
  which the default's consistency does not give (`LLVM2Lean/Tests/IR/Concurrency/Bind/WholeJ.lean`, `tornX`).
  **DRF-SC to SC holds on one graph** (`LlvmDrfScNoTear`, `llvmDrfScNoTear`, from `sc_of_cohAny`):
  a graph of the default's model with no race of either kind, whose synchronising events are SC and
  which meets `LlvmUpdNoneOk`, is SC-consistent, with no convexity hypothesis; a lost update (two
  `seq_cst` exchanges reading no write) is rejected by the default (`lostU_not_default`). The
  default's open obligations named here are `JointFirstSame` and the class-1 insert lemma for the
  accesses class 1 keeps, those that do not write (`LlvmDefaultInsert`: under the rule an inserted
  write can make a logged read racy).
* **RC11 under LangRef's race rule**: the rule gives racing reads no source, so no update races
  with what it reads (`updRaceFree_of_racy`), and the model judges the graph `G'` that gives each
  racing read a source, whose `po ∪ rf` contains `G`'s and is the order. An update's first byte may
  be racy, with no source in `G`; in `G'` it has one, which RC11's atomicity makes its
  coherence-immediate predecessor, and the step is `rc11_joint_first` on `G'`. The coherence order
  is `G`'s, so the condition reads off `G`: **the write coherence-immediately before the reader's
  first byte, when it is after the source's first byte, does not race with it**
  (`JointFirstPredRaceFree`, races under `G`'s happens-before, inside `G'`'s for a release
  sequence that reads no value and no coherence, `RE.RfOnly`). The rule does not give it: it acts
  on racing reads, and this race is between two writes, which makes the first byte racy and drops
  its source, the edge the rank needed. **No rank repairs it**: `tornX` with a plain `i8` store
  to the exchange's byte 0 before it in its thread, the exchange `release` and the load `acquire`,
  is reached, consistent as a whole under the rule, has the conditions `llvmSC` and `llvmRC11`
  take (`UpdRaceFree`, and `JointFirstRaceFree` vacuously, the racing byte having no source), and
  is not acyclic up to its accesses (`LLVM2Lean/Tests/IR/Concurrency/Bind/WholeJ.lean`, `tornP`). With it a
  graph is acyclic up to its accesses (`grpAcyclic_rc11_raceVal`, `grpAcyclic_llvmRC11Poison`; for
  a module `llvmRC11Poison_grpAcyclic`); race freedom gives it
  (`JointFirstPredRaceFree.of_raceFree`). It serves RC11 without the rule too
  (`rc11_joint_first_pred`, `grpAcyclic_rc11_pred`), where it asks of the first byte's source what
  `JointFirstRaceFree` asks.
-/

namespace LLVM2Lean.IR

open LLVM2Lean FVM FVM.Concurrency FVM.Memory.Binding FVM.Memory.WeakModels FVM.Memory.Races

/-! ## SC with update atomicity among joint sources -/

section SCJ
variable {O : Type} {G : Graph ByteMode ByteLoc Byte O} {key : Eid → Option Nat}

/-- **A writing access's event that reads a joint atomic source writes.** -/
theorem JointAtomic.isW_right {a c : Eid} (hj : JointAtomic G a c) : G.isW c :=
  let ⟨_, _, _, hc, _⟩ := hj
  isW_of_wmodeOf hc

/-- **The order of SC with update atomicity among joint sources is acyclic** on the graphs it
accepts. -/
theorem scJ_acyclic {src : Sourceless}
    (hc : (SC.catJ ByteMode.group ByteMode.idx : Cat ByteMode ByteLoc Byte O).cons src G) :
    Acyclic ((RE.ordJ ByteMode.group ByteMode.idx : RE ByteMode ByteLoc Byte O).den G) :=
  hc.2.2 (.acyclic (RE.ordJ ByteMode.group ByteMode.idx)) (by simp [SC.catJ])

/-- **Its order contains `po ∪ rf`.** -/
theorem porfStep_sub_ordJ {a c : Eid} (h : G.porfStep a c) :
    (RE.ordJ ByteMode.group ByteMode.idx : RE ByteMode ByteLoc Byte O).den G a c :=
  h.elim (fun h => have hp : G.po a c := Relation.TransGen.single h; .inl (RE.den_po ▸ hp))
    fun h => .inr (.inl h)

/-- **Under SC with update atomicity among joint sources, reads-from into a writing event is
coherence**, whatever the source: the order contains reads-from and coherence, and coherence the
other way closes a cycle with the reads-from edge (as `Graph.co_of_rf_sc`). -/
theorem co_of_rf_scJ {src : Sourceless}
    (hc : (SC.catJ ByteMode.group ByteMode.idx : Cat ByteMode ByteLoc Byte O).cons src G)
    (hWf : G.Wf) {a c : Eid} (hrf : G.rf c = some a) (hW : G.isW c) : G.co a c := by
  obtain ⟨-, hWa, x, h1, h2⟩ := hWf.rf_dom c a hrf
  have hac := scJ_acyclic hc
  have hne : a ≠ c := by
    rintro rfl
    exact hac a (.single (.inr (.inl hrf)))
  rcases hWf.co_total a c hWa hW ⟨x, h2, h1⟩ hne with h | h
  · exact h
  · exact (hac c (Relation.TransGen.tail (.single (.inr (.inr (.inl h)))) (.inr (.inl hrf)))).elim

/-- **The joint step under SC with update atomicity among joint sources**: an edge from an atomic
access of the reader's extent leads from its first byte to the reader's by coherence, which the
order contains (`co_of_rf_scJ`, `co_first_of_joint`). -/
theorem rankLe_joint_scJ {src : Sourceless}
    (hc : (SC.catJ ByteMode.group ByteMode.idx : Cat ByteMode ByteLoc Byte O).cons src G)
    (hWf : G.Wf) (hinv : WInv G key)
    (hco : ∀ x y, G.co x y ↔ G.isW x ∧ G.isW y ∧ G.sameLoc x y ∧
      ∃ kx ky, key x = some kx ∧ key y = some ky ∧ kx < ky)
    {a c : Eid} (hrf : G.rf c = some a) (hj : JointAtomic G a c) :
    Relation.TransGen ((RE.ordJ ByteMode.group ByteMode.idx : RE ByteMode ByteLoc Byte O).den G)
      (firstByte G a) (firstByte G c) :=
  .single (.inr (.inr (.inl (co_first_of_joint hinv hco hj
    (co_of_rf_scJ hc hWf hrf hj.isW_right)))))

/-- **Under SC with update atomicity among joint sources, a graph whose writing accesses are runs
is acyclic up to them when its read-modify-writes do not race with what they read at their later
bytes** (`UpdRaceFree`; as `grpAcyclic_sc_updRaceFree`, the order `RE.ordJ`). -/
theorem grpAcyclic_scJ_updRaceFree {src : Sourceless}
    (hc : (SC.catJ ByteMode.group ByteMode.idx : Cat ByteMode ByteLoc Byte O).cons src G)
    (hWf : G.Wf) (hinv : WInv G key)
    (hco : ∀ x y, G.co x y ↔ G.isW x ∧ G.isW y ∧ G.sameLoc x y ∧
      ∃ kx ky, key x = some kx ∧ key y = some ky ∧ kx < ky)
    {rs : RE ByteMode ByteLoc Byte O} (hrs : rs.Back)
    (hfree : UpdRaceFree G ((RC11.hb rs).den G)) : G.GrpAcyclic (SameAcc G) :=
  grpAcyclic_of_updRaceFree hWf hinv (scJ_acyclic hc) (fun _ _ h => porfStep_sub_ordJ h) hrs
    (fun _ _ hrf _ _ hj => .inr (rankLe_joint_scJ hc hWf hinv hco hrf hj)) hfree

/-- **And when it is race-free** (`grpAcyclic_scJ_updRaceFree`, `UpdRaceFree.of_raceFree`). -/
theorem grpAcyclic_scJ_raceFree {src : Sourceless}
    (hc : (SC.catJ ByteMode.group ByteMode.idx : Cat ByteMode ByteLoc Byte O).cons src G)
    (hWf : G.Wf) (hinv : WInv G key)
    (hco : ∀ x y, G.co x y ↔ G.isW x ∧ G.isW y ∧ G.sameLoc x y ∧
      ∃ kx ky, key x = some kx ∧ key y = some ky ∧ kx < ky)
    {rs : RE ByteMode ByteLoc Byte O} (hrs : rs.Back) (hfree : G.RaceFree rs)
    (hap : G.ApartFree ((RC11.hb rs).den G)) : G.GrpAcyclic (SameAcc G) :=
  grpAcyclic_scJ_updRaceFree hc hWf hinv hco hrs (UpdRaceFree.of_raceFree hfree hap)

/-- **And given `SrcFirstSC`** (as `grpAcyclic_sc`): the joint sources by coherence, the others
along `po ∪ rf`. -/
theorem grpAcyclic_scJ {src : Sourceless}
    (hc : (SC.catJ ByteMode.group ByteMode.idx : Cat ByteMode ByteLoc Byte O).cons src G)
    (hWf : G.Wf) (hinv : WInv G key)
    (hco : ∀ x y, G.co x y ↔ G.isW x ∧ G.isW y ∧ G.sameLoc x y ∧
      ∃ kx ky, key x = some kx ∧ key y = some ky ∧ kx < ky)
    (hsrc : SrcFirstSC G) : G.GrpAcyclic (SameAcc G) := by
  refine grpAcyclic_of_winv hWf hinv _ (scJ_acyclic hc) (fun _ _ h => porfStep_sub_ordJ h)
    fun a c hrf hns hfc => ?_
  by_cases hj : JointAtomic G a c
  · exact rankLe_joint_scJ hc hWf hinv hco hrf hj
  · exact transGen_mono (fun _ _ h => porfStep_sub_ordJ h) (hsrc a c hrf hns hfc hj)

/-- **Under LangRef's race rule over SC with update atomicity among joint sources, a graph whose
writing accesses are runs is acyclic up to them**, with no hypothesis on races (as
`grpAcyclic_sc_raceVal`): racing reads name no source, and the model's order on the graph `G'`
the rule hands it contains `po ∪ rf` of `G` and its coherence. -/
theorem grpAcyclic_scJ_raceVal {src : Sourceless} {G' : Graph ByteMode ByteLoc Byte O}
    (hWf : G.Wf) (hinv : WInv G key)
    (hco : ∀ x y, G.co x y ↔ G.isW x ∧ G.isW y ∧ G.sameLoc x y ∧
      ∃ kx ky, key x = some kx ∧ key y = some ky ∧ kx < ky)
    {rs : RE ByteMode ByteLoc Byte O} (hrs : rs.Back)
    (hok : ∀ r, G.RacyRead ((RC11.hb rs).den G) r → G.rf r = none)
    (hrev : G.RevalAt (G.RacyRead ((RC11.hb rs).den G)) G') (hW' : G'.Wf)
    (hc : (SC.catJ ByteMode.group ByteMode.idx : Cat ByteMode ByteLoc Byte O).cons src G') :
    G.GrpAcyclic (SameAcc G) := by
  have hsame := Graph.SameButRval.of_revalAt hrev
  have hrf' : ∀ {a c}, G.rf c = some a → G'.rf c = some a := fun {a c} h => by
    have hn : ¬ G.RacyRead ((RC11.hb rs).den G) c := fun hr => by rw [hok c hr] at h; cases h
    rw [hrev.2.1 c hn]; exact h
  have hsub : ∀ a c, G.porfStep a c →
      (RE.ordJ ByteMode.group ByteMode.idx : RE ByteMode ByteLoc Byte O).den G' a c :=
    fun a c h => porfStep_sub_ordJ (G := G') (h.elim (fun h => .inl ((hsame.poStep_iff a c).mpr h))
      fun h => .inr (hrf' h))
  have hord := scJ_acyclic hc
  have hac : Acyclic G.porfStep := fun x hx => hord x (transGen_mono hsub hx)
  refine grpAcyclic_of_updRaceFree hWf hinv hord hsub hrs (fun a c hrf _ _ hj => ?_)
    (updRaceFree_of_racy hWf hac hrs hok)
  have h1 : G'.co a c := co_of_rf_scJ hc hW' (hrf' hrf) ((hsame.isW_iff c).mpr hj.isW_right)
  rw [hrev.1] at h1
  have h2 := co_first_of_joint hinv hco hj h1
  rw [← hrev.1] at h2
  exact .inr (.single (.inr (.inr (.inl h2))))

/-- **The graph of a log consistent under LangRef's race rule over LLVM's SC model with update
atomicity among joint sources is acyclic up to its writing accesses** (`grpAcyclic_scJ_raceVal`). -/
theorem grpAcyclic_llvmSCPoisonJ (hWf : G.Wf) (hinv : WInv G key)
    (hco : ∀ x y, G.co x y ↔ G.isW x ∧ G.isW y ∧ G.sameLoc x y ∧
      ∃ kx ky, key x = some kx ∧ key y = some ky ∧ kx < ky)
    {rs : RE ByteMode ByteLoc Byte O} (hrs : rs.Back)
    (h : G.RaceValOk (llvmSCModelJ (O := O)).cons ((RC11.hb rs).den G) poisonRead) :
    G.GrpAcyclic (SameAcc G) := by
  obtain ⟨hok, G', hW', hrev, hc⟩ := h
  exact grpAcyclic_scJ_raceVal hWf hinv hco hrs (fun r hr => (hok r hr).1) hrev hW' hc.1.1

end SCJ

/-! ## RC11 with update atomicity among joint sources -/

section RC11J
variable {O : Type} {G : Graph ByteMode ByteLoc Byte O} {key : Eid → Option Nat}

/-- **An atomic access of the reader's extent is a joint source** (`Lab.jointSrc`): atomic, and
its mode not apart from the reader's. -/
theorem JointAtomic.jointSrc {a c : Eid} (hj : JointAtomic G a c) {la lc : BLab O}
    (hla : G.lab a = some la) (hlc : G.lab c = some lc) : Lab.jointSrc la lc = true := by
  obtain ⟨ma, mc, ha, hc, hat, -, hx⟩ := hj
  obtain ⟨la', hla', -, hlam⟩ := wmodeOf_some ha
  obtain ⟨lc', hlc', -, hlcm⟩ := wmodeOf_some hc
  rw [hla] at hla'; cases hla'
  rw [hlc] at hlc'; cases hlc'
  unfold Lab.jointSrc
  rw [apart_of_mode hlam hlcm, md_of_mode hlam, hat]
  simp [ByteMode.apart_eq, AccLoc.mixed, hx]

/-- **Under RC11 with update atomicity among joint sources, an update is coherence-after a joint
source it reads**: the other way, coherence then reads-from into the update read whole is a cycle
of its extended coherence through it (`irrefl ([updJ] ; ecoJ)`). -/
theorem co_of_rf_rc11J {rs : RE ByteMode ByteLoc Byte O} {src : Sourceless}
    (hc : (RC11.catJ ByteMode.group ByteMode.idx rs).cons src G) (hWf : G.Wf) {a c : Eid}
    (hrf : G.rf c = some a) (hW : G.isW c) {la lc : BLab O} (hla : G.lab a = some la)
    (hlc : G.lab c = some lc) (hj : Lab.jointSrc la lc = true) :
    G.co a c ∧ (RE.updJ : RE ByteMode ByteLoc Byte O).den G c c := by
  obtain ⟨hR, hWa, x, h1, h2⟩ := hWf.rf_dom c a hrf
  have hirr : Irrefl ((RE.seq RE.updJ RC11.ecoJ : RE ByteMode ByteLoc Byte O).den G) :=
    hc.2.2 (.irrefl _) (by simp [RC11.catJ, RC11.cohAxsJ])
  have hac : Acyclic G.porf :=
    (RC11.porfAcyclicJ ByteMode.group ByteMode.idx src rs).porf G hWf hc
  have hne : a ≠ c := fun e => by subst e; exact hac a (.single (.inr hrf))
  have hU : lc.isU = true := by
    obtain ⟨l, hl, hlR⟩ := hR
    obtain ⟨l', hl', hlW⟩ := hW
    rw [hlc] at hl hl'
    cases hl; cases hl'
    exact isU_of_isR_isW hlR hlW
  have hupd := den_updJ hrf hla hlc hU hj
  refine ⟨?_, hupd⟩
  rcases hWf.co_total a c hWa hW ⟨x, h2, h1⟩ hne with h | h
  · exact h
  · exact (hirr c ⟨c, hupd, .inl (.tail (.single (.inr (.inl h))) (.inl ⟨c, hrf, .inr hupd⟩))⟩).elim

/-- **An event that reads an atomic access of its extent and writes is an update read whole,
coherence-after its source**, under RC11 with update atomicity among joint sources. -/
theorem updJ_of_joint {rs : RE ByteMode ByteLoc Byte O} {src : Sourceless}
    (hc : (RC11.catJ ByteMode.group ByteMode.idx rs).cons src G) (hWf : G.Wf) {s r : Eid}
    (hs : G.rf r = some s) (hj : JointAtomic G s r) :
    G.co s r ∧ (RE.updJ : RE ByteMode ByteLoc Byte O).den G r r := by
  obtain ⟨l, hl, hlW⟩ := hj.isW_right
  obtain ⟨ls, hls, -⟩ := (hWf.rf_dom r s hs).2.1
  exact co_of_rf_rc11J hc hWf hs ⟨l, hl, hlW⟩ hls hl (hj.jointSrc hls hl)

/-- **The first byte of an update whose later byte reads an atomic access of its extent reads one
too**: what RC11 with update atomicity among joint sources needs of the joint step
(`rc11J_joint_first`), in place of `JointFirstRaceFree`. Race freedom does not give it (module
doc); an update whose bytes all read joint sources or none has it. -/
def JointFirstJoint (G : Graph ByteMode ByteLoc Byte O) : Prop :=
  ∀ a c, G.rf c = some a → JointAtomic G a c →
    ∃ w, G.rf (firstByte G c) = some w ∧ JointAtomic G w (firstByte G c)

/-- **Under RC11 with update atomicity among joint sources, an atomic source of a later byte's
extent leads along `po ∪ rf` from its access's first byte to the reader's**, when the reader's
first byte reads an atomic access of the extent `w`: that byte is an update read whole, so atomic,
coherence-right after `w`, and the two first bytes are in coherence (one key per atomic request).
So `w` is the source's first byte (a reads-from edge); or it is coherence-before it, which the
first byte would read past; or after it, and then `w`'s byte at the reader's index sits between
the source and the reader there, against the reader's atomicity. No race condition is asked. -/
theorem rc11J_joint_first {rs : RE ByteMode ByteLoc Byte O} {src : Sourceless}
    (hc : (RC11.catJ ByteMode.group ByteMode.idx rs).cons src G) (hWf : G.Wf)
    (hinv : WInv G key)
    (hco : ∀ x y, G.co x y ↔ G.isW x ∧ G.isW y ∧ G.sameLoc x y ∧
      ∃ kx ky, key x = some kx ∧ key y = some ky ∧ kx < ky)
    {a c : Eid} (hrf : G.rf c = some a) (hj : JointAtomic G a c)
    (h0 : ∃ w, G.rf (firstByte G c) = some w ∧ JointAtomic G w (firstByte G c)) :
    Relation.TransGen G.porfStep (firstByte G a) (firstByte G c) := by
  obtain ⟨w0, hw, hj0⟩ := h0
  have hatom : Irrefl ((RE.atomicityJ : RE ByteMode ByteLoc Byte O).den G) :=
    hc.2.2 (.irrefl _) (by simp [RC11.catJ, RC11.cohAxsJ])
  have hcW := hj.isW_right
  obtain ⟨hac, hU⟩ := updJ_of_joint hc hWf hrf hj
  obtain ⟨hw0c, hU0⟩ := updJ_of_joint hc hWf hw hj0
  obtain ⟨-, haW, hlca⟩ := hWf.rf_dom c a hrf
  obtain ⟨ma, mc, ha, hc', hat, hct, hx⟩ := id hj
  have h0 := co_first_of_joint hinv hco hj hac
  obtain ⟨hfa, hla, hka, -⟩ := hinv.first ha
  obtain ⟨hfc, hlc, hkc, -⟩ := hinv.first hc'
  have ha0W := isW_of_wmodeOf hfa
  have hw0W : G.isW w0 := (hWf.rf_dom _ _ hw).2.1
  have hne0 : firstByte G c ≠ firstByte G a := fun e =>
    hWf.co_irrefl _ (by rw [e] at h0; exact h0)
  have hl0 : G.sameLoc (firstByte G c) (firstByte G a) := ⟨_, hlc, by rw [hla, hx]⟩
  have hl1 : G.sameLoc (firstByte G a) w0 :=
    Graph.sameLoc_trans (Graph.sameLoc_symm hl0) (hWf.rf_dom _ _ hw).2.2
  by_cases hwa : w0 = firstByte G a
  · rw [hwa] at hw; exact .single (.inr hw)
  rcases hWf.co_total _ _ ha0W hw0W hl1 (Ne.symm hwa) with h1 | h1
  · -- a write of the extent after the source's first byte: its byte at the reader's index sits
    -- between the source and the reader there
    exfalso
    obtain ⟨mw, mc0, hmw, hmc0, hwat, -, hxw0⟩ := hj0
    rw [hfc] at hmc0
    cases hmc0
    have hxw : ma.acc = mw.acc := hx.trans hxw0.symm
    obtain ⟨hlcx, hic⟩ := hinv.loc hc'
    obtain ⟨-, -, hW3⟩ := hinv w0 mw hmw
    have hj' : mc.idx < mw.acc.size := by rw [← hxw, hx]; exact hic
    obtain ⟨hwj, hlj, hkj, -⟩ := hW3 mc.idx hj'
    obtain ⟨-, -, -, k1, k2, hk1, hk2, hlt1⟩ := (hco _ _).mp h1
    obtain ⟨-, -, -, k3, k4, hk3, hk4, hlt2⟩ := (hco _ _).mp hw0c
    have e23 : k2 = k3 := Option.some.inj (hk2.symm.trans hk3)
    rw [← e23] at hlt2
    have hlj' : G.sameLoc ⟨w0.tid, w0.idx - mw.idx + mc.idx⟩ c :=
      ⟨_, hlj, by rw [hlcx, ← hxw, hx]⟩
    have hcoa : G.co a ⟨w0.tid, w0.idx - mw.idx + mc.idx⟩ :=
      (hco _ _).mpr ⟨haW, isW_of_wmodeOf hwj,
        Graph.sameLoc_trans (Graph.sameLoc_symm hlca) (Graph.sameLoc_symm hlj'), k1, k2,
        by rw [← hka hat]; exact hk1, by rw [hkj hwat]; exact hk2, hlt1⟩
    have hcoc : G.co ⟨w0.tid, w0.idx - mw.idx + mc.idx⟩ c :=
      (hco _ _).mpr ⟨isW_of_wmodeOf hwj, hcW, hlj', k2, k4, by rw [hkj hwat]; exact hk2,
        by rw [← hkc hct]; exact hk4, hlt2⟩
    have hnc : c ≠ ⟨w0.tid, w0.idx - mw.idx + mc.idx⟩ := fun e =>
      hWf.co_irrefl c (by rw [← e] at hcoc; exact hcoc)
    exact hatom c ⟨c, hU, _, ⟨hnc, a, hrf, hcoa⟩, hcoc⟩
  · -- a write before the source's first byte: the first byte reads past it, against atomicity
    exact (hatom (firstByte G c) ⟨_, hU0, _, ⟨hne0, w0, hw, h1⟩, h0⟩).elim

/-- **Under RC11 with update atomicity among joint sources, a graph whose writing accesses are runs
is acyclic up to them** when its read-modify-writes do not race with what they read at their later
bytes (`UpdRaceFree`) and the first byte of an update whose later byte reads an atomic access of
its extent reads one too (`JointFirstJoint`): the order is `po ∪ rf`
(`grpAcyclic_of_updRaceFree`, `rc11J_joint_first`). Race freedom is not enough (module doc). -/
theorem grpAcyclic_rc11J {rs : RE ByteMode ByteLoc Byte O} {src : Sourceless}
    (hc : (RC11.catJ ByteMode.group ByteMode.idx rs).cons src G) (hWf : G.Wf)
    (hinv : WInv G key)
    (hco : ∀ x y, G.co x y ↔ G.isW x ∧ G.isW y ∧ G.sameLoc x y ∧
      ∃ kx ky, key x = some kx ∧ key y = some ky ∧ kx < ky)
    (hrs : rs.Back) (hfree : UpdRaceFree G ((RC11.hb rs).den G)) (hjj : JointFirstJoint G) :
    G.GrpAcyclic (SameAcc G) :=
  grpAcyclic_of_updRaceFree hWf hinv
    (Graph.acyclic_porf_iff.mp
      ((RC11.porfAcyclicJ ByteMode.group ByteMode.idx src rs).porf G hWf hc))
    (fun _ _ h => h) hrs
    (fun a c hrf _ _ hj => .inr (rc11J_joint_first hc hWf hinv hco hrf hj (hjj a c hrf hj)))
    hfree

end RC11J

/-! ## RC11's joint step from the first byte's coherence predecessor; the race rule -/

section Pred
variable {O : Type} {G : Graph ByteMode ByteLoc Byte O} {key : Eid → Option Nat}

/-- **The write coherence-immediately before the first byte of a read-modify-write whose later byte
reads an atomic access of its extent, when it is coherence-after that access's first byte, does not
race with it**: what RC11 needs of the joint step (`rc11_joint_first_pred`), read off coherence
alone, which LangRef's race rule keeps (the first byte may be racy and have no source). On a graph
RC11 accepts the write is the first byte's source (atomicity), so it asks what
`JointFirstRaceFree` asks of that source. -/
def JointFirstPredRaceFree (G : Graph ByteMode ByteLoc Byte O) (hb : Rel) : Prop :=
  ∀ a c w, G.rf c = some a → JointAtomic G a c → G.co (firstByte G a) w →
    G.co w (firstByte G c) → (∀ w', G.co w w' → ¬ G.co w' (firstByte G c)) →
    ¬ G.Race hb (firstByte G a) w ∧ ¬ G.ApartRace hb (firstByte G a) w

/-- Race freedom gives it. -/
theorem JointFirstPredRaceFree.of_raceFree {rs : RE ByteMode ByteLoc Byte O}
    (hfree : G.RaceFree rs) (hap : G.ApartFree ((RC11.hb rs).den G)) :
    JointFirstPredRaceFree G ((RC11.hb rs).den G) :=
  fun _ _ _ _ _ _ _ _ => ⟨fun h => hfree ⟨_, _, h⟩, hap _ _⟩

/-- **Under RC11, an atomic source of a later byte's extent leads along `po ∪ rf` from its
access's first byte to the reader's** when the write coherence-immediately before the reader's
first byte, if after the source's first byte, does not race with it (`rc11_joint_first`): the
first byte's source is that write (atomicity), and one before the source's first byte would be
read past. -/
theorem rc11_joint_first_pred {rs : RE ByteMode ByteLoc Byte O} {src : Sourceless}
    (hc : (RC11.cat rs).cons src G) (hWf : G.Wf) (hinv : WInv G key)
    (hco : ∀ x y, G.co x y ↔ G.isW x ∧ G.isW y ∧ G.sameLoc x y ∧
      ∃ kx ky, key x = some kx ∧ key y = some ky ∧ kx < ky)
    (hrs : rs.Back) {a c : Eid} (hrf : G.rf c = some a) (hj : JointAtomic G a c)
    (hpred : ∀ w, G.co (firstByte G a) w → G.co w (firstByte G c) →
      (∀ w', G.co w w' → ¬ G.co w' (firstByte G c)) →
      ¬ G.Race ((RC11.hb rs).den G) (firstByte G a) w ∧
        ¬ G.ApartRace ((RC11.hb rs).den G) (firstByte G a) w) :
    Relation.TransGen G.porfStep (firstByte G a) (firstByte G c) := by
  have hatom : Irrefl ((RE.atomicity : RE ByteMode ByteLoc Byte O).den G) :=
    hc.2.2 (.irrefl _) (by simp [RC11.cat, RC11.cohAxs])
  have h0 := co_first_of_joint hinv hco hj (co_of_rf_rc11 hc hWf hrf hj.isW_right)
  obtain ⟨ma, mc, ha, hc', -, -, hx⟩ := id hj
  obtain ⟨hfa, hla, -, -⟩ := hinv.first ha
  obtain ⟨hfc, hlc, -, hRc⟩ := hinv.first hc'
  have hu0W := isW_of_wmodeOf hfc
  have hU0 : G.has Lab.isU (firstByte G c) := by
    obtain ⟨l, hl, hR⟩ := hRc.mpr (hWf.rf_dom c a hrf).1
    obtain ⟨l', hl', hW⟩ := hu0W
    rw [hl] at hl'; cases hl'
    exact ⟨l, hl, isU_of_isR_isW hR hW⟩
  have hne0 : firstByte G c ≠ firstByte G a := fun e =>
    hWf.co_irrefl _ (by rw [e] at h0; exact h0)
  refine rc11_joint_first hc hWf hinv hco hrs hrf hj fun w hw hwa => ?_
  have hwc : G.co w (firstByte G c) := co_of_rf_rc11 hc hWf hw hu0W
  have hl1 : G.sameLoc (firstByte G a) w :=
    Graph.sameLoc_trans ⟨_, hla, by rw [hlc, hx]⟩ (hWf.rf_dom _ _ hw).2.2
  rcases hWf.co_total _ _ (isW_of_wmodeOf hfa) (hWf.rf_dom _ _ hw).2.1 hl1 (Ne.symm hwa) with
    h1 | h1
  · refine hpred w h1 hwc fun w' h2 h3 => hatom (firstByte G c)
      ⟨_, RE.den_filt.mpr ⟨rfl, hU0⟩, w', .inl ⟨fun e => ?_, w, hw, h2⟩, h3⟩
    subst e
    exact hWf.co_irrefl _ h3
  · exact (hatom (firstByte G c) ⟨_, RE.den_filt.mpr ⟨rfl, hU0⟩, _,
      .inl ⟨hne0, w, hw, h1⟩, h0⟩).elim

/-- **Under RC11, a graph whose writing accesses are runs is acyclic up to them** when its
read-modify-writes do not race with what they read at their later bytes and
`JointFirstPredRaceFree` holds (`rc11_joint_first_pred`; as `grpAcyclic_rc11`). -/
theorem grpAcyclic_rc11_pred {rs : RE ByteMode ByteLoc Byte O} {src : Sourceless}
    (hc : (RC11.cat rs).cons src G) (hWf : G.Wf) (hinv : WInv G key)
    (hco : ∀ x y, G.co x y ↔ G.isW x ∧ G.isW y ∧ G.sameLoc x y ∧
      ∃ kx ky, key x = some kx ∧ key y = some ky ∧ kx < ky)
    (hrs : rs.Back) (hfree : UpdRaceFree G ((RC11.hb rs).den G))
    (hjp : JointFirstPredRaceFree G ((RC11.hb rs).den G)) : G.GrpAcyclic (SameAcc G) :=
  grpAcyclic_of_updRaceFree hWf hinv
    (Graph.acyclic_porf_iff.mp ((RC11.porfAcyclic src rs).porf G hWf hc)) (fun _ _ h => h) hrs
    (fun a c hrf _ _ hj => .inr (rc11_joint_first_pred hc hWf hinv hco hrs hrf hj
      fun w h1 h2 h3 => hjp a c w hrf hj h1 h2 h3)) hfree

/-! ### Graphs the race rule relates: the same accesses -/

section Same
variable {G' : Graph ByteMode ByteLoc Byte O}

/-- A graph with the same labels up to the values reads return has the same writing modes. -/
theorem wmodeOf_of_same (h : G.SameButRval G') (e : Eid) : wmodeOf G' e = wmodeOf G e := by
  unfold wmodeOf
  rcases h e with h1 | ⟨v, h1⟩
  · rw [h1]
  · rw [h1]
    cases G.lab e with
    | none => rfl
    | some l => cases l <;> rfl

/-- ... the same first bytes ... -/
theorem firstByte_of_same (h : G.SameButRval G') : firstByte G' = firstByte G := by
  funext e; unfold firstByte; rw [wmodeOf_of_same h]

/-- ... the same writing accesses ... -/
theorem WInv.of_same (h : G.SameButRval G') (hinv : WInv G key) : WInv G' key := by
  intro e mb he
  rw [wmodeOf_of_same h] at he
  obtain ⟨h1, h2, h3⟩ := hinv e mb he
  refine ⟨h1, h2, fun j hj => ?_⟩
  obtain ⟨h4, h5, h6, h7⟩ := h3 j hj
  exact ⟨by rw [wmodeOf_of_same h]; exact h4, by rw [h.loc_eq]; exact h5, h6,
    (h.isR_iff _).trans (h7.trans (h.isR_iff _).symm)⟩

/-- ... the same joint atomic sources ... -/
theorem JointAtomic.of_same (h : G.SameButRval G') {a c : Eid} (hj : JointAtomic G a c) :
    JointAtomic G' a c := by
  obtain ⟨ma, mc, ha, hc, h1, h2, h3⟩ := hj
  exact ⟨ma, mc, by rw [wmodeOf_of_same h]; exact ha, by rw [wmodeOf_of_same h]; exact hc, h1, h2,
    h3⟩

/-- ... the same apart pairs ... -/
theorem apart_of_same (h : G.SameButRval G') {a b : Eid} (hab : G'.Apart a b) : G.Apart a b := by
  obtain ⟨la', lb', ha, hb, hl⟩ := hab
  obtain ⟨la, ha0, hla⟩ := h.lab_of ha
  obtain ⟨lb, hb0, hlb⟩ := h.lab_of hb
  refine ⟨la, lb, ha0, hb0, ?_⟩
  rcases hla with rfl | ⟨v, rfl⟩ <;> rcases hlb with rfl | ⟨w, rfl⟩
  · exact hl
  · rwa [(Lab.apart_setRval _ _ _).2] at hl
  · rwa [(Lab.apart_setRval _ _ _).1] at hl
  · rwa [(Lab.apart_setRval _ _ _).1, (Lab.apart_setRval _ _ _).2] at hl

/-- ... so a pair that does not race in `G` under `hb` does not in `G'` under a larger `hb'`. -/
theorem not_race_of_same (h : G.SameButRval G') {hb hb' : Rel}
    (hsub : ∀ a b, hb a b → hb' a b) {a b : Eid} (hr : ¬ G.Race hb a b) : ¬ G'.Race hb' a b :=
  fun ⟨h1, h2, h3, h4, h5, h6⟩ => hr ⟨h1, (h.sameLoc_iff a b).mp h2,
    h3.imp (h.isW_iff a).mp (h.isW_iff b).mp,
    fun ⟨x, y⟩ => h4 ⟨(h.isAtomic_iff a).mpr x, (h.isAtomic_iff b).mpr y⟩,
    fun x => h5 (hsub _ _ x), fun x => h6 (hsub _ _ x)⟩

/-- ... and likewise for an apart race. -/
theorem not_apartRace_of_same (h : G.SameButRval G') {hb hb' : Rel}
    (hsub : ∀ a b, hb a b → hb' a b) {a b : Eid} (hr : ¬ G.ApartRace hb a b) :
    ¬ G'.ApartRace hb' a b :=
  fun ⟨h1, h2, h3, h4, h5, h6⟩ => hr ⟨h1, (h.sameLoc_iff a b).mp h2,
    h3.imp (h.isW_iff a).mp (h.isW_iff b).mp, apart_of_same h h4,
    fun x => h5 (hsub _ _ x), fun x => h6 (hsub _ _ x)⟩

end Same

/-- **Under LangRef's race rule over RC11, a graph whose writing accesses are runs is acyclic up to
them** when `JointFirstPredRaceFree` holds, races under its own happens-before, for a release
sequence that reads no value and no coherence (`RE.RfOnly`, which both of RC11's have): racing
reads name no source (`updRaceFree_of_racy`), the order is `po ∪ rf` of the graph `G'` the rule
hands the model, which contains `G`'s, and the joint step is `rc11_joint_first_pred` on `G'`, whose
coherence and accesses are `G`'s and whose happens-before contains `G`'s (`RE.den_mono`). -/
theorem grpAcyclic_rc11_raceVal {rs : RE ByteMode ByteLoc Byte O} {src : Sourceless}
    {G' : Graph ByteMode ByteLoc Byte O} (hWf : G.Wf) (hinv : WInv G key)
    (hco : ∀ x y, G.co x y ↔ G.isW x ∧ G.isW y ∧ G.sameLoc x y ∧
      ∃ kx ky, key x = some kx ∧ key y = some ky ∧ kx < ky)
    (hrs : rs.Back) (hro : rs.RfOnly)
    (hok : ∀ r, G.RacyRead ((RC11.hb rs).den G) r → G.rf r = none)
    (hrev : G.RevalAt (G.RacyRead ((RC11.hb rs).den G)) G') (hW' : G'.Wf)
    (hc : (RC11.cat rs).cons src G') (hjp : JointFirstPredRaceFree G ((RC11.hb rs).den G)) :
    G.GrpAcyclic (SameAcc G) := by
  have hsame := Graph.SameButRval.of_revalAt hrev
  have hrf' : ∀ {a c}, G.rf c = some a → G'.rf c = some a := fun {a c} h => by
    have hn : ¬ G.RacyRead ((RC11.hb rs).den G) c := fun hr => by rw [hok c hr] at h; cases h
    rw [hrev.2.1 c hn]; exact h
  have hsub : ∀ a c, G.porfStep a c → G'.porfStep a c :=
    fun a c h => h.elim (fun h => .inl ((hsame.poStep_iff a c).mpr h)) fun h => .inr (hrf' h)
  have hord : Acyclic G'.porfStep :=
    Graph.acyclic_porf_iff.mp ((RC11.porfAcyclic src rs).porf G' hW' hc)
  have hac : Acyclic G.porfStep := fun x hx => hord x (transGen_mono hsub hx)
  have hhb : ∀ a b, (RC11.hb rs).den G a b → (RC11.hb rs).den G' a b :=
    RE.den_mono hsame (fun _ _ h => hrf' h) _ (RE.rfOnly_hb hro)
  have hco' : ∀ x y, G'.co x y ↔ G'.isW x ∧ G'.isW y ∧ G'.sameLoc x y ∧
      ∃ kx ky, key x = some kx ∧ key y = some ky ∧ kx < ky := fun x y => by
    rw [hrev.1, hco, hsame.isW_iff, hsame.isW_iff, hsame.sameLoc_iff]
  have hfb := firstByte_of_same hsame
  refine grpAcyclic_of_updRaceFree hWf hinv hord hsub hrs (fun a c hrf _ _ hj => .inr ?_)
    (updRaceFree_of_racy hWf hac hrs hok)
  have hstep := rc11_joint_first_pred hc hW' (hinv.of_same hsame) hco' hrs (hrf' hrf)
    (hj.of_same hsame) fun w h1 h2 h3 => by
      rw [hfb] at h1 h2 h3 ⊢
      rw [hrev.1] at h1 h2 h3
      obtain ⟨r1, r2⟩ := hjp a c w hrf hj h1 h2 h3
      exact ⟨not_race_of_same hsame hhb r1, not_apartRace_of_same hsame hhb r2⟩
  rw [hfb] at hstep
  exact hstep

/-- **The graph of a log consistent under LangRef's race rule over LLVM's RC11 model is acyclic up
to its writing accesses** given `JointFirstPredRaceFree` (`grpAcyclic_rc11_raceVal`). -/
theorem grpAcyclic_llvmRC11Poison (hWf : G.Wf) (hinv : WInv G key)
    (hco : ∀ x y, G.co x y ↔ G.isW x ∧ G.isW y ∧ G.sameLoc x y ∧
      ∃ kx ky, key x = some kx ∧ key y = some ky ∧ kx < ky)
    {rs : RE ByteMode ByteLoc Byte O} (hrs : rs.Back) (hro : rs.RfOnly)
    (h : G.RaceValOk (llvmRC11Model rs).cons ((RC11.hb rs).den G) poisonRead)
    (hjp : JointFirstPredRaceFree G ((RC11.hb rs).den G)) : G.GrpAcyclic (SameAcc G) := by
  obtain ⟨hok, G', hW', hrev, hc⟩ := h
  exact grpAcyclic_rc11_raceVal hWf hinv hco hrs hro (fun r hr => (hok r hr).1) hrev hW' hc.1.1 hjp

end Pred

/-! ## LLVM's default -/

section Default
variable {O : Type} {G : Graph ByteMode ByteLoc Byte O} {key : Eid → Option Nat}

/-- **The group bridge's per-access condition** (an open obligation of LLVM's default, a condition
on the graphs of a module's runs, as `JointFirstJoint` is per event): the first byte of an update
whose later byte reads an atomic access of its extent reads that access's first byte. With every
source joint an update is atomic towards each write it reads, but a first byte that reads no write
is read in two parts, and an update torn between no write at its first byte and an atomic access of
its extent at a later byte may make its graph not acyclic up to its accesses (as `tornX` per event,
`LLVM2Lean/Tests/IR/Concurrency/Bind/WholeJ.lean`). So the condition stands in for the atomicity
`JointFirstJoint` uses per event. It is no consequence of the default's consistency: the default
accepts the torn exchange, race-free and all `monotonic`, whose update reads an atomic access of
its extent at its later byte and no write at its first, as LangRef allows (no write happens before
that byte; `LLVM2Lean/Tests/IR/Concurrency/Bind/WholeJ.lean`, `tornX_default`, `tornX_not_jointFirstSame`).
What would prove it of a module: its runs' updates read, at every byte, one atomic access of their
extent or none at any byte, checked as `JointFirstJoint` is. -/
def JointFirstSame (G : Graph ByteMode ByteLoc Byte O) : Prop :=
  ∀ a c, G.rf c = some a → JointAtomic G a c → G.rf (firstByte G c) = some (firstByte G a)

/-- **Under LLVM's default, an acyclic graph whose writing accesses are runs is acyclic up to them**
when it has `JointFirstSame`: the rule gives racing reads no source, so no update races with what it
reads (`updRaceFree_of_racy`); `po ∪ rf` is acyclic by hypothesis, as the default's model,
coherence-only, does not make it so (load buffering); the joint step is the reads-from edge
between the first bytes. -/
theorem grpAcyclic_llvmDefault (hWf : G.Wf) (hinv : WInv G key)
    (h : G.RaceValOk (llvmDefaultModel (O := O)).cons ((RC11.hb RC11.rs20).den G) poisonRead)
    (hporf : Acyclic G.porf) (hjs : JointFirstSame G) : G.GrpAcyclic (SameAcc G) := by
  obtain ⟨hok, -⟩ := h
  have hac : Acyclic G.porfStep := Graph.acyclic_porf_iff.mp hporf
  exact grpAcyclic_of_updRaceFree hWf hinv hac (fun _ _ h => h) rs20_ok.back
    (fun a c hrf _ _ hj => .inr (.single (.inr (hjs a c hrf hj))))
    (updRaceFree_of_racy hWf hac rs20_ok.back fun r hr => (hok r hr).1)

end Default

/-! ## Module-level -/

section Module
variable {O : Type} (pick : Pick) (cfg : SemCfg) (m : Module) {po : POrc}
  {setup : MG (GMem pick) CallTarget} {obs : Event → Option O}

/-- **Under SC with update atomicity among joint sources, the graphs of a module's runs are acyclic
up to their writing accesses** when their read-modify-writes do not race with what they read at
their later bytes (`grpAcyclic_scJ_updRaceFree`; as `llvmSC_grpAcyclic_updRaceFree`). -/
theorem llvmSCJ_grpAcyclic_updRaceFree {rs : RE ByteMode ByteLoc Byte O} (hrs : rs.Back)
    (hfree : LlvmStopGraphs llvmSCModelJ RaceRule.none obs pick cfg m po setup
      fun G => UpdRaceFree G ((RC11.hb rs).den G)) :
    LlvmGrpAcyclic llvmSCModelJ RaceRule.none obs pick cfg m po setup := fun ms hms hw =>
  grpAcyclic_scJ_updRaceFree hw.2.1.1 hw.1
    (winv_of_greaches (stopMoves_greaches (sm := llvmSCModelJ) (race := RaceRule.none) (obs := obs) pick cfg
      m hms).1) (fun _ _ => Iff.rfl) hrs (hfree ms hms hw)

/-- **Under LangRef's race rule over SC with update atomicity among joint sources, the graphs of a
module's runs are acyclic up to their writing accesses**, with no hypothesis
(`grpAcyclic_llvmSCPoisonJ`; as `llvmSCPoison_grpAcyclic`). -/
theorem llvmSCPoisonJ_grpAcyclic {rs : RE ByteMode ByteLoc Byte O} (hrs : rs.Back) :
    LlvmGrpAcyclic ((llvmSCModelJ (O := O)).raceVal rs poisonRead) (llvmRaceRule rs) obs pick cfg m po
      setup := fun _ hms hw =>
  grpAcyclic_llvmSCPoisonJ hw.1
    (winv_of_greaches (stopMoves_greaches (sm := (llvmSCModelJ (O := O)).raceVal rs poisonRead)
      (race := (llvmRaceRule rs)) (obs := obs) pick cfg m hms).1) (fun _ _ => Iff.rfl) hrs
      ((Graph.raceRuleOk_iff_raceValOk (RaceRule.raceVal_c11 rs _)).mp hw.2.2)

/-- **Under RC11 with update atomicity among joint sources over `rs`, the graphs of a module's runs
are acyclic up to their writing accesses** when their read-modify-writes do not race with what
they read at their later bytes and they have `JointFirstJoint` (`grpAcyclic_rc11J`). -/
theorem llvmRC11J_grpAcyclic (rs : RE ByteMode ByteLoc Byte O) (hrs : rs.Back)
    (hfree : LlvmStopGraphs (llvmRC11ModelJ rs) RaceRule.none obs pick cfg m po setup
      fun G => UpdRaceFree G ((RC11.hb rs).den G) ∧ JointFirstJoint G) :
    LlvmGrpAcyclic (llvmRC11ModelJ rs) RaceRule.none obs pick cfg m po setup := fun ms hms hw =>
  grpAcyclic_rc11J hw.2.1.1 hw.1
    (winv_of_greaches (stopMoves_greaches (sm := llvmRC11ModelJ rs) (race := RaceRule.none) (obs := obs)
      pick cfg m hms).1) (fun _ _ => Iff.rfl) hrs (hfree ms hms hw).1 (hfree ms hms hw).2

/-- **Under LangRef's race rule over RC11, the graphs of a module's runs are acyclic up to their
writing accesses** when they have `JointFirstPredRaceFree` (`grpAcyclic_llvmRC11Poison`), for a
release sequence that reads no value and no coherence. -/
theorem llvmRC11Poison_grpAcyclic {rs : RE ByteMode ByteLoc Byte O} (hrs : rs.Back)
    (hro : rs.RfOnly)
    (hjp : LlvmStopGraphs ((llvmRC11Model rs).raceVal rs poisonRead) (llvmRaceRule rs) obs pick cfg m po
      setup fun G => JointFirstPredRaceFree G ((RC11.hb rs).den G)) :
    LlvmGrpAcyclic ((llvmRC11Model rs).raceVal rs poisonRead) (llvmRaceRule rs) obs pick cfg m po setup :=
  fun ms hms hw => grpAcyclic_llvmRC11Poison hw.1
    (winv_of_greaches (stopMoves_greaches (sm := (llvmRC11Model rs).raceVal rs poisonRead)
      (race := (llvmRaceRule rs)) (obs := obs) pick cfg m hms).1) (fun _ _ => Iff.rfl) hrs hro
      ((Graph.raceRuleOk_iff_raceValOk (RaceRule.raceVal_c11 rs _)).mp hw.2.2)
    (hjp ms hms hw)

/-- **Under LLVM's default, the graphs of a module's runs are acyclic up to their writing
accesses** when they are acyclic and have the per-access condition (`JointFirstSame`,
`grpAcyclic_llvmDefault`): the graph half of the bridge over whole steps for `llvmDefault`, over
the split model it judges with (`llvmDefaultRule`). The bridge itself does not apply as it stands:
the rule's model is all whole-run, so it is not truncation-exact. -/
theorem llvmDefault_grpAcyclic
    (hjs : LlvmStopGraphs (llvmDefaultRule (O := O)) (llvmRaceRule RC11.rs20) obs pick cfg m po setup
      fun G => Acyclic G.porf ∧ JointFirstSame G) :
    LlvmGrpAcyclic (llvmDefaultRule (O := O)) (llvmRaceRule RC11.rs20) obs pick cfg m po setup := fun ms hms hw =>
  grpAcyclic_llvmDefault hw.1
    (winv_of_greaches (stopMoves_greaches (sm := llvmDefaultRule (O := O)) (race := (llvmRaceRule RC11.rs20))
      (obs := obs) pick cfg m hms).1) ((Graph.raceRuleOk_iff_raceValOk (RaceRule.raceVal_c11 RC11.rs20 _)).mp hw.2.2.1)
      (hjs ms hms hw).1 (hjs ms hms hw).2

end Module

/-! ## Obligations of LLVM's default -/

/-- **DRF-SC to SC at LLVM's default, on one graph**: a graph with no data race and no mixed-size
race, whose synchronising events are sequentially consistent, which meets `LlvmUpdNoneOk` (updates
that read no write see their predecessors) and is `pre`-consistent under the default's model
(coherence-only over `rs20`, every update atomic towards the write it reads, no tearing in
coherence) is `pre`-consistent under SC with every update atomic (`SC.cat`), with the same readings
and no tearing in coherence. `LlvmUpdNoneOk` is the default binding's condition beside the race
rule, so a log the default accepts as a whole meets it (`byteRuleW_wcons`). It is
`sc_of_cohAny` (`FVM/Libraries/Memory/Binding/DRF/GraphAny.lean`): with SC synchronisation and no
race, the condition puts every update that reads no write first in coherence (`UpdNoneOk.first`),
which makes the graph coherence-only consistent with every update atomic (`Coh.cons_of_catJ_any`),
and DRF-SC for coherence-only concludes (`sc_of_coh_raceFreeA`). No convexity hypothesis: an
update's bytes need not be adjacent in program order. Without the condition it is false: a lost
update (two `seq_cst` exchanges reading no write) is race-free and `pre`-consistent under the
default's model, and SC rejects it (`LLVM2Lean/Tests/IR/Concurrency/Bind/WholeJ.lean`, `lostU_not_sc`). -/
def LlvmDrfScNoTear (O : Type) : Prop :=
  ∀ G : Graph ByteMode ByteLoc Byte O, G.Wf → G.ScSync → G.RaceFree RC11.rs20 →
    G.ApartFree ((RC11.hb RC11.rs20).den G) → LlvmUpdNoneOk G →
      (llvmDefaultModel (O := O)).pre G →
        (llvmModel (O := O) { base := .sc, upd := .all, tear := .ntc }).pre G

/-- **DRF-SC to SC at the default holds** (`sc_of_cohAny`): no mixed-size race and no data race
are no race of either kind (`Graph.raceFreeA_iff`); the initial values and no tearing in
coherence read only labels, reads-from and coherence, which the theorem keeps. -/
theorem llvmDrfScNoTear (O : Type) : LlvmDrfScNoTear O :=
  fun _ hG hsync hfree hap hok hpre =>
    ⟨⟨sc_of_cohAny rs20_ok hG hpre.1.1 hsync.scModes (Graph.raceFreeA_iff.mpr ⟨hfree, hap⟩) hok,
      hpre.1.2⟩, hpre.2⟩

/-- **The class-1 insert lemma under no tearing** (an open obligation of LLVM's default): the
accesses of a silenced thread's request that class 1 keeps, those that do not write
(`Binding.notWrite`: reads, the read of an update that does not write, fences), have a choice
keeping the letter's log consistent as a whole under the default binding, as
`llvmRC11_wcons_insert` (`Bind/Letter.lean`) has for every access under RC11.

**Why the accesses that do not write.** Under the race rule an inserted write can make a read
already in the log racy: the read may see the write, which happens neither before nor after it, so
the rule asks the read to name no source, while the log fixes its source; so the lemma fails for
writes. The kept
accesses are events of a thread with no later event in the log and not joined, so nothing
happens after them: they cannot make a logged read racy, as a racing read needs a write it may
see, and one of them that races takes no source and reads poison, which the rule's choice gives
it.

What would prove it: `llvm_wcons_insert` for the rule over the default's model, restricted to
those accesses. It takes the extension of that model's whole-run consistency by the inserted
group, which the fit index gives for the inserted reads that do not race (`llvmDefault_okW`), the
rule's reading for those that do, and `LlvmUpdNoneOk` of the extended graph: an inserted read
does not write, but it can synchronise, and so change what happens before an update that reads no
write once it reads its predecessor. -/
def LlvmDefaultInsert (O : Type) : Prop :=
  ∀ (E : Type) (obs : E → Option O) (L₁ L₂ : BLog E),
    (∀ e ∈ L₁ ++ L₂, ∀ a, e.2 = .mem a → a.norm = a) → (llvmDefault obs).WCons (L₁ ++ L₂) →
    ∀ t : Tid, (llvmDefault obs).NotJoined (L₁ ++ L₂) t →
      (∀ e ∈ L₂, (llvmDefault obs).thr e.1 ≠ (llvmDefault obs).thr t) →
      ∀ {β : Type} (q : BReq β), ∃ c, (llvmDefault obs).WCons
        (L₁ ++ (tagAccs t (q.accs c)).filter Binding.notWrite ++ L₂)

end LLVM2Lean.IR
