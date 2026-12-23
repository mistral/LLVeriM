import LLVM2Lean.Tests.IR.Concurrency.Bind.Guess
import LLVM2Lean.Tests.IR.Concurrency.Bind.Key
import LLVM2Lean.IR.Concurrency.Bind.Whole
import LLVM2Lean.IR.Concurrency.Bind.LogShape

/-!
# Tests of LLVM's runs under the whole-run judgement (`IR/Concurrency/Bind/Whole.lean`)

On `race_counter`'s module: a report in order is a report as a whole under truncation, under SC
and RC11, for every choice function and oracle; the two judgements report the same UB given the
closure under facet re-orderings, which the module's thread program is not proved to have (it
requests no barrier, `tprogG_noBarReq`); and an `i32` write logs four accesses, so the bindings
are outside `Binding.reports_stop_whole_iff`'s hypothesis that an operation logs at most one.

**Steps with one update group** (`Lab.GrpReadsFirst`, `accs_grpReadsFirst`):
* `msAB`, `Key.logAB` read as whole steps: an atomic write `W` of an `i16`, then two 2-byte
  exchanges `A` and `B`, one step each. The exchanges' steps fail the shape without groups
  (`not_readsFirst_AB`) and have the shape with them (`grpReadsFirst_AB`, from
  `accs_grpReadsFirst`); the graph is acyclic up to the two exchanges' groups (`grpAcyclic_AB`,
  by a rank on the groups' first bytes), so the moves are acyclic along `po ∪ rf`
  (`blockAcyclic_AB`, `Binding.blockAcyclic_of_grpReadsFirst`). The torn order of the two
  exchanges, a cycle of their steps, is not reached (`Key.tornW_not_greaches`).
* One key per atomic request orders `A` and `B` alike at both bytes (`co_sibling_of_greaches`
  instantiated on `Key.logAB`).
* `casQ`: a 32-bit `cmpxchg` request, as the mutex's lock issues it: its success logs four
  updates, which fail `Lab.ReadsFirst` and have the group shape, one access's bytes in order
  (`accs_shape`); its failure logs four reads.

**Writing accesses as groups, with no hand-made rank** (`winv_of_greaches`, `grpAcyclic_sc`,
`blockAcyclic_sameAcc`): `msAB`'s log is reached, so its writing accesses are runs of their
threads (`winv_AB`); `A`'s two bytes are one access, `W`'s and `A`'s are not (`sameAcc_A`,
`not_sameAcc_WA`); every reads-from edge into a later byte comes from an atomic access of the
same extent (`srcSC_AB`), so SC gives the graph acyclic up to its accesses (`grpAcyclic_acc_AB`)
and the moves acyclic along `po ∪ rf` (`blockAcyclic_acc_AB`), each move a log the guessing
memory reaches whose updates are one access (`updOne_AB`). On `mutex_counter`'s module the moves
of a run that ends at its first fault are reached (`stopMoves_greaches`), and the two judgements
under SC and RC11 agree over whole steps (`llvm_reports_stop_whole_iff_logShape`, the steps' shape
proved for the modules `ModOk` admits) given the closure under facet re-orderings of whole moves and
`SrcFirstSC` or `SrcFirst` on the graphs (`llvmSC_grpAcyclic`, `llvm_grpAcyclic_of_srcFirst`); it
requests no barrier (`tprogG_noBarReq`). One `byval` copy has the shape of the operations a step may append
(`opsShape_byval1`); two copies made in turn, each read then written, do not, and their labels fail
the step shape (`not_grpReadsFirst_byval2`). A call makes no such step: it reads every source
before it writes any copy (`evalCallArgs`).

**The rank from race freedom** (`rankLe_rf_of_hb`, `grpAcyclic_sc_updRaceFree`): `msAB`'s edges
into later bytes are all from atomic accesses of the extent (`joint_AB`), so none races
(`updRaceFree_AB`) and SC gives the graph acyclic up to its accesses without `SrcFirstSC`
(`grpAcyclic_upd_AB`). On `mutex_counter`, under LangRef's race rule over SC, its runs' graphs
are acyclic up to their accesses with no hypothesis (`llvmSCPoison_grpAcyclic`); the bridges with
`UpdRaceFree` in place of `SrcFirstSC`, and `UpdRaceFree` and `JointFirstRaceFree` in place of
`SrcFirst`, are tested in `LLVM2Lean/Tests/IR/Concurrency/Bind/LogShape.lean`.
-/

namespace LLVM2Lean.Tests.IR.Concurrency.Bind.Whole

open LLVM2Lean FVM LLVM2Lean.IR FVM.Concurrency FVM.Memory.Binding FVM.Memory.WeakModels FVM.Memory.Races
open LLVM2Lean.Tests.IR.Concurrency.Bind.Guess (raceMod)

/-- The SC binding judging the pool's events with no observation. -/
abbrev bSC := llvmSC (O := Empty) (fun _ : Event => none)

/-- **On `race_counter`, a report in order is a report as a whole**, under SC. -/
example (pick : Pick) {po : POrc}
    {k₀ : Cfg (StG (GMem pick)) (GSh) Event (TCtlG (GMem pick)) Ret}
    (h : PostUB.Reports (ε := Outcome) .arb bSC.runModel (tprogG (H := GMem pick) {} raceMod) po k₀) :
    PostUB.Reports (ε := Outcome) .stop bSC.wholeModel (tprogG (H := GMem pick) {} raceMod) po k₀ :=
  llvm_reports_whole_of_runModel pick {} raceMod h

/-- **And under RC11** (LangRef's release sequence, `RC11.rs20`). -/
example (pick : Pick) {po : POrc}
    {k₀ : Cfg (StG (GMem pick)) (GSh) Event (TCtlG (GMem pick)) Ret}
    (h : PostUB.Reports (ε := Outcome) .arb (llvmRC11 (O := Empty) RC11.rs20 (fun _ => none)).runModel
      (tprogG (H := GMem pick) {} raceMod) po k₀) :
    PostUB.Reports (ε := Outcome) .stop (llvmRC11 (O := Empty) RC11.rs20 (fun _ => none)).wholeModel
      (tprogG (H := GMem pick) {} raceMod) po k₀ :=
  llvm_reports_whole_of_runModel pick {} raceMod h

/-- **On `race_counter`'s runs that end at their first fault with no global entry, the bridge's
hypotheses on logs hold** (the module requests no barrier, `tprogG_noBarReq`). -/
example (pick : Pick) {po : POrc}
    {L : BLog Event} {i : Tid} {f : Fault Outcome}
    (h : PostUB.FaultRun .stop (tprogG (H := GMem pick) {} raceMod) po
      (gThreadsInit pick (entrySetup raceMod 0 [])) L i f)
    (hg : ∀ x ∈ L, x.2.global = false) :
    bSC.CommonPo L ∧ bSC.UnlabOwn L :=
  llvm_stop_causalPo pick {} raceMod h hg

/-- **The two judgements on `race_counter`, under SC**, given the closure. -/
example (pick : Pick) {po : POrc}
    (hcl : ReinterleaveClosed (ε := Outcome) SameFacets (tprogG (H := GMem pick) {} raceMod) po
      (gThreadsInit pick (entrySetup raceMod 0 []))) :
    PostUB.Reports (ε := Outcome) .stop bSC.wholeModel (tprogG (H := GMem pick) {} raceMod) po
        (gThreadsInit pick (entrySetup raceMod 0 [])) ↔
      PostUB.Reports (ε := Outcome) .arb bSC.runModel (tprogG (H := GMem pick) {} raceMod) po
        (gThreadsInit pick (entrySetup raceMod 0 [])) :=
  llvmSC_reports_stop_whole_iff pick {} raceMod hcl

/-- **And under RC11** (LangRef's release sequence). -/
example (pick : Pick) {po : POrc}
    (hcl : ReinterleaveClosed (ε := Outcome) SameFacets (tprogG (H := GMem pick) {} raceMod) po
      (gThreadsInit pick (entrySetup raceMod 0 []))) :
    PostUB.Reports (ε := Outcome) .stop (llvmRC11 (O := Empty) RC11.rs20 (fun _ => none)).wholeModel
        (tprogG (H := GMem pick) {} raceMod) po (gThreadsInit pick (entrySetup raceMod 0 [])) ↔
      PostUB.Reports (ε := Outcome) .arb (llvmRC11 (O := Empty) RC11.rs20 (fun _ => none)).runModel
        (tprogG (H := GMem pick) {} raceMod) po (gThreadsInit pick (entrySetup raceMod 0 [])) :=
  llvmRC11_reports_stop_whole_iff pick {} raceMod RC11.rs20 hcl

/-- An `i32` store of `race_counter`'s counter, as the guessing heap issues it. -/
def st4 : BReq Unit := .write .na 0 { blk := 3, off := 0, size := 4 } (List.replicate 4 .poison)

-- It logs four accesses, one per byte, whatever its keys.
#guard (bSC.acc (β := Unit) ⟨st4, [1, 1, 1, 1]⟩ () () ()).length == 4
#guard (bSC.acc (β := Unit) ⟨st4, []⟩ () () ()).length == 4

/-- **So the SC binding is outside `Binding.reports_stop_whole_iff`'s one-access hypothesis.** -/
example : ¬ ∀ {β : Type} (o : bSC.Op β) (m : bSC.μ) (v : β) (m' : bSC.μ),
    (bSC.acc o m v m').length ≤ 1 :=
  llvm_acc_many

/-! ## Steps with one update group -/

section Groups

open LLVM2Lean.Tests.IR.Concurrency.Bind

/-- The moves of `Key.logAB`: `W`'s write of both bytes (the main thread), `A`'s exchange (thread
`[0]`), `B`'s exchange (thread `[1]`), one step each. -/
def msAB : List (Tid × BLog Event) :=
  [([], tagAccs [] (Key.wQ.accs [0])), ([0], tagAccs [0] ((Key.xQ 1 1).accs Key.cA)),
    ([1], tagAccs [1] ((Key.xQ 2 2).accs Key.cB))]

/-- Consistent as a whole under SC (it is in order, `Key.logAB_ok`). -/
theorem wcons_AB : bSC.WCons (logOf msAB) := Key.cg_of_cgB (by decide +kernel)

/-- **Without groups the exchanges' steps fail the shape**: two updates in one step. -/
theorem not_readsFirst_AB : ¬ bSC.ReadsFirst msAB := by unfold Binding.ReadsFirst; decide +kernel

/-- A step that answers one request has its accesses' labels (`Binding.filterMap_lab_evs`). -/
theorem lab_tagAccs (t : Tid) {β : Type} (q : BReq β) (c : q.Ch) :
    (tagAccs t (q.accs c)).filterMap bSC.lab = (q.accs c).map bSC.alab :=
  Binding.filterMap_lab_evs (b := bSC) t (β := β) ⟨q, c⟩ () (q.gans c) ()

/-- **A step that answers one request has the group shape** (`accs_grpReadsFirst`). -/
theorem grf_tagAccs (t : Tid) {β : Type} (q : BReq β) (c : q.Ch) :
    Lab.GrpReadsFirst ((tagAccs t (q.accs c)).filterMap bSC.lab) := by
  rw [lab_tagAccs]; exact accs_grpReadsFirst q c

/-- **With groups they have it**: a write's step writes only, an exchange's updates only
(`accs_grpReadsFirst`). -/
theorem grpReadsFirst_AB : bSC.GrpReadsFirst msAB := by
  intro mv hmv
  simp only [msAB, List.mem_cons, List.not_mem_nil, or_false] at hmv
  rcases hmv with rfl | rfl | rfl
  · exact grf_tagAccs [] Key.wQ [0]
  · exact grf_tagAccs [0] (Key.xQ 1 1) Key.cA
  · exact grf_tagAccs [1] (Key.xQ 2 2) Key.cB

/-- The groups: `A`'s two bytes (model thread `1`), `B`'s (model thread `2`). -/
def sgAB (a c : Eid) : Prop := a.tid = c.tid ∧ 1 ≤ a.tid ∧ a.tid ≤ 2 ∧ a.idx < 2 ∧ c.idx < 2

instance : DecidableRel sgAB := fun a c => by unfold sgAB; infer_instance

/-- The event of entry `j` of block `k` of `msAB`, with its label. -/
def entL (k j : Nat) : Option (Eid × Option (BLab Empty)) :=
  match msAB[k]? with
  | some β => (β.2[j]?).map fun d => (bSC.evAfter (logOf (msAB.take k) ++ β.2.take j) d, bSC.lab d)
  | none => none

theorem entL_of {P Q : List (Tid × BLog Event)} {β : Tid × BLog Event} {A Bs : BLog Event}
    {x : Ev Event BAcc} (hms : msAB = P ++ β :: Q) (hβ : β.2 = A ++ x :: Bs) :
    entL P.length A.length = some (bSC.evAfter (logOf P ++ A) x, bSC.lab x) := by
  unfold entL; rw [hms]; simp [hβ]

theorem pos_lt {P Q : List (Tid × BLog Event)} {β : Tid × BLog Event} {A Bs : BLog Event}
    {x : Ev Event BAcc} (hms : msAB = P ++ β :: Q) (hβ : β.2 = A ++ x :: Bs) :
    P.length < 3 ∧ A.length < 2 := by
  have h1 := congrArg List.length hms
  have hl : ∀ γ ∈ msAB, γ.2.length = 2 := by decide
  have h2 := hl β (by rw [hms]; simp)
  rw [hβ] at h2
  simp only [msAB, List.length_cons, List.length_nil, List.length_append] at h1 h2
  omega

/-- Two updates of one block are of one group, decided on the positions. -/
def blkB (k j₁ j₂ : Nat) : Bool :=
  match entL k j₁, entL k j₂ with
  | some (a, la), some (c, lc) => !(la.any Lab.isUpd && lc.any Lab.isUpd) || decide (sgAB a c)
  | _, _ => true

/-- **The blocks' update groups are the groups**: two updates of one block of `msAB` are `A`'s two
bytes or `B`'s. -/
theorem blkUpd_sg {a c : Eid} (h : bSC.BlkUpd msAB a c) : sgAB a c := by
  obtain ⟨P, β, Q, A₁, y, B₁, A₂, z, B₂, hms, h1, h2, hy, hz, rfl, rfl⟩ := h
  have key : ∀ k < 3, ∀ j₁ < 2, ∀ j₂ < 2, blkB k j₁ j₂ = true := by decide +kernel
  have := key _ (pos_lt hms h1).1 _ (pos_lt hms h1).2 _ (pos_lt hms h2).2
  simp only [blkB, entL_of hms h1, entL_of hms h2, hy, hz, Bool.and_self, Bool.not_true,
    Bool.false_or, decide_eq_true_eq] at this
  exact this

/-- Events of one group are of one block, decided on the positions. -/
def inbB (k j k' j' : Nat) : Bool :=
  match entL k j, entL k' j' with
  | some (a, la), some (c, lc) => !(la.isSome && lc.isSome && decide (sgAB a c)) || k == k'
  | _, _ => true

/-- **A group's events are of one block.** -/
theorem inBlock_sg {a c : Eid} {k k' : Nat} (hs : sgAB a c) (ha : bSC.InBlock msAB k a)
    (hc : bSC.InBlock msAB k' c) : k = k' := by
  obtain ⟨P, β, Q, A, y, B, hms, rfl, hβ, hy, rfl⟩ := ha
  obtain ⟨P', β', Q', A', y', B', hms', rfl, hβ', hy', rfl⟩ := hc
  have key : ∀ k < 3, ∀ j < 2, ∀ k' < 3, ∀ j' < 2, inbB k j k' j' = true := by decide +kernel
  have := key _ (pos_lt hms hβ).1 _ (pos_lt hms hβ).2 _ (pos_lt hms' hβ').1 _ (pos_lt hms' hβ').2
  simp only [inbB, entL_of hms hβ, entL_of hms' hβ', hy, hy', Bool.true_and, decide_eq_true hs,
    Bool.not_true, Bool.false_or, beq_iff_eq] at this
  exact this

/-- The immediate `po ∪ rf` edges of an LLVM graph, decided on labels. -/
def porfG (G : Graph ByteMode ByteLoc Byte Empty) (a c : Eid) : Bool :=
  match G.lab a, G.lab c with
  | some la, some lc => RE.poStepB a la c lc || decide (G.rf c = some a)
  | _, _ => false

theorem porfG_of {G : Graph ByteMode ByteLoc Byte Empty} (hW : G.Wf) {a c : Eid}
    (h : G.porfStep a c) : porfG G a c = true := by
  rcases h with h | h
  · rw [← RE.den_poStep] at h
    obtain ⟨la, lc, ha, hc, h⟩ := h
    simp [porfG, ha, hc, h]
  · have hm := Graph.mem_of_rf hW h
    unfold porfG
    cases hla : G.lab a with
    | none => simp [Graph.mem, hla] at hm
    | some la =>
      cases hlc : G.lab c with
      | none => simp [Graph.mem, hlc] at hm
      | some lc =>
        change G.rf c = some a at h
        simp [h]

/-- The first byte of an event's group. -/
def repAB (a : Eid) : Eid := if 1 ≤ a.tid ∧ a.tid ≤ 2 ∧ a.idx < 2 then ⟨a.tid, 0⟩ else a

/-- A rank of `msAB`'s events along `po ∪ rf`. -/
def rkAB (a : Eid) : Nat := 2 * a.tid + a.idx

/-- **The graph of `msAB` is acyclic up to the exchanges' groups**: every edge of `po ∪ rf`
between two groups increases the rank of the groups' first bytes (`grpAcyclic_of_rep`). -/
theorem grpAcyclic_AB :
    (bSC.graphN (logOf msAB) (numThr (bSC.mlog (logOf msAB)))).GrpAcyclic sgAB := by
  have hW := wcons_AB.1
  change (bSC.graph (logOf msAB)).Wf at hW
  change (bSC.graph (logOf msAB)).GrpAcyclic sgAB
  rw [Key.graph_eq] at hW ⊢
  refine Graph.grpAcyclic_of_rep repAB (fun a c => rkAB a < rkAB c) ?_ ?_ ?_ ?_
  · intro a h
    have : ∀ x y, Relation.TransGen (fun a c => rkAB a < rkAB c) x y → rkAB x < rkAB y := by
      intro x y h
      induction h with
      | single h => exact h
      | tail _ h ih => exact Nat.lt_trans ih h
    exact Nat.lt_irrefl _ (this a a h)
  · rintro ⟨ta, ia⟩ ⟨tc, ic⟩ ⟨h1, h2, h3, h4, h5⟩
    simp only at h1 h2 h3 h4 h5
    subst h1
    simp [repAB, h2, h3, h4, h5]
  · rintro ⟨ta, ia⟩ ⟨tc, ic⟩ h
    unfold repAB at h
    split at h <;> split at h <;> simp only [Eid.mk.injEq] at h
    · rename_i ha hc; dsimp only at ha hc
      exact .inr ⟨h.1, ha.1, ha.2.1, ha.2.2, hc.2.2⟩
    · rename_i ha hc; dsimp only at ha hc; obtain ⟨rfl, rfl⟩ := h
      exact absurd ⟨ha.1, ha.2.1, by omega⟩ hc
    · rename_i ha hc; dsimp only at ha hc; obtain ⟨rfl, rfl⟩ := h
      exact absurd ⟨hc.1, hc.2.1, by omega⟩ ha
    · obtain ⟨rfl, rfl⟩ := h; exact .inl rfl
  · intro a c h hne hns
    have hm := Graph.mem_of_porfStep hW h
    have key : ∀ x ∈ (Key.graphL (logOf msAB)).events, ∀ y ∈ (Key.graphL (logOf msAB)).events,
        porfG (Key.graphL (logOf msAB)) x y = true → x ≠ y → ¬ sgAB x y →
          rkAB (repAB x) < rkAB (repAB y) := by
      decide +kernel
    exact .single (key a ((Graph.mem_events a).mpr hm.1) c ((Graph.mem_events c).mpr hm.2)
      (porfG_of hW h) hne hns)

/-- **The moves of `msAB` are acyclic along `po ∪ rf`**, from the shape of their steps and the
groups (`Binding.blockAcyclic_of_grpReadsFirst`), though two of them make two updates each. -/
theorem blockAcyclic_AB : bSC.BlockAcyclic msAB (numThr (bSC.mlog (logOf msAB))) :=
  Binding.blockAcyclic_of_grpReadsFirst sgAB (by unfold Tagged; decide) grpReadsFirst_AB
    (fun _ hq => lt_nthr hq) wcons_AB.1 (fun _ _ h => blkUpd_sg h)
    (fun _ _ _ _ hs ha hc => inBlock_sg hs ha hc) grpAcyclic_AB

/-- **One key per atomic request orders the exchanges alike at every byte**
(`co_sibling_of_greaches`): in the reached `Key.logAB`, `A`'s byte 1 is coherence-before `B`'s, so
their siblings at byte 0 are too, which is what makes `B`, entered at its byte 1 from `A`'s, ranked
after `A`. -/
example : ∃ w' u' lw' lu', w'.tid = 1 ∧ u'.tid = 2 ∧
    (bSC.graph Key.logAB).lab w' = some lw' ∧ lw'.mode? = some (Key.bm 1 0) ∧
    (bSC.graph Key.logAB).lab u' = some lu' ∧ lu'.mode? = some (Key.bm 2 0) ∧
    (bSC.graph Key.logAB).co w' u' :=
  co_sibling_of_greaches (Key.logAB_ok.1) (w := ⟨1, 1⟩) (u := ⟨2, 1⟩)
    (lw := .upd (Key.bm 1 1) (Key.x2.byte 1) (Key.b8 0) (Key.b8 1))
    (lu := .upd (Key.bm 2 1) (Key.x2.byte 1) (Key.b8 1) (Key.b8 2))
    (by rw [Key.graph_eq]; decide +kernel) rfl rfl (by decide)
    (by rw [Key.graph_eq]; decide +kernel) rfl rfl (by decide) rfl
    Key.logAB_ok.2.2.2 (i := 0) (by decide)

/-- A 32-bit word: block `5`, offset `0`. -/
def lockW : AccLoc := { blk := 5, off := 0, size := 4 }

/-- **The mutex's compare-exchange**, as the guessing heap issues it: a 32-bit `seq_cst`
`cmpxchg` of `lockW` from `0` to `1`, in group `7`, failing to a read. -/
def casQ : BReq (List Byte) :=
  .upd Key.scM Key.scM 7 lockW fun old =>
    if old = List.replicate 4 (Key.b8 0) then some [Key.b8 1, Key.b8 0, Key.b8 0, Key.b8 0]
    else none

/-- It succeeds reading `0` from key `0`, writing at key `1`. -/
def casOk : casQ.Ch := (List.replicate 4 (Key.b8 0, some 0), [1])

/-- It fails reading `1`. -/
def casFail : casQ.Ch := ([(Key.b8 1, some 1), (Key.b8 0, some 1), (Key.b8 0, some 1),
  (Key.b8 0, some 1)], [2])

/-- **Its success logs four updates**: not `Lab.ReadsFirst`, ... -/
theorem cas_not_readsFirst : ¬ Lab.ReadsFirst ((casQ.accs casOk).map bSC.alab) := by
  decide +kernel

/-- ... **but the group shape** (`accs_grpReadsFirst`), and so does its failure, four reads. -/
example : Lab.GrpReadsFirst ((casQ.accs casOk).map bSC.alab) ∧
    Lab.GrpReadsFirst ((casQ.accs casFail).map bSC.alab) :=
  ⟨accs_grpReadsFirst _ _, accs_grpReadsFirst _ _⟩

/-- The failure logs reads only. -/
example : ((casQ.accs casFail).map bSC.alab).all (fun l => l.isR && !l.isW) = true := by
  decide +kernel

/-- **The mutex's compare-exchange has the shape with one access** (`accs_shape`): four updates,
bytes `0` to `3` in order. -/
example : Lab.GrpReadsFirst ((casQ.accs casOk).map bSC.alab) ∧
    UpdOne ((casQ.accs casOk).map bSC.alab) :=
  accs_shape casQ casOk

/-- **A copy's step has the shape** (`ops_shape`): a read request of `x2`, then a write request
of it, with no request in the middle. -/
example : Lab.GrpReadsFirst
      ((([.read Key.scM 0 Key.x2 []] ++ [] ++ [.write Key.scM 0 Key.x2 [Key.b8 0, Key.b8 0] [0]] :
        List BOp).flatMap BOp.accs).map bSC.alab) ∧
    UpdOne ((([.read Key.scM 0 Key.x2 []] ++ [] ++
        [.write Key.scM 0 Key.x2 [Key.b8 0, Key.b8 0] [0]] : List BOp).flatMap BOp.accs).map
      bSC.alab) :=
  ops_shape _ _ _ (by simp) (by decide +kernel) (by decide +kernel)

/-! ### Writing accesses as groups -/

/-- `msAB`'s log is `Key.logAB`. -/
theorem logOf_AB : logOf msAB = Key.logAB := by
  simp [msAB, Key.logAB, logOf]

/-- **`msAB`'s log is reached.** -/
theorem greaches_AB : bSC.GReaches (logOf msAB) () := by
  rw [logOf_AB]; exact Key.logAB_ok.1

/-- **Each move of `msAB` alone is reached**: one request each. -/
theorem greaches_moves_AB : ∀ mv ∈ msAB, bSC.GReaches mv.2 () := by
  intro mv hmv
  simp only [msAB, List.mem_cons, List.not_mem_nil, or_false] at hmv
  rcases hmv with rfl | rfl | rfl
  · simpa using greaches_req (sm := llvmSCModel) (race := RaceRule.none) (obs := fun _ : Event => none)
      [] Key.wQ [0] .nil
  · simpa using greaches_req (sm := llvmSCModel) (race := RaceRule.none) (obs := fun _ : Event => none)
      [0] (Key.xQ 1 1) Key.cA .nil
  · simpa using greaches_req (sm := llvmSCModel) (race := RaceRule.none) (obs := fun _ : Event => none)
      [1] (Key.xQ 2 2) Key.cB .nil

/-- **Its writing accesses are runs of their threads** (`winv_of_greaches`). -/
theorem winv_AB : WInv (bSC.graph (logOf msAB))
    (keyAt bSC.plab (PoolEv.key bSC.wkey) (bSC.mlog (logOf msAB))) :=
  winv_of_greaches greaches_AB

/-- **`A`'s two bytes are one access** (thread `1`, events `0` and `1`). -/
theorem sameAcc_A : SameAcc (bSC.graph (logOf msAB)) ⟨1, 0⟩ ⟨1, 1⟩ := by
  unfold SameAcc; rw [Key.graph_eq]; decide +kernel

/-- **`W`'s first byte and `A`'s are not.** -/
theorem not_sameAcc_WA : ¬ SameAcc (bSC.graph (logOf msAB)) ⟨0, 0⟩ ⟨1, 0⟩ := by
  unfold SameAcc; rw [Key.graph_eq]; decide +kernel

/-- **Each move's updates are one access** (`accs_updOne`). -/
theorem updOne_AB : ∀ mv ∈ msAB, UpdOne (mv.2.filterMap bSC.lab) := by
  intro mv hmv
  simp only [msAB, List.mem_cons, List.not_mem_nil, or_false] at hmv
  rcases hmv with rfl | rfl | rfl
  · exact (lab_tagAccs [] Key.wQ [0]) ▸ accs_updOne _ _
  · exact (lab_tagAccs [0] (Key.xQ 1 1) Key.cA) ▸ accs_updOne _ _
  · exact (lab_tagAccs [1] (Key.xQ 2 2) Key.cB) ▸ accs_updOne _ _

/-- Two writing events of atomic accesses of one extent, decided. -/
def jointB (G : Graph ByteMode ByteLoc Byte Empty) (a c : Eid) : Bool :=
  match wmodeOf G a, wmodeOf G c with
  | some ma, some mc => ModeClass.atomic ma && ModeClass.atomic mc && decide (ma.acc = mc.acc)
  | _, _ => false

theorem jointAtomic_of_jointB {G : Graph ByteMode ByteLoc Byte Empty} {a c : Eid}
    (h : jointB G a c = true) : JointAtomic G a c := by
  unfold jointB at h
  split at h
  · rename_i ma mc ha hc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨ma, mc, ha, hc, h.1.1, h.1.2, h.2⟩
  · cases h

/-- **Every reads-from edge into a later byte of `msAB`'s graph comes from an atomic access of the
extent**: `A` reads `W`, `B` reads `A`; nothing is left of `SrcFirstSC`. -/
theorem srcSC_AB : SrcFirstSC (bSC.graph (logOf msAB)) := by
  have hW := wcons_AB.1
  change (bSC.graph (logOf msAB)).Wf at hW
  rw [Key.graph_eq] at hW ⊢
  intro a c hrf _ hfc hj
  have key : ∀ x ∈ (Key.graphL (logOf msAB)).events, ∀ y ∈ (Key.graphL (logOf msAB)).events,
      (Key.graphL (logOf msAB)).rf y = some x → firstByte (Key.graphL (logOf msAB)) y ≠ y →
        jointB (Key.graphL (logOf msAB)) x y = true := by
    decide +kernel
  have hm := Graph.mem_of_rf hW hrf
  exact absurd (jointAtomic_of_jointB (key a ((Graph.mem_events a).mpr hm.2) c
    ((Graph.mem_events c).mpr hm.1) hrf hfc)) hj

/-- **Under SC, `msAB`'s graph is acyclic up to its writing accesses** (`grpAcyclic_sc`), the
groups and the rank read off the graph. -/
theorem grpAcyclic_acc_AB :
    (bSC.graph (logOf msAB)).GrpAcyclic (SameAcc (bSC.graph (logOf msAB))) :=
  grpAcyclic_sc wcons_AB.2.1.1 wcons_AB.1 winv_AB (fun _ _ => Iff.rfl) srcSC_AB

/-- **The moves of `msAB` are acyclic along `po ∪ rf`** (`blockAcyclic_sameAcc`). -/
theorem blockAcyclic_acc_AB : bSC.BlockAcyclic msAB (numThr (bSC.mlog (logOf msAB))) :=
  blockAcyclic_sameAcc (by unfold Tagged; decide) grpReadsFirst_AB updOne_AB greaches_AB
    greaches_moves_AB wcons_AB.1 grpAcyclic_acc_AB

/-! ### The rank from race freedom -/

/-- **Every reads-from edge into a later byte of `msAB`'s graph comes from an atomic access of the
extent** (`jointB` decided on the graph's events). -/
theorem joint_AB : ∀ a c, (bSC.graph (logOf msAB)).rf c = some a →
    firstByte (bSC.graph (logOf msAB)) c ≠ c → JointAtomic (bSC.graph (logOf msAB)) a c := by
  have hW := wcons_AB.1
  change (bSC.graph (logOf msAB)).Wf at hW
  rw [Key.graph_eq] at hW ⊢
  intro a c hrf hfc
  have key : ∀ x ∈ (Key.graphL (logOf msAB)).events, ∀ y ∈ (Key.graphL (logOf msAB)).events,
      (Key.graphL (logOf msAB)).rf y = some x → firstByte (Key.graphL (logOf msAB)) y ≠ y →
        jointB (Key.graphL (logOf msAB)) x y = true := by
    decide +kernel
  have hm := Graph.mem_of_rf hW hrf
  exact jointAtomic_of_jointB (key a ((Graph.mem_events a).mpr hm.2) c
    ((Graph.mem_events c).mpr hm.1) hrf hfc)

/-- **No exchange of `msAB` races with what it reads at its later byte**, under any
happens-before (`JointAtomic.updRaceFree`). -/
theorem updRaceFree_AB (hb : Rel) : UpdRaceFree (bSC.graph (logOf msAB)) hb :=
  fun a c hrf hfc => (joint_AB a c hrf hfc).updRaceFree

/-- **Under SC, `msAB`'s graph is acyclic up to its writing accesses with no `SrcFirstSC`**
(`grpAcyclic_sc_updRaceFree`, races measured over the C++20 release sequence). -/
theorem grpAcyclic_upd_AB :
    (bSC.graph (logOf msAB)).GrpAcyclic (SameAcc (bSC.graph (logOf msAB))) :=
  grpAcyclic_sc_updRaceFree (rs := RC11.rs20) wcons_AB.2.1.1 wcons_AB.1 winv_AB
    (fun _ _ => Iff.rfl) rs20_ok.back (updRaceFree_AB _)

/-- **Every reads-from edge of `msAB`'s graph keeps the rank along SC's order**
(`rankLe_rf_of_hb`: the edges into later bytes are joint, so happens-before is never asked). -/
example : ∀ a c, (bSC.graph (logOf msAB)).rf c = some a →
    RankLe (bSC.graph (logOf msAB)) ((SC.ord : RE ByteMode ByteLoc Byte Empty).den
      (bSC.graph (logOf msAB))) a c :=
  rankLe_rf_of_hb (rs := RC11.rs20) wcons_AB.1 winv_AB (SC.acyclic_of_cons wcons_AB.2.1.1)
    (fun _ _ h => h.elim (fun h => SC.po_sub_ord _ _ (Relation.TransGen.single h))
      fun h => .inr (.inl h)) rs20_ok.back
    (fun a c hrf _ _ hj => .inr (.single (.inr (.inr (.inl (co_first_of_joint winv_AB
      (fun _ _ => Iff.rfl) hj (Graph.co_of_rf_sc wcons_AB.2.1.1 wcons_AB.1 hrf
        (by obtain ⟨_, _, _, hc, -⟩ := hj; exact isW_of_wmodeOf hc))))))))
    fun a c hrf hfc _ hj => absurd (joint_AB a c hrf hfc) hj

/-! ### On `mutex_counter`'s module -/

/-- `mutex_counter` at `-O0`, elaborated. -/
def mutexMod : Module :=
  (LLVM2Lean.Frontend.elaborateText LLVM2Lean.Tests.IR.Concurrency.LogHeap.mutexO0).toOption.getD
    default

-- The text elaborates and passes the checker, so `mutexMod` is the program, not the empty default.
#guard (LLVM2Lean.Frontend.elaborateText LLVM2Lean.Tests.IR.Concurrency.LogHeap.mutexO0 >>=
  Module.wf).toOption.isSome

/-- **The moves of `mutex_counter`'s runs that end at their first fault are reached**, each alone
and all together (`stopMoves_greaches`). -/
example (pick : Pick) {po : POrc}
    {k₀ : Cfg (StG (GMem pick)) (GSh) Event (TCtlG (GMem pick)) Ret}
    {ms : List (Tid × BLog Event)} (hms : StopMoves (tprogG (H := GMem pick) {} mutexMod) po k₀ ms) :
    bSC.GReaches (logOf ms) () ∧ ∀ mv ∈ ms, bSC.GReaches mv.2 () :=
  stopMoves_greaches pick {} mutexMod hms

/-- **`mutex_counter`'s thread program requests no barrier** (`tprogG_noBarReq`). -/
example (pick : Pick) : (tprogG (H := GMem pick) {} mutexMod).NoBarReq :=
  tprogG_noBarReq {} mutexMod

/-- **The two judgements on `mutex_counter`, under SC**, from its initialisation and entry call,
the steps' shape proved (`llvm_reports_stop_whole_iff_logShape`, the module predicate decided by
`Module.logOk`), given the closure under facet re-orderings of whole moves and `SrcFirstSC` on its runs'
graphs (`llvmSC_grpAcyclic`). -/
example (pick : Pick) {po : POrc} (hok : mutexMod.logOk = true)
    (hcl : StopBlockClosedBy (ε := Outcome) SameFacetBlocks
      (StopMoves (tprogG (H := GMem pick) {} mutexMod) po
        (gThreadsInit pick (entrySetup mutexMod 0 [])))
      (tprogG (H := GMem pick) {} mutexMod) po (gThreadsInit pick (entrySetup mutexMod 0 [])))
    (hsrc : LlvmStopGraphs llvmSCModel RaceRule.none (fun _ : Event => (none : Option Empty)) pick {} mutexMod
      po (entrySetup mutexMod 0 []) SrcFirstSC) :
    PostUB.Reports (ε := Outcome) .stop bSC.wholeModel (tprogG (H := GMem pick) {} mutexMod) po
        (gThreadsInit pick (entrySetup mutexMod 0 [])) ↔
      PostUB.Reports (ε := Outcome) .arb bSC.runModel (tprogG (H := GMem pick) {} mutexMod) po
        (gThreadsInit pick (entrySetup mutexMod 0 [])) :=
  llvm_reports_stop_whole_iff_logShape (Module.logOk_iff.mp hok)
    ((entrySetup_appends mutexMod 0 []).mono (by decide)) llvmSC_truncExact
    (Cat.readsEvents_init _ _ _) hcl (llvmSC_grpAcyclic pick {} mutexMod hsrc)

/-- **And under RC11** (C++20 release sequence), with `SrcFirst`, which every truncation-exact
model keeps (`llvm_grpAcyclic_of_srcFirst`). -/
example (pick : Pick) {po : POrc} (hok : mutexMod.logOk = true)
    (hcl : StopBlockClosedBy (ε := Outcome) SameFacetBlocks
      (StopMoves (tprogG (H := GMem pick) {} mutexMod) po
        (gThreadsInit pick (entrySetup mutexMod 0 [])))
      (tprogG (H := GMem pick) {} mutexMod) po (gThreadsInit pick (entrySetup mutexMod 0 [])))
    (hsrc : LlvmStopGraphs (llvmRC11Model RC11.rs20) RaceRule.none (fun _ : Event => (none : Option Empty))
      pick {} mutexMod po (entrySetup mutexMod 0 []) SrcFirst) :
    PostUB.Reports (ε := Outcome) .stop (llvmRC11 (O := Empty) RC11.rs20 (fun _ => none)).wholeModel
        (tprogG (H := GMem pick) {} mutexMod) po (gThreadsInit pick (entrySetup mutexMod 0 [])) ↔
      PostUB.Reports (ε := Outcome) .arb (llvmRC11 (O := Empty) RC11.rs20 (fun _ => none)).runModel
        (tprogG (H := GMem pick) {} mutexMod) po (gThreadsInit pick (entrySetup mutexMod 0 [])) :=
  llvm_reports_stop_whole_iff_logShape (Module.logOk_iff.mp hok)
    ((entrySetup_appends mutexMod 0 []).mono (by decide)) (llvmRC11_truncExact _)
    (Cat.readsEvents_init _ _ _) hcl
    (llvm_grpAcyclic_of_srcFirst pick {} mutexMod (llvmRC11_truncExact _) hsrc)

/-- **Under LangRef's race rule over SC, every run of `mutex_counter` that ends at its first fault
has a graph acyclic up to its writing accesses**, with no hypothesis on its graphs
(`llvmSCPoison_grpAcyclic`). -/
example (pick : Pick) {po : POrc} {setup : MG (GMem pick) CallTarget} :
    LlvmGrpAcyclic ((llvmSCModel (O := Empty)).raceVal RC11.rs20 poisonRead) (llvmRaceRule RC11.rs20)
      (fun _ : Event => (none : Option Empty)) pick {} mutexMod po setup :=
  llvmSCPoison_grpAcyclic pick {} mutexMod rs20_ok.back

/-! ### `byval` copies -/

/-- A one-byte read, as a `byval` copy reads its source (`byvalBytes`, `abiCheck`). -/
def byvalRd (b : BlockId) : BOp := .read .na 0 { blk := b, off := 0, size := 1 } [(.poison, none)]

/-- A one-byte write, as a `byval` copy writes its copy (`allocCopy`, `makeCopies`). -/
def byvalWr (b : BlockId) : BOp := .write .na 0 { blk := b, off := 0, size := 1 } [.poison] [0]

/-- **One `byval` copy has the shape** (`OpsShape`): its read, then its write. -/
theorem opsShape_byval1 : OpsShape [byvalRd 1, byvalWr 2] :=
  ⟨[byvalRd 1], [], [byvalWr 2], rfl, by decide, by decide, by decide⟩

/-- **The labels of two `byval` copies in one call fail the step shape** (`Lab.GrpReadsFirst`):
the first copy's write may leave the step before the second copy's read may enter it
(`not_grpReadsFirst_of_pos`). A call with two `byval` arguments no longer makes such a step: it
reads both sources before it writes either copy (`evalCallArgs`, `IR/Sem/Step.lean`). -/
theorem not_grpReadsFirst_byval2 :
    ¬ Lab.GrpReadsFirst (([byvalRd 1, byvalWr 2, byvalRd 3, byvalWr 4].flatMap BOp.accs).map
      bSC.alab) :=
  not_grpReadsFirst_of_pos (by decide) (i := 1) (j := 2) (by decide) (by decide) (by decide)

end Groups

end LLVM2Lean.Tests.IR.Concurrency.Bind.Whole
