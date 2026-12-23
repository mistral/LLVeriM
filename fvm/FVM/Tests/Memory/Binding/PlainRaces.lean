import FVM.Libraries.Memory.Binding.PlainRaces
import FVM.Tests.Memory.Binding.RaceVal
import FVM.Tests.Memory.WeakModels.Extension.JointUpd

/-!
# Tests of `FVM.Libraries.Memory.Binding.PlainRaces`: Theorem B on plain load buffering

**Plain load buffering, as logged** (`GL`): two threads, each reads a location plainly and then
writes the other plainly. Both reads race (with the other thread's write), so under the race rule
each names no source and reads `7` (the tests' stand-in for poison, `Lab.ReadsVal 7`). The rule
over coherence-only (through updates read in two parts, per event, on memories that start at `0`,
with no tearing among joint sources: `cohM`) accepts it through the cyclic revaluation `GC`, each
read reading the other thread's write (`gl_coh`). The logged graph meets (H1)–(H3) (`gl_plain`),
so Theorem B gives an acyclic accepted revaluation (`gl_acyclic`), and the rule over RC11 accepts
the log too (`gl_rc11`), though it rejects `GC` (`gc_not_rc11`). The same holds over the C++20
release sequence (`gl_acyclic20`). The label-only condition P0 holds as well (`gl_p0`), and so does
`Graph.RelAcq` (the initial writes release, no read is atomic), so the K1 form applies too. The
binding form is instantiated at the toy RC11 binding (an `example`). All of it holds again with
every source joint (`JointRel.any`) and no tearing in coherence (`cohMC`, `gl_cohC`,
`gl_acyclicC`).

Which hypotheses are needed (the counterexamples are elsewhere): (H1) is (`GLB`,
`FVM.Tests.Memory.WeakModels.Extension.JointUpd`), and so is (H2)'s no-update part (`GRmwS` there,
`GRmwSa`, `FVM.Tests.Memory.Binding.CohRC11.RmwSa`, CE-B1, `FVM.Tests.Memory.Binding.CohRC11.B1`).
The construction needs (H3) (`GSBf0`, `GSBf1`, `FVM.Tests.Memory.Binding.CohRC11.ALit`: the
sourceless choice is rejected), but on those logs an acyclic accepted revaluation still exists:
whether the theorem needs (H3) is open.
-/

open FVM.Memory.Binding FVM.Memory.WeakModels

open FVM.Concurrency.Check (holds_of_check)

namespace FVM.Tests.Memory.Binding.PlainRaces

open FVM.Concurrency Graph FVM.Tests.Concurrency.Model
  FVM.Tests.Memory.WeakModels
open FVM.Concurrency.Check
open FVM.Tests.Concurrency.Model.Extension.JointUpd (noGrp)
open _root_.FVM.Memory.Binding.RaceVal (racyRead_of_check racyOk_of_check)
open FVM.Tests.Memory.Binding (ToyRC11.B ToyRC11.Lg ToyRC11.Mode)

/-- Coherence-only through updates read in two parts, per event, on memories that start at `0`,
with no tearing among joint sources. -/
abbrev cohM : SplitModel Mo Nat Nat Empty :=
  (Coh.splitInitJ noGrp (fun _ => 0) (fun _ => 0) RC11.rs11 .event).withNoTearJ noGrp (fun _ => 0)

/-- Its RC11 variant. -/
abbrev rcM : SplitModel Mo Nat Nat Empty :=
  (RC11.splitInitJ noGrp (fun _ => 0) (fun _ => 0) RC11.rs11 .event).withNoTearJ noGrp (fun _ => 0)

/-- Races measured with RC11's happens-before, C++11 release sequence. -/
abbrev hbN (G : FVM.Tests.Concurrency.Model.Gr) : Rel := (RC11.hb RC11.rs11).den G

/-- The logged threads: each read reads `7`. -/
abbrev thrL : FVM.Tests.Concurrency.Model.Thr := [init 2, [.rd .na 0 7, .wr .na 1 1], [.rd .na 1 7, .wr .na 0 1]]
/-- Coherence: the initial writes first. -/
abbrev coL : List (Eid × Eid) := [(⟨0, 0⟩, ⟨2, 1⟩), (⟨0, 1⟩, ⟨1, 1⟩)]

/-- **The logged graph**: both reads sourceless. -/
abbrev GL : FVM.Tests.Concurrency.Model.Gr := mkG thrL [] coL

/-- **The cyclic revaluation**: each read reads the other thread's write. -/
abbrev GC : FVM.Tests.Concurrency.Model.Gr := mkG [init 2, [.rd .na 0 1, .wr .na 1 1], [.rd .na 1 1, .wr .na 0 1]]
  [(⟨1, 0⟩, ⟨2, 1⟩), (⟨2, 0⟩, ⟨1, 1⟩)] coL

/-! ## Helpers -/

theorem lab_mem {G : FVM.Tests.Concurrency.Model.Gr} {e : Eid} {l : FVM.Tests.Concurrency.Model.L} (h : G.lab e = some l) :
    ∃ ls ∈ G.thr, l ∈ ls := by
  simp only [Graph.lab, Option.bind_eq_some_iff] at h
  obtain ⟨ls, hls, hl⟩ := h
  exact ⟨ls, List.mem_of_getElem? hls, List.mem_of_getElem? hl⟩

/-- A property every label of the threads has, every label of the graph has. -/
theorem all_labs {G : FVM.Tests.Concurrency.Model.Gr} {p : FVM.Tests.Concurrency.Model.L → Bool} (h : G.thr.all (·.all p) = true) {e : Eid}
    {l : FVM.Tests.Concurrency.Model.L} (hl : G.lab e = some l) : p l = true := by
  obtain ⟨ls, hls, hl⟩ := lab_mem hl
  simp only [List.all_eq_true] at h
  exact h ls hls l hl

/-- With no groups no event belongs to an untorn access. -/
theorem aacc_noGrp (G : FVM.Tests.Concurrency.Model.Gr) (r : Eid) : G.aacc noGrp (fun _ => 0) r = none := by
  unfold Graph.aacc
  cases G.lab r with
  | none => rfl
  | some l =>
    simp only [Option.bind_some, Lab.aacc, Lab.agrp]
    split <;> cases l.mode? <;> rfl

/-- No tearing among joint sources holds trivially with no groups. -/
theorem noTearJ_noGrp (G : FVM.Tests.Concurrency.Model.Gr) : G.NoTearJ noGrp (fun _ => 0) := by
  intro r _ a _ _ ha
  rw [aacc_noGrp] at ha
  cases ha

/-! ## The logged graph: its racing reads, and the cyclic revaluation -/

theorem gl_wf : GL.Wf := wfB_iff.mp (by decide +kernel)
theorem gc_wf : GC.Wf := wfB_iff.mp (by decide +kernel)

theorem racy10 : GL.RacyRead (hbN GL) ⟨1, 0⟩ := racyRead_of_check (by decide +kernel)
  (by decide +kernel) (by decide +kernel)
theorem racy20 : GL.RacyRead (hbN GL) ⟨2, 0⟩ := racyRead_of_check (by decide +kernel)
  (by decide +kernel) (by decide +kernel)

/-- **Every racing read of the log names no source and reads `7`.** -/
theorem gl_racyOk : ∀ r, GL.RacyRead (hbN GL) r →
    GL.rf r = none ∧ ∃ l, GL.lab r = some l ∧ Lab.ReadsVal 7 l :=
  racyOk_of_check (okB := fun l => decide (l.rval? = some 7)) (fun _ => decide_eq_true_iff)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem gc_lab_off (e : Eid) (h1 : e ≠ ⟨1, 0⟩) (h2 : e ≠ ⟨2, 0⟩) : GC.lab e = GL.lab e := by
  obtain ⟨t, i⟩ := e
  match t, i with
  | 0, _ => rfl
  | 1, 0 => exact absurd rfl h1
  | 1, _ + 1 => rfl
  | 2, 0 => exact absurd rfl h2
  | 2, _ + 1 => rfl
  | _ + 3, _ => rfl

theorem gc_rf_off (e : Eid) (h1 : e ≠ ⟨1, 0⟩) (h2 : e ≠ ⟨2, 0⟩) : GC.rf e = GL.rf e := by
  simp [mkG, FVM.Concurrency.Graph.rfOf, h1, h2]

/-- **`GC` is a revaluation of the log's racing reads.** -/
theorem gc_reval : GL.RevalAt (GL.RacyRead (hbN GL)) GC := by
  refine ⟨rfl, fun e he => ?_, fun e => ?_⟩
  · have h1 : e ≠ ⟨1, 0⟩ := fun h => he (h ▸ racy10)
    have h2 : e ≠ ⟨2, 0⟩ := fun h => he (h ▸ racy20)
    exact gc_rf_off e h1 h2
  · by_cases h1 : e = ⟨1, 0⟩
    · subst h1; exact .inr ⟨racy10, 1, rfl⟩
    · by_cases h2 : e = ⟨2, 0⟩
      · subst h2; exact .inr ⟨racy20, 1, rfl⟩
      · exact .inl (gc_lab_off e h1 h2)

/-- **Coherence-only accepts the cyclic revaluation**: no sourceless read, no groups. -/
theorem gc_cons : cohM.cons GC := by
  refine SplitModel.withNoTearJ_cons_iff.mpr ⟨⟨⟨?_, ?_⟩, trivial⟩, noTearJ_noGrp GC⟩
  · exact cons_of_check (by decide +kernel) (by decide +kernel)
  · intro r x v hrf _ hv
    have hm : GC.mem r := by
      cases hl : GC.lab r with
      | none => simp [hl] at hv
      | some l => exact mem_of_lab hl
    have hr := (mem_events r).mpr hm
    have : ∀ e ∈ GC.events, GC.rf e = none → (GC.lab e).bind Lab.rval? = none := by
      decide +kernel
    rw [this r hr hrf] at hv
    cases hv

/-- **The rule over coherence-only accepts the log**, through the cyclic revaluation. -/
theorem gl_coh : GL.RaceValOk cohM.cons (hbN GL) (Lab.ReadsVal 7) :=
  ⟨gl_racyOk, GC, gc_wf, gc_reval, gc_cons⟩

/-! ## Theorem B applies -/

/-- **The log meets (H1)–(H3)**: no `po ∪ rf` cycle (it names no source), every read is plain, no
fence. -/
theorem gl_plain : GL.PlainRaces (hbN GL) where
  porf := holds_of_check (ax := .acyclic (RE.union RE.po RE.rf)) (by decide +kernel)
    (by decide +kernel)
  plain r hr := by
    obtain ⟨l, hl, hR⟩ := hr.1
    exact ⟨l, hl, by
      have := all_labs (G := GL)
        (p := fun l => !l.isR || (!l.md ModeClass.atomic && !l.md ModeClass.sc && !l.isU))
        (by decide +kernel) hl
      simpa [hR] using this⟩
  noFsc f _ _ := by
    rintro ⟨l, hl, hF⟩
    have := all_labs (G := GL) (p := fun l => !l.isF) (by decide +kernel) hl
    simp only [Bool.and_eq_true] at hF
    simp [hF.1] at this

/-- **Theorem B: the log has an acyclic accepted revaluation**, though the one `gl_coh` exhibits is
cyclic. -/
theorem gl_acyclic : GL.AcyclicReval cohM.cons (hbN GL) :=
  gl_coh.acyclicReval_of_plainRaces (.inr rfl) JointRel.updLocal_event gl_plain

/-- **So the rule over RC11 accepts the log too.** -/
theorem gl_rc11 : GL.RaceValOk rcM.cons (hbN GL) (Lab.ReadsVal 7) :=
  (raceValOk_iff_acyclic fun _ => Coh.splitInitJ_noTear_rc11_iff).mpr
    ⟨gl_racyOk, gl_acyclic⟩

/-- **The revaluation `gl_coh` exhibits is cyclic**: RC11 rejects it (`po ∪ rf` cycle
`r₁ po w₁ rf r₂ po w₂ rf r₁`). -/
theorem gc_not_rc11 : ¬ rcM.cons GC := fun h => by
  have hc := (Coh.splitInitJ_noTear_rc11_iff.mp h).2
  rw [Graph.den_porf_eq] at hc
  have s1 : GC.porf ⟨1, 0⟩ ⟨1, 1⟩ := .inl (.single (Graph.poStep_iff_union.mpr (.inl ⟨rfl, by decide, by decide⟩)))
  have s2 : GC.porf ⟨1, 1⟩ ⟨2, 0⟩ := .inr (by decide)
  have s3 : GC.porf ⟨2, 0⟩ ⟨2, 1⟩ := .inl (.single (Graph.poStep_iff_union.mpr (.inl ⟨rfl, by decide, by decide⟩)))
  have s4 : GC.porf ⟨2, 1⟩ ⟨1, 0⟩ := .inr (by decide)
  exact hc _ (.tail (.tail (.tail (.single s1) s2) s3) s4)

/-- **Every atomic write releases and every atomic read acquires** in the log (`Graph.RelAcq`):
its atomic events are the initial writes, which release. -/
theorem gl_relAcq : GL.RelAcq := fun e l hl hat => by
  have := all_labs (G := GL) (p := fun l => !l.md ModeClass.atomic ||
    ((!l.isW || l.md ModeClass.rel) && (!l.isR || l.md ModeClass.acq))) (by decide +kernel) hl
  simp only [hat, Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.or_eq_true,
    Bool.not_eq_true'] at this
  exact ⟨fun hw => this.1.resolve_left (by simp [hw]), fun hr => this.2.resolve_left (by simp [hr])⟩

/-- **The K1 form applies**: (H1) follows from the accepted revaluation. -/
example : GL.AcyclicReval cohM.cons (hbN GL) :=
  gl_coh.acyclicReval_of_relAcq (.inr rfl) JointRel.updLocal_event gl_relAcq gl_plain.plain
    gl_plain.noFsc

/-! ## Over the C++20 release sequence -/

/-- Coherence-only as `cohM`, over the C++20 release sequence. -/
abbrev cohM20 : SplitModel Mo Nat Nat Empty :=
  (Coh.splitInitJ noGrp (fun _ => 0) (fun _ => 0) RC11.rs20 .event).withNoTearJ noGrp (fun _ => 0)

/-- Races measured with RC11's happens-before over the C++20 release sequence. -/
abbrev hb20 (G : FVM.Tests.Concurrency.Model.Gr) : Rel := (RC11.hb RC11.rs20).den G

theorem racy10' : GL.RacyRead (hb20 GL) ⟨1, 0⟩ := racyRead_of_check (by decide +kernel)
  (by decide +kernel) (by decide +kernel)
theorem racy20' : GL.RacyRead (hb20 GL) ⟨2, 0⟩ := racyRead_of_check (by decide +kernel)
  (by decide +kernel) (by decide +kernel)

theorem gl_coh20 : GL.RaceValOk cohM20.cons (hb20 GL) (Lab.ReadsVal 7) := by
  refine ⟨racyOk_of_check (okB := fun l => decide (l.rval? = some 7))
    (fun _ => decide_eq_true_iff) (by decide +kernel) (by decide +kernel) (by decide +kernel),
    GC, gc_wf, ⟨rfl, fun e he => ?_, fun e => ?_⟩,
    SplitModel.withNoTearJ_cons_iff.mpr ⟨⟨⟨cons_of_check (by decide +kernel) (by decide +kernel),
      gc_cons.1.1.2⟩, trivial⟩, noTearJ_noGrp GC⟩⟩
  · exact gc_rf_off e (fun h => he (h ▸ racy10')) (fun h => he (h ▸ racy20'))
  · by_cases h1 : e = ⟨1, 0⟩
    · subst h1; exact .inr ⟨racy10', 1, rfl⟩
    · by_cases h2 : e = ⟨2, 0⟩
      · subst h2; exact .inr ⟨racy20', 1, rfl⟩
      · exact .inl (gc_lab_off e h1 h2)

theorem gl_plain20 : GL.PlainRaces (hb20 GL) where
  porf := gl_plain.porf
  plain r hr := by
    obtain ⟨l, hl, hR⟩ := hr.1
    exact ⟨l, hl, by
      have := all_labs (G := GL)
        (p := fun l => !l.isR || (!l.md ModeClass.atomic && !l.md ModeClass.sc && !l.isU))
        (by decide +kernel) hl
      simpa [hR] using this⟩
  noFsc f _ _ := by
    rintro ⟨l, hl, hF⟩
    have := all_labs (G := GL) (p := fun l => !l.isF) (by decide +kernel) hl
    simp only [Bool.and_eq_true] at hF
    simp [hF.1] at this

/-- **Theorem B over the C++20 release sequence.** -/
theorem gl_acyclic20 : GL.AcyclicReval cohM20.cons (hb20 GL) :=
  gl_coh20.acyclicReval_of_plainRaces (.inl rfl) JointRel.updLocal_event gl_plain20

/-! ## The binding form, at the toy RC11 binding -/

/-- **The binding form**, instantiated at the toy language bound to RC11 (C++11 release sequence),
per event: on a log meeting (H1)–(H3) the rules over RC11 and over coherence-only agree. -/
example (L : ToyRC11.Lg)
    (hB : ((ToyRC11.B RC11.rs11).graph L).PlainRaces
      ((RC11.hb RC11.rs11).den ((ToyRC11.B RC11.rs11).graph L))) :=
  Binding.raceVal_wcons_iff_of_plainRaces (ToyRC11.B RC11.rs11)
    (grp := fun _ : ToyRC11.Mode => (none : Option Nat)) (pos := fun _ => 0) (init := fun _ => 0)
    (ok := Lab.ReadsVal 7) (.inr rfl) JointRel.updLocal_event hB

/-! ## The label-only condition -/

/-- **P0 holds of the log**: no atomic read, no update, no SC fence. -/
theorem gl_p0 : GL.NoAtomicReads ∧ GL.NoScFence := by
  refine ⟨fun e l hl hR => ?_, fun e l hl hF => ?_⟩
  · have := all_labs (G := GL)
      (p := fun l => !l.isR || (!l.md ModeClass.atomic && !l.isU)) (by decide +kernel) hl
    simp only [hR, Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.not_eq_true'] at this
    exact this
  · have := all_labs (G := GL) (p := fun l => !l.isF || !l.md ModeClass.sc) (by decide +kernel) hl
    simpa [hF] using this

/-- C11's sequentially consistent modes are atomic. -/
theorem mo_sc_atomic : ∀ m : Mo, ModeClass.sc m = true → ModeClass.atomic m = true := by
  intro m; cases m <;> decide

/-- **Theorem B under P0.** -/
example : GL.AcyclicReval cohM.cons (hbN GL) :=
  gl_coh.acyclicReval_of_noAtomicReads (.inr rfl) mo_sc_atomic JointRel.updLocal_event gl_p0.1
    gl_p0.2

/-- **The per-access reading classifies the updates alike**, on a graph with no update. -/
example : (JointRel.acc noGrp (fun _ => 0) (fun _ => true) : JointRel Mo Nat Nat Empty).UpdLocal
    GL (GL.RacyRead (hbN GL)) :=
  JointRel.updLocal_acc (updMatesOff_of_noUpd fun _ l hl => by
    have := all_labs (G := GL) (p := fun l => !l.isU) (by decide +kernel) hl
    simpa using this)

/-! ## With no tearing in coherence and every source joint -/

/-- Coherence-only through updates with every source joint (`JointRel.any`), on memories that
start at `0`, with no tearing in coherence. -/
abbrev cohMC : SplitModel Mo Nat Nat Empty :=
  (Coh.splitInitJ noGrp (fun _ => 0) (fun _ => 0) RC11.rs11 .any).withNoTearC noGrp (fun _ => 0)

/-- Its RC11 variant. -/
abbrev rcMC : SplitModel Mo Nat Nat Empty :=
  (RC11.splitInitJ noGrp (fun _ => 0) (fun _ => 0) RC11.rs11 .any).withNoTearC noGrp (fun _ => 0)

/-- No tearing in coherence holds trivially with no groups. -/
theorem noTearC_noGrp (G : FVM.Tests.Concurrency.Model.Gr) : G.NoTearC noGrp (fun _ => 0) := by
  intro r _ a _ _ _ ha
  rw [aacc_noGrp] at ha
  cases ha

/-- **The rule over this coherence-only accepts the log**, through the cyclic revaluation. -/
theorem gl_cohC : GL.RaceValOk cohMC.cons (hbN GL) (Lab.ReadsVal 7) :=
  ⟨gl_racyOk, GC, gc_wf, gc_reval, SplitModel.withNoTearC_cons_iff.mpr
    ⟨⟨⟨cons_of_check (by decide +kernel) (by decide +kernel), gc_cons.1.1.2⟩, trivial⟩,
      noTearC_noGrp GC⟩⟩

/-- **Theorem B with no tearing in coherence**, every source joint classifying the updates alike
(`JointRel.updLocal_any`). -/
theorem gl_acyclicC : GL.AcyclicReval cohMC.cons (hbN GL) :=
  gl_cohC.acyclicReval_of_plainRaces_noTearC (.inr rfl) JointRel.updLocal_any gl_plain

/-- **So the rule over RC11 with them accepts the log too.** -/
example : GL.RaceValOk rcMC.cons (hbN GL) (Lab.ReadsVal 7) :=
  (raceValOk_iff_acyclic fun _ => Coh.splitInitJ_noTearC_rc11_iff).mpr ⟨gl_racyOk, gl_acyclicC⟩

/-- **The K1 form and the P0 form apply.** -/
example : GL.AcyclicReval cohMC.cons (hbN GL) :=
  gl_cohC.acyclicReval_of_relAcq_noTearC (.inr rfl) JointRel.updLocal_any gl_relAcq
    gl_plain.plain gl_plain.noFsc
example : GL.AcyclicReval cohMC.cons (hbN GL) :=
  gl_cohC.acyclicReval_of_noAtomicReads_noTearC (.inr rfl) mo_sc_atomic JointRel.updLocal_any
    gl_p0.1 gl_p0.2

/-- **The binding form with no tearing in coherence**, every source joint, at the toy RC11
binding. -/
example (L : ToyRC11.Lg)
    (hB : ((ToyRC11.B RC11.rs11).graph L).PlainRaces
      ((RC11.hb RC11.rs11).den ((ToyRC11.B RC11.rs11).graph L))) :=
  Binding.raceVal_wcons_iff_of_plainRaces_noTearC (ToyRC11.B RC11.rs11)
    (grp := fun _ : ToyRC11.Mode => (none : Option Nat)) (pos := fun _ => 0) (init := fun _ => 0)
    (J := .any) (ok := Lab.ReadsVal 7) (.inr rfl) JointRel.updLocal_any hB

end FVM.Tests.Memory.Binding.PlainRaces
