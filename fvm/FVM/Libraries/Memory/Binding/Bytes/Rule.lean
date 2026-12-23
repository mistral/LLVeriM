import FVM.Libraries.Memory.Binding.Bytes.Lawful
import FVM.Libraries.Memory.Binding.RaceVal
import FVM.Libraries.Memory.WeakModels.Extension.Coh
import FVM.Libraries.Memory.WeakModels.Extension.Fit

/-!
# The byte bindings under the race rule

A race rule that makes a racing read return a value of its own (the initial value, `ByteInit.v₀`)
is judged on the whole run: whether a read races can depend on a write that comes later in the
run. The bindings here are the byte bindings over the race rule's split model
(`SplitModel.raceVal`, `FVM.Libraries.Memory.Binding.RaceVal`): a racing read, measured with RC11's
happens-before over a release sequence `rs`, names no source and reads the initial value
(`Lab.ReadsVal v₀`, `initRead`), and the model accepts the well-formed graph with each racing read
given some value and some source (`Graph.RevalAt`).

* **The bindings** (`byteRule sm rs π obs`): the byte binding to the rule's model, with the rule
  (`RaceRule.raceVal`) as what a race does. Its graphs are the binding to the model's
  (`byteRule_graph`), and its whole-run judgement is `Binding.raceVal`'s (`byteRule_wcons`).
* **Lawful on whole runs** (`byteRule_lawfulW`) when the binding to the model is, for a model that
  reads only events (`ReadsEvents`): one-thread logs have no race (`raceFree_root`,
  `apartFree_root`), so the rule is the model there; the decoder's obligations hold for every
  model (its in-order part is trivial, `byteRule_choose_nonempty`).
* **A racing read** of a log consistent as a whole under the rule (`byteRule_racy`): it names no
  source and reads the initial value; **and nothing else** on a log with no race, mixed-size
  races included (`byteRule_wcons_iff`).
* **Mixed-size races are races**: two atomic bytes of accesses of different extents are apart
  (`ByteMode.apart_def`), so they race (`Graph.ApartRace`) and a read among them, or among the
  writes it may see, reads the initial value like any racing read (`Graph.RacyRead`).
* **With a condition on the whole run beside the rule** (`byteRuleW sm rs W π obs`,
  `SplitModel.withFin`): the whole-run judgement is the rule's and `W` of the log's graph
  (`byteRuleW_wcons`); lawful on whole runs when the binding to the model is and every well-formed
  one-thread graph the model accepts meets `W` (`byteRuleW_lawfulW`): a condition that reads
  whether an access races belongs here, beside the rule, and the model stays truncation-exact.
* **Over the index**: the rule's bindings are `byteBind ix (.rule rs)` and
  `byteBind ix (.ruleW rs W)` (`FVM.Libraries.Memory.Binding.Bytes.Req`), lawful on whole runs for a
  fit index (`byteBind_lawfulW`, through `byteModel_readsEvents`; for `ruleW`, when `W` meets
  `BRace.Ok`), coherence-only's included.

Not here: whether the rule and in-order runs agree on UB (the rule has no in-order counterpart).
-/

namespace FVM.Memory.Binding

open FVM FVM.Concurrency FVM.Memory.WeakModels
open ByteInit (v₀)

variable {Md Blk V E O : Type} [ModeClass Md] [DecidableEq Blk] [Inhabited Blk] [ByteInit V] [ByteInitAt Blk V]

/-- **The label of a racing read under the race rule**: it reads the initial value (in every
byte). -/
abbrev initRead : BLab Md Blk V O → Prop := Lab.ReadsVal v₀

/-- **The byte binding to `sm` under the race rule**: racing reads, measured with RC11's
happens-before over `rs`, read the initial value and name no source (`RaceRule.raceVal`); the
pool's own faults are of the kinds `π`. -/
abbrev byteRule (sm : SplitModel (ByteMode Md Blk) (ByteLoc Blk) V O)
    (rs : RE (ByteMode Md Blk) (ByteLoc Blk) V O) (π : PoolKinds) (obs : E → Option O) : Binding
    (BReq Md Blk V) Empty E (ByteMode Md Blk) (ByteLoc Blk) V O :=
  byteBinding (sm.raceVal rs initRead) (RaceRule.raceVal rs initRead) π obs

omit [Inhabited Blk] [ByteInit V] [ByteInitAt Blk V] in
/-- **No tearing among joint sources reads only events**: a model that reads only events does
with it. -/
theorem readsEvents_withNoTearJ {sm : SplitModel (ByteMode Md Blk) (ByteLoc Blk) V O}
    (h : ReadsEvents sm.cons) :
    ReadsEvents (sm.withNoTearJ ByteMode.group ByteMode.idx).cons := by
  intro G G' hl hr hc hm
  have h' := h G G' hl hr hc ⟨hm.1.1, hm.2⟩
  exact ⟨⟨h'.1, hm.1.2.of_lab_rf hl hr⟩, h'.2⟩

section
variable {sm : SplitModel (ByteMode Md Blk) (ByteLoc Blk) V O}
  {rs : RE (ByteMode Md Blk) (ByteLoc Blk) V O} {race : BRule Md Blk V O}
  {π : PoolKinds} {obs : E → Option O}

/-- The binding under the rule has the graphs of the binding to the model. -/
theorem byteRule_graph (L : BLog Md Blk V E) :
    (byteRule sm rs π obs).graph L = (byteBinding sm race π obs).graph L := rfl

/-- **Its whole-run judgement is `Binding.raceVal`'s** of the binding to the model. -/
theorem byteRule_wcons {L : BLog Md Blk V E} :
    (byteRule sm rs π obs).WCons L ↔ ((byteBinding sm race π obs).raceVal rs initRead).WCons L :=
  Iff.rfl

/-- **A racing read of a log consistent as a whole under the rule names no source and reads
the initial value.** -/
theorem byteRule_racy {L : BLog Md Blk V E} (h : (byteRule sm rs π obs).WCons L) {r : Eid}
    (hr : ((byteRule sm rs π obs).graph L).RacyRead
      ((RC11.hb rs).den ((byteRule sm rs π obs).graph L)) r) :
    ((byteRule sm rs π obs).graph L).rf r = none ∧
      ∃ l, ((byteRule sm rs π obs).graph L).lab r = some l ∧ l.rval? = some v₀ :=
  Binding.WCons.racy_ok (b := byteBinding sm RaceRule.none π obs) h hr

/-- **On a log with no race and no mixed-size race the rule is the model**, for a model that reads
only events: two atomic bytes of accesses of different extents race apart (`ByteMode.apart_def`,
`Graph.ApartRace`). -/
theorem byteRule_wcons_iff (hext : ReadsEvents sm.cons) {L : BLog Md Blk V E}
    (hfree : ((byteBinding sm race π obs).graph L).RaceFree rs)
    (hap : ((byteBinding sm race π obs).graph L).ApartFree
      ((RC11.hb rs).den ((byteBinding sm race π obs).graph L))) :
    (byteRule sm rs π obs).WCons L ↔ (byteBinding sm race π obs).WCons L :=
  Binding.raceVal_wcons_iff (b := byteBinding sm race π obs) hext hfree hap

/-- The events of a main-thread log of accesses are all in thread `0`. -/
theorem tid_root (as : List (BAcc Md Blk V)) (e : Eid)
    (he : ((byteBinding sm race π obs).graph (tagAccs .root as : BLog Md Blk V E)).mem e) :
    e.tid = 0 := by
  obtain ⟨l, hl⟩ := Option.isSome_iff_exists.mp he
  rw [lab_graph_root] at hl
  split at hl
  · assumption
  · cases hl

/-- **A main-thread log of accesses is race-free**: its events are all in thread `0`. -/
theorem raceFree_root (as : List (BAcc Md Blk V)) :
    ((byteBinding sm race π obs).graph (tagAccs .root as : BLog Md Blk V E)).RaceFree rs :=
  Graph.RaceFree.of_oneThread rs (tid_root as)

/-- **Nor has it a mixed-size race** (`Graph.ApartRace`). -/
theorem apartFree_root (as : List (BAcc Md Blk V)) :
    ((byteBinding sm race π obs).graph (tagAccs .root as : BLog Md Blk V E)).ApartFree
      ((RC11.hb rs).den ((byteBinding sm race π obs).graph (tagAccs .root as : BLog Md Blk V E))) :=
  Graph.ApartFree.of_oneThread rs (tid_root as)

/-- **The decoder under the rule is nonempty**: its in-order part is trivial, so every group of
byte events that extends the log's graph well-formedly keeps it `pre`-consistent. -/
theorem byteRule_choose_nonempty (H : BLog Md Blk V E) (m : Unit)
    (hG : (byteRule sm rs π obs).GReaches H m) (t : Tid) {β : Type} (q : BReq Md Blk V β)
    (hP : (byteRule sm rs π obs).Pre H) (hJ : (byteRule sm rs π obs).NotJoined H t) :
    ∃ c, (byteRule sm rs π obs).choose H t q c :=
  byte_choose_nonempty (fun _ _ _ hE hw _ hl =>
    ⟨(hE.preserve (P := fun _ => True) (fun _ _ _ _ _ _ _ _ => trivial) hw trivial hl).1,
      trivial⟩) H m hG t q hP hJ

/-- **The byte binding under the rule is lawful on whole runs** when the binding to the model is,
for a model that reads only events: one-thread logs have no race, so the rule is the model there;
the decoder's obligations hold for every model. -/
theorem byteRule_lawfulW (hB : (byteBinding sm race π obs).LawfulW) (hext : ReadsEvents sm.cons) :
    (byteRule sm rs π obs).LawfulW where
  one_thread tr :=
    (hB.one_thread tr).trans <| exists_congr fun _ => exists_congr fun H =>
      and_congr_right fun hg => by
        obtain ⟨as, rfl⟩ := grun_shape hg
        simp only [List.nil_append]
        exact (byteRule_wcons_iff hext (raceFree_root as) (apartFree_root as)).symm
  one_thread_err _ _ _ e := e.elim
  err_indep H m _ _ _ q c c' e := err_indep H m q c c' e
  choose_sound H m _ t _ q c v m' _ hc hr := choose_sound H m t q c v m' hc hr
  choose_nonempty H m hG t _ q hP hJ := byteRule_choose_nonempty H m hG t q hP hJ
  lab_faithful := lab_faithful'
  choose_onto H m hG t _ q v _ hX := byte_choose_onto H m hG t q v hX

/-! ## The race rule with a condition on the whole run -/

/-- **The byte binding to `sm` under the race rule, with the condition `W` on the whole run**
(`SplitModel.withFin`): the rule's binding (`byteRule`) whose whole-run judgement also asks `W` of
the log's graph. -/
abbrev byteRuleW (sm : SplitModel (ByteMode Md Blk) (ByteLoc Blk) V O)
    (rs : RE (ByteMode Md Blk) (ByteLoc Blk) V O)
    (W : Graph (ByteMode Md Blk) (ByteLoc Blk) V O → Prop) (π : PoolKinds) (obs : E → Option O) :
    Binding (BReq Md Blk V) Empty E (ByteMode Md Blk) (ByteLoc Blk) V O :=
  byteBinding ((sm.raceVal rs initRead).withFin W) (RaceRule.raceVal rs initRead) π obs

variable {W : Graph (ByteMode Md Blk) (ByteLoc Blk) V O → Prop}

/-- **Its whole-run judgement is the rule's, and `W` of the log's graph.** -/
theorem byteRuleW_wcons {L : BLog Md Blk V E} :
    (byteRuleW sm rs W π obs).WCons L ↔
      (byteRule sm rs π obs).WCons L ∧ W ((byteRule sm rs π obs).graph L) :=
  ⟨fun ⟨hW, hp, hf, hw⟩ => ⟨⟨hW, hp, hf⟩, hw⟩, fun ⟨⟨hW, hp, hf⟩, hw⟩ => ⟨hW, hp, hf, hw⟩⟩

/-- **Its decoder is nonempty**: its in-order part is the rule's, trivial. -/
theorem byteRuleW_choose_nonempty (H : BLog Md Blk V E) (m : Unit)
    (hG : (byteRuleW sm rs W π obs).GReaches H m) (t : Tid) {β : Type} (q : BReq Md Blk V β)
    (hP : (byteRuleW sm rs W π obs).Pre H) (hJ : (byteRuleW sm rs W π obs).NotJoined H t) :
    ∃ c, (byteRuleW sm rs W π obs).choose H t q c :=
  byte_choose_nonempty (fun _ _ _ hE hw _ hl =>
    ⟨(hE.preserve (P := fun _ => True) (fun _ _ _ _ _ _ _ _ => trivial) hw trivial hl).1,
      trivial⟩) H m hG t q hP hJ

/-- **The byte binding under the rule with a condition on the whole run is lawful on whole runs**
when the binding to the model is, for a model that reads only events, and a condition that every
well-formed one-thread graph the model accepts meets: a one-thread log has no race, so the rule is
the model there, and the condition holds of it. -/
theorem byteRuleW_lawfulW (hB : (byteBinding sm race π obs).LawfulW) (hext : ReadsEvents sm.cons)
    (hW : ∀ (t : Nat) (G : Graph (ByteMode Md Blk) (ByteLoc Blk) V O),
      (∀ e, G.mem e → e.tid = t) → G.Wf → sm.cons G → W G) :
    (byteRuleW sm rs W π obs).LawfulW where
  one_thread tr :=
    (hB.one_thread tr).trans <| exists_congr fun _ => exists_congr fun H =>
      and_congr_right fun hg => by
        obtain ⟨as, rfl⟩ := grun_shape hg
        simp only [List.nil_append]
        rw [byteRuleW_wcons, byteRule_wcons_iff hext (raceFree_root as) (apartFree_root as)]
        exact ⟨fun h => ⟨h, hW 0 _ (tid_root as) h.1 h.2⟩, fun h => h.1⟩
  one_thread_err _ _ _ e := e.elim
  err_indep H m _ _ _ q c c' e := err_indep H m q c c' e
  choose_sound H m _ t _ q c v m' _ hc hr := choose_sound H m t q c v m' hc hr
  choose_nonempty H m hG t _ q hP hJ := byteRuleW_choose_nonempty H m hG t q hP hJ
  lab_faithful := lab_faithful'
  choose_onto H m hG t _ q v _ hX := byte_choose_onto H m hG t q v hX

end

/-! ## Over the index -/

omit [Inhabited Blk] [ByteInit V] in
/-- **The model of an index reads only events**, unless its tearing rule is `nt`: SC, RC11 and
coherence-only with either update atomicity are cat models (`Cat.readsEvents_init`), and no tearing
among joint sources or in coherence reads only events (`readsEvents_withNoTearJ`,
`SplitModel.readsEvents_withNoTearC`). -/
theorem byteModel_readsEvents {ix : BIx Md Blk V O} (h : ix.tear ≠ .nt) :
    ReadsEvents (byteModel ix).cons := by
  obtain ⟨b, u, t⟩ := ix
  have hc : ReadsEvents (byteCore b u).cons := by
    cases b <;> cases u <;> exact Cat.readsEvents_init _ _ _
  cases t
  · exact hc
  · exact absurd rfl h
  · exact readsEvents_withNoTearJ hc
  · exact SplitModel.readsEvents_withNoTearC hc

/-- **The byte binding of a fit index is lawful on whole runs**, whatever a race does: under the
model (`byteModel_okW`), under the race rule (`byteRule_lawfulW`), and under the rule with a
condition on the whole run that every well-formed one-thread graph the model accepts meets
(`BRace.Ok`, `byteRuleW_lawfulW`); coherence-only's included, which is not truncation-exact. -/
theorem byteBind_lawfulW {ix : BIx Md Blk V O} (h : ix.Ok) (race : BRace Md Blk V O)
    {π : PoolKinds} (obs : E → Option O) (hr : race.Ok (byteModel ix) := by exact trivial) :
    (byteBind ix race π obs).LawfulW := by
  cases race with
  | model => exact (byteModel_okW h).lawfulW
  | rule rs =>
    exact byteRule_lawfulW (byteModel_okW h (race := RaceRule.none) (obs := obs)).lawfulW
      (byteModel_readsEvents h.tear)
  | ruleW rs W =>
    exact byteRuleW_lawfulW (byteModel_okW h (race := RaceRule.none) (obs := obs)).lawfulW
      (byteModel_readsEvents h.tear) hr

end FVM.Memory.Binding
