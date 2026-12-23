import LLVM2Lean.IR.Concurrency.Bind.Lawful
import FVM.Libraries.Memory.Binding.Bytes.Rule
import FVM.Libraries.Memory.Binding.CohFrag
import FVM.Core.Choice.Partial
import FVM.Libraries.Concurrency.Pool.Replay
import FVM.Libraries.Memory.WeakModels.Extension.Update

/-!
# The LLVM bindings under LangRef's race rule

(docs: memory model and atomic orderings, "A racing read is poison")

LangRef (`c46feed:4155-4162`) makes a read that races return `undef` in each byte, which LLVM2Lean
models as poison. Whether a read races can depend on a write
logged after it, so the rule judges whole runs (`Binding.wholeModel`). The rule over a model is
`SplitModel.raceVal` (`FVM/Libraries/Memory/Binding/RaceVal.lean`): a racing read, measured with
RC11's happens-before over a release sequence `rs`, names no source and reads poison
(`Lab.ReadsVal Byte.poison`, `poisonRead`), and the model accepts the graph once each racing read
is given some value and source.

* **The bindings** (`llvmPoison sm rs obs`; `llvmSCPoison`, `llvmRC11Poison`): the LLVM binding
  (`llvmBinding`, its requests, guessing memory and sequential memory) to the model under the rule,
  race rule `llvmRaceRule rs`. Their whole-run judgement is `Binding.raceVal`'s of the binding to
  the model (`llvmPoison_wcons`). Only the decoder differs: it keeps the log `pre`-consistent under
  the rule, whose in-order part is trivial (the rule is all whole-run), so it offers every choice
  that keeps the log's graph well formed; `Binding.raceVal` would keep the decoder of the model,
  which needs the log `pre`-consistent under the model, which a log under the rule need not be
  (a racing read of a value no write wrote).
* **Lawful on whole runs** (`llvmPoison_lawfulW`, from the model's binding lawful on whole runs):
  one-thread agreement holds because a one-thread log has no race, mixed-size or not
  (`Graph.RaceFree.of_oneThread`, `Graph.ApartFree.of_oneThread`), so the rule is the model there
  (`Binding.raceVal_wcons_iff`);
  the decoder's obligations hold for every model (`llvm_choose_onto`, over one key per atomic
  request, the admissibility the bindings share with `llvmBinding`; `llvm_choose_nonempty` with
  well-formedness alone). `llvmSCPoison_lawfulW`, `llvmRC11Poison_lawfulW`.
* **What the rule gives** (`llvmPoison_racy`): in a log consistent as a whole, every racing read
  names no source and reads poison; **and nothing else** on a log with no race, mixed-size races
  included, whose judgement is the model's (`llvmPoison_wcons_iff`).
* **Mixed-size races are races** (`LangRef c46feed:4138-4146`: two overlapping accesses that do
  not access the exact same bytes race, atomic or not): two byte events at one cell whose
  accesses have different extents have apart modes (`ByteMode.apart_eq`), so they race apart
  (`Graph.ApartRace`) and a read among them, or among the writes it may see, reads poison like
  any racing read (`Graph.RacyRead`; `LLVM2Lean/Tests/IR/Concurrency/Bind/Poison.lean`, `mixed_racy`).

* **Without tearing among joint sources** (`llvmSCPoisonNT'`, `llvmRC11PoisonNT'`): the rule over
  the models of `Bind/Lawful.lean` without tearing among joint sources (`llvmSCModelNT'`), lawful
  on whole runs as the others (`llvmSCPoisonNT'_lawfulW`, `llvmRC11PoisonNT'_lawfulW`): no
  tearing reads only labels and reads-from (`readsEvents_withNoTearJ`). A read among a
  mixed-size pair reads poison by the rule, which is LangRef's `undef`; a read among atomic
  writes of its extent does not tear.
* **With update atomicity among joint sources** (`llvmSCPoisonJ`, `llvmRC11PoisonJ`, and their
  forms without tearing among joint sources): the rule over the models of `Bind/Lawful.lean` whose
  updates are atomic towards an atomic source of their extent only, lawful on whole runs as the
  others (`llvmSCPoisonJ_lawfulW`, `llvmRC11PoisonJ_lawfulW`).
* **LLVM's default** (`llvmDefault`, `Bind/Req.lean`): the rule over coherence-only with `rs20`,
  every update atomic towards the write it reads and no tearing in coherence, with updates that
  read no write seeing their predecessors on the whole run (`LlvmUpdNoneOk`, beside the rule,
  `byteRuleW`). Its decoder is nonempty (`llvmDefault_choose_nonempty`); its index is fit
  (`llvmDefaultIx_ok`: every source joint is bounded), so its model has the obligations on whole
  runs (`llvmDefault_okW`), and a one-thread graph its model accepts meets the condition
  (`llvmDefault_raceOk`), so it is lawful on whole runs (`llvmDefault_lawfulW`); neither its model
  nor its model under the rule is truncation-exact (`llvmDefaultRC11Model_truncExact` says what
  is).
* **The default and its RC11 variant agree per log** (`llvmDefault_wcons_iff_rc11`): on every log
  whose graph has an acyclic revaluation the default's model accepts (`LlvmAcyclicReval`, over
  `Binding.AcyclicReval`), the rule over coherence-only and the rule over RC11 judge it alike
  (`Binding.raceVal_wcons_iff_of_acyclic`), as RC11 is coherence-only plus no-thin-air
  (`llvmDefaultRC11Model_cons_iff`), and both ask `LlvmUpdNoneOk` of the same graph. Not on every log, and on paper not on what every program
  reports either (CE-B1, `FVM/Tests/Memory/Binding/CohRC11.lean`, which checks its graphs;
  the step from the program's runs to them is not formalised). Theorem B gives the hypothesis on a
  log with plain races, or under P0, and a module form over a named hypothesis on the accepted
  judged logs (`Bind/PlainRaces.lean`); no decidable check on a module is provided.
* **Over the index**: the rule's bindings are `llvmBind ix (.rule rs)` and, with a condition on
  the whole run, `llvmBind ix (.ruleW rs W)` (`Bind/Req.lean`), lawful on whole runs for every fit
  index (`llvmBind_lawfulW`, with the model's reading of a race too; for `ruleW`, when every
  well-formed one-thread graph the model accepts meets `W`, `BRace.Ok`); the named bindings'
  theorems are its instances.

Not here: whether the rule and in-order runs agree on UB (`Bind/Whole.lean` relates the two
judgements for the bindings without the rule; the rule has no in-order counterpart).

The definitions and proofs are the byte binding's under the race rule
(`FVM/Libraries/Memory/Binding/Bytes/Rule.lean`: `byteRule`, `initRead`), with poison as the initial
value; this module states them at LLVM's bindings and its default.
-/

namespace LLVM2Lean.IR

open LLVM2Lean FVM FVM.Concurrency FVM.Memory.Binding FVM.Memory.WeakModels FVM.Memory.Races

/-! The byte binding's declarations under LLVM's names (the same constants). -/

export FVM.Memory.Binding (
  apartFree_root raceFree_root readsEvents_withNoTearJ tid_root)

variable {E O : Type}

/-- **The label of a racing read under LangRef's rule**: a byte label that reads poison (`v₀`). -/
abbrev poisonRead : BLab O → Prop := initRead

/-- **The LLVM binding to `sm` under LangRef's race rule**: racing reads, measured with RC11's
happens-before over `rs`, read poison and name no source; race rule `llvmRaceRule rs`; the pool's
own faults of the launch's kinds (`launchKinds`), as `llvmBinding`'s. -/
abbrev llvmPoison (sm : SplitModel ByteMode ByteLoc Byte O) (rs : RE ByteMode ByteLoc Byte O)
    (obs : E → Option O) : Binding BReq Empty E ByteMode ByteLoc Byte O :=
  byteRule sm rs launchKinds obs

/-- **The LLVM binding to SC under LangRef's race rule**, races measured with RC11's happens-before
over `rs`. -/
abbrev llvmSCPoison (rs : RE ByteMode ByteLoc Byte O) (obs : E → Option O) :
    Binding BReq Empty E ByteMode ByteLoc Byte O :=
  llvmBind BIx.sc (.rule rs) obs

/-- **The LLVM binding to RC11 over `rs` under LangRef's race rule.** -/
abbrev llvmRC11Poison (rs : RE ByteMode ByteLoc Byte O) (obs : E → Option O) :
    Binding BReq Empty E ByteMode ByteLoc Byte O :=
  llvmBind (BIx.rc11 rs) (.rule rs) obs

/-- **The LLVM binding to SC without tearing among joint sources, under LangRef's race rule**
(`llvmSCModelNT'`). -/
abbrev llvmSCPoisonNT' (rs : RE ByteMode ByteLoc Byte O) (obs : E → Option O) :
    Binding BReq Empty E ByteMode ByteLoc Byte O :=
  llvmBind { base := .sc, upd := .all, tear := .ntj } (.rule rs) obs

/-- **The LLVM binding to RC11 over `rs` without tearing among joint sources, under LangRef's race
rule.** -/
abbrev llvmRC11PoisonNT' (rs : RE ByteMode ByteLoc Byte O) (obs : E → Option O) :
    Binding BReq Empty E ByteMode ByteLoc Byte O :=
  llvmBind { base := .rc11 rs, upd := .all, tear := .ntj } (.rule rs) obs

/-- **The LLVM binding to SC with update atomicity among joint sources, under LangRef's race
rule** (`llvmSCModelJ`). -/
abbrev llvmSCPoisonJ (rs : RE ByteMode ByteLoc Byte O) (obs : E → Option O) :
    Binding BReq Empty E ByteMode ByteLoc Byte O :=
  llvmBind { base := .sc, upd := .joint .event, tear := .torn } (.rule rs) obs

/-- **The LLVM binding to RC11 over `rs` with update atomicity among joint sources, under LangRef's
race rule.** -/
abbrev llvmRC11PoisonJ (rs : RE ByteMode ByteLoc Byte O) (obs : E → Option O) :
    Binding BReq Empty E ByteMode ByteLoc Byte O :=
  llvmBind { base := .rc11 rs, upd := .joint .event, tear := .torn } (.rule rs) obs

/-- **The LLVM binding to SC with update atomicity and no tearing among joint sources, under
LangRef's race rule.** -/
abbrev llvmSCPoisonJNT' (rs : RE ByteMode ByteLoc Byte O) (obs : E → Option O) :
    Binding BReq Empty E ByteMode ByteLoc Byte O :=
  llvmBind { base := .sc, upd := .joint .event, tear := .ntj } (.rule rs) obs

/-- **The LLVM binding to RC11 over `rs` with update atomicity and no tearing among joint sources,
under LangRef's race rule.** -/
abbrev llvmRC11PoisonJNT' (rs : RE ByteMode ByteLoc Byte O) (obs : E → Option O) :
    Binding BReq Empty E ByteMode ByteLoc Byte O :=
  llvmBind { base := .rc11 rs, upd := .joint .event, tear := .ntj } (.rule rs) obs

section
variable {sm : SplitModel ByteMode ByteLoc Byte O} {rs : RE ByteMode ByteLoc Byte O}
  {race : LlvmRule O} {obs : E → Option O}

/-- The binding under the rule has the graphs of the binding to the model. -/
theorem llvmPoison_graph (L : BLog E) :
    (llvmPoison sm rs obs).graph L = (llvmBinding sm race obs).graph L :=
  rfl

/-- **Its whole-run judgement is `Binding.raceVal`'s** of the binding to the model. -/
theorem llvmPoison_wcons {L : BLog E} :
    (llvmPoison sm rs obs).WCons L ↔ ((llvmBinding sm race obs).raceVal rs poisonRead).WCons L :=
  Iff.rfl

/-- **A racing read of a log consistent as a whole under the rule names no source and reads
poison.** -/
theorem llvmPoison_racy {L : BLog E} (h : (llvmPoison sm rs obs).WCons L) {r : Eid}
    (hr : ((llvmPoison sm rs obs).graph L).RacyRead
      ((RC11.hb rs).den ((llvmPoison sm rs obs).graph L)) r) :
    ((llvmPoison sm rs obs).graph L).rf r = none ∧
      ∃ l, ((llvmPoison sm rs obs).graph L).lab r = some l ∧ l.rval? = some Byte.poison :=
  byteRule_racy h hr

/-- **On a log with no race and no mixed-size race the rule is the model**, for a model that reads
only events: two atomic bytes of accesses of different extents race apart (`ByteMode.apart_eq`,
`Graph.ApartRace`). -/
theorem llvmPoison_wcons_iff (hext : ReadsEvents sm.cons) {L : BLog E}
    (hfree : ((llvmBinding sm race obs).graph L).RaceFree rs)
    (hap : ((llvmBinding sm race obs).graph L).ApartFree
      ((RC11.hb rs).den ((llvmBinding sm race obs).graph L))) :
    (llvmPoison sm rs obs).WCons L ↔ (llvmBinding sm race obs).WCons L :=
  byteRule_wcons_iff hext hfree hap

/-- **The decoder under the rule is nonempty**: its in-order part is trivial, so every group of
byte events that extends the log's graph well-formedly keeps it `pre`-consistent. -/
theorem llvmPoison_choose_nonempty (H : BLog E) (m : Unit)
    (hG : (llvmPoison sm rs obs).GReaches H m) (t : Tid) {β : Type} (q : BReq β)
    (hP : (llvmPoison sm rs obs).Pre H) (hJ : (llvmPoison sm rs obs).NotJoined H t) :
    ∃ c, (llvmPoison sm rs obs).choose H t q c :=
  byteRule_choose_nonempty H m hG t q hP hJ

/-- **The LLVM binding under the rule is lawful on whole runs** when the binding to the model is,
for a model that reads only events: one-thread logs have no race, so the rule is the model there;
the decoder's obligations hold for every model. -/
theorem llvmPoison_lawfulW (hB : (llvmBinding sm race obs).LawfulW) (hext : ReadsEvents sm.cons) :
    (llvmPoison sm rs obs).LawfulW :=
  byteRule_lawfulW hB hext

end

/-! ## Over the index -/

/-- **The model of an index reads only events**, unless its tearing rule is `nt` (no tearing among
untorn sources): SC and RC11 with either update atomicity are cat models (`Cat.readsEvents_init`),
and no tearing among joint sources reads only events (`readsEvents_withNoTearJ`). -/
theorem llvmModel_readsEvents {ix : LlvmIx O} (h : ix.tear ≠ .nt) :
    ReadsEvents (llvmModel ix).cons :=
  byteModel_readsEvents h

/-- **The LLVM binding of a fit index is lawful on whole runs**, whatever a race does: under the
model (`llvmModel_okW`), under LangRef's race rule (`llvmPoison_lawfulW`), and under the rule with
a condition on the whole run that every well-formed one-thread graph the model accepts meets
(`BRace.Ok`, `byteRuleW_lawfulW`). -/
theorem llvmBind_lawfulW {ix : LlvmIx O} (h : ix.Ok) (race : LlvmRace O) (obs : E → Option O)
    (hr : BRace.Ok race (llvmModel ix) := by exact trivial) :
    (llvmBind ix race obs).LawfulW :=
  byteBind_lawfulW h race obs hr

/-- **The LLVM binding to SC under the rule is lawful on whole runs.** -/
theorem llvmSCPoison_lawfulW (rs : RE ByteMode ByteLoc Byte O) (obs : E → Option O) :
    (llvmSCPoison rs obs).LawfulW :=
  llvmBind_lawfulW (ix := BIx.sc) BIx.sc_ok (.rule rs) obs

/-- **So is the LLVM binding to RC11 under the rule**, for a release sequence that only loops at a
sink of program order (`RC11.rs11_loops`, `RC11.rs20_loops`). -/
theorem llvmRC11Poison_lawfulW {rs : RE ByteMode ByteLoc Byte O} (hrs : RC11.RsLoops rs)
    (obs : E → Option O) : (llvmRC11Poison rs obs).LawfulW :=
  llvmBind_lawfulW (ix := BIx.rc11 rs) (BIx.rc11_ok hrs) (.rule rs) obs

/-- **The LLVM binding to SC without tearing among joint sources, under the rule, is lawful on
whole runs.** -/
theorem llvmSCPoisonNT'_lawfulW (rs : RE ByteMode ByteLoc Byte O) (obs : E → Option O) :
    (llvmSCPoisonNT' rs obs).LawfulW :=
  llvmBind_lawfulW (ix := { base := .sc, upd := .all, tear := .ntj })
    { base := trivial, upd := trivial, tear := LlvmTear.ntj_ne } (.rule rs) obs

/-- **So is the RC11 one**, for a release sequence that only loops at a sink of program order. -/
theorem llvmRC11PoisonNT'_lawfulW {rs : RE ByteMode ByteLoc Byte O} (hrs : RC11.RsLoops rs)
    (obs : E → Option O) : (llvmRC11PoisonNT' rs obs).LawfulW :=
  llvmBind_lawfulW (ix := { base := .rc11 rs, upd := .all, tear := .ntj })
    { base := hrs, upd := trivial, tear := LlvmTear.ntj_ne } (.rule rs) obs

/-- **The LLVM bindings with update atomicity among joint sources, under the rule, are lawful on
whole runs**: to SC, -/
theorem llvmSCPoisonJ_lawfulW (rs : RE ByteMode ByteLoc Byte O) (obs : E → Option O) :
    (llvmSCPoisonJ rs obs).LawfulW :=
  llvmBind_lawfulW (ix := { base := .sc, upd := .joint .event, tear := .torn })
    { base := trivial, upd := JointRel.event_bounded, tear := LlvmTear.torn_ne } (.rule rs) obs

/-- and to RC11, for a release sequence that only loops at a sink of program order. -/
theorem llvmRC11PoisonJ_lawfulW {rs : RE ByteMode ByteLoc Byte O} (hrs : RC11.RsLoops rs)
    (obs : E → Option O) : (llvmRC11PoisonJ rs obs).LawfulW :=
  llvmBind_lawfulW (ix := { base := .rc11 rs, upd := .joint .event, tear := .torn })
    { base := hrs, upd := JointRel.event_bounded, tear := LlvmTear.torn_ne } (.rule rs) obs

/-! ## LLVM's default -/

/-- **The default binding is the LLVM binding to the split model it judges with**
(`llvmDefaultRule`, `Bind/Req.lean`). -/
theorem llvmDefault_binding (obs : E → Option O) :
    llvmBinding (llvmDefaultRule (O := O)) (llvmRaceRule RC11.rs20) obs = llvmDefault obs :=
  rfl

/-- **The default's whole-run judgement**: the race rule's over the default's model
(`llvmPoison`), and `LlvmUpdNoneOk` of the log's graph (`byteRuleW_wcons`). -/
theorem llvmDefault_wcons {obs : E → Option O} {L : BLog E} :
    (llvmDefault obs).WCons L ↔
      (llvmPoison llvmDefaultModel RC11.rs20 obs).WCons L ∧
        LlvmUpdNoneOk ((llvmDefault obs).graph L) :=
  byteRuleW_wcons

/-- **The default's index is fit** (`LlvmIx.Ok`): the release sequence `rs20` loops only at a sink
(`RC11.rs20_loops`), every source joint is bounded (`JointRel.any_bounded`), and no tearing in
coherence is not no tearing among untorn sources. -/
theorem llvmDefaultIx_ok : (llvmDefaultIx (O := O)).Ok :=
  { base := RC11.rs20_loops, upd := JointRel.any_bounded, tear := LlvmTear.ntc_ne }

/-- **The default's model has the obligations on whole runs** (`llvmModel_okW`): its decoder is
nonempty and one-thread agreement holds, whatever the race rule. -/
theorem llvmDefault_okW {race : LlvmRule O} {obs : E → Option O} :
    LlvmOkW (llvmDefaultModel (O := O)) race obs :=
  llvmModel_okW llvmDefaultIx_ok

/-- **Every well-formed one-thread graph the default's model accepts meets `LlvmUpdNoneOk`**
(`BRace.Ok`): coherence-only through updates read in two parts has no `po ; com` two-cycle
(`Coh.noPoComJ`), so on one thread an update that reads no write is first in coherence and the
condition asks nothing (`Graph.UpdNoneOk.of_oneThread`). -/
theorem llvmDefault_raceOk : BRace.Ok (llvmDefaultRace (O := O)) (llvmModel llvmDefaultIx) :=
  fun _ _ ht hW hc =>
    Graph.UpdNoneOk.of_oneThread hW (Coh.noPoComJ hW (SplitModel.withNoTearC_cons_iff.mp hc).1.1.1)
      ht

/-- **The model of the default's RC11 variant is truncation-exact** (`llvmModel_truncExact`). The
default's model is not: coherence-only admits load buffering
(`FVM/Tests/Memory/WeakModels/Coh.lean`). And the race rule over either (`SplitModel.raceVal`) is
not, for two reasons. Its in-order part is trivial, so it does not keep `po ∪ rf` acyclic in order;
a porf-acyclic in-order part would fix that, for the RC11 variant only. Its whole-run part, the
rule, is not closed under closed prefixes, even on acyclic graphs: a read that races only with
another thread's write reads poison with no source, and in the closed prefix without that write it
does not race, so the model judges it as it is and rejects it when a write happens before it
(`T1 = [x := 1; ld x]`, `T2 = [x := 2]`, all plain). So no split model whose whole-run part is
closed under closed prefixes accepts the graphs the rule accepts, and the bridge from whole runs to
in-order runs does not apply to `llvmDefault` or to `llvmDefaultRC11`, whatever their in-order part.
-/
theorem llvmDefaultRC11Model_truncExact : (llvmDefaultRC11Model (O := O)).TruncExact :=
  llvmModel_truncExact _

/-- **The default's decoder is nonempty** (`byteRuleW_choose_nonempty`): the rule's in-order part
is trivial, so every request has a choice that extends the log's graph well-formedly. -/
theorem llvmDefault_choose_nonempty {obs : E → Option O} (H : BLog E) (m : Unit)
    (hG : (llvmDefault obs).GReaches H m) (t : Tid) {β : Type} (q : BReq β)
    (hP : (llvmDefault obs).Pre H) (hJ : (llvmDefault obs).NotJoined H t) :
    ∃ c, (llvmDefault obs).choose H t q c :=
  byteRuleW_choose_nonempty H m hG t q hP hJ

/-- **The default binding is lawful on whole runs** (`llvmBind_lawfulW`): its index is fit
(`llvmDefaultIx_ok`), and every well-formed one-thread graph its model accepts meets the condition
beside the rule (`llvmDefault_raceOk`). -/
theorem llvmDefault_lawfulW (obs : E → Option O) : (llvmDefault obs).LawfulW :=
  llvmBind_lawfulW llvmDefaultIx_ok _ obs llvmDefault_raceOk

/-! ## The default and its RC11 variant, per log -/

/-- **The RC11 variant's model is the default's plus no-thin-air** (`Coh.splitInitJ_rc11_iff`,
through no tearing in coherence, `SplitModel.withNoTearC_cons_iff`). -/
theorem llvmDefaultRC11Model_cons_iff {G : Graph ByteMode ByteLoc Byte O} :
    (llvmDefaultRC11Model (O := O)).cons G ↔
      (llvmDefaultModel (O := O)).cons G ∧
        Acyclic ((RE.union RE.po RE.rf : RE ByteMode ByteLoc Byte O).den G) := by
  constructor
  · intro h
    obtain ⟨hc, hn⟩ := SplitModel.withNoTearC_cons_iff.mp h
    obtain ⟨hc', ha⟩ := Coh.splitInitJ_rc11_iff.mp hc
    exact ⟨SplitModel.withNoTearC_cons_iff.mpr ⟨hc', hn⟩, ha⟩
  · rintro ⟨h, ha⟩
    obtain ⟨hc, hn⟩ := SplitModel.withNoTearC_cons_iff.mp h
    exact SplitModel.withNoTearC_cons_iff.mpr ⟨Coh.splitInitJ_rc11_iff.mpr ⟨hc, ha⟩, hn⟩

/-- **The log the default judges has an acyclic accepted revaluation** (`Binding.AcyclicReval`):
the graph of `L` has a well-formed revaluation of its racing reads (racing under RC11's
happens-before over `rs20`) that the default's model accepts, with `po ∪ rf` acyclic. The
hypothesis of the agreement of the default and its RC11 variant on `L`
(`llvmDefault_wcons_iff_rc11`). A log of the RC11 variant has one; a log of the default need not
(`FVM/Tests/Memory/WeakModels/Extension/JointUpd.lean`, `GRmwS`). A log the default accepts whose
graph is acyclic, whose racing reads are all plain loads and where no `fence seq_cst` happens before
a racing read has one (Theorem B, `llvmDefault_acyclicReval_of_plainRaces`, `Bind/PlainRaces.lean`;
with every source joint, the updates off the racing reads are classified alike whatever races,
`JointRel.updLocal_any`); so does one with no atomic read and no `fence seq_cst` at all
(`llvmPlainRaces_of_noAtomicReads`). -/
abbrev LlvmAcyclicReval (obs : E → Option O) (L : BLog E) : Prop :=
  (llvmDefault obs).AcyclicReval (llvmDefaultModel (O := O)) RC11.rs20 L

/-- **On a log with an acyclic accepted revaluation the default and its RC11 variant agree**
(`Binding.raceVal_wcons_iff_of_acyclic`, `llvmDefaultRC11Model_cons_iff`): the rule over
coherence-only accepts it exactly when the rule over RC11 does, and both ask `LlvmUpdNoneOk` of
the log's graph (`byteRuleW_wcons`). -/
theorem llvmDefault_wcons_iff_rc11 {obs : E → Option O} {L : BLog E}
    (h : LlvmAcyclicReval obs L) :
    (llvmDefault obs).WCons L ↔ (llvmDefaultRC11 obs).WCons L :=
  (byteRuleW_wcons (sm := llvmDefaultModel) (rs := RC11.rs20) (W := LlvmUpdNoneOk)).trans <|
    (and_congr_left' (((llvmPoison_wcons (race := (llvmRaceRule RC11.rs20))).trans
      ((Binding.raceVal_wcons_iff_of_acyclic (llvmBinding llvmDefaultModel (llvmRaceRule RC11.rs20) obs)
        (sR := llvmDefaultRC11Model) (fun _ => llvmDefaultRC11Model_cons_iff) h).symm)).trans
      (llvmPoison_wcons (race := (llvmRaceRule RC11.rs20))).symm)).trans
    (byteRuleW_wcons (sm := llvmDefaultRC11Model) (rs := RC11.rs20) (W := LlvmUpdNoneOk)).symm

end LLVM2Lean.IR
