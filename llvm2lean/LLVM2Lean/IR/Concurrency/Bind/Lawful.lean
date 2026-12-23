import LLVM2Lean.IR.Concurrency.Bind.Guess
import LLVM2Lean.IR.Concurrency.Bind.Onto
import LLVM2Lean.IR.Concurrency.Bind.Extend
import LLVM2Lean.IR.Concurrency.Bind.OneThread
import FVM.Libraries.Memory.Binding.Bytes.Lawful
import FVM.Core.Choice.Partial
import FVM.Libraries.Concurrency.Pool.Replay
import FVM.Libraries.Memory.WeakModels.Extension.Update

/-!
# Lawfulness of the in-order LLVM bindings

(docs: memory model and atomic orderings, "The bindings to the memory models")

The obligations of a binding (`Binding.Lawful`) for the LLVM bindings (`llvmBinding`,
`IR/Concurrency/Bind/Req.lean`), split into those that hold for every model and those a model must
give (`LlvmOk`):

* **for every model**: label fidelity (`lab_faithful`), error independence and one-thread agreement
  on errors (no request fails: `err_indep`, `one_thread_err`), the decoder's soundness
  (`choose_sound`, by its definition) and completeness (`llvm_choose_onto`,
  `IR/Concurrency/Bind/Onto.lean`) over the admissible accesses, one key per atomic request
  (`OneKey`, `Binding.adm`): the bindings judge fewer runs than their models accept, none whose
  atomic requests are in different coherence orders at different bytes (`akey_sibling_of_greaches`);
* **of the model** (`LlvmOk`): truncation-exactness (SC and RC11 have it, with or without no
  tearing: `llvmSC_truncExact`, `llvmRC11_truncExact`), one-thread agreement (`one_thread`), the
  decoder's nonemptiness (`choose_nonempty`; SC and RC11 have it, `llvmSC_choose_nonempty`,
  `llvmRC11_choose_nonempty`, `IR/Concurrency/Bind/Extend.lean`). SC and RC11 have one-thread
  agreement too (`llvm_one_thread`, `IR/Concurrency/Bind/OneThread.lean`), so they give `LlvmOk`
  (`llvmSC_ok`, `llvmRC11_ok`): `llvmSC` and `llvmRC11` are lawful, in order and as a whole
  (`llvmSC_lawful`, `llvmSC_lawfulW`, `llvmRC11_lawful`, `llvmRC11_lawfulW`).

**On whole runs** (`LlvmOkW`) the binding asks of the model one-thread agreement and the decoder's
nonemptiness only, not truncation-exactness: every model fit for bytes gives it
(`ByteOk.llvmOkW`), coherence-only included (`ByteOk.coh`, `ByteOk.cohJ`), which admits load
buffering and is the base of LLVM's default.

**Over the index** (`LlvmIx`, `Bind/Req.lean`): every fit index (`LlvmIx.Ok`) gives `LlvmOkW`
(`llvmModel_okW`, from `llvmCore_byteOk`), so its binding is lawful as a whole (`llvmBind_lawfulW`,
`Bind/Poison.lean`); one whose base is fit in order besides (`LlvmBase.InOrder`: SC or RC11) gives
`LlvmOk` (`llvmModel_ok`, with `llvmModel_truncExact`), so its binding is lawful in order
(`llvmBind_lawful`). The named bindings' theorems below are its instances.

`LlvmOk.lawful` makes the binding lawful from them, and lawful under the whole-run judgement
through `Binding.Lawful.lawfulW` (`LlvmOk.lawfulW`); `LlvmOkW.lawfulW` from `LlvmOkW` alone. The
two obligations of the model besides truncation-exactness are the toy's (`FVM/Tests/Memory/Binding/ToyLang.lean`, `binding_lawful`
from `ModelOk`) at bytes, for groups of accesses (`Model/Extension/Group.lean`, `ExtList`) and
updates (`Model/Extension/Update.lean`). Two facts bound them:
* **without no tearing** (`llvmSCModel`, `llvmRC11Model`), reading the coherence-latest write at
  every byte and writing above every key extends a `pre`-consistent log (`ExtList.of_distinct`:
  the bytes of an access are distinct locations, and an atomic request's bytes share `K0`), so the
  decoder is nonempty; the price is torn atomic reads among writes of the read's extent (each byte
  read alone, though the writes are in one coherence order at all of them), more behaviours than
  LLVM has. A read among a
  mixed-size pair of atomics gets defined bytes from these models where LangRef gives `undef`
  (fewer behaviours and less UB); the race rule counts that pair as a race and poisons the read
  (`Graph.ApartRace`, `IR/Concurrency/Bind/Poison.lean`);
* **with no tearing among untorn sources** (`llvmSCModelNT`), the decoder is empty after
  mixed-size atomic writes that both happen before an atomic read spanning them; it is not bound;
* **with no tearing among joint sources** (`llvmSCModelNT'`, `llvmRC11ModelNT'`: an atomic read
  does not tear among atomic writes of its extent), the decoder is nonempty
  (`llvmNT_choose_nonempty`, `Bind/Extend.lean`: the coherence-latest writes of the read's extent
  at its bytes are one write access, one key per atomic request), and one-thread agreement holds
  (`llvm_one_threadNT`, through `grun_of_seqRunNTJ`: a one-thread log reads the latest bytes, the
  decoder's answer); so a model fit for bytes gives `LlvmOk` without tearing among joint sources
  too (`llvmNT_ok`), and
  `llvmSCNT'` and `llvmRC11NT'` are lawful, in order and as a whole (`llvmSCNT'_lawful`,
  `llvmSCNT'_lawfulW`, `llvmRC11NT'_lawful`, `llvmRC11NT'_lawfulW`);
* **with update atomicity among joint sources** (`llvmSCModelJ`, `llvmRC11ModelJ`, and their forms
  without tearing among joint sources: an update is atomic towards an atomic source of its extent
  only, and read in two parts after any other source or none,
  `FVM/Libraries/Concurrency/Model/Extension/JointUpd.lean`), the models are fit for bytes too
  (`ByteOk.scJ`, `ByteOk.rc11J`: their orders forbid `po ; com` two-cycles, they are extensible by
  groups); any truncation-exact model fit for bytes gives `LlvmOk` (`ByteOk.llvmOk`), so `llvmSCJ`,
  `llvmRC11J`, `llvmSCJNT'` and `llvmRC11JNT'` are lawful, in order and as a whole
  (`llvmSCJ_lawful`, …, `llvmRC11J_lawfulW`; `llvmSCJNT'` and `llvmRC11JNT'` through
  `llvmBind_lawful`). They keep runs that `llvmSC` drops and LangRef forbids, as `atomicrmw` is
  atomic towards whatever write it reads (`LLVM2Lean/Tests/IR/Concurrency/Bind/Key.lean`, `logW3`); LLVM's
  default makes every source joint (`JointRel.any`).

The definitions and proofs are the byte binding's
(`FVM/Libraries/Memory/Binding/Bytes/Lawful.lean`), which reads no LLVM program; this module states
them at LLVM's bindings, and on an LLVM program (`LlvmOk.answer`, which takes a pool run of a module
over the guessing heap, `tprogG`).
-/

namespace LLVM2Lean.IR

open LLVM2Lean FVM FVM.Concurrency FVM.Memory.Binding FVM.Memory.WeakModels FVM.Memory.Races

/-! The byte binding's declarations under LLVM's names (the same constants). -/

export FVM.Memory.Binding (
  grun_of_seqRunNTJ one_thread_err pre_nilNTJ)

variable {E O : Type}

/-- **What a model gives the LLVM binding** beyond what holds for every model: `Binding.Lawful`'s
`one_thread`, `choose_nonempty` and `trunc_exact`, at `llvmBinding sm race obs` (`BOk`, at the
launch's kinds of the pool's faults, `launchKinds`). -/
abbrev LlvmOk (sm : SplitModel ByteMode ByteLoc Byte O) (race : LlvmRule O)
    (obs : E → Option O) : Prop :=
  BOk sm race launchKinds obs

section
variable {sm : SplitModel ByteMode ByteLoc Byte O} {race : LlvmRule O} {obs : E → Option O}

/-- **The LLVM binding is lawful when its model gives it `LlvmOk`.** -/
theorem LlvmOk.lawful (h : LlvmOk sm race obs) : (llvmBinding sm race obs).Lawful :=
  BOk.lawful h

/-- **And lawful under the whole-run judgement** (`Binding.Lawful.lawfulW`). -/
theorem LlvmOk.lawfulW (h : LlvmOk sm race obs) : (llvmBinding sm race obs).LawfulW :=
  BOk.lawfulW h

end

/-- **What a model gives the LLVM binding on whole runs** beyond what holds for every model:
`Binding.LawfulW`'s `one_thread` and `choose_nonempty`, at `llvmBinding sm race obs` (`BOkW`, at
the launch's kinds of the pool's faults, `launchKinds`): `LlvmOk` without
truncation-exactness, which the default's model, coherence-only, lacks. -/
abbrev LlvmOkW (sm : SplitModel ByteMode ByteLoc Byte O) (race : LlvmRule O)
    (obs : E → Option O) : Prop :=
  BOkW sm race launchKinds obs

section
variable {sm : SplitModel ByteMode ByteLoc Byte O} {race : LlvmRule O} {obs : E → Option O}

/-- **The LLVM binding is lawful under the whole-run judgement when its model gives it
`LlvmOkW`.** -/
theorem LlvmOkW.lawfulW (h : LlvmOkW sm race obs) : (llvmBinding sm race obs).LawfulW :=
  BOkW.lawfulW h

/-- `LlvmOk` gives `LlvmOkW`. -/
theorem LlvmOk.okW (h : LlvmOk sm race obs) : LlvmOkW sm race obs := BOk.okW h

/-- **On an LLVM program**: after a `pre`-consistent log of a pool run of a module over the
guessing heap, a binding whose model gives `LlvmOk` has an answer to every request of a running
thread, and each keeps the log `pre`-consistent (`tprogG_greaches`, then the binding's
obligations). -/
theorem LlvmOk.answer {obs' : Event → Option O} (hok : LlvmOk sm race obs') (pick : Pick)
    (cfg : SemCfg) (m : Module) {po : POrc}
    {k₀ k : Cfg (StG (GMem pick)) (GSh) Event (TCtlG (GMem pick)) Ret}
    {L : BLog Event} (hr : Reach (tprogG (H := GMem pick) cfg m) po k₀ L k)
    (hP : (llvmBinding sm race obs').Pre L)
    (t : Tid) (hJ : (llvmBinding sm race obs').NotJoined L t) {β : Type} (q : BReq β) :
    ∃ c, (llvmBinding sm race obs').choose L t q c ∧
      (llvmBinding sm race obs').Pre (L ++ tagAccs t (q.accs c)) := by
  have hg := tprogG_greaches (sm := sm) (race := race) (obs := obs') pick cfg m hr
  obtain ⟨c, hc⟩ := hok.choose_nonempty L () hg t q hP hJ
  exact ⟨c, hc, hc⟩

end

/-- **A truncation-exact model fit for bytes gives the LLVM binding `LlvmOk`**: one-thread
agreement (`llvm_one_thread`), the decoder's nonemptiness from its extensibility by groups
(`llvm_choose_nonempty`). -/
theorem ByteOk.llvmOk {sm : SplitModel ByteMode ByteLoc Byte O} {race : LlvmRule O}
    {obs : E → Option O} (hM : ByteOk sm) (htr : sm.TruncExact) : LlvmOk sm race obs :=
  hM.bOk htr

/-- **A model fit for bytes gives the LLVM binding `LlvmOkW`**, truncation-exact or not. -/
theorem ByteOk.llvmOkW {sm : SplitModel ByteMode ByteLoc Byte O} {race : LlvmRule O}
    {obs : E → Option O} (hM : ByteOk sm) : LlvmOkW sm race obs :=
  hM.bOkW

section
variable {sm : SplitModel ByteMode ByteLoc Byte O} {race : LlvmRule O} {obs : E → Option O}

local notation "bN" => llvmBinding (sm.withNoTearJ ByteMode.group ByteMode.idx) race obs

/-- **One-thread agreement without tearing among joint sources**, for every model fit for bytes:
a consistent log is consistent under the model alone (`llvm_one_thread`), and the sequential
memory's answers have a log that keeps `NoTearJ` (`grun_of_seqRunNTJ`). -/
theorem llvm_one_threadNT (hM : ByteOk sm) (tr : List (ReqAns BReq)) :
    (∃ s, (bN).SeqRun SMem.init tr s) ↔
      ∃ m H, (bN).GRun .root () ([] : BLog E) tr m H ∧ (bN).Cons H :=
  byte_one_threadNTJ hM tr

/-- **A truncation-exact model fit for bytes gives the LLVM binding `LlvmOk` without tearing among
joint sources**: one-thread agreement (`llvm_one_threadNT`), the decoder's nonemptiness
(`llvmNT_choose_nonempty`), truncation-exactness (`TruncExact.withNoTearJ`). -/
theorem llvmNT_ok (hM : ByteOk sm) (htr : sm.TruncExact) :
    LlvmOk (sm.withNoTearJ ByteMode.group ByteMode.idx) race obs :=
  byteNTJ_ok hM htr

/-- **A model fit for bytes gives the LLVM binding `LlvmOkW` without tearing among joint
sources**, truncation-exact or not. -/
theorem llvmNT_okW (hM : ByteOk sm) :
    LlvmOkW (sm.withNoTearJ ByteMode.group ByteMode.idx) race obs :=
  byteNTJ_okW hM

end

/-- **A fit base and update atomicity give a model fit for bytes** (`ByteOk.sc`, `ByteOk.rc11`,
`ByteOk.coh`, `ByteOk.scJ`, `ByteOk.rc11J`, `ByteOk.cohJ`). -/
theorem llvmCore_byteOk {b : LlvmBase O} {u : LlvmUpd O} (hb : b.Ok) (hu : u.Ok) :
    ByteOk (llvmCore b u) :=
  byteCore_byteOk hb hu

/-- **A fit index gives the LLVM binding `LlvmOkW`**: its base and update atomicity are fit for
bytes (`llvmCore_byteOk`), with torn atomic reads allowed (`ByteOk.llvmOkW`) or no tearing among
joint sources (`llvmNT_okW`); coherence-only's included. -/
theorem llvmModel_okW {ix : LlvmIx O} (h : ix.Ok) {race : LlvmRule O} {obs : E → Option O} :
    LlvmOkW (llvmModel ix) race obs :=
  byteModel_okW h

/-- **A fit index with a base fit in order gives the LLVM binding `LlvmOk`**: `LlvmOkW`
(`llvmModel_okW`), and its model is truncation-exact (`llvmModel_truncExact`), with torn atomic
reads allowed (`ByteOk.llvmOk`) or no tearing among joint sources (`llvmNT_ok`). -/
theorem llvmModel_ok {ix : LlvmIx O} (h : ix.Ok) {race : LlvmRule O} {obs : E → Option O}
    (ho : ix.base.InOrder := by exact trivial) : LlvmOk (llvmModel ix) race obs :=
  byteModel_ok h ho

/-- **The LLVM binding of a fit index with a base fit in order is lawful** in order (and as a
whole for every fit index, `llvmBind_lawfulW`, `Bind/Poison.lean`, for both readings of a race). -/
theorem llvmBind_lawful {ix : LlvmIx O} (h : ix.Ok) (obs : E → Option O)
    (ho : ix.base.InOrder := by exact trivial) : (llvmBind ix .model obs).Lawful :=
  byteBind_lawful h obs ho

/-! ### The named bindings -/

/-- **SC gives the LLVM binding `LlvmOk`.** -/
theorem llvmSC_ok {race : LlvmRule O} {obs : E → Option O} :
    LlvmOk (llvmSCModel (O := O)) race obs :=
  llvmModel_ok (ix := BIx.sc) BIx.sc_ok

/-- **So does RC11**, for a release sequence that only loops at a sink of program order. -/
theorem llvmRC11_ok {rs : RE ByteMode ByteLoc Byte O} (hrs : RC11.RsLoops rs)
    {race : LlvmRule O} {obs : E → Option O} : LlvmOk (llvmRC11Model rs) race obs :=
  llvmModel_ok (ix := BIx.rc11 rs) (BIx.rc11_ok hrs)

/-- **The LLVM binding to SC is lawful.** -/
theorem llvmSC_lawful (obs : E → Option O) : (llvmSC obs).Lawful := llvmSC_ok.lawful

/-- **And lawful under the whole-run judgement.** -/
theorem llvmSC_lawfulW (obs : E → Option O) : (llvmSC obs).LawfulW := llvmSC_ok.lawfulW

/-- **The LLVM binding to RC11 is lawful**, with the C++11 or the C++20 release sequence
(`RC11.rs11_loops`, `RC11.rs20_loops`). -/
theorem llvmRC11_lawful {rs : RE ByteMode ByteLoc Byte O} (hrs : RC11.RsLoops rs)
    (obs : E → Option O) : (llvmRC11 rs obs).Lawful := (llvmRC11_ok hrs).lawful

/-- **And lawful under the whole-run judgement.** -/
theorem llvmRC11_lawfulW {rs : RE ByteMode ByteLoc Byte O} (hrs : RC11.RsLoops rs)
    (obs : E → Option O) : (llvmRC11 rs obs).LawfulW := (llvmRC11_ok hrs).lawfulW

/-- **The LLVM bindings without tearing among joint sources are lawful**, in order and as a
whole: to SC, -/
theorem llvmSCNT'_lawful (obs : E → Option O) : (llvmSCNT' obs).Lawful :=
  llvmBind_lawful (ix := { base := .sc, upd := .all, tear := .ntj })
    { base := trivial, upd := trivial, tear := LlvmTear.ntj_ne } obs

theorem llvmSCNT'_lawfulW (obs : E → Option O) : (llvmSCNT' obs).LawfulW :=
  (llvmModel_ok (ix := { base := .sc, upd := .all, tear := .ntj })
    { base := trivial, upd := trivial, tear := LlvmTear.ntj_ne }).lawfulW

/-- and to RC11 with the C++11 or the C++20 release sequence. -/
theorem llvmRC11NT'_lawful {rs : RE ByteMode ByteLoc Byte O} (hrs : RC11.RsLoops rs)
    (obs : E → Option O) : (llvmRC11NT' rs obs).Lawful :=
  llvmBind_lawful (ix := { base := .rc11 rs, upd := .all, tear := .ntj })
    { base := hrs, upd := trivial, tear := LlvmTear.ntj_ne } obs

theorem llvmRC11NT'_lawfulW {rs : RE ByteMode ByteLoc Byte O} (hrs : RC11.RsLoops rs)
    (obs : E → Option O) : (llvmRC11NT' rs obs).LawfulW :=
  (llvmModel_ok (ix := { base := .rc11 rs, upd := .all, tear := .ntj })
    { base := hrs, upd := trivial, tear := LlvmTear.ntj_ne }).lawfulW

/-- **SC with update atomicity among joint sources gives the LLVM binding `LlvmOk`**
(`ByteOk.scJ`). -/
theorem llvmSCJ_ok {race : LlvmRule O} {obs : E → Option O} :
    LlvmOk (llvmSCModelJ (O := O)) race obs :=
  llvmModel_ok (ix := { base := .sc, upd := .joint .event, tear := .torn })
    { base := trivial, upd := JointRel.event_bounded, tear := LlvmTear.torn_ne }

/-- **So does RC11**, for a release sequence that only loops at a sink of program order. -/
theorem llvmRC11J_ok {rs : RE ByteMode ByteLoc Byte O} (hrs : RC11.RsLoops rs)
    {race : LlvmRule O} {obs : E → Option O} : LlvmOk (llvmRC11ModelJ rs) race obs :=
  llvmModel_ok (ix := { base := .rc11 rs, upd := .joint .event, tear := .torn })
    { base := hrs, upd := JointRel.event_bounded, tear := LlvmTear.torn_ne }

/-- **The LLVM bindings with update atomicity among joint sources are lawful**, in order and as a
whole: to SC, -/
theorem llvmSCJ_lawful (obs : E → Option O) : (llvmSCJ obs).Lawful := llvmSCJ_ok.lawful

theorem llvmSCJ_lawfulW (obs : E → Option O) : (llvmSCJ obs).LawfulW := llvmSCJ_ok.lawfulW

/-- and to RC11 with the C++11 or the C++20 release sequence. -/
theorem llvmRC11J_lawful {rs : RE ByteMode ByteLoc Byte O} (hrs : RC11.RsLoops rs)
    (obs : E → Option O) : (llvmRC11J rs obs).Lawful := (llvmRC11J_ok hrs).lawful

theorem llvmRC11J_lawfulW {rs : RE ByteMode ByteLoc Byte O} (hrs : RC11.RsLoops rs)
    (obs : E → Option O) : (llvmRC11J rs obs).LawfulW := (llvmRC11J_ok hrs).lawfulW

end LLVM2Lean.IR
