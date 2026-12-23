import FVM.Libraries.Memory.Binding.Bytes.Onto
import FVM.Libraries.Memory.Binding.Bytes.Extend
import FVM.Libraries.Memory.Binding.Bytes.OneThread
import FVM.Libraries.Memory.Binding.Whole

/-!
# Lawfulness of the in-order byte bindings

The obligations of a binding (`Binding.Lawful`) for the byte bindings (`byteBinding`,
`FVM.Libraries.Memory.Binding.Bytes.Req`), split into those that hold for every model and those a
model must give (`BOk`):

* **for every model**: label fidelity (`lab_faithful`), error independence and one-thread agreement
  on errors (no request fails: `err_indep`, `one_thread_err`), the decoder's soundness
  (`choose_sound`, by its definition) and completeness (`byte_choose_onto`,
  `FVM.Libraries.Memory.Binding.Bytes.Onto`) over the admissible accesses, one key per untorn
  request (`OneKey`, `Binding.adm`): the bindings judge fewer runs than their models accept, none
  whose untorn requests are in different coherence orders at different bytes
  (`akey_sibling_of_greaches`);
* **of the model** (`BOk`): truncation-exactness (`byteModel_truncExact`), one-thread agreement
  (`one_thread`), the decoder's nonemptiness (`choose_nonempty`, `byte_choose_nonempty`,
  `FVM.Libraries.Memory.Binding.Bytes.Extend`). A truncation-exact model fit for bytes (`ByteOk`,
  `FVM.Libraries.Memory.Binding.Bytes.OneThread`) gives `BOk` (`ByteOk.bOk`). **On whole runs**
  (`BOkW`) the binding asks the last two only, so every model fit for bytes gives it
  (`ByteOk.bOkW`), coherence-only included, which admits load buffering and is not truncation-exact.

**Over the index** (`BIx`, `FVM.Libraries.Memory.Binding.Bytes.Req`): every fit index (`BIx.Ok`)
gives `BOkW` (`byteModel_okW`, from `byteCore_byteOk`), so its binding is lawful as a whole
(`byteBind_lawfulW`, `FVM.Libraries.Memory.Binding.Bytes.Rule`); one whose base is fit in order
besides (`BBase.InOrder`: SC or RC11, not coherence-only) gives `BOk` (`byteModel_ok`, with
`byteModel_truncExact`), so its binding is lawful in order (`byteBind_lawful`).

`BOk.lawful` makes the binding lawful from them, and lawful under the whole-run judgement through
`Binding.Lawful.lawfulW` (`BOk.lawfulW`); `BOkW.lawfulW` from `BOkW` alone. The two obligations of
the model besides truncation-exactness are extensions by groups of accesses
(`FVM.Libraries.Memory.WeakModels.Extension.Group`, `ExtList`) and updates
(`FVM.Libraries.Memory.WeakModels.Extension.Update`). Four facts bound them:
* **without no tearing**, reading the coherence-latest write at every byte and writing above every
  key extends a `pre`-consistent log (`ExtList.of_distinct`: the bytes of an access are distinct
  locations, and an untorn request's bytes share `K0`), so the decoder is nonempty; the price is
  torn untorn reads among writes of the read's extent (each byte read alone, though the writes are
  in one coherence order at all of them). A read among a mixed-size pair of atomics gets defined
  bytes from these models; the race rule counts that pair as a race and gives the read the initial
  value (`Graph.ApartRace`, `FVM.Libraries.Memory.Binding.Bytes.Rule`);
* **with no tearing among untorn sources**, the decoder is empty after mixed-size untorn writes
  that both happen before an untorn read spanning them: no index with it is fit (`BIx.Ok`);
* **with no tearing among joint sources** (an untorn read does not tear among untorn writes of its
  extent), the decoder is nonempty (`byteNTJ_choose_nonempty`,
  `FVM.Libraries.Memory.Binding.Bytes.Extend`: the coherence-latest writes of the read's extent at
  its bytes are one write access, one key per untorn request), and
  one-thread agreement holds (`byte_one_threadNTJ`, through `grun_of_seqRunNTJ`: a one-thread log
  reads the latest bytes, the decoder's answer); so a model fit for bytes gives `BOk` without
  tearing among joint sources too (`byteNTJ_ok`);
* **with no tearing in coherence** (an untorn read takes no byte from a write coherence-before the
  write, at that byte, of the access it reads another byte from), the decoder is nonempty
  (`byteNTC_choose_nonempty`: the coherence-latest bytes meet it) and one-thread agreement holds
  (`byte_one_threadNTC`), so a model fit for bytes gives `BOk` and `BOkW` with it (`byteNTC_ok`,
  `byteNTC_okW`);
* **with update atomicity among joint sources** (an update is atomic towards an atomic source of its
  extent only, and read in two parts after any other source or none,
  `FVM.Libraries.Memory.WeakModels.Extension.JointUpd`), the models are fit for bytes too
  (`ByteOk.scJ`, `ByteOk.rc11J`: their orders forbid `po ; com` two-cycles, they are extensible by
  groups);
* **coherence-only** (RC11 without no-thin-air), with either update atomicity, is fit for bytes
  (`ByteOk.coh`, `ByteOk.cohJ`): its coherence axiom forbids `po ; com` two-cycles, and update
  atomicity, or the self-read clause through updates read in two parts, forbids an event reading
  from itself, which RC11 gets from no-thin-air.
-/

namespace FVM.Memory.Binding

open FVM FVM.Concurrency FVM.Memory.WeakModels
open ByteInit (v₀)
open ByteInitAt (initAt)

variable {Md Blk V E O : Type} [ModeClass Md] [DecidableEq Blk] [Inhabited Blk] [ByteInit V]
  [ByteInitAt Blk V]

/-- **What a model gives the byte binding** beyond what holds for every model: `Binding.Lawful`'s
`one_thread`, `choose_nonempty` and `trunc_exact`, at `byteBinding sm race π obs`. -/
structure BOk (sm : SplitModel (ByteMode Md Blk) (ByteLoc Blk) V O) (race : BRule Md Blk V O)
    (π : PoolKinds) (obs : E → Option O) : Prop where
  /-- one-thread agreement (`Lawful.one_thread`) -/
  one_thread : ∀ tr : List (ReqAns (BReq Md Blk V)),
    (∃ s, (byteBinding sm race π obs).SeqRun SMem.init tr s) ↔
      ∃ m H, (byteBinding sm race π obs).GRun .root () [] tr m H ∧
        (byteBinding sm race π obs).Cons H
  /-- the decoder is nonempty (`Lawful.choose_nonempty`) -/
  choose_nonempty : ∀ (H : BLog Md Blk V E) (m : Unit), (byteBinding sm race π obs).GReaches H m →
    ∀ (t : Tid) {β : Type} (q : BReq Md Blk V β), (byteBinding sm race π obs).Pre H →
      (byteBinding sm race π obs).NotJoined H t → ∃ c, (byteBinding sm race π obs).choose H t q c
  /-- the model is truncation-exact (`Lawful.trunc_exact`) -/
  trunc_exact : sm.TruncExact

section
variable {sm : SplitModel (ByteMode Md Blk) (ByteLoc Blk) V O} {race : BRule Md Blk V O}
  {π : PoolKinds} {obs : E → Option O}

/-- **One-thread agreement on errors**: neither memory fails a request. -/
theorem one_thread_err (tr : List (ReqAns (BReq Md Blk V))) {β : Type} (q : BReq Md Blk V β)
    (e : Empty) :
    (∃ s, (byteBinding sm race π obs).SeqRun SMem.init tr s ∧
        (byteBinding sm race π obs).runSeq q s = .error e) ↔
      ∃ m H c, (byteBinding sm race π obs).GRun .root () [] tr m H ∧
        (byteBinding sm race π obs).Cons H ∧
        (byteBinding sm race π obs).run ((byteBinding sm race π obs).D.dec q c) m = .error e :=
  e.elim

/-- **The byte binding is lawful when its model gives it `BOk`.** -/
theorem BOk.lawful (h : BOk sm race π obs) : (byteBinding sm race π obs).Lawful where
  one_thread := h.one_thread
  one_thread_err tr _ q e := one_thread_err tr q e
  err_indep H m _ _ _ q c c' e := err_indep H m q c c' e
  choose_sound H m _ t _ q c v m' _ hc hr := choose_sound H m t q c v m' hc hr
  choose_nonempty := h.choose_nonempty
  lab_faithful := lab_faithful'
  choose_onto H m hG t _ q v _ hX := byte_choose_onto H m hG t q v hX
  trunc_exact := h.trunc_exact

/-- **And lawful under the whole-run judgement** (`Binding.Lawful.lawfulW`). -/
theorem BOk.lawfulW (h : BOk sm race π obs) : (byteBinding sm race π obs).LawfulW :=
  haveI := h.lawful
  inferInstance

/-- **What a model gives the byte binding on whole runs** beyond what holds for every model:
`Binding.LawfulW`'s `one_thread` (with the whole-run judgement) and `choose_nonempty`, at
`byteBinding sm race π obs`; `BOk` without truncation-exactness, which a model that admits load
buffering (coherence-only) lacks. -/
structure BOkW (sm : SplitModel (ByteMode Md Blk) (ByteLoc Blk) V O) (race : BRule Md Blk V O)
    (π : PoolKinds) (obs : E → Option O) : Prop where
  /-- one-thread agreement under the whole-run judgement (`LawfulW.one_thread`) -/
  one_thread : ∀ tr : List (ReqAns (BReq Md Blk V)),
    (∃ s, (byteBinding sm race π obs).SeqRun SMem.init tr s) ↔
      ∃ m H, (byteBinding sm race π obs).GRun .root () [] tr m H ∧
        (byteBinding sm race π obs).WCons H
  /-- the decoder is nonempty (`LawfulW.choose_nonempty`) -/
  choose_nonempty : ∀ (H : BLog Md Blk V E) (m : Unit), (byteBinding sm race π obs).GReaches H m →
    ∀ (t : Tid) {β : Type} (q : BReq Md Blk V β), (byteBinding sm race π obs).Pre H →
      (byteBinding sm race π obs).NotJoined H t → ∃ c, (byteBinding sm race π obs).choose H t q c

/-- **The byte binding is lawful under the whole-run judgement when its model gives it `BOkW`**:
the rest holds for every model. -/
theorem BOkW.lawfulW (h : BOkW sm race π obs) : (byteBinding sm race π obs).LawfulW where
  one_thread := h.one_thread
  one_thread_err _ _ _ e := e.elim
  err_indep H m _ _ _ q c c' e := err_indep H m q c c' e
  choose_sound H m _ t _ q c v m' _ hc hr := choose_sound H m t q c v m' hc hr
  choose_nonempty := h.choose_nonempty
  lab_faithful := lab_faithful'
  choose_onto H m hG t _ q v _ hX := byte_choose_onto H m hG t q v hX

/-- `BOk` gives `BOkW` (`BOk.lawfulW`). -/
theorem BOk.okW (h : BOk sm race π obs) : BOkW sm race π obs :=
  ⟨h.lawfulW.one_thread, h.choose_nonempty⟩

end

/-- **A truncation-exact model fit for bytes gives the byte binding `BOk`**: one-thread
agreement (`byte_one_thread`), the decoder's nonemptiness from its extensibility by groups
(`byte_choose_nonempty`). -/
theorem ByteOk.bOk {sm : SplitModel (ByteMode Md Blk) (ByteLoc Blk) V O} {race : BRule Md Blk V O}
    {π : PoolKinds} {obs : E → Option O} (hM : ByteOk sm) (htr : sm.TruncExact) :
    BOk sm race π obs :=
  ⟨byte_one_thread hM, byte_choose_nonempty hM.ext, htr⟩

/-- **A model fit for bytes gives the byte binding `BOkW`**, truncation-exact or not. -/
theorem ByteOk.bOkW {sm : SplitModel (ByteMode Md Blk) (ByteLoc Blk) V O} {race : BRule Md Blk V O}
    {π : PoolKinds} {obs : E → Option O} (hM : ByteOk sm) : BOkW sm race π obs :=
  ⟨byte_one_threadW hM, byte_choose_nonempty hM.ext⟩

/-! ## No tearing among joint sources -/

section NTJ
variable {sm : SplitModel (ByteMode Md Blk) (ByteLoc Blk) V O} {race : BRule Md Blk V O}
  {π : PoolKinds} {obs : E → Option O}

local notation "bN" => byteBinding (sm.withNoTearJ ByteMode.group ByteMode.idx) race π obs

/-- The empty log is `pre`-consistent without tearing among joint sources. -/
theorem pre_nilNTJ (hM : ByteOk sm) : (bN).Pre ([] : BLog Md Blk V E) := fun n => by
  rw [List.take_nil]
  exact ⟨(bN).graph_nil_wf, hM.pre_empty _ (bN).graph_nil_wf (bN).graph_nil_mem,
    Graph.noTearJ_of_not_mem (bN).graph_nil_mem⟩

/-- **From the sequential memory to the guessing memory, without tearing among joint sources**
(as `grun_of_seqRun`): each request takes the coherence-maximal bytes, the latest ones, through
the decoder's answer that keeps `NoTearJ` (`exists_keepsNTJ`). -/
theorem grun_of_seqRunNTJ (hM : ByteOk sm) :
    ∀ (tr : List (ReqAns (BReq Md Blk V))) (as₀ : List (BAcc Md Blk V)) (s₀ s : SMem Blk V),
      (bN).GReaches (tagAccs .root as₀ : BLog Md Blk V E) () → (bN).Pre
      (tagAccs .root as₀ : BLog Md Blk V E) →
      regs initAt (as₀.map (bN).alab) = s₀ → SeqRunOf srun s₀ tr s →
      ∃ H', (bN).GRun .root () (tagAccs .root as₀) tr () H' ∧ (bN).Pre H'
  | [], _, _, _, _, hP, _, _ => ⟨_, .nil _ _, hP⟩
  | ⟨β, q, v⟩ :: tr, as₀, s₀, s, hG, hP, hreg, hS => by
    cases hS with
    | @cons _ s₁ _ _ _ _ _ h1 h2 =>
      obtain ⟨hW0, hc0⟩ := hP (tagAccs .root as₀ : BLog Md Blk V E).length
      rw [List.take_length] at hW0 hc0
      obtain ⟨-, -, hpc, -⟩ := hM.props _ hW0 hc0.1
      obtain ⟨f, hf⟩ := exists_readSrc_fun hW0
      have hfs : ∀ y, (f y).1 = s₀ y := fun y => by
        obtain ⟨src, hsrc⟩ := readSrc_last_of_noPoCom (init := initAt)
          (lab_graph_root as₀) hW0 hpc y
        rw [← hreg]; exact readSrc_value_unique hW0 (hf y) hsrc
      obtain ⟨c, hc, hans⟩ := exists_keepsNTJ hM.ext hG hP (notJoined_root as₀) f hf q
      have hv : q.gans c = v := hans s₀ hfs v _ h1
      subst hv
      have hP' : (bN).Pre (tagAccs .root (as₀ ++ q.accs c) : BLog Md Blk V E) := by
        rw [tagAccs_append]; exact hc
      have hG' : (bN).GReaches (tagAccs .root (as₀ ++ q.accs c) : BLog Md Blk V E) () := by
        rw [tagAccs_append]; exact .req .root q c hG rfl
      have hreg' : regs initAt ((as₀ ++ q.accs c).map (bN).alab) = s₁ := by
        rw [List.map_append, regs_append, hreg, ← regs_qlab q s₀ h1]
        congr 1
        exact accs_lab q c
      obtain ⟨H', hg, hP''⟩ := grun_of_seqRunNTJ hM tr _ _ _ hG' hP' hreg' h2
      refine ⟨H', .cons c rfl ?_, hP''⟩
      rw [tagAccs_append] at hg
      exact hg

/-- **One-thread agreement without tearing among joint sources**, for every model fit for bytes:
a consistent log is consistent under the model alone (`byte_one_thread`), and the sequential
memory's answers have a log that keeps `NoTearJ` (`grun_of_seqRunNTJ`). -/
theorem byte_one_threadNTJ (hM : ByteOk sm) (tr : List (ReqAns (BReq Md Blk V))) :
    (∃ s, (bN).SeqRun SMem.init tr s) ↔
      ∃ m H, (bN).GRun .root () ([] : BLog Md Blk V E) tr m H ∧ (bN).Cons H := by
  constructor
  · rintro ⟨s, hs⟩
    obtain ⟨H', hg, hP⟩ := grun_of_seqRunNTJ hM tr [] SMem.init s .nil (pre_nilNTJ hM) rfl hs
    exact ⟨(), H', hg, fun n => ⟨(hP n).1, (hP n).2, hM.fin_of_pre _ (hP n).2.1⟩⟩
  · rintro ⟨m, H, hg, hc⟩
    exact (byte_one_thread (race := race) (π := π) (obs := obs) hM tr).mpr
      ⟨m, H, hg, fun n => ⟨(hc n).1, (hc n).2.1.1, (hc n).2.2⟩⟩

/-- **A truncation-exact model fit for bytes gives the byte binding `BOk` without tearing among
joint sources**: one-thread agreement (`byte_one_threadNTJ`), the decoder's nonemptiness
(`byteNTJ_choose_nonempty`), truncation-exactness (`TruncExact.withNoTearJ`). -/
theorem byteNTJ_ok (hM : ByteOk sm) (htr : sm.TruncExact) :
    BOk (sm.withNoTearJ ByteMode.group ByteMode.idx) race π obs :=
  ⟨byte_one_threadNTJ hM, byteNTJ_choose_nonempty hM.ext, htr.withNoTearJ⟩

/-- **One-thread agreement under the whole-run judgement without tearing among joint sources**
(`byte_one_threadNTJ`, `byte_one_threadW`). -/
theorem byte_one_threadNTJW (hM : ByteOk sm) (tr : List (ReqAns (BReq Md Blk V))) :
    (∃ s, (bN).SeqRun SMem.init tr s) ↔
      ∃ m H, (bN).GRun .root () ([] : BLog Md Blk V E) tr m H ∧ (bN).WCons H := by
  constructor
  · intro h
    obtain ⟨m, H, hg, hc⟩ := (byte_one_threadNTJ hM tr).mp h
    have hc' := hc H.length
    rw [List.take_length] at hc'
    exact ⟨m, H, hg, hc'⟩
  · rintro ⟨m, H, hg, hc⟩
    exact (byte_one_threadW (race := race) (π := π) (obs := obs) hM tr).mpr
      ⟨m, H, hg, ⟨hc.1, hc.2.1.1, hc.2.2⟩⟩

/-- **A model fit for bytes gives the byte binding `BOkW` without tearing among joint sources**,
truncation-exact or not. -/
theorem byteNTJ_okW (hM : ByteOk sm) :
    BOkW (sm.withNoTearJ ByteMode.group ByteMode.idx) race π obs :=
  ⟨byte_one_threadNTJW hM, byteNTJ_choose_nonempty hM.ext⟩

end NTJ

/-! ## No tearing in coherence -/

section NTC
variable {sm : SplitModel (ByteMode Md Blk) (ByteLoc Blk) V O} {race : BRule Md Blk V O}
  {π : PoolKinds} {obs : E → Option O}

local notation "bC" => byteBinding (sm.withNoTearC ByteMode.group ByteMode.idx) race π obs

/-- The empty log is `pre`-consistent without tearing in coherence. -/
theorem pre_nilNTC (hM : ByteOk sm) : (bC).Pre ([] : BLog Md Blk V E) := fun n => by
  rw [List.take_nil]
  exact ⟨(bC).graph_nil_wf, hM.pre_empty _ (bC).graph_nil_wf (bC).graph_nil_mem,
    Graph.noTearC_of_not_mem (bC).graph_nil_mem⟩

/-- **From the sequential memory to the guessing memory, without tearing in coherence** (as
`grun_of_seqRunNTJ`): each request takes the coherence-maximal bytes, the latest ones, through the
decoder's answer that keeps `NoTearC` (`exists_keepsNTC`). -/
theorem grun_of_seqRunNTC (hM : ByteOk sm) :
    ∀ (tr : List (ReqAns (BReq Md Blk V))) (as₀ : List (BAcc Md Blk V)) (s₀ s : SMem Blk V),
      (bC).GReaches (tagAccs .root as₀ : BLog Md Blk V E) () → (bC).Pre
      (tagAccs .root as₀ : BLog Md Blk V E) →
      regs initAt (as₀.map (bC).alab) = s₀ → SeqRunOf srun s₀ tr s →
      ∃ H', (bC).GRun .root () (tagAccs .root as₀) tr () H' ∧ (bC).Pre H'
  | [], _, _, _, _, hP, _, _ => ⟨_, .nil _ _, hP⟩
  | ⟨β, q, v⟩ :: tr, as₀, s₀, s, hG, hP, hreg, hS => by
    cases hS with
    | @cons _ s₁ _ _ _ _ _ h1 h2 =>
      obtain ⟨hW0, hc0⟩ := hP (tagAccs .root as₀ : BLog Md Blk V E).length
      rw [List.take_length] at hW0 hc0
      obtain ⟨-, -, hpc, -⟩ := hM.props _ hW0 hc0.1
      obtain ⟨f, hf⟩ := exists_readSrc_fun hW0
      have hfs : ∀ y, (f y).1 = s₀ y := fun y => by
        obtain ⟨src, hsrc⟩ := readSrc_last_of_noPoCom (init := initAt)
          (lab_graph_root as₀) hW0 hpc y
        rw [← hreg]; exact readSrc_value_unique hW0 (hf y) hsrc
      obtain ⟨c, hc, hans⟩ := exists_keepsNTC hM.ext hG hP (notJoined_root as₀) f hf q
      have hv : q.gans c = v := hans s₀ hfs v _ h1
      subst hv
      have hP' : (bC).Pre (tagAccs .root (as₀ ++ q.accs c) : BLog Md Blk V E) := by
        rw [tagAccs_append]; exact hc
      have hG' : (bC).GReaches (tagAccs .root (as₀ ++ q.accs c) : BLog Md Blk V E) () := by
        rw [tagAccs_append]; exact .req .root q c hG rfl
      have hreg' : regs initAt ((as₀ ++ q.accs c).map (bC).alab) = s₁ := by
        rw [List.map_append, regs_append, hreg, ← regs_qlab q s₀ h1]
        congr 1
        exact accs_lab q c
      obtain ⟨H', hg, hP''⟩ := grun_of_seqRunNTC hM tr _ _ _ hG' hP' hreg' h2
      refine ⟨H', .cons c rfl ?_, hP''⟩
      rw [tagAccs_append] at hg
      exact hg

/-- **One-thread agreement without tearing in coherence**, for every model fit for bytes (as
`byte_one_threadNTJ`, through `grun_of_seqRunNTC`). -/
theorem byte_one_threadNTC (hM : ByteOk sm) (tr : List (ReqAns (BReq Md Blk V))) :
    (∃ s, (bC).SeqRun SMem.init tr s) ↔
      ∃ m H, (bC).GRun .root () ([] : BLog Md Blk V E) tr m H ∧ (bC).Cons H := by
  constructor
  · rintro ⟨s, hs⟩
    obtain ⟨H', hg, hP⟩ := grun_of_seqRunNTC hM tr [] SMem.init s .nil (pre_nilNTC hM) rfl hs
    exact ⟨(), H', hg, fun n => ⟨(hP n).1, (hP n).2, hM.fin_of_pre _ (hP n).2.1⟩⟩
  · rintro ⟨m, H, hg, hc⟩
    exact (byte_one_thread (race := race) (π := π) (obs := obs) hM tr).mpr
      ⟨m, H, hg, fun n => ⟨(hc n).1, (hc n).2.1.1, (hc n).2.2⟩⟩

/-- **A truncation-exact model fit for bytes gives the byte binding `BOk` without tearing in
coherence**: one-thread agreement (`byte_one_threadNTC`), the decoder's nonemptiness
(`byteNTC_choose_nonempty`), truncation-exactness (`TruncExact.withNoTearC`). -/
theorem byteNTC_ok (hM : ByteOk sm) (htr : sm.TruncExact) :
    BOk (sm.withNoTearC ByteMode.group ByteMode.idx) race π obs :=
  ⟨byte_one_threadNTC hM, byteNTC_choose_nonempty hM.ext, htr.withNoTearC⟩

/-- **One-thread agreement under the whole-run judgement without tearing in coherence**
(`byte_one_threadNTC`, `byte_one_threadW`). -/
theorem byte_one_threadNTCW (hM : ByteOk sm) (tr : List (ReqAns (BReq Md Blk V))) :
    (∃ s, (bC).SeqRun SMem.init tr s) ↔
      ∃ m H, (bC).GRun .root () ([] : BLog Md Blk V E) tr m H ∧ (bC).WCons H := by
  constructor
  · intro h
    obtain ⟨m, H, hg, hc⟩ := (byte_one_threadNTC hM tr).mp h
    have hc' := hc H.length
    rw [List.take_length] at hc'
    exact ⟨m, H, hg, hc'⟩
  · rintro ⟨m, H, hg, hc⟩
    exact (byte_one_threadW (race := race) (π := π) (obs := obs) hM tr).mpr
      ⟨m, H, hg, ⟨hc.1, hc.2.1.1, hc.2.2⟩⟩

/-- **A model fit for bytes gives the byte binding `BOkW` without tearing in coherence**,
truncation-exact or not. -/
theorem byteNTC_okW (hM : ByteOk sm) :
    BOkW (sm.withNoTearC ByteMode.group ByteMode.idx) race π obs :=
  ⟨byte_one_threadNTCW hM, byteNTC_choose_nonempty hM.ext⟩

end NTC

/-! ## Over the index -/

omit [Inhabited Blk] [ByteInit V] in
/-- **A fit base and update atomicity give a model fit for bytes** (`ByteOk.sc`, `ByteOk.rc11`,
`ByteOk.coh`, `ByteOk.scJ`, `ByteOk.rc11J`, `ByteOk.cohJ`). -/
theorem byteCore_byteOk {b : BBase Md Blk V O} {u : BUpd Md Blk V O} (hb : b.Ok) (hu : u.Ok) :
    ByteOk (byteCore b u) := by
  cases b <;> cases u
  · exact ByteOk.sc
  · exact ByteOk.scJ hu
  · exact ByteOk.rc11 hb
  · exact ByteOk.rc11J hb hu
  · exact ByteOk.coh hb
  · exact ByteOk.cohJ hb hu

/-- **A fit index gives the byte binding `BOkW`**: its base and update atomicity are fit for
bytes (`byteCore_byteOk`), with torn reads allowed (`ByteOk.bOkW`), no tearing among
joint sources (`byteNTJ_okW`) or no tearing in coherence (`byteNTC_okW`). -/
theorem byteModel_okW {ix : BIx Md Blk V O} (h : ix.Ok) {race : BRule Md Blk V O} {π : PoolKinds}
    {obs : E → Option O} :
    BOkW (byteModel ix) race π obs := by
  obtain ⟨b, u, t⟩ := ix
  have hM : ByteOk (byteCore b u) := byteCore_byteOk h.base h.upd
  cases t
  · exact hM.bOkW
  · exact absurd rfl h.tear
  · exact byteNTJ_okW hM
  · exact byteNTC_okW hM

/-- **A fit index with a base fit in order gives the byte binding `BOk`**: its base and update
atomicity are fit for bytes (`byteCore_byteOk`) and its model is truncation-exact
(`byteModel_truncExact`), with torn reads allowed (`ByteOk.bOk`), no tearing among joint
sources (`byteNTJ_ok`) or no tearing in coherence (`byteNTC_ok`). -/
theorem byteModel_ok {ix : BIx Md Blk V O} (h : ix.Ok) {race : BRule Md Blk V O} {π : PoolKinds}
    {obs : E → Option O} (ho : ix.base.InOrder := by exact trivial) :
    BOk (byteModel ix) race π obs := by
  obtain ⟨b, u, t⟩ := ix
  have hM : ByteOk (byteCore b u) := byteCore_byteOk h.base h.upd
  have htr : (byteCore b u).TruncExact := byteModel_truncExact ⟨b, u, .torn⟩ ho
  cases t
  · exact hM.bOk htr
  · exact absurd rfl h.tear
  · exact byteNTJ_ok hM htr
  · exact byteNTC_ok hM htr

/-- **The byte binding of a fit index with a base fit in order is lawful** in order (and as a whole
for every fit index, `byteBind_lawfulW`, `FVM.Libraries.Memory.Binding.Bytes.Rule`, for both
readings of a race). -/
theorem byteBind_lawful {ix : BIx Md Blk V O} (h : ix.Ok) {π : PoolKinds} (obs : E → Option O)
    (ho : ix.base.InOrder := by exact trivial) :
    (byteBind ix .model π obs).Lawful :=
  (byteModel_ok h ho).lawful

end FVM.Memory.Binding
