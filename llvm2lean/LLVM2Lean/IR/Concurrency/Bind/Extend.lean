import LLVM2Lean.IR.Concurrency.Bind.Onto
import FVM.Libraries.Memory.Binding.Bytes.Extend
import FVM.Core.Choice.Partial
import FVM.Libraries.Concurrency.Pool.Replay
import FVM.Libraries.Memory.WeakModels.Extension.Update

/-!
# Every request of the LLVM bindings has an answer

(docs: memory model and atomic orderings, "The bindings to the memory models")

The decoder of the LLVM bindings is nonempty (`Binding.Lawful.choose_nonempty`) for every model
extensible by groups of byte events at their initial values (`llvmInit`, `llvm_choose_nonempty`):
every fit index's (`llvmModel_choose_nonempty`; SC and RC11, `llvmSC_choose_nonempty`,
`llvmRC11_choose_nonempty`). The answer, after a `pre`-consistent log the guessing memory reaches
(`exists_group`):

* a read, or the read of an update, takes at each byte the value of the coherence-maximal write
  there (the byte's initial value if there is none, `ReadSrc`, `exists_readSrc`) and names that
  write's key;
* a write, or the write of an update, gives byte `i` the key `K0 + keyIx m i`, `K0` above every key
  of the log (`bkmax`): `K0` for every byte of an atomic request, `K0 + i` for a plain write's; so
  each write is coherence-last at its byte;
* a fence chooses nothing.

The bytes of an access are distinct locations, so each byte's extension in the log's graph is
enough (`ExtList.of_distinct`), and the bytes of an atomic request may share their key; the log
extended by the access has the graph extended by its byte labels (`Binding.graph_append_snocs`),
consistent by the model's extensibility (`Binding.pre_append_group`). The reads take the
coherence-latest bytes, so an atomic read may read its bytes from different writes when mixed-size
atomic writes overlap: the models used here allow this (no `NoTear`).

**No tearing among joint sources** (`llvmNT_choose_nonempty`, for the models of
`SplitModel.withNoTearJ`: `llvmSCNT'_choose_nonempty`). The same
answer keeps `Graph.NoTearJ`. The access is new: its `i`-th byte is at index `i` of the access
(`accs_bmode`) and is appended at the thread's next event plus `i`, so no event of the log is of
it (`accReads_of_next`), whatever group the request names. Its joint sources are one write access
(`acc_eq_of_max`): two coherence-maximal writes at bytes `i` and `j` of the access, atomic and of
its extent (a byte event touches the byte its mode names, `loc_of_greaches`; not apart means the
same extent, `acc_eq_of_byte`), each have a sibling at the other's byte with their key
(`keyAt_sibling_of_greaches`), at most the key of the maximal write there (`key_le_of_max`); so
their keys are equal, and the sibling is the maximal write (`key_inj_of_wf`), of the same group
(`grp_eq_of_max`). The bytes of one request are consecutive events of its thread, byte `i` at the
request's first event plus `i` (`keyAt_sibling_eid_of_greaches`), so the sibling is of the same
access too: same thread, same first event.

**The bytes of an atomic request share its key in every log the guessing memory reaches**
(`akey_sibling_of_greaches`): an atomic writing access has, at every byte of its access, an access
of the same thread, mode and group with the same key. So two atomic requests that write the same
bytes are in the same coherence order at each of them (a graph's coherence is the keys' order at a
location), the condition a torn exchange breaks (`LLVM2Lean/Tests/IR/Concurrency/Bind/Key.lean`).

The definitions and proofs are the byte binding's
(`FVM/Libraries/Memory/Binding/Bytes/Extend.lean`), with `llvmInit` as the initial values; this
module states them at LLVM's bindings and models.
-/

namespace LLVM2Lean.IR

open LLVM2Lean FVM FVM.Concurrency FVM.Memory.Binding FVM.Memory.WeakModels

/-! The byte binding's declarations under LLVM's names (the same constants). -/

export FVM.Memory.Binding (
  BAcc.lab_loc BAcc.lab_mode aacc_lab acc_eq_of_byte acc_eq_of_max accs_bmode akey_of_key
  akey_sibling_accs akey_sibling_of_greaches bch bkmax eq_of_getElem?_range exists_group
  exists_keeps exists_keepsNTJ exists_readSrc_fun getD_range_map grp_eq_of_max jacc_facts
  keyAt_of_greaches keyAt_sibling_eid_of_greaches keyAt_sibling_of_greaches key_le_of_max
  key_of_akey key_of_norm keyed_of_greaches le_bkmax locOk_accs locOk_of_greaches
  loc_of_greaches mode_plab_of_not_mem norm_of_greaches sib_key_le srcK srcK_facts)

variable {E O : Type}

section
variable {sm : SplitModel ByteMode ByteLoc Byte O} {race : LlvmRule O} {obs : E → Option O}

local notation "bL" => llvmBinding sm race obs

/-- **The decoder is nonempty** (`Binding.Lawful.choose_nonempty`) for a model extensible by groups
of events at their initial values (`llvmInit`, `hext`): after a `pre`-consistent log the guessing
memory reaches, every request of a thread no event joins has a choice keeping the log
`pre`-consistent (`exists_keeps`, `Binding.pre_append_group`). -/
theorem llvm_choose_nonempty
    (hext : ∀ (t : Nat) (G : Graph ByteMode ByteLoc Byte O) (es : List (BLab O × Option Eid)),
      ExtList llvmInit t G es → G.Wf → sm.pre G → (∀ a, G.lab a ≠ some (.join t)) →
        (G.snocs t es).Wf ∧ sm.pre (G.snocs t es))
    (H : BLog E) (m : Unit) (hG : (bL).GReaches H m) (t : Tid) {β : Type} (q : BReq β)
    (hP : (bL).Pre H) (hJ : (bL).NotJoined H t) : ∃ c, (bL).choose H t q c :=
  byte_choose_nonempty hext H m hG t q hP hJ

end

section
variable {sm : SplitModel ByteMode ByteLoc Byte O} {race : LlvmRule O} {obs : E → Option O}

local notation "bN" => llvmBinding (sm.withNoTearJ ByteMode.group ByteMode.idx) race obs

/-- **The decoder under no tearing among joint sources is nonempty**, for a model extensible by
groups of events at their initial values (`llvmInit`, `hext`). -/
theorem llvmNT_choose_nonempty
    (hext : ∀ (t : Nat) (G : Graph ByteMode ByteLoc Byte O) (es : List (BLab O × Option Eid)),
      ExtList llvmInit t G es → G.Wf → sm.pre G → (∀ a, G.lab a ≠ some (.join t)) →
        (G.snocs t es).Wf ∧ sm.pre (G.snocs t es))
    (H : BLog E) (m : Unit) (hG : (bN).GReaches H m) (t : Tid) {β : Type} (q : BReq β)
    (hP : (bN).Pre H) (hJ : (bN).NotJoined H t) : ∃ c, (bN).choose H t q c :=
  byteNTJ_choose_nonempty hext H m hG t q hP hJ

end

/-- **The model of a fit base and update atomicity is extensible by groups** of events at their
initial values (`llvmInit`): SC and RC11 (`ExtList.snocs_pre`, `ExtList.snocs_pre_rc11`), with
update atomicity among the joint sources of a reading bounded at a sink (`ExtList.snocs_preJ`,
`ExtList.snocs_preJ_rc11`). -/
theorem llvmCore_ext {b : LlvmBase O} {u : LlvmUpd O} (hb : b.Ok) (hu : u.Ok) :
    ∀ (t : Nat) (G : Graph ByteMode ByteLoc Byte O) (es : List (BLab O × Option Eid)),
      ExtList llvmInit t G es → G.Wf → (llvmCore b u).pre G →
        (∀ a, G.lab a ≠ some (.join t)) →
          (G.snocs t es).Wf ∧ (llvmCore b u).pre (G.snocs t es) :=
  byteCore_ext hb hu

/-- **The decoder of a fit index is nonempty** (`Binding.Lawful.choose_nonempty`): with torn atomic
reads allowed (`llvm_choose_nonempty`) or no tearing among joint sources
(`llvmNT_choose_nonempty`), from the extensibility of its base and update atomicity
(`llvmCore_ext`). -/
theorem llvmModel_choose_nonempty {ix : LlvmIx O} (h : ix.Ok) {race : LlvmRule O}
    {obs : E → Option O} (H : BLog E) (m : Unit)
    (hG : (llvmBinding (llvmModel ix) race obs).GReaches H m) (t : Tid) {β : Type} (q : BReq β)
    (hP : (llvmBinding (llvmModel ix) race obs).Pre H)
    (hJ : (llvmBinding (llvmModel ix) race obs).NotJoined H t) :
    ∃ c, (llvmBinding (llvmModel ix) race obs).choose H t q c :=
  byteModel_choose_nonempty h H m hG t q hP hJ

/-- **The SC binding's decoder is nonempty** (`llvmModel_choose_nonempty`). -/
theorem llvmSC_choose_nonempty {race : LlvmRule O} {obs : E → Option O} (H : BLog E)
    (m : Unit) (hG : (llvmBinding llvmSCModel race obs).GReaches H m) (t : Tid) {β : Type}
    (q : BReq β) (hP : (llvmBinding llvmSCModel race obs).Pre H)
    (hJ : (llvmBinding llvmSCModel race obs).NotJoined H t) :
    ∃ c, (llvmBinding llvmSCModel race obs).choose H t q c :=
  llvmModel_choose_nonempty (ix := BIx.sc) BIx.sc_ok H m hG t q hP hJ

/-- **The RC11 binding's decoder is nonempty**, for a release sequence that only loops at a sink
of program order (`RC11.rs11_loops`, `RC11.rs20_loops`). -/
theorem llvmRC11_choose_nonempty {rs : RE ByteMode ByteLoc Byte O} (hrs : RC11.RsLoops rs)
    {race : LlvmRule O} {obs : E → Option O} (H : BLog E)
    (m : Unit) (hG : (llvmBinding (llvmRC11Model rs) race obs).GReaches H m) (t : Tid) {β : Type}
    (q : BReq β) (hP : (llvmBinding (llvmRC11Model rs) race obs).Pre H)
    (hJ : (llvmBinding (llvmRC11Model rs) race obs).NotJoined H t) :
    ∃ c, (llvmBinding (llvmRC11Model rs) race obs).choose H t q c :=
  llvmModel_choose_nonempty (ix := BIx.rc11 rs) (BIx.rc11_ok hrs) H m hG t q hP hJ

/-- **The decoder of the SC binding without tearing among joint sources is nonempty.** -/
theorem llvmSCNT'_choose_nonempty {race : LlvmRule O} {obs : E → Option O} (H : BLog E)
    (m : Unit) (hG : (llvmBinding llvmSCModelNT' race obs).GReaches H m) (t : Tid) {β : Type}
    (q : BReq β) (hP : (llvmBinding llvmSCModelNT' race obs).Pre H)
    (hJ : (llvmBinding llvmSCModelNT' race obs).NotJoined H t) :
    ∃ c, (llvmBinding llvmSCModelNT' race obs).choose H t q c :=
  llvmModel_choose_nonempty (ix := { base := .sc, upd := .all, tear := .ntj })
    { base := trivial, upd := trivial, tear := LlvmTear.ntj_ne } H m hG t q hP hJ

end LLVM2Lean.IR
