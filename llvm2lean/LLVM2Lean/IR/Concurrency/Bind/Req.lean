import LLVM2Lean.IR.Concurrency.Bind.ByteLab
import FVM.Libraries.Memory.Binding.Bytes.Req
import FVM.Libraries.Memory.Binding.UpdNone
import FVM.Core.Choice.Partial
import FVM.Libraries.Concurrency.Pool.Replay
import FVM.Libraries.Memory.WeakModels.Extension.Update
import LLVM2Lean.IR.Gpu.Barrier

/-!
# The LLVM binding's requests and its two memories

(docs: memory model and atomic orderings, "The bindings to the memory models"; memory model and
atomic orderings, "The heaps the semantics runs over")

What a binding (`FVM.Memory.Binding.Binding`, `FVM/Libraries/Memory/Binding/Basic.lean`) needs of LLVM:
the requests its memories answer, the guessing memory with its oracle choices, the sequential
memory, and the labels of a request (`qlab`). They are the byte binding's
(`FVM/Libraries/Memory/Binding/Bytes/Req.lean`: `BReq`, `byteBinding`, `byteModel`, `byteBind`), at
LLVM's modes, blocks and bytes with the initial values `llvmInit` (`Bind/ByteLab.lean`); the names
below are LLVM's for them. The heap that issues these requests from LLVM's content requests (`CReq`)
is the guessing heap (`IR/Concurrency/Bind/Guess.lean`).

**Requests** (`BReq`) are at the level of one access: read the bytes of a location, write bytes
to it, update it (read, then maybe write, atomically), or a fence, each with its mode and its group
(the access it is, `ByteMode.grp`). An update carries its function from the bytes read to the bytes
written (`none`: no write, a failed `cmpxchg`), and answers the bytes read: what the update makes
of them (its result, or its error, `cmpxchg` on poison) is the thread's to compute after the
request. So no request fails (`Err := Empty`), and the binding's error independence (`err_indep`)
holds; the errors of LLVM's accesses come from the block records, which the guessing heap checks
on its own copy of them, before or after the request, whatever the choice (`Bind/Guess.lean`).

**Labels** (`BReq.qlab`): the request's access label (`BReq.ilab`, as `Inst.label?` gives it: an
update that does not write is a read at its failure mode), expanded to bytes (`ILab.expand`,
`FVM/Libraries/Memory/Binding/Bytes/Lab.lean`, exported in `Bind/ByteLab.lean`) in the request's
group.

**The guessing memory** has no state of its own, as the toy's (`FVM/Tests/Memory/Binding/
ToyLang.lean`): an operation is a request with its choices (`Op β := (q : BReq β) × q.Ch`).
A read chooses each byte's value and the coherence key of the write it reads from (none: the
initial value, `llvmInit`); a write chooses coherence keys (the models' coherence orders are per
location, a byte); an update chooses both. Its accesses (`accs`) carry the keys in their mode
(`AMd`: the byte mode, the source key, the write key), one access per byte.

**One coherence key per atomic request** (`keyIx`): the bytes of an atomic write or update all take
the request's key, the first of its choice; a plain write takes one key per byte. LangRef gives a
set of perfectly overlapping `monotonic` (or stronger) accesses one modification order and puts an
update immediately after such a write it reads in it (`c46feed:4217-4227`); `unordered` accesses get
no such order (`c46feed:4247-4248`), and take one key here too, which constrains no run of a
spawning module, where `unordered` is unsupported (`Bind/Guess.lean`). Per byte, two exchanges of
one `i16` could be ordered one way at byte 0 and the other way at byte 1 and read torn values
(`LLVM2Lean/Tests/IR/Concurrency/Bind/Key.lean`). With one key, two atomic requests are ordered the same way
at every byte they share. Plain racing writes may disagree per byte, as LangRef lets them (a read
among them is `undef`). The models, which judge each byte alone, still accept the graphs of the
per-byte choices: the binding does not log them, and declares so by its admissibility (`OneKey`,
`Binding.adm`), which decoder completeness reads. The condition is not a model's: the DRF-SC witness
rebuilds coherence (`Graph.RaceValOk.scOn_setCo_lock`, `Binding/DRF/LockRv.lean`). Two atomic accesses of
different extents that overlap get one order too, which LangRef does not ask (they race, and a read
among them is `undef`, poison under the race rule): the runs where they are ordered differently at
two bytes are dropped, racy runs only.
Whether the choices make a consistent run is the model's judgement of the log (`Binding.Cons`),
and the decoder offers the choices that keep the log `pre`-consistent (`keeps`).

**The sequential memory** (`srun`) is a map from bytes to bytes, at their initial values
(`llvmInit`) at first: content bytes poison, as `Mem.byteAt` reads an unwritten byte
(`IR/Memory/Mem.lean`), and the liveness bytes live.

**The bindings** (`llvmBase`, `llvmBinding`): to a split model over byte labels whose sourceless
reads read their bytes' initial values (`llvmInit`), with a race rule (`LlvmRule`); the pool's threads are
the model's (`Tid.enc`), and the post-UB rule is truncation (`stop`), as the toy's.

**LLVM's default** (`llvmDefault`, its model `llvmDefaultModel`): coherence-only (RC11 without
no-thin-air) over `rs20`, an update atomic towards every write it reads (`JointRel.any`), no
tearing in coherence (`Graph.NoTearC`), under LangRef's race rule, with an update that reads no
write seeing its coherence predecessor (`LlvmUpdNoneOk`, judged on the whole run beside the rule);
the only base and race reading that report at least LangRef's UB (its docstring says why, and what
it under-reports). Its RC11 variant (`llvmDefaultRC11`) has RC11 over `rs20` as its base; the two
agree on every log with an acyclic accepted revaluation (`llvmDefault_wcons_iff_rc11`,
`Bind/Poison.lean`), which Theorem B gives on logs with plain races (`Bind/PlainRaces.lean`).

**The models, indexed** (`llvmModel`, `LlvmIx`): a base (SC, or RC11 or coherence-only over a
release sequence, `LlvmBase`), an update atomicity (every update atomic at every byte, or among the
joint sources of a reading, `LlvmUpd`), and a tearing rule (torn atomic reads allowed, no tearing
among untorn sources, no tearing among joint sources, or no tearing in coherence, `LlvmTear`).
**The bindings, indexed** (`llvmBind`): the binding to an index's model with what a race does
(`LlvmRace`: nothing beyond the model, or LangRef's race rule, possibly with a condition on the
whole run beside it). The named models and bindings below are abbreviations of these. Their
obligations are stated once over the index: on whole runs (`llvmModel_okW`, `Bind/Lawful.lean`;
`llvmBind_lawfulW`, `Bind/Poison.lean`) for an index that is fit (`LlvmIx.Ok`: the release
sequence only loops at a sink, the joint reading is bounded at a sink, and the tearing rule is not
`nt`, no tearing among untorn sources, whose model `llvmSCModelNT` has no binding) and, for a
condition on the whole run, one every well-formed one-thread graph of the model meets
(`BRace.Ok`), and in order (`llvmModel_truncExact`;
`llvmModel_ok`, `llvmBind_lawful`) for one whose base is fit in order besides (`LlvmBase.InOrder`:
SC or RC11; coherence-only admits load buffering and is not truncation-exact). On an LLVM module (`tprogG` over the
guessing heap) nothing reads the race rule: what a binding reports there is its threads'
faults (`PostUB.Reports`), and race UB (`Binding.Behaves.race`) is defined for request programs only. So
on LLVM programs the bindings to SC and RC11 (`llvmSC`, `llvmRC11`) give a racing read a value
the model gives it; LangRef's race rule, a racing read reads poison, is
the bindings `llvmSCPoison` and `llvmRC11Poison` (`Bind/Poison.lean`). Beside them,
`llvmSCNT'` and `llvmRC11NT'` bind the models without tearing among joint sources
(`llvmSCModelNT'`): an atomic read does not tear between atomic writes of its extent. And
`llvmSCJ`, `llvmRC11J` (with `llvmSCJNT'`, `llvmRC11JNT'`) bind the models with **update
atomicity among joint sources** (`llvmSCModelJ`): an update is atomic towards a source of its
extent that is atomic (`c46feed:4224-4227`), and is read in two parts, its read then its write,
after any other source, where `llvmSCModel` keeps it atomic at every byte. LangRef makes
`atomicrmw` and a successful `cmpxchg` atomic towards whatever write they read
(`c46feed:12805-12807`, `12659`, `12711-12713`, read through C++'s rule, `c46feed:4192-4195`), so
these per-event instruments accept runs LangRef forbids; the default's reading is every source
(`JointRel.any`). What this module proves of them: label
fidelity (`lab_faithful`), error independence (`err_indep`), soundness of the decoder
(`choose_sound`), each for every model; the remaining obligations are `Bind/Lawful.lean`'s.
-/


namespace LLVM2Lean.IR

open LLVM2Lean FVM FVM.Concurrency FVM.Memory.Binding FVM.Memory.WeakModels

/-! The byte binding's declarations under LLVM's names (the same constants). -/

export FVM.Memory.Binding (
  BReq.read BReq.write BReq.upd BReq.fence BReq.bm OneKey accs_lab akey_keyIx akey_of_untorn
  choose_sound err_indep gacc gdecode grun grun_eq keeps keyIx keyIx_le lab_faithful
  lab_faithful' oneKey_accs padB padB_vals srun vals vals_getElem? vals_length)

/-! ## Requests and the two memories -/

/-- **A request of the LLVM binding** (`FVM.Memory.Binding.BReq`): one access, with its mode and group. -/
abbrev BReq := FVM.Memory.Binding.BReq AccMode BlockId Byte

/-- A byte's choice: its value and the coherence key of the write it reads from (none: the byte's
initial value, `llvmInit`). -/
abbrev BCh := FVM.Memory.Binding.BCh Byte

/-- The access modes of the guessing memory: the byte mode, the source key of a read, the coherence
key of a write. -/
abbrev AMd := FVM.Memory.Binding.AMd AccMode BlockId

/-- The accesses of the guessing memory. -/
abbrev BAcc := FVM.Memory.Binding.BAcc AccMode BlockId Byte

/-- The guessing memory's operations: a request with its choices. -/
abbrev GOp := FVM.Memory.Binding.GOp AccMode BlockId Byte

/-- The sequential memory's state: every byte's value, its initial value at first (`llvmInit`). -/
abbrev SMem := FVM.Memory.Binding.SMem BlockId Byte

/-- The log entries of the LLVM bindings. -/
abbrev BLog (E : Type) := FVM.Memory.Binding.BLog AccMode BlockId Byte E

/-! ## The bindings -/

variable {E O : Type}

/-- **What a race does in an LLVM binding** (`BRule`: a race rule at byte labels). The bindings to a
model alone take `RaceRule.none`: on an LLVM module nothing reads a binding's race rule (module
doc), so a racing read gets a value the model gives it. LangRef's rule is `llvmRaceRule`. -/
abbrev LlvmRule (O : Type) := BRule AccMode BlockId Byte O

/-- **LangRef's race rule over `rs`** (`RaceRule.raceVal`): races measured with RC11's
happens-before over `rs`, a racing read names no source and reads poison. -/
abbrev llvmRaceRule (rs : RE ByteMode ByteLoc Byte O) : LlvmRule O :=
  RaceRule.raceVal rs (Lab.ReadsVal Byte.poison)

/-- **The LLVM binding to the model `sm`** (`byteBase`: sourceless reads read their initial values,
`llvmInit`), races leading to `race`, the pool's own faults of the launch's kinds (`launchKinds`:
every barrier fault UB), a thread's own event observed by `obs`, pool thread `t` read as the
model's `thr t`, with no decoder; its admissible accesses have one key per atomic request
(`OneKey`). -/
abbrev llvmBase (sm : SplitModel ByteMode ByteLoc Byte O) (race : LlvmRule O)
    (obs : E → Option O) (thr : Tid → Nat) : Binding BReq Empty E ByteMode ByteLoc Byte O :=
  byteBase sm race launchKinds obs thr

/-- **The LLVM binding to `sm` on many threads** (`byteBinding`): the pool's threads are the
model's, the decoder keeps the log `pre`-consistent (`keeps`), the pool's own faults are of the
launch's kinds (`launchKinds`). -/
abbrev llvmBinding (sm : SplitModel ByteMode ByteLoc Byte O) (race : LlvmRule O)
    (obs : E → Option O) : Binding BReq Empty E ByteMode ByteLoc Byte O :=
  byteBinding sm race launchKinds obs

/-! ## The models and bindings, indexed -/

/-- **The base model of an LLVM binding** (`BBase`): SC, or RC11 or coherence-only over a release
sequence. -/
abbrev LlvmBase (O : Type) := BBase AccMode BlockId Byte O

/-- **Update atomicity** (`BUpd`): every update atomic at every byte, or among the joint sources of
a reading. -/
abbrev LlvmUpd (O : Type) := BUpd AccMode BlockId Byte O

/-- **Tearing** (`BTear`): torn atomic reads allowed, no tearing among untorn sources, no tearing
among joint sources, or no tearing in coherence. -/
abbrev LlvmTear := BTear

/-- Torn atomic reads allowed is not no tearing among untorn sources. -/
theorem LlvmTear.torn_ne : (BTear.torn : LlvmTear) ≠ .nt := BTear.torn_ne

/-- No tearing among joint sources is not no tearing among untorn sources. -/
theorem LlvmTear.ntj_ne : (BTear.ntj : LlvmTear) ≠ .nt := BTear.ntj_ne

/-- No tearing in coherence is not no tearing among untorn sources. -/
theorem LlvmTear.ntc_ne : (BTear.ntc : LlvmTear) ≠ .nt := BTear.ntc_ne

/-- **The index of an LLVM model** (`BIx`): its base, update atomicity and tearing rule. -/
abbrev LlvmIx (O : Type) := BIx AccMode BlockId Byte O

/-- **The model of a base and an update atomicity** (`byteCore`), over bytes that start at
`llvmInit`, torn atomic reads allowed. -/
abbrev llvmCore : LlvmBase O → LlvmUpd O → SplitModel ByteMode ByteLoc Byte O := byteCore

/-- **The LLVM model of an index** (`byteModel`): its base and update atomicity, under its tearing
rule. -/
abbrev llvmModel (ix : LlvmIx O) : SplitModel ByteMode ByteLoc Byte O := byteModel ix

/-- **What a race does in an LLVM binding** (`BRace`): nothing beyond the model (`model`: race
rule `RaceRule.none`, which no LLVM run reads, so a racing read gets a value the model gives it), or
LangRef's rule (`rule rs`: a racing read, measured with RC11's happens-before over `rs`, names no
source and reads poison; race rule `llvmRaceRule rs`, `Bind/Poison.lean`), possibly with a
condition `W` on the whole run beside it (`ruleW rs W`, `SplitModel.withFin`: one that reads
whether an access races, as the default's `LlvmUpdNoneOk`). -/
abbrev LlvmRace (O : Type) := BRace AccMode BlockId Byte O

/-- **The LLVM binding of an index**, with what a race does (`byteBind`), the pool's own faults of
the launch's kinds (`launchKinds`). -/
abbrev llvmBind (ix : LlvmIx O) (race : LlvmRace O) (obs : E → Option O) :
    Binding BReq Empty E ByteMode ByteLoc Byte O :=
  byteBind ix race launchKinds obs

/-- **A base the obligations hold for** (`BBase.Ok`): the release sequence of RC11 or of
coherence-only only loops at a sink of program order. -/
abbrev LlvmBase.Ok (b : LlvmBase O) : Prop := BBase.Ok b

/-- **An update atomicity the obligations hold for** (`BUpd.Ok`): the joint reading is bounded at a
sink. -/
abbrev LlvmUpd.Ok (u : LlvmUpd O) : Prop := BUpd.Ok u

/-- **A base fit for runs judged in order** (`BBase.InOrder`): SC and RC11, whose models are
truncation-exact; not coherence-only. -/
abbrev LlvmBase.InOrder (b : LlvmBase O) : Prop := BBase.InOrder b

/-- **An index the obligations on whole runs hold for** (`BIx.Ok`): a fit base and update
atomicity, and a tearing rule other than `nt` (no tearing among untorn sources: its decoder may be
empty and one-thread agreement fails, `llvmSCModelNT`). The obligations in order ask besides a base
fit in order (`LlvmBase.InOrder`). -/
abbrev LlvmIx.Ok (ix : LlvmIx O) : Prop := BIx.Ok ix

/-- **SC over bytes that start at `llvmInit`.** Per byte: an atomic read whose bytes read from two
atomic writes of its extent (a torn read) is consistent, which over-approximates LLVM's runs
(`llvmSCModelNT'` forbids it). A mixed-size pair of atomic accesses (different extents, overlapping)
is a race under LangRef (`c46feed:4138-4146`), whose read is `undef`; per byte the model sees two
atomic accesses and gives the read defined bytes, which under-approximates. The race rule counts
such a pair as a race (`Graph.ApartRace`, `llvmSCPoison`).

**An update is atomic at every byte, whatever it reads**: coherence-right after its source, which
is C++'s reading of a read-modify-write, and an update that reads no write is first in coherence.
LangRef makes `atomicrmw` and a successful `cmpxchg` atomic towards whatever write they read
(`c46feed:12805-12807`, `12659`, `12711-12713`, read through C++'s rule, `c46feed:4192-4195`; the
perfectly overlapping case is `c46feed:4224-4227`), so on updates that read a write this model is
LangRef's: it drops an exchange reading two plain bytes that happen before it, placed in the
modification order after an `i16` store unordered with it (`LLVM2Lean/Tests/IR/Concurrency/Bind/Key.lean`,
`logW3`), as LangRef does. On updates that read no write it drops runs LangRef allows: two
`monotonic` exchanges of never-written memory both read `undef` (`c46feed:4155-4156`), and both
cannot be first (`LLVM2Lean/Tests/IR/Concurrency/Bind/AtomicSources.lean`, `lostUMono_not_all`). The
default's reading keeps them (`LlvmUpdNoneOk`).
-/
abbrev llvmSCModel : SplitModel ByteMode ByteLoc Byte O := llvmModel BIx.sc

/-- **RC11 over the release sequence `rs`, over bytes that start at `llvmInit`**, torn atomic reads
allowed as for `llvmSCModel`. -/
abbrev llvmRC11Model (rs : RE ByteMode ByteLoc Byte O) : SplitModel ByteMode ByteLoc Byte O :=
  llvmModel (BIx.rc11 rs)

/-- **SC over bytes that start at `llvmInit`, without tearing among untorn sources** (`Graph.NoTear`
on the byte accesses: an access is its group, its thread and its first byte's event). It is not
bound: with mixed-size atomic accesses in a log it has no extension for some reads (an atomic read
after an atomic write and a smaller atomic write inside it, both happening before it, must read the
latest write at each byte, which tears). `llvmSCModelNT'` does not have this problem. -/
abbrev llvmSCModelNT : SplitModel ByteMode ByteLoc Byte O :=
  llvmModel { base := .sc, upd := .all, tear := .nt }

/-- **RC11 over `rs`, over bytes that start at `llvmInit`, without tearing among untorn sources** (as
`llvmSCModelNT`). -/
abbrev llvmRC11ModelNT (rs : RE ByteMode ByteLoc Byte O) : SplitModel ByteMode ByteLoc Byte O :=
  llvmModel { base := .rc11 rs, upd := .all, tear := .nt }

/-- **SC over bytes that start at `llvmInit`, without tearing among joint sources**
(`Graph.NoTearJ`: an access is its group, its thread and its first byte's event, the byte's position
its index `ByteMode.idx`). The bytes of an atomic read that read atomic writes of the read's extent
read them from one write access: LangRef's rule that a read returning a defined value does not tear
(`c46feed:4165-4168`), on the sources of one extent. A byte read from an atomic write of another
extent is not constrained: the two accesses are apart (`ByteMode.apart_eq`), they race, and LangRef
gives the read `undef` (`c46feed:4138-4146`), which these per-byte models do not (the race rule
does, `llvmSCPoisonNT'`). Bytes read from plain writes or the initial value are not constrained
either (as `Graph.NoTear`), an over-approximation. Its decoder is nonempty
(`llvmSCNT'_choose_nonempty`, `Bind/Extend.lean`): the coherence-latest writes of the read's extent
at its bytes are one write access, since an atomic request has one key and its bytes are consecutive
events of its thread. -/
abbrev llvmSCModelNT' : SplitModel ByteMode ByteLoc Byte O :=
  llvmModel { base := .sc, upd := .all, tear := .ntj }

/-- **RC11 over `rs`, over bytes that start at `llvmInit`, without tearing among joint sources** (as
`llvmSCModelNT'`). -/
abbrev llvmRC11ModelNT' (rs : RE ByteMode ByteLoc Byte O) : SplitModel ByteMode ByteLoc Byte O :=
  llvmModel { base := .rc11 rs, upd := .all, tear := .ntj }

/-- **The LLVM binding to SC**, race rule `RaceRule.none`. Nothing applied to an LLVM module reads the
race rule (module doc): on LLVM programs a racing read gets a value SC gives it. LangRef's race rule is `llvmSCPoison` (`Bind/Poison.lean`). -/
abbrev llvmSC (obs : E → Option O) : Binding BReq Empty E ByteMode ByteLoc Byte O :=
  llvmBind BIx.sc .model obs

/-- **The LLVM binding to RC11** over the release sequence `rs`, race rule `RaceRule.none`; on LLVM
programs a racing read gets a value RC11 gives it (module doc).
LangRef's race rule is `llvmRC11Poison` (`Bind/Poison.lean`). -/
abbrev llvmRC11 (rs : RE ByteMode ByteLoc Byte O) (obs : E → Option O) :
    Binding BReq Empty E ByteMode ByteLoc Byte O :=
  llvmBind (BIx.rc11 rs) .model obs

/-- **The LLVM binding to SC without tearing among joint sources** (`llvmSCModelNT'`), race
rule `RaceRule.none`, read on LLVM programs as `llvmSC` is. -/
abbrev llvmSCNT' (obs : E → Option O) : Binding BReq Empty E ByteMode ByteLoc Byte O :=
  llvmBind { base := .sc, upd := .all, tear := .ntj } .model obs

/-- **The LLVM binding to RC11 over `rs` without tearing among joint sources**
(`llvmRC11ModelNT'`), race rule `RaceRule.none`. -/
abbrev llvmRC11NT' (rs : RE ByteMode ByteLoc Byte O) (obs : E → Option O) :
    Binding BReq Empty E ByteMode ByteLoc Byte O :=
  llvmBind { base := .rc11 rs, upd := .all, tear := .ntj } .model obs

/-- **SC over bytes that start at `llvmInit`, with update atomicity among joint sources**
(`SC.catJ`, `FVM/Libraries/Concurrency/Model/Extension/JointUpd.lean`). An update stays atomic
towards a source that is atomic and of its extent (joint, `Lab.jointSrc`: LangRef's perfectly
overlapping `monotonic` or stronger write, `c46feed:4224-4227`); one that reads a plain write, an
atomic write of another extent, or no write (the initial value: no write happens before it,
`c46feed:4155-4157`) is read in two parts, its read before its write, and writes may come between
its source and itself in coherence. The bytes of an access are one access (`ByteMode.group`,
`ByteMode.idx`), their read parts before their write parts. LangRef makes `atomicrmw` and a
successful `cmpxchg` atomic towards whatever write they read (`c46feed:12805-12807`, `12711-12713`,
read through C++'s rule, `c46feed:4192-4195`), so this instrument accepts runs LangRef forbids: a
lost update on a counter whose initializer both updates read
(`LLVM2Lean/Tests/IR/Concurrency/Bind/AtomicSources.lean`). -/
abbrev llvmSCModelJ : SplitModel ByteMode ByteLoc Byte O :=
  llvmModel { base := .sc, upd := .joint .event, tear := .torn }

/-- **RC11 over `rs`, over bytes that start at `llvmInit`, with update atomicity among joint
sources** (`RC11.catJ`; as `llvmSCModelJ`). -/
abbrev llvmRC11ModelJ (rs : RE ByteMode ByteLoc Byte O) : SplitModel ByteMode ByteLoc Byte O :=
  llvmModel { base := .rc11 rs, upd := .joint .event, tear := .torn }

/-- **SC with update atomicity among joint sources, without tearing among joint sources.** -/
abbrev llvmSCModelJNT' : SplitModel ByteMode ByteLoc Byte O :=
  llvmModel { base := .sc, upd := .joint .event, tear := .ntj }

/-- **RC11 over `rs` with update atomicity among joint sources, without tearing among joint
sources.** -/
abbrev llvmRC11ModelJNT' (rs : RE ByteMode ByteLoc Byte O) : SplitModel ByteMode ByteLoc Byte O :=
  llvmModel { base := .rc11 rs, upd := .joint .event, tear := .ntj }

/-- **The LLVM binding to SC with update atomicity among joint sources** (`llvmSCModelJ`), race
rule `RaceRule.none`, read on LLVM programs as `llvmSC` is. -/
abbrev llvmSCJ (obs : E → Option O) : Binding BReq Empty E ByteMode ByteLoc Byte O :=
  llvmBind { base := .sc, upd := .joint .event, tear := .torn } .model obs

/-- **The LLVM binding to RC11 over `rs` with update atomicity among joint sources**, race
rule `RaceRule.none`. -/
abbrev llvmRC11J (rs : RE ByteMode ByteLoc Byte O) (obs : E → Option O) :
    Binding BReq Empty E ByteMode ByteLoc Byte O :=
  llvmBind { base := .rc11 rs, upd := .joint .event, tear := .torn } .model obs

/-- **The LLVM binding to SC with update atomicity and no tearing among joint sources.** -/
abbrev llvmSCJNT' (obs : E → Option O) : Binding BReq Empty E ByteMode ByteLoc Byte O :=
  llvmBind { base := .sc, upd := .joint .event, tear := .ntj } .model obs

/-- **The LLVM binding to RC11 over `rs` with update atomicity and no tearing among joint
sources.** -/
abbrev llvmRC11JNT' (rs : RE ByteMode ByteLoc Byte O) (obs : E → Option O) :
    Binding BReq Empty E ByteMode ByteLoc Byte O :=
  llvmBind { base := .rc11 rs, upd := .joint .event, tear := .ntj } .model obs

/-! ## LLVM's default -/

/-- **The per-access joint reading at byte labels** (`byteAccJ`): a source is joint when it is
atomic, of the reader's extent, and every byte of the reader's access, from its first to its last
(`ByteMode.last`), reads the byte at its index of one write access, from such a source. An
instrument: the default makes every source joint (`JointRel.any`). -/
abbrev llvmAccJ : JointRel ByteMode ByteLoc Byte O := byteAccJ

/-- **Updates that read no write see their predecessors, at LLVM's default** (`Graph.UpdNoneOk`,
`FVM/Libraries/Memory/Binding/UpdNone.lean`): for every update that reads no write, does not race
and has a coherence-immediate predecessor, no other write to its location happens before it in the
graph where every such update reads its predecessor (`Graph.readPred`), happens-before and racing
reads RC11's over `rs20`, as the race rule's. A LangRef update reads the last write before its own
in the modification order (`atomicrmw`, `cmpxchg`: `c46feed:12805-12807`, `12711-12713`, read
through C++'s rule, `c46feed:4192-4195`), and reads `undef` only when no write to the byte happens
before it (`c46feed:4155-4156`): so an `acquire` update whose predecessor releases cannot read no
write, and two `monotonic` exchanges of never-written memory both may. It reads whether an update
races, and what happens before it once it reads its predecessor, so it is judged on whole runs,
beside the race rule (`BRace.ruleW`). -/
abbrev LlvmUpdNoneOk (G : Graph ByteMode ByteLoc Byte O) : Prop :=
  G.UpdNoneOk (RC11.hb RC11.rs20).den (Graph.racyOf (RC11.hb RC11.rs20).den)

/-- **The index of LLVM's default**: coherence-only (RC11 without no-thin-air) over the C++20
release sequence, every update atomic towards the write it reads (`JointRel.any`), no tearing in
coherence (`BTear.ntc`). -/
abbrev llvmDefaultIx : LlvmIx O := { base := .coh RC11.rs20, upd := .joint .any, tear := .ntc }

/-- **The index of the default's RC11 variant**: the default's with RC11 over the C++20 release
sequence as its base, no-thin-air included. -/
abbrev llvmDefaultRC11Ix : LlvmIx O := { base := .rc11 RC11.rs20, upd := .joint .any, tear := .ntc }

/-- **What a race does at LLVM's default**: LangRef's race rule, races measured with RC11's
happens-before over `rs20`, and beside it, on the whole run, updates that read no write see their
predecessors (`LlvmUpdNoneOk`). -/
abbrev llvmDefaultRace : LlvmRace O := .ruleW RC11.rs20 LlvmUpdNoneOk

/-- **LLVM's default model**: coherence-only over `rs20` (RC11 without no-thin-air) on bytes that
start at `llvmInit`, every update atomic towards the write it reads, no atomic read torn in
coherence. LLVM's default binding (`llvmDefault`) judges its runs under LangRef's race rule over
it. It admits load buffering, so it is not truncation-exact. -/
abbrev llvmDefaultModel : SplitModel ByteMode ByteLoc Byte O := llvmModel llvmDefaultIx

/-- **The split model LLVM's default binding judges with**: LangRef's race rule over the default's
model (a racing read, measured with RC11's happens-before over `rs20`, names no source and reads
poison), and `LlvmUpdNoneOk` on the whole run beside it (`SplitModel.withFin`). -/
abbrev llvmDefaultRule : SplitModel ByteMode ByteLoc Byte O :=
  ((llvmDefaultModel (O := O)).raceVal RC11.rs20 (Lab.ReadsVal Byte.poison)).withFin LlvmUpdNoneOk

/-- **LLVM's default binding**: the default model (`llvmDefaultModel`: coherence-only over `rs20`,
every update atomic towards the write it reads, no tearing in coherence) under LangRef's race rule,
races measured with RC11's happens-before over `rs20` (a racing read names no source and reads
poison, `Bind/Poison.lean`), and, on the whole run, updates that read no write see their
predecessors (`LlvmUpdNoneOk`).

**Why this one.** Among the bases (SC, RC11 or coherence-only over `rs11` or `rs20`) and what a
race does (the model's value, or the rule), it is the only pair that reports at least LangRef's UB:
* SC drops the weak runs LangRef allows `monotonic`, `acquire` and `release` accesses (message
  passing through relaxed flags, store buffering);
* RC11 forbids `po ∪ rf` cycles, so it drops load buffering, which LangRef allows with `monotonic`
  accesses, and never reports UB reachable only through it; coherence-only is RC11 without that
  axiom (`Coh.cat`, `FVM/Libraries/Memory/WeakModels/Coh.lean`) and keeps those runs;
* `rs11`'s same-thread step synchronises where LangRef's release sequences, continued by
  read-modify-writes only (`c46feed:4261-4268`), do not, so it drops runs and hides races;
* without the rule a racing read gets a value a write wrote, where LangRef gives `undef`
  (`c46feed:4155-4162`), on which a branch is UB.

**Its update and tearing readings are LangRef's.** An update is atomic towards whatever write it
reads (`atomicrmw` and `cmpxchg`, `c46feed:12805-12807`, `12659`, `12711-12713`, read through C++'s
rule, `c46feed:4192-4195`; the perfectly overlapping case is `c46feed:4224-4227`): a plain write,
a global's initializer (logged as plain writes) and an atomic write of another extent included, so
two first locks after `pthread_mutex_init` do not both succeed
(`LLVM2Lean/Tests/IR/Concurrency/Bind/AtomicSources.lean`, `mutexFirst_not_default`). An update that reads no
write is read in two parts, its read before its write, and other writes may come before it in
coherence; `LlvmUpdNoneOk` asks that no other write happen before it once it reads its coherence
predecessor, so two `monotonic` exchanges of never-written memory both read `undef`
(`lostUMono_default`) and two `seq_cst` ones do not (`LLVM2Lean/Tests/IR/Concurrency/Bind/WholeJ.lean`,
`lostU_not_default`). An atomic read takes no byte from a write coherence-before the write, at that
byte, of an access it reads another byte from (`Graph.NoTearC`, `c46feed:4165-4168`), whatever its
sources (`tornInit_not_default`); a byte that reads no write is not constrained, as LangRef's
`undef` byte is not. No event reads from itself (`Coh.catJ`'s self-read clause): an update read in
two parts that reads its own write is a cycle of its parts, which RC11 excludes by no-thin-air and
LangRef by the update's atomicity.

**Its RC11 variant** (`llvmDefaultRC11`) has RC11 over `rs20` as its base, the rest the same. The
two agree on every log with an acyclic accepted revaluation (`LlvmAcyclicReval`,
`llvmDefault_wcons_iff_rc11`, `Bind/Poison.lean`). They do not agree on every log, even when
every atomic write releases and every atomic read acquires, and on paper not on what every program
reports either (CE-B1, `FVM/Tests/Memory/Binding/CohRC11.lean`, which checks its graphs; the
step from the program's runs to them is not formalised). Theorem B gives the agreement on a log the
default accepts with no `po ∪ rf` cycle, whose racing reads are plain loads, with no `fence seq_cst`
before one, or under P0; per module, over a named hypothesis on the accepted judged logs; and the
RC11 variant is safe whenever the default is (`Bind/PlainRaces.lean`). No decidable check on a
module is provided that gives the agreement.

**Known under-reports.** The executable rule and the interpreter (`ruleRun`, `Bind/RuleRun.lean`;
`llvm2lean-run`) report less than this binding: their non-racing reads read the latest logged write,
so they miss the weak runs, load buffering included, and an update takes all its bytes in one step,
so they miss updates that read no write read in two parts. No theorem ties them to it.

**What holds**, on whole runs only:
* the decoder is nonempty (`llvmDefault_choose_nonempty`);
* lawful as a whole (`llvmDefault_lawfulW`): its index is fit (`llvmDefaultIx_ok`), and every
  well-formed one-thread graph its model accepts meets `LlvmUpdNoneOk` (`llvmDefault_raceOk`);
* the group bridge's graph condition, on a judged graph with `po ∪ rf` acyclic, given
  `JointFirstSame` (`grpAcyclic_llvmDefault`, `Bind/WholeJ.lean`);
* DRF-SC to SC on one graph: a graph its model accepts, with no race of either kind, whose
  synchronising events are SC and which meets `LlvmUpdNoneOk`, is SC-consistent with no tearing in
  coherence (`llvmDrfScNoTear`, `Bind/WholeJ.lean`), with no convexity hypothesis.

Neither its model nor the race rule over it (`SplitModel.raceVal`) is truncation-exact. The model
admits load buffering. The rule is not closed under closed prefixes, even on acyclic graphs (a read
racing only with another thread's write does not race in the prefix without it), which no split
model with the rule's judgement can fix; `LlvmUpdNoneOk`, judged beside it, is not either
(`LLVM2Lean/Tests/IR/Concurrency/Bind/AtomicSources.lean`, `updNone_prefix_racy`, `updNone_prefix_co`). So the bridge from whole runs to
in-order runs does not apply to it, nor to its RC11 variant, whose model alone is truncation-exact
(`llvmDefaultRC11Model_truncExact`). Open obligations: the class-1 insert lemma for the accesses
class 1 keeps, those that do not write (`LlvmDefaultInsert`: under the rule an inserted write can
make a logged read racy), and the group bridge's per-access condition on a module's runs
(`JointFirstSame`, which fails for a module with a torn exchange). -/
abbrev llvmDefault (obs : E → Option O) : Binding BReq Empty E ByteMode ByteLoc Byte O :=
  llvmBind llvmDefaultIx llvmDefaultRace obs

/-- **The model of the default's RC11 variant**: the default's (`llvmDefaultModel`) with RC11 over
`rs20` as its base, so its graphs are the default model's with `po ∪ rf` acyclic
(`Coh.splitInitJ_noTearC_rc11_iff`). It is truncation-exact (`llvmDefaultRC11Model_truncExact`). -/
abbrev llvmDefaultRC11Model : SplitModel ByteMode ByteLoc Byte O := llvmModel llvmDefaultRC11Ix

/-- **The default's RC11 variant**: LangRef's race rule over the RC11 variant's model
(`llvmDefaultRC11Model`), races measured as the default measures them, and updates that read no
write seeing their predecessors as at the default (`llvmDefaultRace`). It reports no UB reachable
only through load buffering; the proofs that need truncation-exactness or `po ∪ rf` acyclicity of
the model are stated for it. -/
abbrev llvmDefaultRC11 (obs : E → Option O) : Binding BReq Empty E ByteMode ByteLoc Byte O :=
  llvmBind llvmDefaultRC11Ix llvmDefaultRace obs

/-! ## Truncation-exactness -/

/-- **Every LLVM model with a base fit in order is truncation-exact** (`byteModel_truncExact`):
SC and RC11; coherence-only, the default's base, is not (`LlvmBase.InOrder`). -/
theorem llvmModel_truncExact (ix : LlvmIx O) (ho : ix.base.InOrder := by exact trivial) :
    (llvmModel ix).TruncExact :=
  byteModel_truncExact ix ho

/-- SC and RC11, and the two with update atomicity among joint sources, are truncation-exact
(`llvmModel_truncExact`). -/
theorem llvmSC_truncExact : (llvmSCModel : SplitModel ByteMode ByteLoc Byte O).TruncExact :=
  llvmModel_truncExact _

theorem llvmRC11_truncExact (rs : RE ByteMode ByteLoc Byte O) : (llvmRC11Model rs).TruncExact :=
  llvmModel_truncExact _

theorem llvmSCJ_truncExact : (llvmSCModelJ : SplitModel ByteMode ByteLoc Byte O).TruncExact :=
  llvmModel_truncExact _

theorem llvmRC11J_truncExact (rs : RE ByteMode ByteLoc Byte O) : (llvmRC11ModelJ rs).TruncExact :=
  llvmModel_truncExact _

end LLVM2Lean.IR
