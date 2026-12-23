import FVM.Libraries.Memory.Binding.Bytes.Lab
import FVM.Libraries.Memory.Binding.Basic
import FVM.Libraries.Concurrency.Model.Init
import FVM.Libraries.Memory.WeakModels.Extension.RC11.Extend
import FVM.Libraries.Memory.WeakModels.Extension.JointUpd
import FVM.Libraries.Memory.Binding.RaceVal

/-!
# The byte binding's requests and its two memories

What a binding (`FVM.Memory.Binding.Binding`, `FVM.Libraries.Memory.Binding.Basic`) needs at byte labels
(`FVM.Libraries.Memory.Binding.Bytes.Lab`): the requests its memories answer, the guessing memory
with its oracle choices, the sequential memory, and the labels of a request (`qlab`). An instance's
heap issues these requests from its own memory operations.

**Requests** (`BReq`) are at the level of one access: read the bytes of a location, write bytes
to it, update it (read, then maybe write, atomically), or a fence, each with its mode and its group
(the access it is, `ByteMode.grp`). An update carries its function from the bytes read to the bytes
written (`none`: no write, a failed compare-exchange), and answers the bytes read: what the update
makes of them is the thread's to compute after the request. So no request fails (`Err := Empty`),
and the binding's error independence (`err_indep`) holds; an instance's errors come from its own
checks, before or after the request, whatever the choice.

**Labels** (`BReq.qlab`): the request's access label (`BReq.ilab`: an update that does not write
is a read at its failure mode), expanded to bytes (`ILab.expand`) in the request's group.

**The guessing memory** has no state of its own: an operation is a request with its choices
(`GOp β := (q : BReq Md Blk V β) × q.Ch`). A read chooses each byte's value and the coherence key
of the write it reads from (none: the initial value); a write chooses coherence keys (the models'
coherence orders are per location, a byte); an update chooses both. Its accesses (`accs`) carry
the keys in their mode (`AMd`: the byte mode, the source key, the write key), one access per byte.

**One coherence key per untorn request** (`keyIx`): the bytes of a write or update whose mode is
untorn (`ModeClass.untorn`, the language's, by default the atomic modes) all take the request's key,
the first of its choice; any other write takes one key per byte. Per byte, two atomic exchanges of
one two-byte location could be ordered one way at byte 0 and the other way at byte 1 and read torn
values. With one key, two untorn requests are ordered the same way at every byte they share; racing
writes that may tear may disagree per byte. The models, which judge each byte alone,
still accept the graphs of the per-byte choices: the binding does not log them, and declares so by
its admissibility (`OneKey`, `Binding.adm`), which decoder completeness reads. The condition is not
a model's: the DRF-SC witness rebuilds coherence (`Graph.RaceValOk.scOn_setCo_lock`,
`FVM.Libraries.Memory.Binding.DRF.LockRv`). Two atomic accesses of different extents that overlap
get one order too: the runs where they are ordered differently at two bytes are dropped, and those
are racy runs (the two are apart, `ByteMode.apart_def`); so do two untorn accesses of different
extents. Whether the choices make a consistent run
is the model's judgement of the log (`Binding.Cons`), and the decoder offers the choices that keep
the log `pre`-consistent (`keeps`).

**The sequential memory** (`srun`) is a map from bytes to bytes, every byte at its initial value
at first (`ByteInitAt.initAt`).

**The bindings** (`byteBase`, `byteBinding`): to a split model over byte labels whose sourceless
reads read the initial value, with what a race does (`BRule`, a `RaceRule` at byte labels) and the
kinds of the pool's own faults (`PoolKinds`, with no default: the binding gives them to the pool
program of every program run over it, `Binding.prog_poolKinds`); the pool's threads are the
model's (`Tid.enc`), and the post-UB rule is truncation (`stop`).

**The models, indexed** (`byteModel`, `BIx`): a base (SC, or RC11 or coherence-only over a release
sequence, `BBase`), an update atomicity (every update atomic at every byte, or among the joint
sources of a reading, `BUpd`), and a tearing rule (torn reads allowed, no tearing among untorn
sources, no tearing among joint sources, or no tearing in coherence, `BTear`); a language names the
usual ones by their presets (`BIx.sc`, `BIx.rc11`, `BIx.coh`: every update atomic at every byte, torn
reads allowed; each fit, `BIx.sc_ok`, and `BIx.rc11_ok` and `BIx.coh_ok` over a release sequence
that only loops at a sink) rather than by position. **The bindings, indexed**
(`byteBind`): the binding to an index's model with what a race does (`BRace`: nothing beyond the
model, no race being an error, or the race rule, under which a racing read reads `ByteInit.v₀`,
possibly with a condition on the whole run beside it, `SplitModel.withFin`). Their obligations are
stated once over the index: on whole runs (`byteModel_okW`,
`FVM.Libraries.Memory.Binding.Bytes.Lawful`; `byteBind_lawfulW`,
`FVM.Libraries.Memory.Binding.Bytes.Rule`) for an index that is fit (`BIx.Ok`: the release sequence
only loops at a sink, the joint reading is bounded at a sink, and the tearing rule is not `nt`) and,
for a condition on the whole run, one that every well-formed one-thread graph the model accepts
meets (`BRace.Ok`), and in order (`byteModel_truncExact`; `byteModel_ok`, `byteBind_lawful`) for one
whose base is fit in order besides (`BBase.InOrder`: SC or RC11; coherence-only admits load
buffering and is not truncation-exact). The per-access joint reading at byte labels is `byteAccJ`.
What this module proves of every model: label fidelity (`lab_faithful`), error independence
(`err_indep`), soundness of the decoder (`choose_sound`); the remaining obligations are
`FVM.Libraries.Memory.Binding.Bytes.Lawful`'s. -/
namespace FVM.Memory.Binding

open FVM FVM.Concurrency FVM.Memory.WeakModels
open ByteInit (v₀)
open ByteInitAt (initAt)

/-! ## Requests -/

/-- **A request of the byte binding**: one access, with its mode and group. -/
inductive BReq (Md Blk V : Type) : Type → Type where
  /-- read the bytes of `x` with mode `m`, in group `g`: answers the bytes read -/
  | read (m : Md) (g : Nat) (x : AccLoc Blk) : BReq Md Blk V (List V)
  /-- write `bs` to `x` with mode `m`, in group `g` -/
  | write (m : Md) (g : Nat) (x : AccLoc Blk) (bs : List V) : BReq Md Blk V Unit
  /-- update `x`: read its bytes, then write `f` of them with mode `m` when `f` gives bytes, or
  else only read with the failure mode `mf`; in group `g`; answers the bytes read -/
  | upd (m mf : Md) (g : Nat) (x : AccLoc Blk) (f : List V → Option (List V)) :
      BReq Md Blk V (List V)
  /-- a fence with mode `m`, in group `g`, naming the location `x` in its byte mode: it reads and
  writes nothing, and the location is data of its event (a block an instance marks, or a location
  of size zero) -/
  | fence (m : Md) (g : Nat) (x : AccLoc Blk) : BReq Md Blk V Unit

/-- The group of a request. -/
def BReq.grp {Md Blk V : Type} : {β : Type} → BReq Md Blk V β → Nat
  | _, .read _ g _ | _, .write _ g _ _ | _, .upd _ _ g _ _ | _, .fence _ g _ => g

section
variable {Md Blk V : Type} [ByteInit V]

/-- `bs` cut or padded with `ByteInit.v₀` to `n` bytes: what an access of `n` bytes reads of an
answer. An update's function reads its answer so (`BReq.ilab`), so that its labels depend on the
bytes the labels show and nothing else, which decoder completeness needs (`byte_choose_onto`). -/
def padB (bs : List V) (n : Nat) : List V := (List.range n).map fun i => bs.getD i v₀

namespace BReq

/-- **The access label of a request answered `v`**: a read of the bytes answered, a write of the
bytes written, an update of the bytes answered and the bytes its function gives (a read at the
failure mode when it gives none), a fence. -/
def ilab {O : Type} : {β : Type} → BReq Md Blk V β → β → ILab Md Blk V O
  | _, .read m _ x, v => .rd m x v
  | _, .write m _ x bs, _ => .wr m x bs
  | _, .upd m mf _ x f, rb =>
    match f (padB rb x.size) with
    | some wb => .upd m x rb wb
    | none => .rd mf x rb
  | _, .fence m _ _, _ => .fence m

/-- **The binding's labels of a request answered `v`**: its access label, byte by byte, in its
group; a fence's one label names its location in its byte mode. -/
def qlab [Inhabited Blk] {O : Type} : {β : Type} → BReq Md Blk V β → β → List (BLab Md Blk V O)
  | _, q@(.read ..), v => ILab.expand q.grp (q.ilab v)
  | _, q@(.write ..), v => ILab.expand q.grp (q.ilab v)
  | _, q@(.upd ..), v => ILab.expand q.grp (q.ilab v)
  | _, .fence m g x, _ => [.fence ⟨m, g, x, 0⟩]

end BReq

end

/-! ## The guessing memory -/

/-- A byte's choice: its value and the coherence key of the write it reads from (none: the initial
value). -/
abbrev BCh (V : Type) := V × Option Nat

/-- The access modes of the guessing memory: the byte mode, the source key of a read, the coherence
key of a write. -/
abbrev AMd (Md Blk : Type) := ByteMode Md Blk × Option Nat × Option Nat

/-- The accesses of the guessing memory. -/
abbrev BAcc (Md Blk V : Type) := Access (ByteLoc Blk) V (AMd Md Blk)

/-- **The oracle choices of a request**: a read's byte choices, a write's coherence keys (byte `i`
takes the `keyIx`-th: the first for every byte of an untorn write), an update's byte choices and
keys, none for a fence. -/
def BReq.Ch {Md Blk V : Type} : {β : Type} → BReq Md Blk V β → Type
  | _, .read .. => List (BCh V)
  | _, .write .. => List Nat
  | _, .upd .. => List (BCh V) × List Nat
  | _, .fence .. => Unit

/-- The byte mode of byte `i` of an access of mode `m`, group `g`, at `x`. -/
abbrev BReq.bm {Md Blk : Type} (m : Md) (g : Nat) (x : AccLoc Blk) (i : Nat) : ByteMode Md Blk :=
  ⟨m, g, x, i⟩

/-- **The key byte `i` of a write or update of mode `m` takes**, as an index in its choice of keys:
the first for every byte of an untorn access (one key per request), the `i`-th for one that may
tear. Untorn is the language's (`ModeClass.untorn`, by default the atomic modes), as no tearing
reads it. -/
def keyIx {Md : Type} [ModeClass Md] (m : Md) (i : Nat) : Nat := if ModeClass.untorn m then 0 else i

theorem keyIx_le {Md : Type} [ModeClass Md] (m : Md) (i : Nat) : keyIx m i ≤ i := by
  unfold keyIx; split <;> omega

/-- **At FVM's default, the key is the atomic one**: at a mode type whose untorn modes are its
atomic ones (`ModeClass.UntornAtomic`), byte `i` takes the first key for an atomic access and the
`i`-th for a plain one, the rewrite for a proof that unfolds `keyIx` to atomicity. -/
theorem keyIx_default {Md : Type} [ModeClass Md] (h : ModeClass.UntornAtomic Md) (m : Md)
    (i : Nat) : keyIx m i = if ModeClass.atomic m then 0 else i := by
  rw [keyIx, h m]

section
variable {Md Blk V : Type} [ByteInit V]

/-- The `n` values of byte choices `c`, `ByteInit.v₀` past its end. -/
def vals (c : List (BCh V)) (n : Nat) : List V :=
  (List.range n).map fun i => (c.getD i (v₀, none)).1

/-- **The answer a choice gives**: the bytes chosen, for a read or an update. -/
def BReq.gans : {β : Type} → (q : BReq Md Blk V β) → q.Ch → β
  | _, .read _ _ x, c => vals c x.size
  | _, .write .., _ => ()
  | _, .upd _ _ _ x _, c => vals c.1 x.size
  | _, .fence .., _ => ()

end

section
variable {Md Blk V : Type} [ModeClass Md] [ByteInit V]

namespace BReq

/-- **The accesses of a request with a choice**, one per byte, the keys in their modes: a read's
byte `i` reads the value chosen from the source chosen; a write's byte `i` writes the `i`-th byte
at the `keyIx`-th key (the first for every byte of an untorn write); an update's byte `i` reads as
a read and writes the `i`-th byte its function gives at the `keyIx`-th key, or only reads at the
failure mode; a fence is one access with its mode. -/
def accs : {β : Type} → (q : BReq Md Blk V β) → q.Ch → List (BAcc Md Blk V)
  | _, .read m g x, c => (List.range x.size).map fun i =>
      .read (x.byte i) (c.getD i (v₀, none)).1 (bm m g x i, (c.getD i (v₀, none)).2, none)
  | _, .write m g x bs, k => (List.range x.size).map fun i =>
      .write (x.byte i) (bs.getD i v₀) (bm m g x i, none, some (k.getD (keyIx m i) 0))
  | _, .upd m mf g x f, (c, k) =>
    match f (vals c x.size) with
    | some wb => (List.range x.size).map fun i =>
        .update (x.byte i) (c.getD i (v₀, none)).1 (wb.getD i v₀)
          (bm m g x i, (c.getD i (v₀, none)).2, some (k.getD (keyIx m i) 0))
    | none => (List.range x.size).map fun i =>
        .read (x.byte i) (c.getD i (v₀, none)).1 (bm mf g x i, (c.getD i (v₀, none)).2, none)
  | _, .fence m g x, _ => [.fence (bm m g x 0, none, none)]

end BReq

end

/-- The guessing memory's operations: a request with its choices. -/
abbrev GOp (Md Blk V : Type) (β : Type) := (q : BReq Md Blk V β) × q.Ch

section
variable {Md Blk V : Type} [ModeClass Md] [ByteInit V]

/-- How the guessing memory carries a request's choices. -/
def gdecode : Decode (BReq Md Blk V) (GOp Md Blk V) where
  Ch q := q.Ch
  dec q c := ⟨q, c⟩
  erase o := o.1
  erase_dec _ _ := rfl

/-- **The guessing memory**: no state; an operation answers its choice. -/
def grun {β : Type} (o : GOp Md Blk V β) (_ : Unit) : Except Empty (β × Unit) :=
  .ok (o.1.gans o.2, ())

/-- The accesses of an operation. -/
def gacc {β : Type} (o : GOp Md Blk V β) (_ : Unit) (_ : β) (_ : Unit) : List (BAcc Md Blk V) :=
  o.1.accs o.2

end

/-! ## The sequential memory -/

/-- The sequential memory's state: every byte's content. -/
abbrev SMem (Blk V : Type) := ByteLoc Blk → V

section
variable {Md Blk V : Type} [DecidableEq Blk] [ByteInit V] [ByteInitAt Blk V]

/-- The memory before any write: every byte at its initial value (`ByteInitAt.initAt`). -/
def SMem.init : SMem Blk V := initAt

/-- The bytes of `x` in `s`. -/
def SMem.read (s : SMem Blk V) (x : AccLoc Blk) : List V :=
  (List.range x.size).map fun i => s (x.byte i)

/-- `bs` written to `x` (`ByteInit.v₀` past its end). -/
def SMem.write (s : SMem Blk V) (x : AccLoc Blk) (bs : List V) : SMem Blk V := fun c =>
  if x.Has c then bs.getD (c.2 - x.off) v₀ else s c

/-- **The sequential memory**: a read answers the bytes, a write writes them, an update reads,
then writes what its function gives; a fence does nothing. -/
def srun : {β : Type} → BReq Md Blk V β → SMem Blk V → Except Empty (β × SMem Blk V)
  | _, .read _ _ x, s => .ok (s.read x, s)
  | _, .write _ _ x bs, s => .ok ((), s.write x bs)
  | _, .upd _ _ _ x f, s =>
    match f (s.read x) with
    | some wb => .ok (s.read x, s.write x wb)
    | none => .ok (s.read x, s)
  | _, .fence .., s => .ok ((), s)

end

/-! ## One key per untorn request -/

section
variable {Md Blk V : Type} [ModeClass Md] [DecidableEq Blk]

/-- **The key of an untorn write**: a writing access (a write or an update) whose byte mode is
untorn (`ModeClass.untorn`) gives its key (`0` when it has none, as `BAcc.norm` keys it); any other
access none. -/
def BAcc.akey : BAcc Md Blk V → Option Nat
  | .write _ _ (mb, _, k) | .update _ _ _ (mb, _, k) =>
    if ModeClass.untorn mb then some (k.getD 0) else none
  | _ => none

/-- **One key per untorn request**, the byte bindings' admissibility (`Binding.adm`): the untorn
writing accesses of a request's list share one key. The guessing memory's accesses have it
(`oneKey_accs`); a list of per-byte keys for an untorn request does not, though the models may
accept its graph. -/
def OneKey (as : List (BAcc Md Blk V)) : Prop :=
  ∀ a ∈ as, ∀ a' ∈ as, ∀ k k', a.akey = some k → a'.akey = some k' → k = k'

/-- A byte of an access of mode `m` keyed at the `keyIx`-th key of `k` has an untorn key only when
`m` is untorn, and then it is the first. -/
theorem akey_keyIx {m : Md} {g : Nat} {x : AccLoc Blk} {i : Nat} {k : List Nat} {kk : Nat}
    (h : (if ModeClass.untorn (BReq.bm m g x i) then some ((some (k.getD (keyIx m i) 0)).getD 0)
      else none) = some kk) : ModeClass.untorn m = true ∧ kk = k.getD 0 0 := by
  by_cases hm : ModeClass.untorn m = true
  · simp only [ByteMode.untorn_eq, hm, ↓reduceIte, keyIx, Option.getD_some, Option.some.injEq] at h
    exact ⟨hm, h.symm⟩
  · simp [ByteMode.untorn_eq, hm] at h

/-- The `keyIx`-th key of an untorn byte is the first. -/
theorem akey_of_untorn {m : Md} (g : Nat) (x : AccLoc Blk) (i : Nat) (k : List Nat)
    (hm : ModeClass.untorn m = true) :
    (if ModeClass.untorn (BReq.bm m g x i) then some ((some (k.getD (keyIx m i) 0)).getD 0)
      else none) = some (k.getD 0 0) := by
  simp [ByteMode.untorn_eq, hm, keyIx]

variable [ByteInit V]

/-- **The guessing memory's accesses have one key per untorn request.** -/
theorem oneKey_accs {β : Type} (q : BReq Md Blk V β) (c : q.Ch) : OneKey (q.accs c) := by
  cases q with
  | read m g x =>
    intro a ha _ _ k _ hk
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp ha
    simp [BAcc.akey] at hk
  | write m g x bs =>
    intro a ha a' ha' k k' hk hk'
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp ha
    obtain ⟨j, -, rfl⟩ := List.mem_map.mp ha'
    exact (akey_keyIx hk).2.trans (akey_keyIx hk').2.symm
  | upd m mf g x f =>
    obtain ⟨c, k⟩ := c
    intro a ha a' ha' kk kk' hk hk'
    simp only [BReq.accs] at ha ha'
    split at ha
    · rename_i wb hf
      rw [hf] at ha'
      obtain ⟨i, -, rfl⟩ := List.mem_map.mp ha
      obtain ⟨j, -, rfl⟩ := List.mem_map.mp ha'
      exact (akey_keyIx hk).2.trans (akey_keyIx hk').2.symm
    · obtain ⟨i, -, rfl⟩ := List.mem_map.mp ha
      simp [BAcc.akey] at hk
  | fence m g x =>
    intro a ha _ _ k _ hk
    simp only [BReq.accs, List.mem_singleton] at ha
    subst ha
    simp [BAcc.akey] at hk

end

/-! ## The bindings -/

/-- The log entries of the byte bindings. -/
abbrev BLog (Md Blk V E : Type) := List (Ev E (BAcc Md Blk V))

section
variable {Md Blk V E O : Type} [ModeClass Md] [DecidableEq Blk] [Inhabited Blk] [ByteInit V]
  [ByteInitAt Blk V]

/-- **What a race does in a byte binding**: a race rule (`RaceRule`) at byte labels. -/
abbrev BRule (Md Blk V O : Type) := RaceRule (ByteMode Md Blk) (ByteLoc Blk) V O

/-- **The byte binding to the model `sm`** (sourceless reads read the initial value,
`SplitModel.withInit`), what a race does being `race`, the pool's own faults of the kinds `π`
(`Binding.poolKinds`), a thread's own event observed by `obs`, pool thread `t` read as the model's
`thr t`, with no decoder; its admissible accesses have one key per untorn request (`OneKey`).
No default for `π`, since the binding gives these kinds to the pool program of every program run
over it (`Binding.prog_poolKinds`), so a language passes its own, the ones its launch uses, or
FVM's (`PoolKinds.default`). -/
abbrev byteBase (sm : SplitModel (ByteMode Md Blk) (ByteLoc Blk) V O) (race : BRule Md Blk V O)
    (π : PoolKinds) (obs : E → Option O) (thr : Tid → Nat) :
    Binding (BReq Md Blk V) Empty E (ByteMode Md Blk) (ByteLoc Blk) V O where
  model := sm
  obs := obs
  thr := thr
  Op := GOp Md Blk V
  μ := Unit
  D := gdecode
  run := grun
  init := ()
  AMd := AMd Md Blk
  mode := Prod.fst
  K := Nat
  rsrc a := a.2.1
  wkey a := a.2.2
  acc := gacc
  σ := SMem Blk V
  runSeq := srun
  initSeq := SMem.init
  qlab q v := q.qlab v
  choose _ _ _ _ _ := True
  rule := race
  poolKinds := π
  adm := OneKey
  postUB := .stop

/-- **The decoder on many threads**: the choices that keep the log `pre`-consistent. `pre`
reads no kinds of the pool's faults, so the log is judged with FVM's (`PoolKinds.default`), and the
decoder is the same whatever kinds the binding has. -/
def keeps (sm : SplitModel (ByteMode Md Blk) (ByteLoc Blk) V O) (race : BRule Md Blk V O)
    (obs : E → Option O) (H : BLog Md Blk V E) (t : Tid) {β : Type} (q : BReq Md Blk V β)
    (c : q.Ch) : Prop :=
  (byteBase sm race PoolKinds.default obs Tid.enc).Pre (H ++ tagAccs t (q.accs c))

/-- **The byte binding to `sm` on many threads**: the pool's threads are the model's, the decoder
keeps the log `pre`-consistent, the pool's own faults are of the kinds `π`. No default for `π`,
since the binding gives these kinds to the pool program of every program run over it
(`Binding.prog_poolKinds`), so a language passes its own, the ones its launch uses, or FVM's
(`PoolKinds.default`). -/
abbrev byteBinding (sm : SplitModel (ByteMode Md Blk) (ByteLoc Blk) V O) (race : BRule Md Blk V O)
    (π : PoolKinds) (obs : E → Option O) :
    Binding (BReq Md Blk V) Empty E (ByteMode Md Blk) (ByteLoc Blk) V O :=
  { byteBase sm race π obs Tid.enc with choose := fun H t _ q c => keeps sm race obs H t q c }

end

/-! ## The models and bindings, indexed -/

/-- **The base model of a byte binding.** -/
inductive BBase (Md Blk V O : Type) where
  /-- sequential consistency -/
  | sc
  /-- RC11 over the release sequence `rs` -/
  | rc11 (rs : RE (ByteMode Md Blk) (ByteLoc Blk) V O)
  /-- coherence-only over the release sequence `rs`: RC11 without no-thin-air
  (`acyclic (po ∪ rf)`), `FVM.Libraries.Memory.WeakModels.Coh` -/
  | coh (rs : RE (ByteMode Md Blk) (ByteLoc Blk) V O)

/-- **Update atomicity**: every update atomic at every byte (`all`, C++'s reading), or atomic only
towards the joint sources of a reading and read in two parts otherwise (`joint J`,
`FVM.Libraries.Memory.WeakModels.Extension.JointUpd`). -/
inductive BUpd (Md Blk V O : Type) where
  /-- every update atomic at every byte -/
  | all
  /-- update atomicity among the joint sources of `J` -/
  | joint (J : JointRel (ByteMode Md Blk) (ByteLoc Blk) V O)

/-- **Tearing**: torn reads allowed (`torn`), no tearing among untorn sources (`nt`,
`Graph.NoTear`), no tearing among joint sources (`ntj`, `Graph.NoTearJ`), or no tearing in coherence
(`ntc`, `Graph.NoTearC`: an untorn read takes no byte from a write coherence-before the write, at
that byte, of the access it reads another byte from, whatever its sources). Untorn is the language's
(`ModeClass.untorn`, by default the atomic modes). -/
inductive BTear where
  /-- torn reads allowed -/
  | torn
  /-- no tearing among untorn sources -/
  | nt
  /-- no tearing among joint sources -/
  | ntj
  /-- no tearing in coherence -/
  | ntc
  deriving DecidableEq

/-- Torn reads allowed is not no tearing among untorn sources. -/
theorem BTear.torn_ne : BTear.torn ≠ .nt := by decide

/-- No tearing among joint sources is not no tearing among untorn sources. -/
theorem BTear.ntj_ne : BTear.ntj ≠ .nt := by decide

/-- No tearing in coherence is not no tearing among untorn sources. -/
theorem BTear.ntc_ne : BTear.ntc ≠ .nt := by decide

/-- **The index of a byte model**: its base, update atomicity and tearing rule. -/
structure BIx (Md Blk V O : Type) where
  /-- the base model -/
  base : BBase Md Blk V O
  /-- update atomicity -/
  upd : BUpd Md Blk V O
  /-- the tearing rule -/
  tear : BTear

/-- **What a race does in a byte binding**: nothing beyond the model (`model`: no race,
`RaceRule.none`, the model deciding every read), or the race rule (`rule rs`: a racing read,
measured with RC11's happens-before over `rs`, names no source and reads `ByteInit.v₀`,
`RaceRule.raceVal`, `FVM.Libraries.Memory.Binding.Bytes.Rule`), possibly with a condition `W` on
the whole run beside it (`ruleW rs W`, `SplitModel.withFin`): one that may read whether an access
races, so that it belongs with the rule rather than with the model, which stays truncation-exact. -/
inductive BRace (Md Blk V O : Type) where
  /-- a racing read gets a value the model gives it -/
  | model
  /-- a racing read, under RC11's happens-before over `rs`, reads `ByteInit.v₀` -/
  | rule (rs : RE (ByteMode Md Blk) (ByteLoc Blk) V O)
  /-- the race rule over `rs`, and the whole run meets `W` -/
  | ruleW (rs : RE (ByteMode Md Blk) (ByteLoc Blk) V O)
      (W : Graph (ByteMode Md Blk) (ByteLoc Blk) V O → Prop)

end FVM.Memory.Binding

namespace FVM.Concurrency

section
variable {Md X V O : Type}

/-- **A split model with a condition `W` on the whole run beside its own**: `fin ∧ W`, `pre`
unchanged. -/
def SplitModel.withFin (s : SplitModel Md X V O) (W : Graph Md X V O → Prop) :
    SplitModel Md X V O where
  pre := s.pre
  fin G := s.fin G ∧ W G
  hb := s.hb
  pre_restrict := s.pre_restrict

end

end FVM.Concurrency

namespace FVM.Memory.Binding

open FVM FVM.Concurrency FVM.Memory.WeakModels
open ByteInit (v₀)
open ByteInitAt (initAt)

section
variable {Md Blk V E O : Type} [ModeClass Md] [DecidableEq Blk] [Inhabited Blk] [ByteInit V]
  [ByteInitAt Blk V]

/-- **The model of a base and an update atomicity**, over bytes that start at the initial value,
torn reads allowed. -/
abbrev byteCore : BBase Md Blk V O → BUpd Md Blk V O → SplitModel (ByteMode Md Blk)
    (ByteLoc Blk) V O
  | .sc, .all => SC.splitInit initAt
  | .rc11 rs, .all => RC11.splitInit initAt rs
  | .coh rs, .all => Coh.splitInit initAt rs
  | .sc, .joint J => SC.splitInitJ ByteMode.group ByteMode.idx initAt J
  | .rc11 rs, .joint J => RC11.splitInitJ ByteMode.group ByteMode.idx initAt rs J
  | .coh rs, .joint J => Coh.splitInitJ ByteMode.group ByteMode.idx initAt rs J

/-- **The byte model of an index**: its base and update atomicity, under its tearing rule, over the
language's untorn accesses (`ModeClass.untorn`, through the byte modes). -/
abbrev byteModel (ix : BIx Md Blk V O) : SplitModel (ByteMode Md Blk) (ByteLoc Blk) V O :=
  match ix.tear with
  | .torn => byteCore ix.base ix.upd
  | .nt => (byteCore ix.base ix.upd).withNoTear ByteMode.group ByteMode.idx
  | .ntj => (byteCore ix.base ix.upd).withNoTearJ ByteMode.group ByteMode.idx
  | .ntc => (byteCore ix.base ix.upd).withNoTearC ByteMode.group ByteMode.idx

/-- **The byte binding of an index**, with what a race does, the pool's own faults of the kinds
`π`. No default for `π`, since the binding gives these kinds to the pool program of every program
run over it (`Binding.prog_poolKinds`), so a language passes its own, the ones its launch uses, or
FVM's (`PoolKinds.default`). -/
abbrev byteBind (ix : BIx Md Blk V O) (race : BRace Md Blk V O) (π : PoolKinds)
    (obs : E → Option O) : Binding (BReq Md Blk V) Empty E (ByteMode Md Blk) (ByteLoc Blk) V O :=
  match race with
  | .model => byteBinding (byteModel ix) RaceRule.none π obs
  | .rule rs => byteBinding ((byteModel ix).raceVal rs (Lab.ReadsVal v₀))
      (RaceRule.raceVal rs (Lab.ReadsVal v₀)) π obs
  | .ruleW rs W => byteBinding (((byteModel ix).raceVal rs (Lab.ReadsVal v₀)).withFin W)
      (RaceRule.raceVal rs (Lab.ReadsVal v₀)) π obs

end

section
variable {Md Blk V O : Type} [ModeClass Md] [DecidableEq Blk]

/-- **A base the obligations on whole runs hold for**: the release sequence of RC11 or of
coherence-only only loops at a sink of program order (`RC11.RsLoops`). -/
def BBase.Ok : BBase Md Blk V O → Prop
  | .sc => True
  | .rc11 rs => RC11.RsLoops rs
  | .coh rs => RC11.RsLoops rs

/-- **A base fit for runs judged in order**: its models are truncation-exact. SC and RC11 are;
coherence-only is not, as it admits load buffering (`FVM.Tests.Memory.WeakModels.Coh`), and
a binding to it is judged on whole runs only (`FVM.Libraries.Memory.Binding.Whole`). -/
def BBase.InOrder : BBase Md Blk V O → Prop
  | .sc | .rc11 _ => True
  | .coh _ => False

/-- **An update atomicity the obligations hold for**: the joint reading is bounded at a sink
(`JointRel.Bounded`), as the per-event one is. -/
def BUpd.Ok : BUpd Md Blk V O → Prop
  | .all => True
  | .joint J => J.Bounded

/-- **An index the obligations on whole runs hold for** (`BOkW`, `byteBind_lawfulW`): a fit base and
update atomicity, and a tearing rule other than `nt` (no tearing among untorn sources: its decoder
may be empty and one-thread agreement fails). The obligations in order (`BOk`, `byteBind_lawful`)
ask besides a base fit for runs judged in order (`BBase.InOrder`), whose models are
truncation-exact. -/
structure BIx.Ok (ix : BIx Md Blk V O) : Prop where
  /-- the base is fit -/
  base : ix.base.Ok
  /-- the update atomicity is fit -/
  upd : ix.upd.Ok
  /-- the tearing rule is not `nt` -/
  tear : ix.tear ≠ .nt

/-- **The SC index**: sequential consistency, every update atomic at every byte, torn reads
allowed. A language names it rather than writing its three fields by position. -/
abbrev BIx.sc : BIx Md Blk V O := { base := .sc, upd := .all, tear := .torn }

/-- **The RC11 index over the release sequence `rs`**: every update atomic at every byte, torn reads
allowed. -/
abbrev BIx.rc11 (rs : RE (ByteMode Md Blk) (ByteLoc Blk) V O) : BIx Md Blk V O :=
  { base := .rc11 rs, upd := .all, tear := .torn }

/-- **The coherence-only index over the release sequence `rs`**: every update atomic at every byte,
torn reads allowed. -/
abbrev BIx.coh (rs : RE (ByteMode Md Blk) (ByteLoc Blk) V O) : BIx Md Blk V O :=
  { base := .coh rs, upd := .all, tear := .torn }

omit [ModeClass Md] [DecidableEq Blk] in
/-- **The SC index is fit.** -/
theorem BIx.sc_ok : (BIx.sc : BIx Md Blk V O).Ok := ⟨trivial, trivial, BTear.torn_ne⟩

omit [ModeClass Md] [DecidableEq Blk] in
/-- **The RC11 index is fit** over a release sequence that only loops at a sink
(`RC11.RsLoops`). -/
theorem BIx.rc11_ok {rs : RE (ByteMode Md Blk) (ByteLoc Blk) V O} (h : RC11.RsLoops rs) :
    (BIx.rc11 rs).Ok :=
  ⟨h, trivial, BTear.torn_ne⟩

omit [ModeClass Md] [DecidableEq Blk] in
/-- **The coherence-only index is fit** over a release sequence that only loops at a sink
(`RC11.RsLoops`). -/
theorem BIx.coh_ok {rs : RE (ByteMode Md Blk) (ByteLoc Blk) V O} (h : RC11.RsLoops rs) :
    (BIx.coh rs).Ok :=
  ⟨h, trivial, BTear.torn_ne⟩

omit [ModeClass Md] [DecidableEq Blk] in
/-- **A fit index stays fit under another tearing rule** than no tearing among untorn sources
(`BTear.nt`, whose decoder may be empty, `BIx.Ok`). -/
theorem BIx.Ok.withTear {ix : BIx Md Blk V O} (h : ix.Ok) {t : BTear} (ht : t ≠ .nt) :
    ({ ix with tear := t } : BIx Md Blk V O).Ok :=
  ⟨h.base, h.upd, ht⟩

omit [ModeClass Md] [DecidableEq Blk] in
/-- **A fit index stays fit under another update atomicity** that is fit. -/
theorem BIx.Ok.withUpd {ix : BIx Md Blk V O} (h : ix.Ok) {u : BUpd Md Blk V O} (hu : u.Ok) :
    ({ ix with upd := u } : BIx Md Blk V O).Ok :=
  ⟨h.base, hu, h.tear⟩

/-- **What a race reading needs for lawfulness, over the model `sm`**: nothing, but for a
condition `W` on the whole run beside the race rule (`ruleW rs W`), which must hold of every
well-formed graph of one thread that `sm` accepts. A one-thread run has no race, so the rule is the
model there (`byteBind_lawfulW`, `FVM.Libraries.Memory.Binding.Bytes.Rule`). -/
def BRace.Ok (race : BRace Md Blk V O) (sm : SplitModel (ByteMode Md Blk) (ByteLoc Blk) V O) :
    Prop :=
  match race with
  | .model | .rule _ => True
  | .ruleW _ W => ∀ (t : Nat) (G : Graph (ByteMode Md Blk) (ByteLoc Blk) V O),
      (∀ e, G.mem e → e.tid = t) → G.Wf → sm.cons G → W G

/-! ## The per-access joint reading -/

/-- **The last byte of its access**: its index is the access's size less one. -/
def ByteMode.last (m : ByteMode Md Blk) : Bool := m.idx + 1 == m.acc.size

/-- **The per-access joint reading at byte labels** (`JointRel.acc`): a source is joint when it is
atomic, of the reader's extent, and every byte of the reader's access, from its first to its last
(`ByteMode.last`), reads the byte at its index of one write access, from such a source.
`JointRel.acc` asks only that consecutive bytes read consecutive bytes of one write access; at byte
labels a joint source has the reader's whole location (its mode is not apart,
`ByteMode.apart_def`), so byte `i` reads byte `i`. -/
abbrev byteAccJ : JointRel (ByteMode Md Blk) (ByteLoc Blk) V O :=
  JointRel.acc ByteMode.group ByteMode.idx ByteMode.last

end

/-! ## Obligations that hold for every model -/

section
variable {Md Blk V E O : Type} [ModeClass Md] [DecidableEq Blk] [Inhabited Blk] [ByteInit V]
  [ByteInitAt Blk V]
  {sm : SplitModel (ByteMode Md Blk) (ByteLoc Blk) V O} {race : BRule Md Blk V O} {π : PoolKinds}
  {obs : E → Option O}

theorem vals_length (c : List (BCh V)) (n : Nat) : (vals c n).length = n := by simp [vals]

theorem vals_getElem? (c : List (BCh V)) {n i : Nat} (h : i < n) :
    (vals c n)[i]? = some (c[i]?.getD (v₀, none)).1 := by
  simp [vals, h, List.getD_eq_getElem?_getD]

/-- The values of byte choices have the location's size already. -/
theorem padB_vals (c : List (BCh V)) (n : Nat) : padB (vals c n) n = vals c n := by
  unfold padB
  conv => rhs; unfold vals
  apply List.map_congr_left
  intro i hi
  simp only [List.mem_range] at hi
  simp [List.getD_eq_getElem?_getD, vals_getElem? c hi]

omit [DecidableEq Blk] [ByteInitAt Blk V] in
/-- The access of a guessing operation, as a label: the byte labels of the request, at the
answer the choice gives. -/
theorem accs_lab {β : Type} (q : BReq Md Blk V β) (c : q.Ch) :
    (q.accs c).map
        (fun a => ((Access.lab a : Lab (AMd Md Blk) (ByteLoc Blk) V O).mapMd Prod.fst)) =
      q.qlab (q.gans c) := by
  cases q with
  | read m g x =>
    change List (BCh V) at c
    simp only [BReq.accs, BReq.qlab, BReq.ilab, BReq.grp, BReq.gans, ILab.expand, List.map_map]
    apply List.map_congr_left
    intro i hi
    simp only [List.mem_range] at hi
    simp [Access.lab, Lab.mapMd, vals_getElem? _ hi, List.getD_eq_getElem?_getD]
  | write m g x bs =>
    simp only [BReq.accs, BReq.qlab, BReq.ilab, BReq.grp, ILab.expand, List.map_map]
    apply List.map_congr_left
    intro i _
    simp [Access.lab, Lab.mapMd]
  | upd m mf g x f =>
    obtain ⟨c, k⟩ := c
    simp only [BReq.accs, BReq.qlab, BReq.ilab, BReq.grp, BReq.gans]
    rw [padB_vals]
    cases hf : f (vals c x.size) with
    | some wb =>
      simp only [ILab.expand, List.map_map]
      apply List.map_congr_left
      intro i hi
      simp only [List.mem_range] at hi
      simp [Access.lab, Lab.mapMd, vals_getElem? _ hi, List.getD_eq_getElem?_getD]
    | none =>
      simp only [ILab.expand, List.map_map]
      apply List.map_congr_left
      intro i hi
      simp only [List.mem_range] at hi
      simp [Access.lab, Lab.mapMd, vals_getElem? _ hi, List.getD_eq_getElem?_getD]
  | fence m g x => rfl

omit [ModeClass Md] [DecidableEq Blk] [Inhabited Blk] [ByteInitAt Blk V] in
/-- The guessing memory answers every operation with its choice. -/
theorem grun_eq {β : Type} {o : GOp Md Blk V β} {m m' : Unit} {v : β}
    (h : grun o m = .ok (v, m')) : v = o.1.gans o.2 := by
  simp only [grun, Except.ok.injEq, Prod.mk.injEq] at h
  exact h.1.symm

/-- **Label fidelity** (`Lawful.lab_faithful`): the guessing memory's accesses label as the
request's byte labels at its answer, for every model. -/
theorem lab_faithful (thr : Tid → Nat) : (byteBase sm race π obs thr).LabFaithful := by
  intro β q c m v m' h
  simp only [grun, Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, -⟩ := h
  exact accs_lab q c

theorem lab_faithful' : (byteBinding sm race π obs).LabFaithful := by
  intro β q c m v m' h
  simp only [grun, Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, -⟩ := h
  exact accs_lab q c

/-- **Error independence** (`Lawful.err_indep`): no request fails, whatever the choice. -/
theorem err_indep (_H : BLog Md Blk V E) (m : Unit) {β : Type} (q : BReq Md Blk V β)
    (c c' : q.Ch) (e : Empty) :
    (byteBinding sm race π obs).run ((byteBinding sm race π obs).D.dec q c) m = .error e →
      (byteBinding sm race π obs).run ((byteBinding sm race π obs).D.dec q c') m = .error e :=
  e.elim

/-- **Soundness of the decoder** (`Lawful.choose_sound`): a chosen answer keeps a `pre`-consistent
log `pre`-consistent, by definition. -/
theorem choose_sound (H : BLog Md Blk V E) (m : Unit) (t : Tid) {β : Type} (q : BReq Md Blk V β)
    (c : q.Ch) (v : β) (m' : Unit) (hc : (byteBinding sm race π obs).choose H t q c)
    (_ : (byteBinding sm race π obs).run ((byteBinding sm race π obs).D.dec q c) m = .ok (v, m')) :
    (byteBinding sm race π obs).Pre (H ++ (byteBinding sm race π obs).evs t
      ((byteBinding sm race π obs).D.dec q c) m v m') := hc

omit [Inhabited Blk] [ByteInit V] in
/-- **The byte model of a base fit in order is truncation-exact** (`Lawful.trunc_exact`): SC and
RC11, with update atomicity at every byte or among the joint sources of any reading, are, and no
tearing among untorn sources or among joint sources keeps it (`TruncExact.withNoTear`,
`TruncExact.withNoTearJ`). Coherence-only is not (`BBase.InOrder`). -/
theorem byteModel_truncExact (ix : BIx Md Blk V O) (ho : ix.base.InOrder := by exact trivial) :
    (byteModel ix).TruncExact := by
  obtain ⟨b, u, t⟩ := ix
  have hc : (byteCore b u).TruncExact := by
    cases b <;> cases u
    · exact SC.truncExact_init _
    · exact SC.truncExact_initJ _ _ _
    · exact RC11.truncExact_init _ _
    · exact RC11.truncExact_initJ _ _ _ _
    · exact ho.elim
    · exact ho.elim
  cases t
  · exact hc
  · exact hc.withNoTear
  · exact hc.withNoTearJ
  · exact hc.withNoTearC

end

end FVM.Memory.Binding
