import FVM.Libraries.Memory.WeakModels.C11Ord
import FVM.Libraries.Memory.Binding.Bytes.Lab
import LLVM2Lean.IR.Syntax.Ast
import LLVM2Lean.IR.Memory.Byte
import FVM.Core.Choice.Partial
import FVM.Libraries.Memory.WeakModels.Extension.Update

/-!
# The modes, locations and labels of LLVM's accesses

(docs: memory model and atomic orderings, "Accesses as labels")

What a concurrent binding reads off each memory access of the LLVM instance, apart from the
instructions that make the accesses: the generic labels of the graph layer (`Concurrency.Lab`,
`FVM/Libraries/Concurrency/Graph/Basic.lean`) at LLVM's modes, locations and values (`ILab`). The
label of an executed instruction (`Inst.label?`) is `IR/Concurrency/Label.lean`'s.

* **Modes** (`AccMode`): `na`, a plain access, or `atom o s`, an atomic one with its ordering and
  its `syncscope`. The ordering's classification (`AccMode.atomic`, `rel`, `acq`, `sc`) is LangRef's
  (`LangRef c46feed:4186-4290`): every ordering is atomic for the race rule, `unordered` included
  ("at least one of them is not atomic", `:4138-4146`); `release`, `acq_rel` and `seq_cst`
  release, `acquire`, `acq_rel` and `seq_cst` acquire: C11's classification (`FVM.Memory.WeakModels.C11Ord`)
  of the orderings LangRef relates to C11's (`AtomicOrd.c11?`; `monotonic` is `relaxed`), which
  `unordered` is not. The classification a model reads (the
  `ModeClass` instance) is that of the mode as another thread sees it (`AccMode.across`): an
  access or fence at `syncscope("singlethread")` synchronises only within its thread
  (`:4294-4298`), so the models see a plain access (docs: memory model and atomic orderings,
  "Synchronisation scopes and unordered"). Whether such an access races with another thread's is the
  race rule's "target-specific requirements for that `syncscope`" (`:4144-4146`): the front end
  rejects it in a module that may run more than one thread (`Elab.checkSingleThreadScope`), so
  across threads only `singlethread` fences, which synchronise with nothing there, reach the models.
* **`unordered`** is atomic, but the models give every atomic access `monotonic`'s coherence, which
  LangRef says `unordered` lacks (`:4247-4248`): the guessing, logging and poisoning heaps answer
  `unsupported` for an `unordered` load or store in a module that spawns (`CReq.unordered`,
  `gOrdered`, `IR/Concurrency/LogHeap.lean`, `IR/Concurrency/Bind/Guess.lean`; docs: memory model
  and atomic orderings, "Synchronisation scopes and unordered"). On one thread the classification is
  exact, since program order orders every access.
* **Locations** (`AccLoc`, the byte binding's `FVM.Memory.Binding.AccLoc` over LLVM's blocks): the bytes
  an access touches, a block, an offset and a size. Reads are per byte (`LangRef
  c46feed:4123-4131`), so a location is a range, not a cell; atomic accesses that overlap must
  overlap exactly to act atomically (`:4202-4206`), and two that overlap otherwise race
  (`:4138-4146`). `AccLoc.mixed` tells them apart: the byte modes of two such accesses are apart
  (`ByteMode.apart_eq`), so they do not synchronise (`RE.rfS`, `RC11.sw`; only accesses of the
  exact same bytes do, `:4260-4266`) and the race rule counts them as a race (`Graph.ApartRace`,
  `IR/Concurrency/Bind/Poison.lean`).
* **Values** are the bytes: those read (before the access) and those written. A per-byte binding
  reads them byte by byte; `decode` gives the value back.
-/

namespace LLVM2Lean.IR

open LLVM2Lean FVM

/-! The byte binding's declarations under LLVM's names (the same constants). -/

export FVM.Memory.Binding (
  AccLoc.mk AccLoc.not_mixed_self AccLoc.overlaps_comm AccLoc.overlaps_of_has)

/-! ## Orderings -/

/-- **LLVM's orderings as C11's** (`FVM.Memory.WeakModels.C11Ord`), as LangRef relates them: `monotonic`
"corresponds to the C/C++ `memory_order_relaxed`" (`LangRef c46feed:4253`), and `acquire`,
`release`, `acq_rel` and `seq_cst` to C11's of their names (`:4258`, `:4267-4268`, `:4273`,
`:4283-4284`). `unordered`, atomic with no coherence (`:4247-4248`), has no C11 counterpart. -/
def AtomicOrd.c11? : AtomicOrd → Option FVM.Memory.WeakModels.C11Ord
  | .unordered => none
  | .monotonic => some .relaxed
  | .acquire => some .acquire
  | .release => some .release
  | .acqRel => some .acqRel
  | .seqCst => some .seqCst

/-- **C11's orderings as LLVM's**: `relaxed` is `monotonic`. -/
def AtomicOrd.ofC11 : FVM.Memory.WeakModels.C11Ord → AtomicOrd
  | .relaxed => .monotonic
  | .acquire => .acquire
  | .release => .release
  | .acqRel => .acqRel
  | .seqCst => .seqCst

@[simp] theorem AtomicOrd.c11?_ofC11 (o : FVM.Memory.WeakModels.C11Ord) :
    (AtomicOrd.ofC11 o).c11? = some o := by
  cases o <;> rfl

/-! ## Modes -/

/-- The mode of an access: plain (`na`) or atomic, with its ordering and scope. -/
inductive AccMode where
  | na
  | atom (o : AtomicOrd) (s : SyncScope)
  deriving DecidableEq, Repr, Inhabited

namespace AccMode

/-- The mode of a `load` or `store` with atomic part `ao`. -/
def ofAtomic : Option Atomic → AccMode
  | none => .na
  | some a => .atom a.ord a.scope

/-- The ordering, if atomic. -/
def ord? : AccMode → Option AtomicOrd
  | na => none
  | atom o _ => some o

/-- The ordering as C11's, if atomic and not `unordered` (`AtomicOrd.c11?`). -/
def c11? (m : AccMode) : Option FVM.Memory.WeakModels.C11Ord := m.ord?.bind AtomicOrd.c11?

/-- Atomic: every ordering, `unordered` included (the race rule of `LangRef c46feed:4138-4146`). -/
def atomic (m : AccMode) : Bool := m.ord?.isSome

/-- Release semantics, C11's (`C11Ord.rel`): `release`, `acq_rel`, `seq_cst` (on a write, a
read-modify-write or a fence). -/
def rel (m : AccMode) : Bool := m.c11?.any FVM.Memory.WeakModels.C11Ord.rel

/-- Acquire semantics, C11's (`C11Ord.acq`): `acquire`, `acq_rel`, `seq_cst` (on a read, a
read-modify-write or a fence). -/
def acq (m : AccMode) : Bool := m.c11?.any FVM.Memory.WeakModels.C11Ord.acq

/-- Sequentially consistent, C11's (`C11Ord.sc`): `seq_cst`. -/
def sc (m : AccMode) : Bool := m.c11?.any FVM.Memory.WeakModels.C11Ord.sc

/-- At least `monotonic`: the accesses LangRef's coherence rules and modification orders are about
(`LangRef c46feed:4229-4249`; they "do not hold for `unordered` atomics"), those with a C11
ordering. -/
def mono (m : AccMode) : Bool := m.c11?.isSome

/-- A mode with a C11 ordering is atomic. -/
theorem atomic_of_c11? {m : AccMode} {o : FVM.Memory.WeakModels.C11Ord} (h : m.c11? = some o) :
    m.atomic = true := by
  cases m with
  | na => cases h
  | atom => rfl

theorem sc_rel {m : AccMode} (h : m.sc = true) : m.rel = true := by
  unfold sc at h; unfold rel
  cases hm : m.c11? with
  | none => rw [hm] at h; cases h
  | some o => rw [hm] at h; exact FVM.Memory.WeakModels.C11Ord.sc_rel h

theorem sc_acq {m : AccMode} (h : m.sc = true) : m.acq = true := by
  unfold sc at h; unfold acq
  cases hm : m.c11? with
  | none => rw [hm] at h; cases h
  | some o => rw [hm] at h; exact FVM.Memory.WeakModels.C11Ord.sc_acq h

theorem rel_atomic {m : AccMode} (h : m.rel = true) : m.atomic = true := by
  unfold rel at h
  cases hm : m.c11? with
  | none => rw [hm] at h; cases h
  | some o => exact atomic_of_c11? hm

theorem acq_atomic {m : AccMode} (h : m.acq = true) : m.atomic = true := by
  unfold acq at h
  cases hm : m.c11? with
  | none => rw [hm] at h; cases h
  | some o => exact atomic_of_c11? hm

/-- **The mode as another thread sees it**: an atomic mode at the system scope is itself, any other
mode a plain access. An access or fence at `syncscope("singlethread")` "only *synchronizes with*
other operations running in the same thread (for example, in signal handlers) and it is related in
the `seq_cst` order and the monotonic modification order with other operations in the same thread"
(`LangRef c46feed:4294-4298`). Against another thread's access it therefore does not synchronise,
and the orders it is placed in are the thread's own: across threads it neither synchronises nor is
atomic. Whether a `singlethread` *access* races with another thread's is the race rule's "the
target-specific requirements for that `syncscope`" (`:4144-4146`), so the front end rejects such
an access in a module that may run more than one thread (`Elab.checkSingleThreadScope`); a
`singlethread` fence, which synchronises with nothing across threads, is read exactly. Within its
thread program order already orders it, so nothing is lost there. A target
scope, which the front end refuses on every target (`Elab.elabScope`), is classified the
same way: fewer synchronisations and more races, which over-approximates the behaviours and the UB
(docs: readings of LangRef, "Deviations that add undefined behaviour"); the GPU scopes need models
that read them (docs: memory model and atomic orderings, "Synchronisation scopes and unordered"). -/
def across : AccMode → AccMode
  | atom o .system => atom o .system
  | _ => na

@[simp] theorem across_system (o : AtomicOrd) : (atom o .system).across = atom o .system := rfl
@[simp] theorem across_singleThread (o : AtomicOrd) : (atom o .singleThread).across = na := rfl
@[simp] theorem across_na : na.across = na := rfl

theorem across_across (m : AccMode) : m.across.across = m.across := by
  cases m with
  | na => rfl
  | atom o s => cases s <;> rfl

/-- LLVM's modes classified for the model library (docs: what LLVM2Lean takes from FVM, "Access
modes for the model library"), as another thread sees them (`across`): at the system scope, an
access is atomic when it has an ordering, `unordered` included; `release`, `acq_rel` and `seq_cst`
release, `acquire`, `acq_rel` and `seq_cst` acquire; `seq_cst` is sequentially consistent. A mode at
`syncscope("singlethread")` is none of these: across threads it is a plain access, and within its
thread program order orders it.

`unordered` is atomic, so the models give it `monotonic`'s coherence, which LangRef says it lacks
("These coherence rules do not hold for `unordered` atomics", `LangRef c46feed:4247-4248`): the
classification is exact for it on one thread only, and the guessing, logging and poisoning heaps
answer `unsupported` for an `unordered` load or store in a module that spawns (`CReq.unordered`,
`gOrdered`; the census has no use of it). These four tests have no default; the class's other
fields keep FVM's: no two of these modes are apart (`ModeClass.apart`'s default), while the byte
modes are, for accesses of different extents (`ByteMode.apart_eq`). -/
instance : Concurrency.ModeClass AccMode where
  atomic m := m.across.atomic
  rel m := m.across.rel
  acq m := m.across.acq
  sc m := m.across.sc

/-- At the system scope the models read the ordering's classification. -/
theorem modeClass_system (o : AtomicOrd) :
    Concurrency.ModeClass.atomic (atom o .system) = (atom o .system).atomic ∧
    Concurrency.ModeClass.rel (atom o .system) = (atom o .system).rel ∧
    Concurrency.ModeClass.acq (atom o .system) = (atom o .system).acq ∧
    Concurrency.ModeClass.sc (atom o .system) = (atom o .system).sc := ⟨rfl, rfl, rfl, rfl⟩

/-- At `syncscope("singlethread")` the models see a plain access: not atomic, not synchronising. -/
theorem modeClass_singleThread (o : AtomicOrd) :
    Concurrency.ModeClass.atomic (atom o .singleThread) = false ∧
    Concurrency.ModeClass.rel (atom o .singleThread) = false ∧
    Concurrency.ModeClass.acq (atom o .singleThread) = false ∧
    Concurrency.ModeClass.sc (atom o .singleThread) = false := ⟨rfl, rfl, rfl, rfl⟩

/-- **LLVM's untorn accesses are its atomic ones** (`ModeClass.untorn`'s default): a plain
access wider than a byte may tear, so a binding orders its write per byte. -/
theorem untorn_eq_atomic (m : AccMode) :
    Concurrency.ModeClass.untorn m = Concurrency.ModeClass.atomic m := rfl

end AccMode

/-! ## Locations and labels -/

/-- **The bytes `[off, off + size)` of block `blk`**: the byte binding's locations
(`FVM.Memory.Binding.AccLoc`, `FVM/Libraries/Memory/Binding/Bytes/Lab.lean`) over LLVM's blocks. Reads
are per byte (`LangRef c46feed:4123-4131`), so a location is a range, not a cell. Two locations that
overlap without being the same bytes are a mixed-size pair (`AccLoc.mixed`): two accesses so placed
race when happens-before orders neither, atomic or not (`:4138-4146`; atomic accesses act atomically
only when they overlap exactly, `:4202-4206`). -/
abbrev AccLoc := FVM.Memory.Binding.AccLoc BlockId

/-- **The labels of the LLVM instance**: LLVM's modes and locations, the bytes as values, and the
observable payloads `O` the binding chooses (the trace events); the byte binding's access labels
(`FVM.Memory.Binding.ILab`) at LLVM's modes, blocks and bytes. -/
abbrev ILab (O : Type) := FVM.Memory.Binding.ILab AccMode BlockId Byte O

/-- The mode of a plain access is not atomic; an atomic access's is. -/
theorem AccMode.ofAtomic_atomic (ao : Option Atomic) :
    (AccMode.ofAtomic ao).atomic = ao.isSome := by
  cases ao <;> rfl

end LLVM2Lean.IR
