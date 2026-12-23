import LLVM2Lean.IR.Concurrency.Label
import FVM.Libraries.Memory.Binding.Bytes.Lab
import LLVM2Lean.IR.Memory.FixedCodec
import FVM.Core.Choice.Partial
import FVM.Libraries.Memory.WeakModels.Extension.Update

/-!
# Byte labels: an LLVM access as one event per byte

(docs: what LLVM2Lean takes from FVM, "Access modes for the model library"; memory model and atomic
orderings, "Tearing mixed sizes and scopes")

LLVM reads and writes memory per byte (`LangRef c46feed:4123-4131`: a read "reads a series of bytes
written by (defined) write operations", and each of its bytes "may see any write to the same
byte"), so a binding to the library's models judges an access byte by byte: one
event per byte it touches, at a byte location, with that byte's value. The byte labels are the
byte binding's (`FVM/Libraries/Memory/Binding/Bytes/Lab.lean`, `ILab.expand`), at LLVM's modes
(`AccMode`), blocks (`BlockId`) and bytes (`Byte`), with **initial values `llvmInit`**
(`ByteInitAt`): a content byte no access wrote reads poison, as `Mem.byteAt` reads an unwritten byte
(`IR/Memory/Mem.lean`), and a block's two **liveness bytes**, at offsets past every content byte
(`recT`, `recE`), start live, the lifetime byte dead for a block that starts dead.
A list of bytes shorter than its location is padded with poison (`ByteInit Byte`), the more
undefined value, so the padding never makes a run more defined than its access (docs: readings of
LangRef, "Deviations that add undefined behaviour").

* **Byte locations** (`ByteLoc`) are the cells of the concrete memory, a block and an offset
  (`Mem.contents`).
* **Byte modes** (`ByteMode`): the access's mode, its group, its whole location and the byte's
  index. The whole location tells a byte of an `i16` inside an `i32` from a byte of the `i32`
  itself, so two bytes at one cell whose accesses have different extents are a mixed-size pair
  (`AccLoc.mixed`, `ByteMode.mixed` when both are atomic). Their modes are **apart**
  (`ByteMode.apart_eq`; no two of LLVM's access modes are apart, so apart at bytes is the extents'
  test alone): LangRef makes two overlapping accesses that do not access the exact same bytes race
  even when both are atomic (`c46feed:4138-4146`), so the race rule counts such a pair as a race
  (`Graph.ApartRace`, `Graph.RacyRead`) and the bindings under the rule (`llvmSCPoison`,
  `llvmRC11Poison`, `Bind/Poison.lean`) give a read among it poison. Only accesses of the exact
  same bytes synchronise (`c46feed:4202-4206`, `:4260-4266`): RC11's synchronises-with and release
  sequences take only reads-from steps between modes that are not apart (`RE.rfS`,
  `FVM/Libraries/Memory/WeakModels/RC11.lean`), so an `i16` acquire load reading bytes of an
  `i32` release store synchronises
  with nothing (`LLVM2Lean/Tests/IR/Concurrency/Bind/ByteLab.lean`: `mpMixed_racy`), as in the executable
  rule (`HbRun.access`, `FVM/Libraries/Memory/Races/Hb.lean`). The bindings without the rule
  (`llvmSC`, `llvmRC11`, `Bind/Req.lean`) read only the models, which judge each byte alone: a
  mixed-size pair of atomics gets defined bytes there, which drops LangRef's `undef`
  (`c46feed:4155-4162`), an under-approximation. The models judge each byte alone, without no
  tearing, so an atomic read may also read its bytes from different writes of the same extent (a
  torn read): more behaviours than LLVM gives, an over-approximation. The models without tearing
  among joint sources (`llvmSCModelNT'`, `llvmRC11ModelNT'`, `Graph.NoTearJ` with `ByteMode.group`
  and the byte's index `ByteMode.idx`) forbid that among atomic writes of the read's extent, and are
  bound beside them (`llvmSCNT'`, `llvmRC11NT'`, `Bind/Lawful.lean`). LLVM's default forbids it
  whatever the sources (no tearing in coherence, `Graph.NoTearC`: a byte read from a plain write, an
  initializer or a write of another extent included, `c46feed:4165-4168`), a byte that reads no
  write excepted (`llvmDefault`, `Bind/Req.lean`). The models without tearing among untorn
  sources (`llvmSCModelNT`, `llvmRC11ModelNT`) are not bound.
* **The classification** the models read (`ModeClass ByteMode`) is the access mode's (`AccMode`'s
  instance, through `AccMode.across`). A `seq_cst` access at the system scope is atomic, releases
  and acquires (`ScLaws AccMode`), so the graph-level DRF-SC theorems apply to LLVM's byte labels.
  Their fragment asks every synchronising event to be SC, but for ordered locations (`ord`,
  `drf_sc_ruleA`). A heap block's **end byte** can be one: written gone once, by `free` with
  release, and read with acquire by an allocation that reuses the block (the allocator's
  synchronisation, `FVM.SyncObjects.AllocatorSync`), it is a location written once (`Graph.OrdOnce`,
  `FVM/Libraries/Memory/Binding/DRF/LockChain.lean`), whose atomic accesses are ordered in every
  well-formed graph, so the Core's general fragment (`drf_sc_ruleA`) admits it. LLVM's DRF-SC
  statements are still over `Graph.ScSync` (`drf_sc_bytes`; at the default, `LlvmDrfScNoTear`, to
  SC), which the allocator's release and acquire break; restating them over the end bytes as ordered
  locations is open (docs: limits, "Unproved links for threaded programs").
  A stack block's liveness bytes are written by plain writes (a frame's pop, hiding, the end of a
  thread's stack), judged as races like any plain access (`Bind/Guess.lean`: `gPop`, `gHide`,
  `gEnds`).
* **Values** are bytes: an access's label carries the bytes read and written as lists
  (`Inst.label?`); the labels of executed accesses have `size` bytes (`Mem.readBytes` and `encode`).
* **Labels without a location** (fences, observable events, thread and barrier events) are one
  label each.

LLVM's atomic types have a size of one byte or more (`LangRef c46feed:11040-11045`), so no atomic
access is dropped as an access of size zero.
-/

namespace LLVM2Lean.IR

open LLVM2Lean FVM FVM.Concurrency FVM.Memory.Binding FVM.Memory.WeakModels

/-! The byte binding's declarations under LLVM's names (the same constants). -/

export FVM.Memory.Binding (
  ByteMode.mk AccLoc.byte_of_has ByteMode.acq_eq ByteMode.apart_of_mixed ByteMode.atomic_eq
  ByteMode.rel_eq ByteMode.sc_eq ILab.expand ILab.expand_kind ILab.expand_length
  ILab.expand_loc_has ILab.expand_mode ILab.expand_rvals ILab.expand_wvals)

/-- A byte of memory: a block and an offset in it, the cells of `Mem.contents`. -/
abbrev ByteLoc := FVM.Memory.Binding.ByteLoc BlockId

/-- **The mode of a byte event** of the LLVM instance (`FVM.Memory.Binding.ByteMode`): the access's mode,
its group, its whole location and the byte's index in it. -/
abbrev ByteMode := FVM.Memory.Binding.ByteMode AccMode BlockId

/-- The labels of the per-byte models: byte modes, byte locations, a byte as the value. -/
abbrev BLab (O : Type) := FVM.Memory.Binding.BLab AccMode BlockId Byte O

/-- **Poison pads and is what a racing read reads**: a list of bytes shorter than its location is
padded with poison, the more undefined value, and LangRef's race rule makes a racing read read
poison (`poisonRead`, `Bind/Poison.lean`). -/
instance : ByteInit Byte := ⟨Byte.poison⟩

/-! ## The liveness bytes -/

/-- **The offset of a block's lifetime byte** (`recT`), past every content byte: a content access
is bounded by its block's size, and every block's size is below the layout's bound (`2 ^ 47` on
the memory's targets, `Layout.Static`) and below `2 ^ 63` (`maxAlloc`), so no content byte's
offset reaches `2 ^ 64`. -/
def recBase : Nat := 2 ^ 65

/-- **The lifetime byte** of block `b`: written by `lifetime.start` (alive, `recLive`) and
`lifetime.end` (dead, poison), and dead by the other stack ends that leave a block dead (a frame's
pop, `llvm.stackrestore`, a `byval` copy's end). A load of a dead block reads poison and a store to
it is UB (`LangRef c46feed:3830-3832`). -/
def recT (b : BlockId) : ByteLoc := (b, recBase)

/-- **The end byte** of block `b`: written gone (poison) by a deallocation (`free`, and the end of
a thread's stack at `pthread_exit`, `freeStack`), hidden (`recHidden`) by hiding a frame in a
`tail` call, and live (`recLive`) by revealing it again. Every access to a gone block is UB; one to
a hidden block is judged as at `Mem` by the hiding thread, and for another thread the frame is torn
down: its store is UB and its load `unsupported` (`gLiveCheck`); only a deallocation's write is a
free (`freedOf`, `Bind/Nofree.lean`). -/
def recE (b : BlockId) : ByteLoc := (b, recBase + 1)

/-- **The code of a live liveness byte**: alive for the lifetime byte, live for the end byte. Every
other value, poison included, is dead (lifetime) or gone (end): a racing read of a liveness byte
reads poison, so it never makes a block more alive than it is. -/
def recLive : Byte := Byte.ofBits 1

/-- **The code of a hidden end byte**: a frame's block hidden by a `tail` call. It is off, as gone
is (no other thread's store is defined, nor its load decided: `gLiveCheck`), but it is no
deallocation, so the `nofree` judgement does not count its write as a free (`freedOf`): the block is
revealed live again at the call's return. -/
def recHidden : Byte := Byte.ofBits 2

theorem recHidden_ne_recLive : recHidden ≠ recLive := by decide

/-- **The code of a hidden end byte whose hide LLVM exploits** (`Mem.BlockMeta.noModRef`: an IR
`alloca` of a frame hidden by a `tail` call without a `byval` argument): hidden, as `recHidden`, and
another thread's load there is UB, as the callee's is (`gLiveCheck`, `Mem.tailAllocaMsg`). -/
def recHiddenNMR : Byte := Byte.ofBits 3

theorem recHiddenNMR_ne_recLive : recHiddenNMR ≠ recLive := by decide
theorem recHiddenNMR_ne_recHidden : recHiddenNMR ≠ recHidden := by decide

/-- **The initial value of each byte of LLVM's models** (`ByteInitAt`): the end byte starts live,
so an allocation writes nothing to it; the lifetime byte starts alive, or dead (poison) for a block
that starts dead (`Fixed.startsDead`, decoded from the block id, `BlockId.fixed`); every other
byte, contents included, starts poison, as `Mem.byteAt` reads an unwritten byte. The decoding gives
a block's `startsDead` only for an id made by `BlockId.ofFixed`. The guessing heap makes its ids
so (`GThread.alloc`), so the lifetime byte of a block that starts dead (a dead-start `alloca`)
starts poison here, and an access's record check reads it so (`gLiveCheck`). -/
def llvmInit (c : ByteLoc) : Byte :=
  if c.2 = recBase + 1 then recLive
  else if c.2 = recBase ∧ c.1.fixed.startsDead = false then recLive
  else Byte.poison

/-- The models' and the sequential memory's initial values are `llvmInit`. -/
instance : ByteInitAt BlockId Byte := ⟨llvmInit⟩

@[simp] theorem llvmInit_recE (b : BlockId) : llvmInit (recE b) = recLive := by
  simp [llvmInit, recE]

theorem llvmInit_recT (b : BlockId) :
    llvmInit (recT b) = if b.fixed.startsDead then Byte.poison else recLive := by
  cases h : b.fixed.startsDead <;> simp [llvmInit, recT, recBase, h]

/-- **A content byte starts poison**: every byte below the liveness bytes. -/
theorem llvmInit_of_lt {c : ByteLoc} (h : c.2 < recBase) : llvmInit c = Byte.poison := by
  have h₁ : c.2 ≠ recBase + 1 := by omega
  have h₂ : c.2 ≠ recBase := by omega
  simp [llvmInit, h₁, h₂]

/-- **The laws of a sequentially consistent mode** (`ScLaws`): as another thread sees it
(`AccMode.across`), a `seq_cst` access at the system scope is atomic, releases and acquires
(`AccMode.sc_rel`, `AccMode.sc_acq`, `AccMode.rel_atomic`). -/
instance : ScLaws AccMode where
  sc_atomic _ h := AccMode.rel_atomic (AccMode.sc_rel h)
  sc_rel _ h := AccMode.sc_rel h
  sc_acq _ h := AccMode.sc_acq h

/-- **Two byte modes are apart exactly when their accesses are a mixed-size pair**: no two of
LLVM's access modes are apart, so the byte modes' test is the extents' alone, definitionally. -/
@[simp] theorem ByteMode.apart_eq (m m' : ByteMode) : ModeClass.apart m m' = m.acc.mixed m'.acc :=
  rfl

end LLVM2Lean.IR
