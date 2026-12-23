import LLVM2Lean.IR.Concurrency.Bind.ByteLab
import LLVM2Lean.IR.Concurrency.MutexSpec
import FVM.Libraries.Memory.Binding.Bytes.Race
import FVM.Core.Choice.Partial
import FVM.Libraries.Concurrency.Pool.Replay

/-!
# Race freedom from the pool logic over LLVM's byte labels

(docs: what LLVM2Lean takes from FVM, "Data races and DRF-SC"; memory model and atomic orderings,
"Tearing mixed sizes and scopes")

The theorems are the byte binding's (`FVM/Libraries/Memory/Binding/Bytes/Race.lean`:
`ByteMode.OfExt`, `race_free_bytes`, `drf_sc_bytesA`, `drf_sc_bytes`, `ILab.accesses`), at LLVM's
byte labels, whose access modes are never apart (their `hmd` holds by `rfl`); this module adds the
byte accesses of LLVM's instructions on the heap.

LLVM's accesses are judged byte by byte (`ILab.expand`, `IR/Concurrency/Bind/ByteLab.lean`), at
byte modes that keep the access's extent. Two byte modes of different extents are apart
(`ByteMode.apart_eq`): LangRef makes two overlapping accesses that do not access the exact same
bytes race, atomic or not (`LangRef c46feed:4138-4146`), and only accesses of the exact same bytes
synchronise (`c46feed:4202-4206`, `:4260-4266`), so RC11's synchronisation takes only reads-from
steps between byte modes of one extent (`RE.rfS`). No byte instance has the no-apart hypothesis
of `PSpec.race_free_graph` (`ByteMode.not_noApart`).

Race freedom from the pool logic (`FVM/Libraries/Memory/Binding/LogicRace.lean`) asks only that each
synchronisation's chain of updates act together (`WritesNapart`), which a proof gets from the
writes to its guards having modes of one class (`PSpec.GuardModes`). Over byte labels a cell's
class is the byte modes of one extent (`ByteMode.OfExt`, not apart: `ByteMode.apart_of_ofExt`):

* `race_free_bytes`: a program proved with the guard discipline whose atomic accesses to each
  byte are parts of accesses of one extent (`PSpec.AtomIn` with `ByteMode.OfExt`: the lock word of
  a mutex taken and released only by `i32` compare-exchanges and exchanges, as
  `pthread_mutex_lock` and `_unlock` do, `IR/Concurrency/MutexSpec.lean`) has graphs with no two
  atomic bytes of different extents at one cell (`Graph.NoApartAtomics`), no data race and no
  apart race (`Graph.ApartRace`, LangRef's mixed-size race), under RC11's happens-before and
  SC's. Other cells may be accessed plainly in any size: the guard discipline orders those
  accesses.
* `drf_sc_bytesA`: plain DRF-SC over byte labels for such a proof (`PSpec.drf_scA_modes`,
  `FVM/Libraries/Memory/Binding/Sim.lean`), for the SC graphs its runs realize: an RC11-consistent
  graph of the program whose synchronising bytes are `seq_cst` (`Graph.ScModes`) has no data race
  and no apart race, and is SC-consistent. The graph may have atomic bytes of different extents
  at one cell (an `i16` atomic access inside an `i32` one, ordered by happens-before): it need
  not be a run's graph, so `PSpec.AtomIn` says nothing of it. `drf_sc_bytes` is its form for a
  graph with no such pair (`Graph.ScSync`).

The absence of data races alone needs one extent only for the writes to the guards
(`PSpec.race_free_graph_modes` with `PSpec.GuardModes` and `ByteMode.OfExt`).

**The byte accesses of a step on LLVM's heap.** The pool program over LLVM's heap (`heapL`) logs
no accesses (its hook is empty), and a hook on the heap alone cannot recover them (a read leaves
no trace). A client proved over the heap logs them step by step instead (`Prog.withLog`,
`PSpec.withLog`, `FVM/Libraries/Memory/Binding/LogSteps.lean`), each step's accesses as LLVM labels
them: an access's label (`Inst.labelAt?`, `IR/Concurrency/Label.lean`) expanded to its bytes
(`ILab.expand`) and read as the pool's memory events (`ILab.accesses`, `BLab.access?`), with the
bytes read from the heap before the step and written in the heap after it (`Inst.heapAccesses`).
The mutex's accesses (`MutexSpec.lean`): the compare-exchange that takes the lock, an acquiring
update of the word's four bytes when it is taken and an acquiring read of them when it is not
(`casAccs`, `casAccs_eq`), the exchange that gives it back, a releasing update (`xchgAccs`,
`xchgAccs_eq`); a plain `i32` load and store (`loadAccs`, `storeAccs`). Applying `race_free_bytes`
to such a client needs the guard discipline over its logged accesses (`PSpec.Guarded`: the lock
word in `Sh` and every protected cell's guard, the protected cells moved only by the lock's
compare-exchange and exchange), one extent per byte for its atomic accesses (`PSpec.AtomIn`) and
`NoReuse`; the plain DRF-SC also needs the runs to realize the SC graphs (`Realizes`, docs: limits,
"Unproved links for threaded programs"). The theorems are instantiated on a toy mutex over byte
labels (`LLVM2Lean/Tests/IR/Concurrency/LogicRace.lean`), and on LLVM's own mutex in the `N`-thread
counter (`LLVM2Lean/Tests/IR/Concurrency/MutexN.lean`), with LangRef's release sequence
(`RC11.rs20`: only updates of the same bytes continue it, `LangRef c46feed:4260-4266`).
-/


namespace LLVM2Lean.IR

open LLVM2Lean FVM FVM.Memory FVM.Concurrency FVM.Memory.Binding FVM.Memory.WeakModels

/-! The byte binding's declarations under LLVM's names (the same constants). -/

export FVM.Memory.Binding (
  BLab.access? ByteMode.apart_of_ofExt ByteMode.not_noApart ILab.mem_accesses_rd
  ILab.mem_accesses_upd ILab.mem_accesses_wr ILab.upd_mem_accesses drf_sc_bytes drf_sc_bytesA
  race_free_bytes)

/-! ## The byte accesses of a step on the heap -/

section Accesses

/-- An access of the byte instance: the pool's memory event over LLVM's byte labels
(`FVM.Memory.Binding.ByteAcc`). -/
abbrev ByteAcc := FVM.Memory.Binding.ByteAcc AccMode BlockId Byte

/-- **The byte accesses of an instruction executed on the heap** through `q`, from heap `h` to
heap `h'`, with result `r`: its label (`Inst.labelAt?`, at the heaps with an empty stack), in
group `0`, as byte accesses. The race theorems read no group. -/
def Inst.heapAccesses (i : Inst) (q : Ptr) (h h' : Heap) (r : Val) : List ByteAcc :=
  match i.labelAt? (O := Empty) q (h.toMem {}) (h'.toMem {}) r with
  | some l => ILab.accesses 0 l
  | none => []

/-- The bytes of the `i32` at `q` in heap `h`. -/
def bytes32At (q : Ptr) (h : Heap) : List Byte :=
  (h.toMem {}).readBytes q.blk q.off.toNat (Ty.int 32).storeSize

/-- **The byte accesses of `pthread_mutex_lock`'s compare-exchange** of the word at `q`
(`lockCas`), from heap `h` to `h'`: an acquiring update of the word's four bytes when it takes the
lock (`ok`), an acquiring read of them otherwise. -/
def casAccs (q : Ptr) (ok : Bool) (h h' : Heap) : List ByteAcc :=
  ILab.accesses (O := Empty) 0 (if ok then .upd (.atom .acquire .system) (.of q (.int 32))
    (bytes32At q h) (bytes32At q h') else .rd (.atom .acquire .system) (.of q (.int 32))
    (bytes32At q h))

/-- **The byte accesses of `pthread_mutex_unlock`'s exchange** of the word at `q`
(`unlockXchg`): a releasing update of its four bytes. -/
def xchgAccs (q : Ptr) (h h' : Heap) : List ByteAcc :=
  ILab.accesses (O := Empty) 0
    (.upd (.atom .release .system) (.of q (.int 32)) (bytes32At q h) (bytes32At q h'))

/-- The byte accesses of a plain `i32` load at `q` (`load32`): plain reads of its four bytes. -/
def loadAccs (q : Ptr) (h : Heap) : List ByteAcc :=
  ILab.accesses (O := Empty) 0 (.rd .na (.of q (.int 32)) (bytes32At q h))

/-- The byte accesses of a plain `i32` store at `q` (`store32`), the heap after it `h'`: plain
writes of its four bytes. -/
def storeAccs (q : Ptr) (h' : Heap) : List ByteAcc :=
  ILab.accesses (O := Empty) 0 (.wr .na (.of q (.int 32)) (bytes32At q h'))

/-- **The compare-exchange's accesses are LLVM's label of it**: the instruction `lockCas` runs
(`syncCasI (.int 32) .acquire .acquire`, `lockCas_exec`), with a result whose success flag is
`ok`. -/
theorem casAccs_eq (q : Ptr) (h h' : Heap) (r : Val) :
    casAccs q (cmpxchgOk r) h h' = (syncCasI (.int 32) .acquire .acquire).heapAccesses q h h' r :=
  rfl

/-- **The exchange's accesses are LLVM's label of it**: the instruction `unlockXchg` runs
(`syncRmwI .xchg (.int 32) .release`, `unlockXchg_exec`). -/
theorem xchgAccs_eq (q : Ptr) (h h' : Heap) (r : Val) :
    xchgAccs q h h' = (syncRmwI .xchg (.int 32) .release).heapAccesses q h h' r :=
  rfl

/-- The plain load's accesses are LLVM's label of a plain `i32` load. -/
theorem loadAccs_eq (q : Ptr) (h h' : Heap) (r : Val) (opd : Opd) (al : Nat) (vol : Bool) :
    loadAccs q h = (Inst.load (.int 32) opd al vol).heapAccesses q h h' r :=
  rfl

/-- The plain store's accesses are LLVM's label of a plain `i32` store. -/
theorem storeAccs_eq (q : Ptr) (h h' : Heap) (r : Val) (v opd : Opd) (al : Nat) (vol : Bool) :
    storeAccs q h' = (Inst.store (.int 32) v opd al vol).heapAccesses q h h' r :=
  rfl

section
variable {q : Ptr} {h h' : Heap} {w : ByteAcc}

/-- **An access of the compare-exchange**: a byte of the word, acquiring, of the word's extent;
it writes only as an update (the lock taken). -/
theorem mem_casAccs {ok : Bool} (hw : w ∈ casAccs q ok h h') :
    ∃ i < (AccLoc.of q (.int 32)).size, w.cell? = some ((AccLoc.of q (.int 32)).byte i) ∧
      w.mode = { md := .atom .acquire .system, grp := 0, acc := .of q (.int 32), idx := i } ∧
      (w.isWrite = true → w.isUpdate = true) := by
  unfold casAccs at hw
  cases ok with
  | true =>
    obtain ⟨i, hi, rfl⟩ := ILab.mem_accesses_upd hw
    exact ⟨i, hi, rfl, rfl, fun _ => rfl⟩
  | false =>
    obtain ⟨i, hi, rfl⟩ := ILab.mem_accesses_rd hw
    exact ⟨i, hi, rfl, rfl, fun h => nomatch h⟩

/-- **An access of the exchange**: an update of a byte of the word, releasing, of the word's
extent. -/
theorem mem_xchgAccs (hw : w ∈ xchgAccs q h h') :
    ∃ i < (AccLoc.of q (.int 32)).size, w.cell? = some ((AccLoc.of q (.int 32)).byte i) ∧
      w.mode = { md := .atom .release .system, grp := 0, acc := .of q (.int 32), idx := i } ∧
      w.isUpdate = true := by
  obtain ⟨i, hi, rfl⟩ := ILab.mem_accesses_upd hw
  exact ⟨i, hi, rfl, rfl, rfl⟩

/-- An access of the plain load: a plain read of a byte of the `i32`. -/
theorem mem_loadAccs (hw : w ∈ loadAccs q h) :
    ∃ i < (AccLoc.of q (.int 32)).size, w.cell? = some ((AccLoc.of q (.int 32)).byte i) ∧
      w.mode.md = .na ∧ w.isWrite = false := by
  obtain ⟨i, hi, rfl⟩ := ILab.mem_accesses_rd hw
  exact ⟨i, hi, rfl, rfl, rfl⟩

/-- An access of the plain store: a plain write of a byte of the `i32`. -/
theorem mem_storeAccs (hw : w ∈ storeAccs q h') :
    ∃ i < (AccLoc.of q (.int 32)).size, w.cell? = some ((AccLoc.of q (.int 32)).byte i) ∧
      w.mode.md = .na ∧ w.isWrite = true := by
  obtain ⟨i, hi, rfl⟩ := ILab.mem_accesses_wr hw
  exact ⟨i, hi, rfl, rfl, rfl⟩

/-- **Taking the lock updates the word's first byte**, acquiring. -/
theorem casAccs_upd : .update ((AccLoc.of q (.int 32)).byte 0) ((bytes32At q h).getD 0 .poison)
    ((bytes32At q h').getD 0 .poison)
    { md := .atom .acquire .system, grp := 0, acc := .of q (.int 32), idx := 0 } ∈
      casAccs q true h h' :=
  ILab.upd_mem_accesses (by simp [AccLoc.of])

/-- **Releasing the lock updates the word's first byte**, releasing. -/
theorem xchgAccs_upd : .update ((AccLoc.of q (.int 32)).byte 0) ((bytes32At q h).getD 0 .poison)
    ((bytes32At q h').getD 0 .poison)
    { md := .atom .release .system, grp := 0, acc := .of q (.int 32), idx := 0 } ∈
      xchgAccs q h h' :=
  ILab.upd_mem_accesses (by simp [AccLoc.of])

end

end Accesses

end LLVM2Lean.IR
