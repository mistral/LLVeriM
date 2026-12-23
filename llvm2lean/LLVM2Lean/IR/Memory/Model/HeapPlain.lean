import LLVM2Lean.IR.Memory.Model.Heap
import LLVM2Lean.IR.Memory.Model.LawsAlloc

/-!
# The plain operations neither read nor write the stack

The instance over the heap (`Model.Heap`) runs a plain operation on the heap put on the empty
stack. The semantics runs it on its memory, whose stack is the running thread's. The two agree
when the operation neither reads nor writes the stack: run on a memory whose heap is put on any
stack `k` (`onStk k m`), it is its run on `m` with the new heap put on `k` (`StackFree`). This is
the transfer lemma of each plain operation (`stackFree`): every operation of `Model.Instance`
except the eight threaded ones and `readGlob`, whose answer holds the stack (`Op.stackUse`).
`freeCopy` is plain: its guard reads the copy mark of a record (`Mem.copyAt`), not the frames.

The proofs push `onStk` out through each operation: its reads of the memory are reads of the heap
(`check_onStk`, `meta?_onStk`, `rivals_onStk`, `floor_onStk`, … by `rfl`), and its writes commute
with it (`writeBytes_onStk`, `setLive_onStk`, `modifyMeta_onStk`).
-/

namespace LLVM2Lean.IR.MemInst
open FVM

open LLVM2Lean.IR Std FVM.Memory

/-- A memory's heap put on the stack `k`. -/
def onStk (k : Stack) (m : Mem) : Mem := m.heap.toMem k

@[simp] theorem onStk_onStk (k k' : Stack) (m : Mem) : onStk k (onStk k' m) = onStk k m := rfl

@[simp] theorem heap_onStk (k : Stack) (m : Mem) : (onStk k m).heap = m.heap := rfl

@[simp] theorem stack_onStk (k : Stack) (m : Mem) : (onStk k m).stack = k := rfl

theorem toMem_eq_onStk (h : Heap) (k : Stack) : h.toMem k = onStk k (h.toMem {}) := rfl

/-! ## Reads of the heap, writes that commute with the stack -/

section
variable (k : Stack) (m : Mem)

@[simp] theorem check_onStk : (onStk k m).check = m.check := rfl
@[simp] theorem meta?_onStk : (onStk k m).meta? = m.meta? := rfl
@[simp] theorem copySrc_onStk : (onStk k m).copySrc = m.copySrc := rfl
@[simp] theorem rivals_onStk : (onStk k m).rivals = m.rivals := rfl
@[simp] theorem floor_onStk : (onStk k m).floor = m.floor := rfl
@[simp] theorem place_onStk : (onStk k m).place = m.place := rfl
@[simp] theorem hwm_onStk : (onStk k m).hwm = m.hwm := rfl
@[simp] theorem readBytes_onStk : (onStk k m).readBytes = m.readBytes := rfl
@[simp] theorem bytesOf_onStk : (onStk k m).bytesOf = m.bytesOf := rfl
@[simp] theorem load_onStk : (onStk k m).load = m.load := rfl
@[simp] theorem loadU_onStk : (onStk k m).loadU = m.loadU := rfl
@[simp] theorem byvalBytes_onStk : (onStk k m).byvalBytes = m.byvalBytes := rfl
@[simp] theorem uninitAt_onStk : (onStk k m).uninitAt = m.uninitAt := rfl
@[simp] theorem fixedOf_onStk : (onStk k m).fixedOf = m.fixedOf := rfl
@[simp] theorem hiddenAt_onStk : (onStk k m).hiddenAt = m.hiddenAt := rfl
@[simp] theorem rmwHidden_onStk (t : Ty) (p : PPtr) (q : Ptr) (a : Nat) (f : Mem.RmwUpd) :
    (onStk k m).rmwHidden t p q a f = m.rmwHidden t p q a f := rfl
@[simp] theorem setLive_onStk (b : BlockId) (l : Live) :
    (onStk k m).setLive b l = onStk k (m.setLive b l) := rfl
@[simp] theorem modifyMeta_onStk (b : BlockId) (f : BlockMeta → BlockMeta) :
    (onStk k m).modifyMeta b f = onStk k (m.modifyMeta b f) := rfl
theorem setNoModRef_onStk (bs : List BlockId) (v : Bool) :
    (onStk k m).setNoModRef bs v = onStk k (m.setNoModRef bs v) := by
  induction bs generalizing m with
  | nil => rfl
  | cons b bs ih => exact ih (m := m.modifyMeta b fun k => { k with noModRef := v })
@[simp] theorem writeBytes_onStk (b : BlockId) (o : Nat) (bs : List Byte) :
    (onStk k m).writeBytes b o bs = onStk k (m.writeBytes b o bs) := rfl
@[simp] theorem poisonRange_onStk (b : BlockId) (o n : Nat) :
    (onStk k m).poisonRange b o n = onStk k (m.poisonRange b o n) := rfl

end

/-- The result of a step with its new memory's heap put on `k`. -/
abbrev mapStk {α : Type} (k : Stack) (r : Except Outcome (α × Mem)) : Except Outcome (α × Mem) :=
  r.map fun p => (p.1, onStk k p.2)

/-! ## The operations of `Mem` -/

section Ops
variable (k : Stack) (m : Mem)

theorem store_onStk (t : Ty) (p : PPtr) (v : Val) (a : Nat) :
    (onStk k m).store t p v a = (m.store t p v a).map (onStk k) := by
  simp only [Mem.store, bind, Except.bind, pure, Except.pure, check_onStk, writeBytes_onStk]
  (repeat' split) <;> rfl

@[simp] theorem loadVia_onStk : (onStk k m).loadVia = m.loadVia := rfl
@[simp] theorem loadViaU_onStk : (onStk k m).loadViaU = m.loadViaU := rfl

theorem storeVia_onStk (sp : AccSpace) (t : Ty) (p : PPtr) (v : Val) (a : Nat) :
    (onStk k m).storeVia sp t p v a = (m.storeVia sp t p v a).map (onStk k) := by
  rw [Mem.storeVia_eq, Mem.storeVia_eq, store_onStk]
  show (do (m.spaceCheck sp p); (m.store t p v a).map (onStk k)) = _
  cases m.spaceCheck sp p <;> rfl

/-- A read-modify-write on a memory's heap at any stack: its run on the memory, the new heap put on
the stack (`check_onStk`, `load_onStk`, `fixedOf_onStk`, `store_onStk`). -/
theorem rmw_onStk (t : Ty) (p : PPtr) (a : Nat) (f : Mem.RmwUpd) :
    (onStk k m).rmw t p a f = mapStk k (m.rmw t p a f) := by
  simp only [Mem.rmw, bind, Except.bind, pure, Except.pure, check_onStk, load_onStk, loadU_onStk,
    fixedOf_onStk, store_onStk, hiddenAt_onStk, rmwHidden_onStk]
  (repeat' split) <;> first
    | rfl
    | exact (Mem.map_rmwHidden _).symm
    | (simp_all [Except.map, mapStk])

theorem free_onStk (fam : Fam) (p : PPtr) :
    (onStk k m).free fam p = (m.free fam p).map (onStk k) := by
  simp only [Mem.free, meta?_onStk, setLive_onStk]
  (repeat' split) <;> rfl

theorem memcpy_onStk (d s : PPtr) (n : Nat) :
    (onStk k m).memcpy d s n = (m.memcpy d s n).map (onStk k) := by
  simp only [Mem.memcpy, bind, Except.bind, pure, Except.pure, check_onStk, copySrc_onStk,
    writeBytes_onStk, bytesOf_onStk]
  (repeat' split) <;> first | rfl | exact (Mem.map_bulkRefusal _ _ _).symm

theorem memmove_onStk (d s : PPtr) (n : Nat) :
    (onStk k m).memmove d s n = (m.memmove d s n).map (onStk k) := by
  simp only [Mem.memmove, bind, Except.bind, pure, Except.pure, check_onStk, writeBytes_onStk,
    bytesOf_onStk]
  (repeat' split) <;> first | rfl | exact (Mem.map_bulkRefusal _ _ _).symm

theorem memset_onStk (d : PPtr) (v : PVal 8) (n : Nat) :
    (onStk k m).memset d v n = (m.memset d v n).map (onStk k) := by
  simp only [Mem.memset, bind, Except.bind, pure, Except.pure, check_onStk, writeBytes_onStk]
  (repeat' split) <;> rfl

theorem alloc_onStk (size align : Nat) (kind : Kind) (live : Live) (c : Nat) (u l : Bool)
    (sp : AddrSpace := 0) (r : Region := .all) (cp : Bool := false) :
    (onStk k m).alloc size align kind live c u l sp r cp =
      mapStk k (m.alloc size align kind live c u l sp r cp) := by
  simp only [Mem.alloc, place_onStk]
  (repeat' split) <;> rfl

theorem malloc_onStk (fam : Fam) (size align : Nat) (s : Bool) (c : Nat) :
    (onStk k m).malloc fam size align s c = mapStk k (m.malloc fam size align s c) := by
  simp only [Mem.malloc]
  split
  · rfl
  · exact alloc_onStk k m _ _ _ _ _ _ _

theorem calloc_onStk (a n : Nat) (s : Bool) (c : Nat) :
    (onStk k m).calloc a n s c = mapStk k (m.calloc a n s c) := by
  rw [calloc_eq, calloc_eq, malloc_onStk]
  by_cases hs : 2 ^ 64 ≤ a * n
  · simp only [hs, ite_true]; rfl
  · simp only [hs, ite_false]
    cases m.malloc .malloc (a * n) 16 s c with
    | error e => rfl
    | ok r =>
      obtain ⟨p, m'⟩ := r
      by_cases hp : p = Ptr.null
      · simp only [mapStk, Except.map, hp, ite_true]
      · simp only [mapStk, Except.map, hp, ite_false]; rfl

theorem realloc_onStk (p : PPtr) (n : Nat) (s : Bool) (c : Nat) :
    (onStk k m).realloc p n s c = mapStk k (m.realloc p n s c) := by
  by_cases hp : p = .val Ptr.null ∨ p = .noprov 0
  · rw [realloc_null _ hp, realloc_null _ hp, malloc_onStk]
  rw [realloc_eq _ hp, realloc_eq _ hp, meta?_onStk]
  cases reallocCheck p n m.meta? with
  | error e => rfl
  | ok qk =>
    obtain ⟨q, kk⟩ := qk
    dsimp only
    rw [setLive_onStk, malloc_onStk]
    cases (m.setLive q.blk .freed).malloc .malloc n 16 s c with
    | error e => rfl
    | ok r =>
      obtain ⟨r, m'⟩ := r
      by_cases hr : r = Ptr.null
      · simp only [mapStk, Except.map, hr, ite_true]
      · simp only [mapStk, Except.map, hr, ite_false]; rfl

theorem allocCopy_onStk (size align : Nat) (bs : List Byte) (c : Nat) :
    (onStk k m).allocCopy size align bs c = mapStk k (m.allocCopy size align bs c) := by
  simp only [Mem.allocCopy, bind, Except.bind, pure, Except.pure, alloc_onStk]
  cases m.alloc size align .stack .alive c with
  | error e => rfl
  | ok r => rfl

theorem initGlobal_onStk (b : BlockId) (t : Ty) (v : Val) :
    (onStk k m).initGlobal b t v = (m.initGlobal b t v).map (onStk k) := by
  simp only [Mem.initGlobal, meta?_onStk, writeBytes_onStk]
  (repeat' split) <;> rfl

theorem poisonFrom_onStk (b : BlockId) (o : Nat) :
    (onStk k m).poisonFrom b o = onStk k (m.poisonFrom b o) := by
  simp only [Mem.poisonFrom, meta?_onStk]
  split <;> rfl

theorem foldl_poisonRange_onStk (b : BlockId) (rs : List (Nat × Nat)) :
    rs.foldl (fun m (oc : Nat × Nat) => m.poisonRange b oc.1 oc.2) (onStk k m) =
      onStk k (rs.foldl (fun m (oc : Nat × Nat) => m.poisonRange b oc.1 oc.2) m) := by
  induction rs generalizing m with
  | nil => rfl
  | cons r rs ih => exact ih (m.poisonRange b r.1 r.2)

theorem poisonArg_onStk (n : Option Nat) (v : Val) :
    (onStk k m).poisonArg n v = onStk k (m.poisonArg n v) := by
  simp only [Mem.poisonArg, meta?_onStk]
  repeat' split
  all_goals first | rfl | exact poisonFrom_onStk k m _ _ | exact foldl_poisonRange_onStk k m _ _

theorem readCStr_go_onStk (q : Ptr) (left : Nat) :
    ∀ fuel i acc, Mem.readCStr.go (onStk k m) q left fuel i acc = Mem.readCStr.go m q left fuel i acc
  | 0, _, _ => rfl
  | fuel + 1, i, acc => by
    simp only [Mem.readCStr.go, readCStr_go_onStk q left fuel] <;> rfl

theorem readCStr_onStk (p : PPtr) (mx : Option Nat) : (onStk k m).readCStr p mx = m.readCStr p mx := by
  simp only [Mem.readCStr, check_onStk, meta?_onStk, hiddenAt_onStk, readCStr_go_onStk]

end Ops

/-! ## The plain operations of the instance -/

/-- **The operation neither reads nor writes the stack**: run on a memory's heap put on any stack,
it is its run on that memory with the new heap put on the stack. -/
def StackFree {β : Type} (o : Op β) : Prop :=
  ∀ (k : Stack) (m : Mem), MemInst.run o (onStk k m) = mapStk k (MemInst.run o m)

theorem withMem_onStk {α : Type} (k : Stack) (m : Mem) (r : Except Outcome α) :
    withMem (onStk k m) r = mapStk k (withMem m r) := by
  cases r <;> rfl

theorem unitAns_onStk (k : Stack) (r : Except Outcome Mem) :
    unitAns (r.map (onStk k)) = mapStk k (unitAns r) := by
  cases r <;> rfl

/-- **Every operation but the threaded ones and `readGlob` is stack-free.** -/
theorem stackFree {β : Type} (o : Op β) (h : o.stackUse = false) : StackFree o := by
  intro k m
  cases o with
  | load sp t p a => exact withMem_onStk k m _
  | store sp t p v a =>
    exact (congrArg unitAns (storeVia_onStk k m sp t p v a)).trans (unitAns_onStk k _)
  | rmw t p a f => exact rmw_onStk k m t p a f
  | malloc fam size align s c => exact malloc_onStk k m _ _ _ _ _
  | free fam p => exact (congrArg unitAns (free_onStk k m fam p)).trans (unitAns_onStk k _)
  | memcpy d s n => exact (congrArg unitAns (memcpy_onStk k m d s n)).trans (unitAns_onStk k _)
  | alloc size align kind live c u l sp r => exact alloc_onStk k m _ _ _ _ _ _ _ _ _
  | memset d v n => exact (congrArg unitAns (memset_onStk k m d v n)).trans (unitAns_onStk k _)
  | memmove d s n => exact (congrArg unitAns (memmove_onStk k m d s n)).trans (unitAns_onStk k _)
  | escape b => rfl
  | setHidden b hd => rfl
  | setNoModRef bs v => show Except.ok ((), _) = _; rw [setNoModRef_onStk]; rfl
  | poisonRange b o n => rfl
  | poisonFrom b o => show Except.ok ((), _) = _; rw [poisonFrom_onStk]; rfl
  | poisonArg n v => show Except.ok ((), _) = _; rw [poisonArg_onStk]; rfl
  | allocCopy size align bs c =>
    show allocCopyRun _ _ _ _ _ = mapStk k (allocCopyRun _ _ _ _ _)
    simp only [allocCopyRun]
    split
    · exact allocCopy_onStk k m _ _ _ _
    · rfl
  | calloc a n s c => exact calloc_onStk k m _ _ _ _
  | realloc p n s c => exact realloc_onStk k m _ _ _ _
  | check p n a acc => exact withMem_onStk k m _
  | initGlobal b t v =>
    exact (congrArg unitAns (initGlobal_onStk k m b t v)).trans (unitAns_onStk k _)
  | byvalBytes src n a => exact withMem_onStk k m _
  | fixedOf b =>
    show withMem (onStk k m) (.ok ((onStk k m).fixedOf b)) = mapStk k (withMem m (.ok (m.fixedOf b)))
    rw [show (onStk k m).fixedOf b = m.fixedOf b from rfl]
    exact withMem_onStk k m _
  | liveOf b =>
    show withMem (onStk k m) (.ok ((onStk k m).livenessOf b)) =
      mapStk k (withMem m (.ok (m.livenessOf b)))
    rw [show (onStk k m).livenessOf b = m.livenessOf b from rfl]
    exact withMem_onStk k m _
  | actMark =>
    show withMem (onStk k m) (.ok (onStk k m).blocks.size) =
      mapStk k (withMem m (.ok m.blocks.size))
    rw [show (onStk k m).blocks.size = m.blocks.size from rfl]
    exact withMem_onStk k m _
  | cStr p mx =>
    show withMem _ _ = _
    rw [readCStr_onStk]
    exact withMem_onStk k m _
  | freeCopy v =>
    show freeCopyRun (onStk k m) v = mapStk k (freeCopyRun m v)
    match v with
    | .ptr (.val q) =>
      have hc : (onStk k m).copyAt q.blk = m.copyAt q.blk := rfl
      simp only [freeCopyRun, hc]
      cases m.copyAt q.blk <;> rfl
    | .ptr .poison | .ptr (.noprov _ ..) | .int .. | .byte _ | .vec .. | .agg .. | .unit => rfl
  | _ => cases h

end LLVM2Lean.IR.MemInst
