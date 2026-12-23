import LLVM2Lean.IR.Memory.Model.Sep
import LLVM2Lean.IR.Memory.Model.HeapSep
import LLVM2Lean.IR.Spec.MemModel.Ops
import LLVM2Lean.IR.Spec.MemModel.Split
import LLVM2Lean.IR.Concurrency.Thread

/-!
# The read-modify-write's locality, and the mutex's accesses as the heap's operations

The program logic of a lock on LLVM's own steps (the
blocking primitives; docs: threads and GPU launches, "The pool logic on LLVM threads"; threads and
GPU launches, "Mutexes, condition variables and one-time initialisation") needs a triple for the
accesses `pthread_mutex_lock` and `_unlock` make (`FVM.SyncObjects.Mutex.lock` and `unlock` at
LLVM's accesses, `IR/Concurrency/ThreadLib.lean`): a `cmpxchg` and an `atomicrmw xchg` of the lock
word, each one memory operation, `Mem.rmw` (`IR/Memory/Atomic.lean`). This module gives it, beside
`store_localG` and `load_localG` (`IR/Memory/Model/Sep.lean`):

* **`rmw_localG`**: the guarded locality of `Op.rmw`. It owns the accessed cells and the block's
  record (alive), as `store` does. The value read is the owned bytes read as a `load` reads them
  (`loadAns`), and the update `u` answers `(res, w)` on it and the block records, which are global
  (`globRecs`; `Mem.fixedOf` is the global part's, `fixedOf_glob`): the guard pins that answer,
  so the post owns the written value's bytes, or the cells as they were (`rmwCells`). The
  permission on the cells may be any when the update writes nothing (`hp`), so a compare-exchange
  that fails needs only a share of the word: a thread that does not hold a lock can try it.
* The updates on `i32`: `cmpxchgUpd_int`, `rmwIntUpd_xchg`; the result of a compare-exchange read
  back (`syncCasRes_agg`).
* The accesses of `pthread_mutex_lock` and `_unlock` without their environment frame
  (`heapOps n`, for the thread whose owner code is `n`: each access's instruction as `Inst.exec`
  runs it with no effect check, `ur = []`):
  the compare-exchange from `0` to the owner word (`lockCas`) and the exchange with `0`
  (`unlockXchg`), as `Inst.exec` runs `syncCasI (.int 32) .acquire .acquire` and `syncRmwI .xchg
  (.int 32) .release` on their operands (alignment `4`, no spurious failure; `lockCas_exec`,
  `unlockXchg_exec`); each is the heap's plain operation through `heapL` (`lockCas_eq`,
  `unlockXchg_eq`), so its triple comes from `rmw_localG` through `LocalG.heap` and
  `LTriple.memOp`.
* The lock and the unlock on the heap (`mutexLockH`, `mutexUnlockH`) are the library's
  (`FVM.SyncObjects.Mutex.lock`, `unlock`) at these accesses: the thread step's own protocol, with the
  same decisions (`FVM.SyncObjects.Mutex.lockThen`, `unlockCheck`), and only the frame removed. They
  take the thread's owner code itself, not its id: a client numbers its threads as it chooses
  (`LLVM2Lean/Tests/IR/Concurrency/MutexN.lean` numbers its workers by index).

What the program logic of `LLVM2Lean/Tests/IR/Concurrency/Rmw.lean` does not cover: the environment frame
around the access (`syncAcc`: the effect checks of `checkInstEffect`, whose answer `ur` the
equalities above take empty, and `withLimits`), which needs the machine's checks on the general
path (every thread step of a module that spawns has `tagged` set, `St.enterThread`).
-/

namespace LLVM2Lean.IR.MemInst
open FVM

open LLVM2Lean.IR Std FVM.Memory MemModel MProp

section
variable [Who]

/-- The block records the update of a read-modify-write reads, from the global part
(`Mem.fixedOf`, `fixedOf_glob`). -/
def globRecs (g : Glob) : BlockId → Option Fixed := fun b => (g.blocks[b]?).map (·.fixed)

/-- The cells at `r` after a read-modify-write that wrote `w`: the written value's bytes, or the
cells `f` as they were. -/
def rmwCells (t : Ty) (r : Ptr) (f : BlockId × Nat → Option Byte) :
    Option Val → BlockId × Nat → Option Byte
  | none => f
  | some x => fun l => (encode t x)[l.2 - r.off.toNat]?

end

section
variable {w : Who}

/-- **`rmw`**: the accessed cells (values `f`, at permission `p`, which must be full if the update
writes) and the block's record (alive) at any permission `q`. The guard: the access rule's global
part for a write (`AccessOK`), the read's bytes needing no refusal (`LoadOK`), and the update's
answer `(res, w)` on the value read (`loadAns` of the owned bytes) and the block records. The result is `res`; the cells after hold the written value
(`rmwCells`); `glob` is unchanged; no failure. -/
theorem rmw_localG (t : Ty) (r : Ptr) (a : Nat) (u : Mem.RmwUpd) (ht : t.storable = true)
    (res : Val) (w : Option Val) (hw : ∀ x, w = some x → t.admits x = true) (p q : Perm)
    (hp : w.isSome = true → p = Perm.full) (f : BlockId × Nat → Option Byte) :
    LocalG Mem (Op.rmw t (.val r) a u)
      (fun g => AccessOK g r t.storeSize a .write ∧ LoadOK g t r f .alive ∧
        u (globRecs g) (loadAns g t r f .alive) = .ok (res, w))
      (blockPt (cellsIn r.blk r.off.toNat t.storeSize) p f r.blk q .alive)
      (fun _ => blockPt (cellsIn r.blk r.off.toNat t.storeSize) p (rmwCells t r f w) r.blk q .alive)
      (fun v g g' => g' = g ∧ v = res) (fun _ => False) := by
  intro m b c hwf ⟨hG, hR, hu⟩ hj hb
  -- the value read: `load`'s (`load_localG`), with no refusal
  have hl := load_localG t r a ht p q f .alive (by decide) m b c hwf ⟨hG.toRead, hR⟩ hj hb
  have hloadU : m.loadU t (.val r) a = .ok (loadAns (globOf m) t r f .alive) := by
    have e : MemModel.run (μ := Mem) (Op.load {} t (.val r) a) m =
        withMem m (m.loadU t (.val r) a) := rfl
    rw [e] at hl
    cases h : m.loadU t (.val r) a with
    | error e' => rw [h] at hl; exact hl.elim
    | ok v => rw [h] at hl; exact congrArg Except.ok hl.1.2
  have hload := Mem.load_of_loadU hloadU
  have hi : infoOf m r.blk = some .alive := Res.info_of_join hj hb.2.2.1
  obtain ⟨k, -, -, hckw⟩ := check_of_guard hG hi (by decide) (fun _ => rfl)
  have hck := (Mem.check_read_of_write hckw).1
  have hu' : u m.fixedOf (loadAns (globOf m) t r f .alive) = .ok (res, w) := by
    rw [show m.fixedOf = globRecs (globOf m) from funext (fixedOf_glob m)]; exact hu
  have hrun : MemModel.run (μ := Mem) (Op.rmw t (.val r) a u) m = m.rmw t (.val r) a u := rfl
  rw [hrun]
  cases w with
  | none =>
    have : m.rmw t (.val r) a u = .ok (res, m) := by
      simp only [Mem.rmw, Mem.deref, Mem.hiddenAt_of_check_ok hck, Bool.false_eq_true, ↓reduceIte,
        hck, hload, hloadU, hu', bind, Except.bind, pure, Except.pure]
    rw [this]
    exact ⟨⟨rfl, rfl⟩, b, hb, hj⟩
  | some x =>
    obtain rfl := hp rfl
    have hs := store_localG t r x a ht (hw x rfl) q f m b c hwf hG hj hb
    have e : MemModel.run (μ := Mem) (Op.store {} t (.val r) x a) m =
        unitAns (m.store t (.val r) x a) := rfl
    rw [e] at hs
    cases h : m.store t (.val r) x a with
    | error e' => rw [h] at hs; exact hs.elim
    | ok m' =>
      rw [h] at hs
      have : m.rmw t (.val r) a u = .ok (res, m') := by
        simp only [Mem.rmw, Mem.deref, Mem.hiddenAt_of_check_ok hck, Bool.false_eq_true,
          ↓reduceIte, hck, hload, hloadU, hu', h, bind, Except.bind, pure, Except.pure]
      rw [this]
      exact ⟨⟨hs.1, rfl⟩, hs.2⟩

end

end LLVM2Lean.IR.MemInst

namespace LLVM2Lean.IR

open LLVM2Lean FVM FVM.Memory LLVM2Lean.IR.MemInst FVM.Concurrency FVM.Memory.Binding FVM.Memory.WeakModels

/-! ## The updates on `i32` -/

section
variable {w : Who}

/-- **A compare-exchange of `iN` integers**, no spurious failure: equal to `c`, it writes `n`; the
result is `{ value read, success }`. -/
theorem cmpxchgUpd_int (w : Nat) (r : Recs) (x c n : BitVec w) :
    cmpxchgUpd (.int w) (.int w (.val c)) (.int w (.val n)) false r (.int w (.val x)) =
      .ok (.agg [.int w (.val x), .int 1 (.val (if x == c then 1 else 0))],
        if x == c then some (.int w (.val n)) else none) := by
  by_cases h : x = c <;> simp [cmpxchgUpd, cmpxchgEq, h, bind, Except.bind, pure, Except.pure]

/-- **An exchange** writes its operand and answers the value read. -/
theorem rmwIntUpd_xchg (t : Ty) (v : Val) (r : Recs) (old : Val) :
    rmwIntUpd .xchg t v r old = .ok (old, some v) := by
  cases t <;> rfl

/-- The result of a compare-exchange, read back (`syncCasRes`). -/
theorem syncCasRes_agg (x : BitVec 32) (b : Bool) :
    syncCasRes 32 (.agg [.int 32 (.val x), .int 1 (.val (if b then 1 else 0))]) = pure (x, b) := by
  cases b <;> simp [syncCasRes, syncInt]

end

/-! ## The mutex's accesses as the heap's operations -/

section
variable [Who]

/-- **The compare-exchange of `pthread_mutex_lock`** (`FVM.SyncObjects.Mutex.lock`), as `Inst.exec` runs
`syncCasI (.int 32) .acquire .acquire` on the operands `q`, `0`, `w`: `Mem.rmw` at
`cmpxchgAlign (.int 32) 0 = 4`, with `cmpxchgUpd`, not `weak`, so no spurious failure. -/
def lockCas (q : Ptr) (w : BitVec 32) : M Val :=
  liftMem (·.rmw (.int 32) (.val q) 4 (cmpxchgUpd (.int 32) (syncI32 0) (syncI32 w) false))

/-- **The exchange of `pthread_mutex_unlock`** (`FVM.SyncObjects.Mutex.unlock`), as `Inst.exec` runs
`syncRmwI .xchg (.int 32) .release` on the operands `q`, `0`: `Mem.rmw` at
`alignOr (.int 32) 0 = 4`, with `rmwIntUpd .xchg`. -/
def unlockXchg (q : Ptr) : M Val :=
  liftMem (·.rmw (.int 32) (.val q) 4 (rmwIntUpd .xchg (.int 32) (syncI32 0)))

end

section
variable {w : Who}

theorem cmpxchgAlign_i32 : cmpxchgAlign (.int 32) 0 = 4 := rfl

theorem alignOr_i32 : alignOr (.int 32) 0 = 4 := rfl

/-- **`lockCas` is what `Inst.exec` runs for the lock's compare-exchange** (`Mutex.lock`): the
instruction `syncCasI (.int 32) .acquire .acquire` on the operands `q`, `0`, `w`, with no bytes
left unwritten by a `memory(write)` activation (`ur = []`, what `checkInstEffect` answers when
the thread's accesses are free of limits; otherwise the instruction is `unsupported`). -/
theorem lockCas_exec (q : Ptr) (w : BitVec 32) :
    Inst.exec #[.ptr (.val q), syncI32 0, syncI32 w] (syncCasI (.int 32) .acquire .acquire) [] =
      lockCas q w := by
  simp only [Inst.exec, syncCasI, Opd.eval, lockCas, cmpxchgAlign_i32, cmpxchgCapture]
  simp [Val.asPtr, syncI32, bind, pure]
  funext r
  simp [ReaderT.bind, ReaderT.pure, pure_bind]
  (erw [pure_bind]) <;> rfl

/-- **`unlockXchg` is what `Inst.exec` runs for the unlock's exchange** (`Mutex.unlock`): the
instruction `syncRmwI .xchg (.int 32) .release` on the operands `q`, `0`, with `ur = []` as for
`lockCas_exec`. -/
theorem unlockXchg_exec (q : Ptr) :
    Inst.exec #[.ptr (.val q), syncI32 0] (syncRmwI .xchg (.int 32) .release) [] = unlockXchg q := by
  simp only [Inst.exec, syncRmwI, Opd.eval, unlockXchg, alignOr_i32]
  simp [Val.asPtr, syncI32, bind, pure]
  funext r
  simp [ReaderT.bind, ReaderT.pure, pure_bind]
  (erw [pure_bind]) <;> rfl

/-- A read-modify-write is the heap's plain operation through `heapL`. -/
theorem liftMem_rmw_heap (t : Ty) (q : Ptr) (a : Nat) (u : Mem.RmwUpd) :
    (liftMem (·.rmw t (.val q) a u) : M Val) = memOp heapL id (HOp.rmw t (.val q) a u) := by
  have : (liftMem (·.rmw t (.val q) a u) : M Val) = memOp stL id (Op.rmw t (.val q) a u) :=
    liftMem_eq (Op.rmw t (.val q) a u)
  rw [this]
  exact memOpL_stL_plain _ _ rfl (stackFree _ rfl)

theorem lockCas_eq (q : Ptr) (w : BitVec 32) :
    lockCas q w = memOp heapL id
      (HOp.rmw (.int 32) (.val q) 4 (cmpxchgUpd (.int 32) (syncI32 0) (syncI32 w) false)) :=
  liftMem_rmw_heap ..

theorem unlockXchg_eq (q : Ptr) :
    unlockXchg q = memOp heapL id (HOp.rmw (.int 32) (.val q) 4 (rmwIntUpd .xchg (.int 32) (syncI32 0))) :=
  liftMem_rmw_heap ..

end

section
variable [Who]

/-- **The accesses of the synchronisation objects on the heap**, for the thread whose owner code is
`n`: each access is its instruction as `Inst.exec` runs it (`syncInst`, `syncEnv`), without the
frame `syncAcc` puts around it (no effect check, `ur = []`, no limits), over the whole memory; the
other parts are the thread step's (`syncOps`), but for the owner code (`FVM.SyncObjects.SyncOps.owner`),
`n` whatever the id: the lock and unlock on the heap run for one thread, named by its code
(`mutexLockH`, `mutexUnlockH`). -/
def heapOps (n : Nat) : FVM.SyncObjects.SyncOps Outcome St Event Heap Ptr Val where
  acc a := Inst.exec (syncEnv a) (syncInst a) []
  int := syncInt
  casRes := syncCasRes
  wordAt w h q := syncWordAt w (LShared.shHeap (H := Mem) h) q
  tag := mutexTag
  owner _ := n

end

section
variable {w : Who}

/-- The lock's compare-exchange on the heap is `lockCas`. -/
theorem heapOps_cas (n : Nat) (q : Ptr) (w : BitVec 32) :
    (heapOps n).acc (.cas 32 q 0 w .acquire .acquire) = lockCas q w :=
  lockCas_exec q w

/-- The unlock's exchange on the heap is `unlockXchg`. -/
theorem heapOps_xchg (n : Nat) (q : Ptr) :
    (heapOps n).acc (.rmw .xchg 32 q 0 .release) = unlockXchg q :=
  unlockXchg_exec q

end

section
variable [Who]

/-- **`pthread_mutex_lock` of the word at `q` by the thread whose owner code is `i`, on the heap**:
the library's lock (`FVM.SyncObjects.Mutex.lock`) at the heap's accesses for that code (`heapOps i`,
at any id: `Tid.root`): the owner word (`ownerWord?`), the compare-exchange (`lockCas`,
`heapOps_cas`), then the decision (`FVM.SyncObjects.Mutex.lockThen`), going on at `next` once the mutex
is taken. -/
def mutexLockH {C R : Type} (i : Nat) (q : Ptr) (retry next : C) : M (Next St Heap C R) :=
  FVM.SyncObjects.Mutex.lock (heapOps i) Tid.root q (fun _ => pure (.cont next)) retry

/-- **`pthread_mutex_unlock` of the word at `q` by the thread whose owner code is `i`, on the
heap**: the library's unlock (`FVM.SyncObjects.Mutex.unlock`) at the heap's accesses for that code
(`heapOps i`, at any id: `Tid.root`): the exchange (`unlockXchg`, `heapOps_xchg`) and its owner
check (`FVM.SyncObjects.Mutex.unlockCheck`), then on at `next`. -/
def mutexUnlockH {C R : Type} (i : Nat) (q : Ptr) (next : C) : M (Next St Heap C R) := do
  FVM.SyncObjects.Mutex.unlock (heapOps i) Tid.root q
  pure (.cont next)

end

section
variable {w : Who}

theorem heapOps_int (n w : Nat) (v : Val) : (heapOps n).int w v = syncInt w v := rfl

theorem heapOps_casRes (n w : Nat) (v : Val) : (heapOps n).casRes w v = syncCasRes w v := rfl

/-- Every thread's owner code at the heap's accesses for `n` is `n`. -/
theorem heapOps_owner (n : Nat) (t : Tid) : (heapOps n).owner t = n := rfl

/-- **The lock on the heap, written out**: the owner word, `lockCas`, its result, the decision. -/
theorem mutexLockH_eq {C R : Type} (i : Nat) (q : Ptr) (retry next : C) :
    (mutexLockH i q retry next : M (Next St Heap C R)) = (do
      let w ← ownerWord? i
      let (old, ok) ← syncCasRes 32 (← lockCas q w)
      FVM.SyncObjects.Mutex.lockThen (heapOps i) w q old ok (fun _ => pure (.cont next)) retry) := by
  unfold mutexLockH FVM.SyncObjects.Mutex.lock
  simp only [heapOps_owner, heapOps_cas, heapOps_casRes]

/-- **The unlock on the heap, written out**: the owner word, `unlockXchg`, its result, the owner
check, then on at `next`. -/
theorem mutexUnlockH_eq {C R : Type} (i : Nat) (q : Ptr) (next : C) :
    (mutexUnlockH i q next : M (Next St Heap C R)) = (do
      let w ← ownerWord? i
      FVM.SyncObjects.Mutex.unlockCheck w (← syncInt 32 (← unlockXchg q))
      pure (.cont next)) := by
  unfold mutexUnlockH FVM.SyncObjects.Mutex.unlock
  simp only [heapOps_owner, heapOps_xchg, heapOps_int, bind_assoc]

end

end LLVM2Lean.IR
